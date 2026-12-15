import ProofSTT.Foundation.Hierarchy.Rank.Strict
import ProofSTT.Foundation.Hierarchy.Realization

/-!
Sharp rank of a semantic verifier. A purported verifier is a definable
relation on ((left code, right code), witness). It need not terminate,
or even be computable. Even restricted to rank-zero conclusions, soundness
at its own bound prevents completeness. One more rank suffices for truth
on every well-formed input of the lower fragment.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank.Verification
open Term Ty

def request (a b : Term) (w : Val) := Val.cons (.cons (code a) (code b)) w

def ClosedAt (n : Nat) (a : Term) := a.valid [] 0 ∧ a.bounded n
def TrueAt (a b : Term) := ∀ ρ, eval ρ 0 a ⊑ eval ρ 0 b
def Accepts (r a b : Term) := ∃ w, eval zero 0 r (request a b w)
def Sound (n : Nat) (r : Term) := ∀ a b, ClosedAt n a → ClosedAt n b → Accepts r a b → TrueAt a b
def Complete (n : Nat) (r : Term) := ∀ a b, ClosedAt n a → ClosedAt n b → TrueAt a b → Accepts r a b

def missing (r : Term) := Term.neg (collect 0 (.iUnion 0 top
  (inc 0 (.prod (.prod (.prod (.lit (T.encode 1)) (.var 1)) (.var 1)) (.var 0)) r.up.up)))
def name (t : Term) := Term.lit (code t)

variable {r a b : Term} {n m : Nat}

theorem closed_missing (h : ClosedAt n r) : ClosedAt n (missing r) := by
  constructor
  · apply valid_collect
    exact Bool.and_eq_true_iff.mpr ⟨rfl,valid_inc (by simp [valid]) (valid_up (valid_up h.1 _) _)⟩
  · simp [missing,collect,refineBy,select,inc,notP,diff,squash,truth,top,Term.bounded,
      Term.up,bounded_rename,h.2]

theorem missing_iff (r t : Term) :
    eval zero 0 (missing r) (code t) ↔ ¬Accepts r (name t) t := by
  simp only [missing,eval_neg,eval_collect,holds_some,eval_top,true_and,holds_inc,eval_prod,
    eval_var,add_next,add_here,eval_up]
  change (¬∃ w : Domain 0, product (i := 0)
    (product (i := 0) (product (i := 0) (one (T.encode 1)) (one (code t))) (one (code t))) (one w) ⊑ eval zero 0 r) ↔ _
  simp only [product_one (i := 0),one_le]
  rfl

theorem self (h : ClosedAt n r) :
    TrueAt (name (missing r)) (missing r) ↔ ¬Accepts r (name (missing r)) (missing r) := by
  rw [← missing_iff]
  exact ⟨fun p => p zero _ rfl,fun p ρ => by
    rw [Term.closed (closed_missing h).1 ρ zero]
    exact (one_le ..).mpr p⟩

/-- A specific true inclusion with no accepting witness. -/
theorem incomplete (h : ClosedAt n r) (s : Sound n r) :
    TrueAt (name (missing r)) (missing r) ∧ ¬Accepts r (name (missing r)) (missing r) := by
  have k := self h
  have no : ¬Accepts r (name (missing r)) (missing r) :=
    fun m => k.mp (s (name (missing r)) _ ⟨rfl,rfl⟩ (closed_missing h) m) m
  exact ⟨k.mpr no,no⟩

/-- The higher relation can ignore its witness. It describes truth,
and this theorem does not make it an executable checker. -/
def relation (n : Nat) :=
  let check := inc 0 (interpret (Nat.zero_le n) (.var 1)) (interpret (Nat.zero_le n) (.var 0))
  Term.prod (.iUnion 0 top (.iUnion 0 top (select check (.prod (.var 1) (.var 0))))) top

theorem safe (n : Nat) : Safe n [] 0 (relation n) :=
  let z := Nat.zero_le (n+1)
  Safe.prod (Safe.union z Safe.any (Safe.union z Safe.any (Safe.select (Safe.inc z
    (Safe.interpret (Nat.zero_le n) Safe.next) (Safe.interpret (Nat.zero_le n) Safe.here))
    (Safe.prod Safe.next Safe.here)))) Safe.any

theorem relation_iff (l : ClosedAt n a) (k : ClosedAt n b) (w : Val) :
    eval zero 0 (relation n) (request a b w) ↔ TrueAt a b := by
  change product (i := 0) _ _ (node 0 (node 0 (code a) (code b)) w) ↔ _
  rw [at_node,and_iff_left (eval_top zero 0 w)]
  simp only [eval_iUnion,eval_top,true_and,eval_select,eval_prod,eval_var,add_here,add_next,
    at_node,one]
  simp only [← and_assoc,exists_eq_right']
  have e : ∀ ρ, eval ρ 0 a ⊑ eval ρ 0 b ↔ eval zero 0 a ⊑ eval zero 0 b :=
    fun ρ => by rw [Term.closed l.1 ρ zero,Term.closed k.1 ρ zero]
  rw [holds_inc,interpret_code _ n _ a l.1 l.2 (by simp),interpret_code _ n _ b k.1 k.2 (by simp)]
  exact ⟨fun d ρ => (e ρ).mpr d,fun d => d zero⟩

/-- Defining a complete truth relation for rank n takes exactly n+1,
even with arbitrary runtime proof objects available as witnesses. -/
theorem exact_rank (n m : Nat) :
    (∃ r, ClosedAt m r ∧ Sound n r ∧ Complete n r) ↔ n < m := by
  constructor
  · rintro ⟨r,h,s,c⟩
    apply Nat.lt_of_not_ge
    intro z
    have d : ClosedAt n r := ⟨h.1,bounded_mono z r h.2⟩
    obtain ⟨v,u⟩ := incomplete d s
    exact u (c (name (missing r)) _ ⟨rfl,rfl⟩ (closed_missing d) v)
  · intro l
    exact ⟨relation n,⟨(safe n).valid,bounded_mono l _ (safe n).bounded⟩,
      by rintro a b h k ⟨w,u⟩; exact (relation_iff h k w).mp u,
      fun _ _ h k v => ⟨.nil,(relation_iff h k _).mpr v⟩⟩

/-- A verifier may have a captured environment and can signal rejection
in any way. Only an actual successful return of :accept counts. -/
def program (f : Val) := collect 0 (returns (.lit f) (.var 0) (.lit (.atom "accept")))
def AcceptsBy (f : Val) (a b : Term) :=
  ∃ w, (Cmd.call f (request a b w)).Runs (.atom "accept")

theorem program_iff (f : Val) (a b : Term) : Accepts (program f) a b ↔ AcceptsBy f a b := by
  unfold Accepts AcceptsBy
  apply exists_congr
  intro w
  rw [program,eval_collect]
  exact returns_iff _ rfl (add_here ..) rfl

theorem no_complete_program (f : Val)
    (s : ∀ a b, ClosedAt 0 a → ClosedAt 0 b → AcceptsBy f a b → TrueAt a b) :
    ∃ a b, ClosedAt 0 a ∧ ClosedAt 0 b ∧ TrueAt a b ∧ ¬AcceptsBy f a b := by
  have h : ClosedAt 0 (program f) := ⟨rfl,rfl⟩
  have k : Sound 0 (program f) := fun a b l q e => s _ _ l q ((program_iff ..).mp e)
  obtain ⟨v,u⟩ := incomplete h k
  exact ⟨name (missing (program f)),_,⟨rfl,rfl⟩,closed_missing h,v,fun e => u ((program_iff ..).mpr e)⟩

end ProofSTT.Foundation.Hierarchy.Rank.Verification
