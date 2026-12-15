import ProofSTT.Algebra.Math.Numbers

/-!
Dedekind cuts of rational representatives. Downward closure includes equality,
so the truth of membership cannot depend on the representative. A sequence
is one set of pairs of an index and a rational code.
-/
namespace ProofSTT.Algebra.Math.Cuts
open Arithmetic Upper

abbrev Rep := Nat × Nat × Nat
abbrev Pred := Ty Rep
def rat (x : Rep) := Q.ofN x.1 x.2.1 x.2.2
def encode (x : Rep) := pack x.1 (pack x.2.1 x.2.2)
def part (A : Ty Nat) : Pred := fun x => A (encode x)
def seqAt (A : Ty Nat) (i : Nat) : Pred := fun x => A (pack i (encode x))

def Cut (P : Pred) : Prop :=
  (∃ x, P x) ∧ (∃ x, ¬ P x) ∧
  (∀ x y, rat x ≤ rat y → P y → P x) ∧
  (∀ x, P x → ∃ y, P y ∧ rat x < rat y)

def Below (P Q : Pred) := ∀ x, P x → Q x
def UpperBound (A B : Ty Nat) := ∀ n, Below (seqAt A n) (part B)

theorem represents (r : Rat) : ∃ x, rat x = r := by
  obtain ⟨a,b,c,h⟩ := Q.onto r
  exact ⟨(a,b,c),h⟩

theorem respects {P : Pred} (h : Cut P) {x y : Rep} (e : rat x = rat y) :
    P x ↔ P y := by
  exact ⟨h.2.2.1 _ _ (by grind),h.2.2.1 _ _ (by grind)⟩

def embed (r : Rat) : Pred := fun x => rat x < r

theorem embed_cut (r : Rat) : Cut (embed r) := by
  obtain ⟨a,ha⟩ := represents (r-1)
  obtain ⟨b,hb⟩ := represents r
  unfold Cut embed
  refine ⟨⟨a,by grind⟩,⟨b,by grind⟩,?_,?_⟩
  · intros; grind
  · intro x hx
    obtain ⟨y,hy⟩ := represents ((rat x+r)/2)
    exact ⟨y,by grind,by grind⟩

theorem embed_order (r s : Rat) : Below (embed r) (embed s) ↔ r ≤ s := by
  unfold Below embed
  constructor
  · intro h
    obtain ⟨x,hx⟩ := represents s
    by_cases k : r ≤ s
    · exact k
    · have l := h x (by grind)
      grind
  · intros; grind

theorem total {P Q : Pred} (p : Cut P) (q : Cut Q) : Below P Q ∨ Below Q P := by
  by_cases e : Below P Q
  · exact .inl e
  · have witness : ∃ x, P x ∧ ¬ Q x := by
      apply Classical.byContradiction
      intro k
      exact e (fun x u => Classical.byContradiction (fun n => k ⟨x,u,n⟩))
    obtain ⟨x,h,n⟩ := witness
    right
    intro y k
    rcases Rat.le_total (a := rat x) (b := rat y) with l | l
    · exact (n (q.2.2.1 _ _ l k)).elim
    · exact p.2.2.1 _ _ l h

/-- A single set variable can denote a cut or a sequence of cuts. The
depth argument counts the intervening number binders over representatives. -/
inductive View where
  | plain (i : Nat)
  | row (i : Nat)

def point (v : View) (depth : Nat) (x : Q) : F :=
  match v with
  | .plain i => .mem x.code i
  | .row i => .mem (tuple (nv depth) x.code) i

def meaning (ν : Numbers) (σ : Sets) : View → Pred
  | .plain i => part (σ i)
  | .row i => seqAt (σ i) (ν 0)

def cut (v : View) : F :=
  let x := Q.var 3
  let y := Q.var 0
  conj (Q.ex (point v 3 y))
    (conj (Q.ex (neg (point v 3 y)))
    (conj (Q.all (Q.all (.imp (neg (Q.less y x)) (.imp (point v 6 y) (point v 6 x)))))
          (Q.all (.imp (point v 3 y) (Q.ex (conj (point v 6 y) (Q.less x y)))))))

def below (p q : View) : F :=
  Q.all (.imp (point p 3 (Q.var 0)) (point q 3 (Q.var 0)))

def extend (x : Rep) (ν : Numbers) := push x.2.2 (push x.2.1 (push x.1 ν))

theorem forallRep (p : F) (ν : Numbers) (σ : Sets) :
    (Q.all p).holds ν σ ↔ ∀ x, p.holds (extend x ν) σ :=
  ⟨fun h x => h x.1 x.2.1 x.2.2,fun h a b c => h (a,b,c)⟩

theorem existsRep (p : F) (ν : Numbers) (σ : Sets) :
    (Q.ex p).holds ν σ ↔ ∃ x, p.holds (extend x ν) σ := by
  rw [Q.ex_iff]
  exact ⟨fun ⟨a,b,c,h⟩ => ⟨(a,b,c),h⟩,fun ⟨x,h⟩ => ⟨x.1,x.2.1,x.2.2,h⟩⟩

private theorem at₁ (ν : Numbers) (σ : Sets) (v : View) (x : Rep) :
    (point v 3 (Q.var 0)).holds (extend x ν) σ ↔ meaning ν σ v x := by
  cases v <;> simp only [point,Formula.holds,Q.code,tuple_val] <;> rfl

private theorem at₂ (ν : Numbers) (σ : Sets) (v : View) (x y : Rep) :
    (point v 6 (Q.var 3)).holds (extend y (extend x ν)) σ ↔ meaning ν σ v x := by
  cases v <;> simp only [point,Formula.holds,Q.code,tuple_val] <;> rfl

private theorem at₃ (ν : Numbers) (σ : Sets) (v : View) (x y : Rep) :
    (point v 6 (Q.var 0)).holds (extend y (extend x ν)) σ ↔ meaning ν σ v y := by
  cases v <;> simp only [point,Formula.holds,Q.code,tuple_val] <;> rfl

private theorem now (ν : Numbers) (x : Rep) : (Q.var 0).value (extend x ν) = rat x := rfl
private theorem prev (ν : Numbers) (x y : Rep) :
    (Q.var 3).value (extend y (extend x ν)) = rat x := rfl

theorem cut_iff (ν : Numbers) (σ : Sets) (v : View) :
    (cut v).holds ν σ ↔ Cut (meaning ν σ v) := by
  simp only [cut,Cut,conj_iff,existsRep,forallRep,neg,Formula.holds,at₁,at₂,at₃,
    Q.less_iff,now,prev,imp_false,Rat.not_lt]

theorem below_iff (ν : Numbers) (σ : Sets) (v w : View) :
    (below v w).holds ν σ ↔ Below (meaning ν σ v) (meaning ν σ w) := by
  simp only [below,forallRep,Formula.holds,at₁,Below]

def allCuts (i : Nat) : F := .allNum (cut (.row i))
def upper (i j : Nat) : F := .allNum (below (.row i) (.plain j))

theorem allCuts_iff (ν : Numbers) (σ : Sets) (i : Nat) :
    (allCuts i).holds ν σ ↔ ∀ n, Cut (seqAt (σ i) n) := by
  simp only [allCuts,Formula.holds,cut_iff,meaning,push]

theorem upper_iff (ν : Numbers) (σ : Sets) (i j : Nat) :
    (upper i j).holds ν σ ↔ UpperBound (σ i) (σ j) := by
  simp only [upper,Formula.holds,below_iff,meaning,push,UpperBound]

def exSet (p : F) := neg (.allSet (neg p))
theorem exSet_iff (ν : Numbers) (σ : Sets) (p : F) :
    (exSet p).holds ν σ ↔ ∃ A : Ty Nat, p.holds ν (push A σ) := by
  simp [exSet,neg,Formula.holds]

def lub : F :=
  .allSet (.imp (allCuts 0)
    (.imp (exSet (conj (cut (.plain 0)) (upper 1 0)))
      (exSet (conj (cut (.plain 0)) (conj (upper 1 0)
        (.allSet (.imp (conj (cut (.plain 0)) (upper 2 0))
                       (below (.plain 1) (.plain 0)))))))))

/-- The witness is the union. The bound supplies a missing rational and
roundness follows by staying in a single member of the sequence. -/
theorem complete : Theorem lub := by
  rw [theorem_iff,TrueInNat]
  simp only [lub,Formula.holds,conj_iff,allCuts_iff,exSet_iff,upper_iff,below_iff,
    cut_iff,meaning,push]
  rintro A h ⟨B,hB,k⟩
  let U : Ty Nat := fun z => ∃ n, A (pack n z)
  refine ⟨U,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := (h 0).1
    obtain ⟨y,hy⟩ := hB.2.1
    refine ⟨⟨x,0,hx⟩,⟨y,?_⟩,?_,?_⟩
    · rintro ⟨n,u⟩
      exact hy (k n y u)
    · rintro a b l ⟨n,u⟩
      exact ⟨n,(h n).2.2.1 _ _ l u⟩
    · rintro a ⟨n,u⟩
      obtain ⟨b,bm,l⟩ := (h n).2.2.2 a u
      exact ⟨b,⟨n,bm⟩,l⟩
  · exact fun n _ u => ⟨n,u⟩
  · rintro C ⟨_,u⟩ a ⟨n,m⟩
    exact u n a m

theorem representable (P : Pred) : ∃ A : Ty Nat, part A = P := by
  let A : Ty Nat := fun n => ∃ x, n = encode x ∧ P x
  refine ⟨A,?_⟩
  funext x
  apply propext
  constructor
  · rintro ⟨y,e,h⟩
    have k : x = y := by
      obtain ⟨a,b,c⟩ := x
      obtain ⟨d,f,g⟩ := y
      simpa [encode] using e
    exact k.symm ▸ h
  · exact fun h => ⟨x,rfl,h⟩

def orderLaw : F := .allSet (.allSet
  (.imp (cut (.plain 1)) (.imp (cut (.plain 0))
    (disj (below (.plain 1) (.plain 0)) (below (.plain 0) (.plain 1))))))

theorem linear : Theorem orderLaw := by
  rw [theorem_iff,TrueInNat]
  simp only [orderLaw,Formula.holds,cut_iff,disj_iff,below_iff,meaning,push]
  exact fun _ _ => total

theorem inhabited : Theorem (exSet (cut (.plain 0))) := by
  rw [theorem_iff,TrueInNat,exSet_iff]
  obtain ⟨A,e⟩ := representable (embed 0)
  refine ⟨A,?_⟩
  rw [cut_iff,meaning,push,e]
  exact embed_cut _

end ProofSTT.Algebra.Math.Cuts
