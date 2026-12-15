import ProofSTT.Foundation.Universe.Program.Realize

/-!
Verification against a mathematical function in the object language.
No assumption of computability is made on the specification.
-/
namespace ProofSTT.Foundation.Universe.Program
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega (typed)
universe u

def represents (f a m : Term) := Term.meet (typed f funs) (eqv (table f a) m)
def executable (a m : Term) := Term.iUnion funs (eqv (table (.var 0) a.up) m.up)

variable {ρ : Env.{u}} {a b t f m x : Term} {F : Val}

theorem callable_iff :
    holds ρ (typed f funs) ↔ ∃ F, eval ρ f = one (runtime F) ∧ callable F := by
  rw [holds_typed,eval_funs]
  constructor
  · rintro ⟨_,e,_,p,rfl⟩; exact ⟨_,e,p⟩
  · rintro ⟨_,e,p⟩; exact ⟨_,e,at_runtime.mpr p⟩

theorem apply_table (h : holds ρ (typed f funs)) (k : holds ρ (typed x a)) :
    eval ρ (app (table f a) x) = eval ρ (output f x) := by
  obtain ⟨F,e,_⟩ := callable_iff.mp h
  obtain ⟨v,d,p⟩ := holds_typed.mp k
  funext z; apply propext
  rw [eval_app ρ (table_point e _) d,applyTo,fiber,IsSmall.decode,eval_sum,sums_at,at_row e,
    eval_output e d]
  exact ⟨And.right,fun t => ⟨p,t⟩⟩

/-- An extensional specification is realized exactly when every input
is a runtime value with a successful call yielding the specified answer. -/
theorem represents_iff (k : holds ρ (typed m (piTy a b))) :
    holds ρ (represents f a m) ↔ ∃ F, eval ρ f = one (runtime F) ∧ callable F ∧
      ∀ v, eval ρ a v → ∃ i j, v = runtime i ∧ (Cmd.call F i).Runs j ∧
        family ρ (app m.up (.var 0)) v = one (runtime j) := by
  obtain ⟨w,d,l⟩ := holds_typed.mp k
  rw [eval_pi] at l
  have eq (v) : family ρ (app m.up (.var 0)) v = applyTo w v :=
    eval_app _ ((eval_up ..).trans d) rfl
  rw [represents,holds_both,callable_iff,holds_eqv,d]
  constructor
  · rintro ⟨⟨F,e,c⟩,s⟩
    rw [table_point e] at s
    obtain rfl := (one_inj s).symm
    refine ⟨F,e,c,fun v p => ?_⟩
    obtain ⟨y,h⟩ := l.2 _ p
    have r : applyTo (small_rows e a).code v y := (congrFun h y).mpr rfl
    rw [applyTo,fiber,IsSmall.decode,eval_sum,sums_at] at r
    obtain ⟨i,j,rfl,q,rfl⟩ := (at_row e).mp r.2
    exact ⟨i,j,rfl,q,(eq _).trans h⟩
  · rintro ⟨F,e,c,s⟩
    refine ⟨⟨F,e,c⟩,?_⟩
    rw [table,lam,eval_box]
    suffices eval ρ (sumTy a (row f)) = contents w by
      rw [this]; exact boxed (box_contents l.code)
    have point (v) (p : eval ρ a v) : family ρ (row f) v = applyTo w v := by
      obtain ⟨i,j,rfl,q,h⟩ := s v p
      rw [eq] at h
      rw [h]
      exact unique_row e q
    rw [eval_sum]
    apply Ty.ext
    · intro z r
      obtain ⟨v,y,rfl,p,u⟩ := sums_iff.mp r
      exact (congrFun (point v p) y).mp u
    · intro z r
      obtain ⟨v,y,rfl,p,_⟩ := sums_iff.mp (l.typed _ r)
      exact sums_at.mpr ⟨p,(congrFun (point v p) y).mpr r⟩

theorem implements_lam (h : holds ρ (typed f funs))
    (p : ∀ v, eval ρ a v → family ρ (row f) v = family ρ t v) :
    holds ρ (represents f a (lam a t)) := by
  rw [represents,holds_both,holds_eqv,table,eval_lam,eval_lam]
  refine ⟨h,congrArg boxes (Ty.ext ?_ ?_)⟩
  · intro z k
    obtain ⟨v,w,rfl,q,d⟩ := sums_iff.mp k
    exact sums_at.mpr ⟨q,(congrFun (p v q) w).mp d⟩
  · intro z k
    obtain ⟨v,w,rfl,q,d⟩ := sums_iff.mp k
    exact sums_at.mpr ⟨q,(congrFun (p v q) w).mpr d⟩

/-- A singleton upper bound on the postcondition identifies the
mathematical function, without deciding equality of either program. -/
theorem specify (h : holds ρ (typed f (contract a b)))
    (p : ∀ v, eval ρ a v → ∃ y, family ρ t v = one y ∧ family ρ b v ⊑ family ρ t v) :
    holds ρ (represents f a (lam a t)) := by
  apply implements_lam ((realization ..).mp h).1
  obtain ⟨z,e,k⟩ := holds_typed.mp h
  obtain ⟨F,rfl,_,q⟩ := (eval_contract ..).mp k
  intro v m
  obtain ⟨y,d,l⟩ := p _ m
  obtain ⟨i,j,rfl,r,s⟩ := q _ m
  have u : runtime j = y := (congrFun d _).mp (l _ s)
  rw [d,← u]
  exact unique_row e r

theorem realized (h : holds ρ (represents f a m)) (p : holds ρ (typed m (piTy a b))) :
    holds ρ (typed f (contract a b)) := by
  rw [represents,holds_both,holds_eqv] at h
  refine (realization ..).mpr ⟨h.1,?_⟩
  rw [holds_typed,h.2]; exact holds_typed.mp p

theorem exists_program (h : holds ρ (represents f a m)) : holds ρ (executable a m) := by
  obtain ⟨c,k⟩ := (holds_both ..).mp h
  obtain ⟨F,e,l⟩ := callable_iff.mp c
  rw [executable,holds_some,eval_funs]
  refine ⟨runtime F,at_runtime.mpr l,?_⟩
  rw [holds_eqv,eval_up,table_point (F := F) (f := .var 0) (by rfl)]
  have q := (holds_eqv ..).mp k
  rw [table_point e] at q
  rw [← q]
  apply congrArg one
  rw [IsSmall.eq]
  funext z; apply propext
  rw [rows e,rows (F := F) (f := .var 0) (by rfl),eval_up]

end ProofSTT.Foundation.Universe.Program
