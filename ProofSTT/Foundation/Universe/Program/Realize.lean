import ProofSTT.Foundation.Universe.Program.Contract

/-!
Successful evaluation defines a small graph even for a partial
program. For a callable it defines a mathematical dependent section
exactly when the program is total with the given postcondition.
-/
namespace ProofSTT.Foundation.Universe.Program
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega (typed)
universe u

variable {ρ : Env.{u}} {a b f g x : Term} {F G i : Val}

theorem unique_row {j : Val} (e : eval ρ f = one (runtime F)) (k : (Cmd.call F i).Runs j) :
    family ρ (row f) (runtime i) = one (runtime j) := by
  apply Ty.ext
  · intro z t
    obtain ⟨l,w,d,u,rfl⟩ := (at_row e).mp t
    obtain rfl := runtime_inj d
    exact congrArg runtime (Cmd.deterministic u k)
  · rintro _ rfl; exact (at_call e i j).mpr k

theorem rows (e : eval ρ f = one (runtime F)) (a : Term) (z : Obj.{u}) :
    eval ρ (sumTy a (row f)) z ↔ ∃ i j, z = runtime (.cons i j) ∧
      eval ρ a (runtime i) ∧ (Cmd.call F i).Runs j := by
  rw [eval_sum,sums_iff]
  constructor
  · rintro ⟨v,w,rfl,p,q⟩
    obtain ⟨i,j,rfl,h,rfl⟩ := (at_row e).mp q
    exact ⟨i,j,rfl,p,h⟩
  · rintro ⟨i,j,rfl,p,q⟩
    exact ⟨_,_,rfl,p,(at_call e i j).mpr q⟩

theorem small_rows (e : eval ρ f = one (runtime F)) (a : Term) :
    IsSmall (eval ρ (sumTy a (row f))) := by
  apply (IsSmall.runtimeSet any).sub
  intro z p
  obtain ⟨i,j,rfl,_⟩ := (rows e a z).mp p
  exact ⟨.cons i j,trivial,rfl⟩

theorem table_point (e : eval ρ f = one (runtime F)) (a : Term) :
    eval ρ (table f a) = one (small_rows e a).code := boxed (small_rows e a).witness

theorem table_app (e : eval ρ f = one (runtime F)) (d : eval ρ x = one (runtime i))
    (a : Term) (z : Obj.{u}) :
    eval ρ (app (table f a) x) z ↔ eval ρ a (runtime i) ∧
      ∃ j, (Cmd.call F i).Runs j ∧ z = runtime j := by
  rw [eval_app ρ (table_point e _) d,applyTo,fiber,IsSmall.decode,eval_sum,sums_at,at_row e]
  simp

theorem table_ext (e : eval ρ f = one (runtime F)) (d : eval ρ g = one (runtime G))
    (a : Term) :
    holds ρ (eqv (table f a) (table g a)) ↔
      ∀ i, eval ρ a (runtime i) → ∀ j, (Cmd.call F i).Runs j ↔ (Cmd.call G i).Runs j := by
  rw [holds_eqv,table_point e,table_point d,
    show ∀ y z : Obj.{u}, one y = one z ↔ y = z from
      fun _ _ => ⟨one_inj,by rintro rfl; rfl⟩,IsSmall.eq]
  constructor
  · intro p i h j
    have k := iff_of_eq (congrFun p (node (runtime i) (runtime j)))
    simpa only [eval_sum,sums_at,h,true_and,at_call e,at_call d] using k
  · intro p
    funext z; apply propext
    rw [rows e,rows d]
    exact exists_congr fun i => exists_congr fun j =>
      and_congr_right fun _ => and_congr_right fun k => p i k j

/-- Callability remains essential, since every program has an empty
graph on the empty domain. -/
theorem realization (ρ : Env.{u}) (f a b : Term) :
    holds ρ (typed f (contract a b)) ↔
      holds ρ (typed f funs) ∧ holds ρ (typed (table f a) (piTy a b)) := by
  constructor
  · intro p
    obtain ⟨v,e,q⟩ := holds_typed.mp p
    obtain ⟨F,rfl,c,h⟩ := (eval_contract ..).mp q
    refine ⟨holds_typed.mpr ⟨_,e,by rw [eval_funs,at_runtime]; exact c⟩,?_⟩
    have sm : IsSmall (eval ρ a) := by
      apply (IsSmall.runtimeSet any).sub
      intro x k
      obtain ⟨i,_,rfl,_⟩ := h _ k
      exact ⟨i,trivial,rfl⟩
    apply pi_intro sm
    intro x k
    obtain ⟨i,j,rfl,m,n⟩ := h _ k
    exact ⟨_,unique_row e m,n⟩
  · rintro ⟨p,q⟩
    obtain ⟨v,e,k⟩ := holds_typed.mp p
    rw [eval_funs] at k
    obtain ⟨F,c,rfl⟩ := k
    obtain ⟨w,d,l⟩ := holds_typed.mp q
    rw [table_point e] at d
    obtain rfl := (one_inj d).symm
    rw [eval_pi] at l
    refine holds_typed.mpr ⟨_,e,(eval_contract ..).mpr ⟨F,rfl,c,?_⟩⟩
    intro v t
    obtain ⟨y,h⟩ := l.2 _ t
    have m : applyTo (small_rows e a).code v y := (congrFun h y).mpr rfl
    have n := (l.result m).2
    rw [applyTo,fiber,IsSmall.decode,eval_sum,sums_at] at m
    obtain ⟨i,j,rfl,r,rfl⟩ := (at_row e).mp m.2
    exact ⟨i,j,rfl,r,n⟩

theorem transfer (ρ : Env.{u}) (f a b : T) :
    holds ρ (base (T.typed f (T.pi a b))) ↔
      holds ρ (typed (base f) funs) ∧
      holds ρ (typed (table (base f) (base a)) (piTy (base a) (base b))) := by
  rw [← typed_base,← realization,holds_typed,holds_typed,contract_base]

theorem table_base (ρ : Env.{u}) (t s : T) (e : t.den (model ρ) = one F) :
    eval ρ (table (base t) (base s)) = eval ρ (.box (base (T.graphOn t s))) := by
  unfold table lam
  rw [eval_box,eval_box,eval_base]
  apply congrArg boxes
  funext z; apply propext
  rw [rows (base_point ρ e),eval_base]
  constructor
  · rintro ⟨i,j,rfl,p,q⟩
    exact at_runtime.mpr ((T.graph_iff _ _ _ e).mpr ⟨i,j,rfl,at_runtime.mp p,q⟩)
  · rintro ⟨w,k,rfl⟩
    obtain ⟨i,j,rfl,p,q⟩ := (T.graph_iff _ _ _ e).mp k
    exact ⟨i,j,rfl,at_runtime.mpr p,q⟩

end ProofSTT.Foundation.Universe.Program
