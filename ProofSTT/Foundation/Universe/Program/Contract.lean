import ProofSTT.Foundation.Universe.Program.Translate
import ProofSTT.Foundation.Universe.Check.Maps
import ProofSTT.Foundation.Calls

/-!
Ordinary arrows ignore inputs outside the runtime region. Subtracting
the arrow to bottom therefore *excludes* an attempted total call on
a mathematical value. Recover a genuine dependent runtime contract
even for domains and result families written in the larger algebra.
-/
namespace ProofSTT.Foundation.Universe.Program
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega (typed)
universe u

def funs := Term.arr .bot .bot
def succeeds (x b : Term) := diff (.arr x b) (.arr x .bot)
def contract (a b : Term) := Term.meet funs (inter a (succeeds (.var 0) b))
def output (f x : Term) := collect (inc f.up (succeeds x.up (.var 0)))
def row (f : Term) := output f.up (.var 0)
def table (f a : Term) := lam a (row f)

variable {ρ : Env.{u}} {x a b f : Term} {v z : Obj.{u}} {F : Val}

theorem eval_funs (ρ : Env.{u}) : eval ρ funs = spread callable := by
  change spread (ordinary empty empty) = _
  rw [ordinary.empty_domain]

theorem eval_succeeds (e : eval ρ x = one v) :
    eval ρ (succeeds x b) (runtime F) ↔
      ∃ i j, v = runtime i ∧ (Cmd.call F i).Runs j ∧ eval ρ b (runtime j) := by
  change (arrow (eval ρ x) (eval ρ b) (runtime F) ∧
     ¬ arrow (eval ρ x) empty (runtime F)) ↔ _
  rw [e,arrow_runtime,arrow_runtime]
  by_cases k : ∃ i, v = runtime i
  · obtain ⟨i,rfl⟩ := k
    rw [slice_one,show slice.{u} empty = empty from rfl,ordinary.success]
    simp [Cmd.Has,slice]
  · have d : slice (one v) = empty := by
      apply Ty.ext
      · intro i p; exact (k ⟨i,Eq.symm p⟩).elim
      · intro _ h; contradiction
    rw [d,ordinary.empty_domain,ordinary.empty_domain]
    exact ⟨fun p => (p.2 p.1).elim,by rintro ⟨i,_,l,_⟩; exact (k ⟨i,l⟩).elim⟩

theorem eval_output (e : eval ρ f = one (runtime F)) (d : eval ρ x = one v) :
    eval ρ (output f x) z ↔
      ∃ i j, v = runtime i ∧ (Cmd.call F i).Runs j ∧ z = runtime j := by
  rw [output,eval_collect,holds_inc,eval_up,e,one_le,eval_succeeds ((eval_up ..).trans d)]
  simp [eval_var,one,push,eq_comm]

theorem at_row (e : eval ρ f = one (runtime F)) :
    family ρ (row f) v z ↔
      ∃ i j, v = runtime i ∧ (Cmd.call F i).Runs j ∧ z = runtime j :=
  eval_output ((eval_up ..).trans e) rfl

theorem at_call (e : eval ρ f = one (runtime F)) (i j : Val) :
    family ρ (row f) (runtime i) (runtime j) ↔ (Cmd.call F i).Runs j := by
  simp [at_row e]

theorem eval_contract (ρ : Env.{u}) (a b : Term) (z : Obj.{u}) :
    eval ρ (contract a b) z ↔ ∃ F, z = runtime F ∧ callable F ∧
      ∀ v, eval ρ a v → ∃ i j, v = runtime i ∧ (Cmd.call F i).Runs j ∧ family ρ b v (runtime j) := by
  rw [contract,eval_meet,eval_funs]
  constructor
  · rintro ⟨⟨F,c,rfl⟩,p⟩
    exact ⟨F,rfl,c,fun _ k => (eval_succeeds (x := .var 0) rfl).mp ((eval_inter ..).mp p _ k)⟩
  · rintro ⟨F,rfl,c,p⟩
    exact ⟨at_runtime.mpr c,(eval_inter ..).mpr fun _ k =>
      (eval_succeeds (x := .var 0) rfl).mpr (p _ k)⟩

theorem contract_base (ρ : Env.{u}) (a b : T) :
    eval ρ (contract (base a) (base b)) = eval ρ (base (T.pi a b)) := by
  have eq (i : Val) : family ρ (base b) (runtime i) =
      spread (b.den (Foundation.push (one i) (model ρ))) := by
    rw [family,eval_base,model_push,slice_one]
  rw [eval_base ρ (T.pi a b),T.den_pi]
  apply Ty.ext
  · intro z k
    obtain ⟨F,rfl,c,p⟩ := (eval_contract ..).mp k
    refine at_runtime.mpr ⟨c,fun i d => ?_⟩
    obtain ⟨i',j,r,m,n⟩ := p (runtime i) (by rw [eval_base]; exact at_runtime.mpr d)
    obtain rfl := runtime_inj r
    rw [eq,at_runtime] at n
    exact ⟨j,m,n⟩
  · rintro _ ⟨F,⟨c,p⟩,rfl⟩
    rw [eval_contract]
    refine ⟨F,rfl,c,?_⟩
    rw [eval_base]
    rintro _ ⟨i,d,rfl⟩
    obtain ⟨j,m,n⟩ := p _ d
    exact ⟨i,j,rfl,m,by rw [eq,at_runtime]; exact n⟩

theorem base_point {t : T} (ρ : Env.{u}) (e : t.den (model ρ) = one F) :
    eval ρ (base t) = one (runtime F) := by
  rw [eval_base,e]
  funext z; simp [spread,one]

theorem typed_base (ρ : Env.{u}) (t s : T) :
    holds ρ (typed (base t) (base s)) ↔ holds ρ (base (T.typed t s)) := by
  rw [holds_typed,holds_base,T.typed_iff]
  constructor
  · rintro ⟨v,e,k⟩
    rw [eval_base] at k
    obtain ⟨i,h,rfl⟩ := k
    rw [eval_base] at e
    exact ⟨i,by simpa only [slice_spread,slice_one] using congrArg slice e,h⟩
  · rintro ⟨i,e,k⟩
    exact ⟨_,base_point ρ e,by rw [eval_base,at_runtime]; exact k⟩

end ProofSTT.Foundation.Universe.Program
