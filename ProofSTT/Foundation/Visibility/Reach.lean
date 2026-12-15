import ProofSTT.Foundation.Visibility.Local
import ProofSTT.Foundation.Observation

/-! Each kind of observation in the locality proof has an operation
in the plain syntax. The successful result test must ignore errors. -/
namespace ProofSTT.Foundation.Boundary.Visibility
open Ty Execution T
open Point (idFn atId)

variable {a b : T} {A B S : VTy} {ρ σ : Model} {v x y z f : Val} {n k : Nat}

def input (a : T) : T := .meet funs (.neg (.arr a .bot))
def output (a : T) : T := .meet funs (.neg (onSuccess top (.neg a)))
def parts (a : T) : T := .join (.prod a top) (.prod top a)
def nextTo (a : T) : T := .join (parts a) (.join (input a) (output a))

theorem input_iff (ρ : Model) (a : T) (v) :
    (input a).den ρ v ↔ callable v ∧ ∃ x, a.den ρ x ∧ ¬Diverges (.call v x) := by
  change funs.den ρ v ∧ ¬ordinary (a.den ρ) empty v ↔ _
  rw [den_funs,Observation.bottom]
  apply and_congr_right
  intro c
  simp [c]

theorem output_iff (ρ : Model) (a : T) (v) :
    (output a).den ρ v ↔ ∃ x y, (Cmd.call v x).Runs y ∧ a.den ρ y := by
  change funs.den ρ v ∧ ¬(onSuccess top (.neg a)).den ρ v ↔ _
  rw [den_funs,onSuccess_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun k => h.2 ⟨h.1,fun x _ y m u => k ⟨x,y,m,u⟩⟩
  · rintro ⟨x,y,m,e⟩
    exact ⟨ordinary.success_callable m,fun k => k.2 x (fun p => p) y m e⟩

theorem nextTo_iff (ρ : Model) (a : T) (v) :
    (nextTo a).den ρ v ↔ ∃ x, Edge v x ∧ a.den ρ x := by
  change (parts a).den ρ v ∨ (input a).den ρ v ∨ (output a).den ρ v ↔ _
  rw [input_iff,output_iff]
  constructor
  · rintro (h|⟨c,x,m,e⟩|⟨x,y,p,t⟩)
    · cases v <;> try exact h.elim False.elim False.elim
      exact h.elim (fun p => ⟨_,.left _ _,p.1⟩) (fun p => ⟨_,.right _ _,p.2⟩)
    · exact ⟨_,.arg c e,m⟩
    · exact ⟨_,.result x p,t⟩
  · rintro ⟨x,e,m⟩
    cases e with
    | left => exact .inl (.inl ⟨m,fun p => p⟩)
    | right => exact .inl (.inr ⟨fun p => p,m⟩)
    | arg c p => exact .inr (.inl ⟨c,x,m,p⟩)
    | result y p => exact .inr (.inr ⟨y,x,p,m⟩)

theorem plain_nextTo (h : plain a) : plain (nextTo a) := by
  have t := plain_success (a := top) (b := .neg a) rfl h
  simp [nextTo,input,output,parts,plain,funs,top,fragment,h]
  exact t

theorem scoped_nextTo (h : a.scopedAt k) : (nextTo a).scopedAt k := by
  have t := scope_success (a := top) (b := .neg a) (n := k) rfl h
  simp [nextTo,input,output,parts,funs,top,scopedAt,h]
  exact t

def reach (a : T) : Nat → T
  | 0 => a
  | n+1 => .join a (nextTo (reach a n))

theorem reach_iff (ρ : Model) (a : T) (n v) :
    (reach a n).den ρ v ↔ ∃ x, ball n v x ∧ a.den ρ x := by
  induction n generalizing v with
  | zero => simp [reach,ball,Ty.one]
  | succ n ih =>
    change a.den ρ v ∨ (nextTo (reach a n)).den ρ v ↔ _
    rw [nextTo_iff]
    constructor
    · rintro (m|⟨x,e,h⟩)
      · exact ⟨_,center _ _,m⟩
      obtain ⟨z,k,t⟩ := (ih x).mp h
      exact ⟨z,step e _ k,t⟩
    · rintro ⟨x,rfl | ⟨z,e,t⟩,m⟩
      · exact .inl m
      exact .inr ⟨z,e,(ih z).mpr ⟨_,t,m⟩⟩

theorem plain_reach (n) (h : plain a) : plain (reach a n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact Bool.and_eq_true_iff.mpr ⟨h,plain_nextTo ih⟩

theorem scoped_reach (n) (h : a.scopedAt k) : (reach a n).scopedAt k := by
  induction n with
  | zero => exact h
  | succ _ ih => exact Bool.and_eq_true_iff.mpr ⟨h,scoped_nextTo ih⟩

end ProofSTT.Foundation.Boundary.Visibility
