import ProofSTT.Foundation.Behavior.Syntax

/-!
The coinductive expression, the test against bottom and unrestricted
program contexts all yield the same comparison on every pair.
-/
namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}
open T
variable {ρ : Model} {i j l m t : T}

theorem formula_prop (rel x y : T) : (formula rel x y).Proposition := by
  intro op ρ v h
  exact imp_prop (inc x .nil) (inc y .nil) (inc_prop _ _) op ρ v h.1.1

theorem pairs_iff (p : T) (h : p.Proposition) (v : Val) :
    (pairs p).den ρ v ↔ ∃ x y, v = .cons x y ∧
      holds ordinary (push (one y) (push (one x) ρ)) p := by
  simp only [den,pairs,eval_iUnion,eval_top,any,true_and,when_prop _ _ _ _ _ h]
  simp only [eval,push,pair_one,Ty.one]
  exact exists_congr fun _ => exists_congr fun _ => and_comm

theorem body_iff (A : VTy) (ρ : Model) (v : Val) :
    body.den (push A ρ) v ↔ ∃ x y, v = .cons x y ∧ Step (unpack A) x y := by
  rw [body,pairs_iff _ (formula_prop _ _ _)]
  exact exists_congr fun x => exists_congr fun y =>
    and_congr_right fun _ => formula_iff (.var 2) (x := x) (y := y) rfl rfl

def pack (R : Relation) : VTy
  | .cons x y => R x y
  | _ => False

theorem greatest (ρ : Model) : simulation.den ρ = pack Below := by
  apply Ty.ext
  · intro v h
    obtain ⟨A,t,k⟩ := (den_nu ρ body v).mp h
    have sim : Simulation (unpack A) := by
      intro x y p
      obtain ⟨_,_,u,m⟩ := (body_iff A ρ _).mp (t (.cons x y) p)
      cases u; exact m
    obtain ⟨x,y,rfl,_⟩ := (body_iff A ρ _).mp (t v k)
    exact Behavior.coinduct sim (a := x) (b := y) k
  · apply T.coinduct
    intro v h
    cases v with
    | cons a b => exact (body_iff _ _ _).mpr ⟨_,_,rfl,unfold h⟩
    | _ => contradiction

theorem contextual_type (ρ : Model) (x y : Val) :
    simulation.den ρ (.cons x y) ↔
      ordinary (one y) empty ⊑ ordinary (one x) empty := by
  rw [greatest,singleton]; rfl

theorem coinductive_iff (p : i.den ρ = one x) (q : j.den ρ = one y) :
    holds ordinary ρ (approximates i j) ↔
      holds ordinary ρ (inc (.prod i j) simulation) := by
  rw [below_iff p q,holds_inc]
  change Below x y ↔ pair (i.den ρ) (j.den ρ) ⊑ simulation.den ρ
  rw [p,q,pair_one,one_sub,greatest]; rfl

theorem full_abstraction (p : i.den ρ = one x) (q : j.den ρ = one y) :
    holds ordinary ρ (contextual i j) ↔ ∀ (t : Expr) (σ : Env),
      Diverges (.eval (x::σ) t) ↔ Diverges (.eval (y::σ) t) := by
  rw [contextual_iff p q,contexts]

end ProofSTT.Foundation.Behavior
