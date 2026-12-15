import ProofSTT.Foundation.RelationalMap
import ProofSTT.Programs

/-!
Comparison with the original, host-indexed specification of map.
All dependent postconditions are recovered by quantifying over
ordinary types of pairs. No symbol for the host function is needed.
-/
namespace ProofSTT.Foundation.RelationalMap
open Ty T

theorem erasure : Expr.lam plan.erase = Programs.map := rfl

def relation (P : Val → VTy) : VTy
  | .cons x y => P x y
  | _ => False

def sectionOf (R : VTy) : Val → VTy := fun x y => R (.cons x y)

theorem all_relations (P : Val → VTy) : sectionOf (relation P) = P := rfl

theorem step (ρ : Model) (r : Nat) (R : VTy) (xs ys : Val) :
    (layer r).den (push R ρ) (.cons xs ys) ↔
      (xs = .nil ∧ ys = .nil) ∨ ∃ x y t u, ρ r (.cons x y) ∧ R (.cons t u) ∧
        xs = .cons x t ∧ ys = .cons y u := by
  let m := push R ρ
  have head (x y : Val) :
      (fiber (.var (r+2)) (.var 0)).den (push (one x) m) y ↔ ρ r (.cons x y) :=
    fiber_iff _ _ _ (X := x) (by rfl)
  let env := fun x y t => push (one t) (push (one y) (push (one x) m))
  have tail (x y t u : Val) :
      (fiber (.var 3) (.var 0)).den (env x y t) u ↔ R (.cons t u) :=
    fiber_iff _ _ _ (X := t) (by rfl)
  have both (x y t u : Val) :
      (T.prod (.prod (.var 3) (.var 1)) (.prod (.var 2) (.var 0))).den
        (push (one u) (env x y t)) (.cons xs ys) ↔ xs = .cons x t ∧ ys = .cons y u := by
    change pair (one x) (one t) xs ∧ pair (one y) (one u) ys ↔ _
    rw [pair_one,pair_one]; rfl
  constructor
  · rintro (e|⟨x,_,y,h,t,_,u,j,k⟩)
    · exact .inl e
    · exact .inr ⟨x,y,t,u,(head x y).mp h,(tail x y t u).mp j,(both x y t u).mp k⟩
  · rintro (e|⟨x,y,t,u,h,j,k⟩)
    · exact .inl e
    · exact .inr ⟨x,eval_top _ _ ▸ trivial,y,(head x y).mpr h,t,
        eval_top _ _ ▸ trivial,u,(tail x y t u).mpr j,(both x y t u).mpr k⟩

theorem unfolds (ρ : Model) (r : Nat) (xs ys : Val) :
    (graph r).den ρ (.cons xs ys) ↔
      (xs = .nil ∧ ys = .nil) ∨ ∃ x y t u, ρ r (.cons x y) ∧ (graph r).den ρ (.cons t u) ∧
        xs = .cons x t ∧ ys = .cons y u := by
  have e := T.fixed ρ (positive r)
  rw [den_inst] at e
  exact (iff_of_eq (congrFun e.symm _)).trans (step ..)

theorem pointwise (ρ : Model) (r : Nat) (xs ys : Val) :
    (graph r).den ρ (.cons xs ys) ↔ Programs.mapped (sectionOf (ρ r)) xs ys := by
  rw [unfolds]
  cases xs with
  | cons x t =>
    cases ys with
    | cons y u =>
      constructor
      · rintro (⟨e,_⟩|⟨a,b,c,d,p,q,l,k⟩)
        · cases e
        · cases l; cases k
          exact ⟨p,(pointwise ρ r t u).mp q⟩
      · intro p
        exact .inr ⟨x,y,t,u,p.1,(pointwise ρ r t u).mpr p.2,rfl,rfl⟩
    | _ => simp [Programs.mapped,cell]
  | _ => simp [Programs.mapped,one,Ty.empty]
termination_by structural xs

theorem den_mapped (ρ : Model) (r : Nat) {a : T} (xs : Val) (s : a.den ρ = one xs) :
    (mapped r a).den ρ = Programs.mapped (sectionOf (ρ r)) xs := by
  funext ys
  exact propext ((fiber_iff ρ ys _ s).trans (pointwise ..))

theorem family (ρ : Model) (f : Val) :
    statement.den ρ f ↔ ∀ (A : VTy) (P : Val → VTy),
      (dep A P ⇛ dep (lists A) (Programs.mapped P)) f := by
  have h (A R : VTy) :
      (T.pi (.pi (.var 1) (fiber (.var 1) (.var 0)))
        (.pi (.listOf (.var 2)) (mapped 2 (.var 0)))).den (push R (push A ρ)) =
        (dep A (sectionOf R) ⇛ dep (lists A) (Programs.mapped (sectionOf R))) := by
    let m := push R (push A ρ)
    have a : (T.pi (.var 1) (fiber (.var 1) (.var 0))).den m = dep A (sectionOf R) := by
      rw [den_pi]
      have e (x : Val) : (fiber (.var 1) (.var 0)).den (push (one x) m) = sectionOf R x := by
        funext y
        exact propext (fiber_iff _ _ _ (X := x) (by rfl))
      simp only [e]
      rfl
    have b (x : Val) : (T.pi (.listOf (.var 2)) (mapped 2 (.var 0))).den (push (one x) m) =
        dep (lists A) (Programs.mapped (sectionOf R)) := by
      rw [den_pi,den_listOf]
      have e (t : Val) : (mapped 2 (.var 0)).den (push (one t) (push (one x) m)) =
          Programs.mapped (sectionOf R) t := den_mapped _ _ _ rfl
      simp only [e]
      rfl
    change (T.pi _ _).den m = _
    rw [den_pi,a]
    simp only [b]; rfl
  constructor
  · intro p A P
    rw [← all_relations P,← h]
    exact p A (relation P)
  · intro p A R
    exact Eq.mpr (congrFun (h A R) f) (p A (sectionOf R))

def fn := Val.closure plan.erase []

theorem correct (A : VTy) (P : Val → VTy) :
    (dep A P ⇛ dep (lists A) (Programs.mapped P)) fn :=
  (family (fun _ => Ty.empty) fn).mp
    (proof.proves.valid _ (by simp [Satisfies]) _ rfl) A P

end ProofSTT.Foundation.RelationalMap
