import ProofSTT.Types
import ProofSTT.Logic

namespace ProofSTT
open Ty Cmd

/-- A semantic context is a concrete environment with hypotheses on its entries.
Open derivations are families over all environments satisfying those hypotheses. -/
inductive Typing : Env → Expr → VTy → Type where
  | var (lookup : ρ[i]? = some v) : Typing ρ (.var i) (one v)
  | atom (a) : Typing ρ (.atom a) (one (.atom a))
  | nil : Typing ρ .nil (one .nil)
  | cons : Typing ρ h A → Typing ρ t B → Typing ρ (.cons h t) (cell A (fun _ => B))
  | lam (body : ∀ x, A x → Typing (x :: ρ) e (B x)) : Typing ρ (.lam e) (dep A B)
  | app : Typing ρ f (dep A B) → Typing ρ a A →
      (∀ x, A x → B x ⊑ C) → Typing ρ (.app f a) C
  | ifNil : Typing ρ t A →
      (∀ x, (A ⋒ one .nil) x → Typing ρ y C) →
      (∀ x, (A ⋒ ∼ₜ one .nil) x → Typing ρ n C) → Typing ρ (.ifNil t y n) C
  | recList : Typing ρ z (P .nil) →
      (∀ x xs r, A x → lists A xs → P xs r →
        Typing (r :: x :: xs :: ρ) b (P (.cons x xs))) →
      Typing ρ (.recList z b) (dep (lists A) P)
  | poly (B : VTy → VTy) : (∀ A, Typing ρ e (B A)) → Typing ρ e (fun v => ∀ A, B A v)
  | inter : Typing ρ e A → Typing ρ e B → Typing ρ e (A ⋒ B)
  | sub : Typing ρ e A → Proof [] (.incl A B) → Typing ρ e B

namespace Typing
variable {ρ : Env} {A B : VTy} {e : Expr}

def weaken (d : Typing ρ e A) (s : A ⊑ B) : Typing ρ e B :=
  .sub d (.gen fun _ => .sub s .here)

def applyFn {f x : Expr} (d : Typing ρ f (A ⇛ B)) (a : Typing ρ x A) :
    Typing ρ (.app f x) B := .app d a (fun _ _ => Ty.refl _)

/-- Singleton specialization keeps the exact input in the conclusion. -/
def specialize {f a : Expr} {P : Val → VTy} {x : Val}
    (d : Typing ρ f (dep A P)) (arg : Typing ρ a (one x)) (h : A x) :
    Typing ρ (.app f a) (P x) :=
  .app (d.weaken (dep_sub (A := A) (C := one x) (B := P) (E := P)
    (fun y e => (show y = x from e).symm ▸ h) (fun _ _ => Ty.refl _))) arg
    (fun y e => (show y = x from e).symm ▸ Ty.refl _)

private theorem rec_sound {z : Val} {b : Expr} {P : Val → VTy}
    (hz : P .nil z)
    (step : ∀ x xs r, A x → lists A xs → P xs r →
      (eval (r :: x :: xs :: ρ) b).Has (P (.cons x xs))) :
    dep (lists A) P (.recList z b ρ) := by
  refine ⟨trivial, lists.induction
    (P := fun xs => (call (.recList z b ρ) xs).Has (P xs)) ⟨z,⟨1,rfl⟩,hz⟩ ?_⟩
  rintro x xs ax ts ⟨r,⟨n,rn⟩,pr⟩
  obtain ⟨v,⟨m,vm⟩,pv⟩ := step x xs r ax ts pr
  refine ⟨v,⟨max n m + 1,?_⟩,pv⟩
  simp [run,layer,mono (Nat.le_max_left n m) rn,
    mono (Nat.le_max_right n m) vm]

/-- Every derivable program terminates and its unique result belongs to its type. -/
theorem sound (d : Typing ρ e A) : (eval ρ e).Has A := by
  induction d with
  | var lookup => exact ⟨_,⟨1,lookup⟩,rfl⟩
  | atom a => exact ⟨.atom a,⟨1,rfl⟩,rfl⟩
  | nil => exact ⟨.nil,⟨1,rfl⟩,rfl⟩
  | cons _ _ i j =>
    obtain ⟨x,⟨n,h⟩,a⟩ := i
    obtain ⟨y,⟨m,k⟩,b⟩ := j
    refine ⟨.cons x y,⟨max n m + 1,?_⟩,a,b⟩
    simp [run,layer,mono (Nat.le_max_left n m) h,mono (Nat.le_max_right n m) k]
  | @lam A ρ e B _ i =>
    refine ⟨.closure e ρ,⟨1,rfl⟩,trivial,fun x a => ?_⟩
    obtain ⟨y,⟨n,h⟩,b⟩ := i x a
    exact ⟨y,⟨n+1,h⟩,b⟩
  | app _ _ s i j =>
    obtain ⟨f,⟨n,h⟩,fn⟩ := i
    obtain ⟨x,⟨m,k⟩,a⟩ := j
    obtain ⟨y,⟨l,r⟩,b⟩ := fn.2 x a
    let N := n+m+l
    refine ⟨y,⟨N+1,?_⟩,s x a y b⟩
    simp [run,layer,mono (show n ≤ N by omega) h,mono (show m ≤ N by omega) k,
      mono (show l ≤ N by omega) r]
  | @ifNil ρ t A y C n _ _ _ i j k =>
    obtain ⟨x,⟨l,h⟩,a⟩ := i
    have next : (eval ρ (if isNil x then y else n)).Has C := by
      cases x
      · exact k _ ⟨a,by intro e; cases e⟩
      · exact j _ ⟨a,rfl⟩
      all_goals exact k _ ⟨a,by intro e; cases e⟩
    obtain ⟨v,⟨m,r⟩,c⟩ := next
    refine ⟨v,⟨max l m + 1,?_⟩,c⟩
    simp [run,layer,mono (Nat.le_max_left l m) h,mono (Nat.le_max_right l m) r]
  | @recList ρ z P A b _ _ i j =>
    obtain ⟨v,⟨n,h⟩,a⟩ := i
    refine ⟨.recList v b ρ,⟨n+1,?_⟩,rec_sound a j⟩
    simp [run,layer,h]
  | poly _ _ i =>
    obtain ⟨v,r,_⟩ := i Ty.any
    exact ⟨v,r,fun A => (i A).result r⟩
  | inter _ _ i j => exact i.both j
  | sub _ p i => exact i.weaken p.check

end Typing
end ProofSTT
