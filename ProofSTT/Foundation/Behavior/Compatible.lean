import ProofSTT.Foundation.Behavior.Order

/-!
Close the applicative preorder under all value constructors, with one
step of the preorder on the right. To prove compatibility it suffices to
show this larger relation is itself an applicative simulation.
-/
namespace ProofSTT.Foundation.Behavior
open Ty Execution


mutual
  inductive Near : Val → Val → Prop where
    | nil : Below .nil y → Near .nil y
    | atom {a : String} : Below (.atom a) y → Near (.atom a) y
    | cons : Near a x → Near b y → Below (.cons x y) z → Near (.cons a b) z
    | closure {e : Expr} : Many σ τ → Below (.closure e τ) z → Near (.closure e σ) z
    | recList {e : Expr} : Near a b → Many σ τ → Below (.recList b e τ) z → Near (.recList a e σ) z
  inductive Many : Env → Env → Prop where
    | nil : Many [] []
    | cons : Near x y → Many σ τ → Many (x::σ) (y::τ)
end

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}

mutual
  theorem Near.refl : (x : Val) → Near x x
    | .nil => .nil (Behavior.refl _)
    | .atom _ => .atom (Behavior.refl _)
    | .cons x y => .cons (Near.refl x) (Near.refl y) (Behavior.refl _)
    | .closure _ σ => .closure (Many.refl σ) (Behavior.refl _)
    | .recList x _ σ => .recList (Near.refl x) (Many.refl σ) (Behavior.refl _)
  theorem Many.refl : (σ : Env) → Many σ σ
    | [] => .nil
    | x::σ => .cons (Near.refl x) (Many.refl σ)
end

theorem Near.right (l : Near x y) (m : Below y z) : Near x z := by
  cases l with
  | nil p => exact .nil (trans p m)
  | atom p => exact .atom (trans p m)
  | cons a b p => exact .cons a b (trans p m)
  | closure a p => exact .closure a (trans p m)
  | recList a b p => exact .recList a b (trans p m)

theorem Near.includes (p : Below x y) : Near x y := (Near.refl x).right p

theorem Near.shape (h : Near x y) : Cmd.isNil x = Cmd.isNil y := by
  cases h <;> rename_i p <;> exact (unfold p).shape

theorem Near.nil_iff (h : Near x y) : x = .nil ↔ y = .nil := by
  have t := h.shape; cases x <;> cases y <;> simp [Cmd.isNil] at t ⊢

theorem Near.unpack (p : Near x (.cons a b)) (m : Proper b) :
    ∃ h t, x = .cons h t ∧ Near h a ∧ Near t b := by
  cases p with
  | cons l r h =>
    obtain ⟨_,_,u,_,w,q⟩ := (unfold h).cell a b rfl m
    cases u
    exact ⟨_,_,rfl,l.right w,r.right q⟩
  | _ =>
    rename_i h
    obtain ⟨_,_,u,_⟩ := (unfold h).cell _ _ rfl m
    contradiction

theorem Near.proper (p : Near x y) (m : Proper y) : Proper x := by
  refine lists.induction (A := any) (P := fun w => ∀ v, Near v w → Proper v) ?_ ?_ y m x p
  · intro v h
    rw [h.nil_iff.mpr rfl]; exact lists.nil _
  · intro a b _ k ih v h
    obtain ⟨_,_,rfl,_,l⟩ := h.unpack k
    exact proper_cons.mpr (ih _ l)

theorem Near.cell (p : Near x y) : Cell Near x y := by
  rintro a b rfl m
  obtain ⟨_,_,rfl,l,r⟩ := p.unpack m
  exact ⟨_,_,rfl,r.proper m,l,r⟩

end ProofSTT.Foundation.Behavior
