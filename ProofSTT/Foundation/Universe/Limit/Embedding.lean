import ProofSTT.Foundation.Universe.Numbers

/-!
Preserve all of Ω including the level of each empty box. An Ω box
at level i is represented as (i, code for the image of its contents).
This cannot collide with an old pair, whose second component is never
a bare collection. Runtime leaves, pairs and closures keep their meaning.
-/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

noncomputable section

def follow {α : Type} (f : α → Obj.{u}) (X : Ty α) : Subset.{u} :=
  fun x => ∃ a, X a ∧ x = f a

theorem follows {α : Type} (f : α → Obj.{u}) (X : Ty α) : IsSmall (follow f X) := by
  refine ⟨ULift.{u} (Subtype X),fun a => f a.down.val,Ty.ext ?_ ?_⟩
  · rintro _ ⟨a,k,rfl⟩; exact ⟨⟨⟨a,k⟩⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨_,i.down.property,rfl⟩

theorem follow_at {α : Type} {f : α → Obj.{u}} (p : Function.Injective f)
    {X : Ty α} {x} : follow f X (f x) ↔ X x :=
  ⟨by rintro ⟨y,h,e⟩; exact (p e).symm ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem follow_eq {α : Type} {f : α → Obj.{u}} (p : Function.Injective f)
    {X Y : Ty α} (e : follow f X = follow f Y) : X = Y := by
  funext x; apply propext; rw [← follow_at p (X := X),← follow_at p (X := Y),e]

def tier (i : Nat) (k : Domain i → Obj.{u}) : Tier (Domain i) → Obj.{u}
  | .box X => node (num i) (follows k X).code
  | .pair a b => node (tier i k a) (tier i k b)

theorem tier_naked {i k} {r : Tier (Domain i)} {A : Subset.{u}} (h : IsSmall A) :
    tier i k r ≠ h.code := by
  cases r <;> exact node_group

theorem tier_inj {i : Nat} {k : Domain i → Obj.{u}} (p : Function.Injective k) :
    Function.Injective (tier i k) := by
  intro x y
  induction x generalizing y with
  | box X =>
    cases y with
    | box Y =>
      intro e
      exact congrArg Tier.box (follow_eq p ((IsSmall.eq ..).mp (node_eq.mp e).2))
    | pair a b => exact fun e => (tier_naked _ (node_eq.mp e).2.symm).elim
  | pair a b l r =>
    cases y with
    | box X => exact fun e => (tier_naked _ (node_eq.mp e).2).elim
    | pair v w =>
      intro e
      rw [l (node_eq.mp e).1,r (node_eq.mp e).2]

def embed : (i : Nat) → Domain i → Obj.{u}
  | 0 => runtime
  | i+1 => tier i (embed i)

theorem injective (i : Nat) : Function.Injective (embed.{u} i) := by
  induction i with
  | zero => exact runtime_inj
  | succ i ih => exact tier_inj ih

def send : Omega.Obj → Obj.{u}
  | .base v h => atom v h
  | .pair x y => node (send x) (send y)
  | .box i X => node (num i) (follows (embed i) X).code

theorem send_naked {x : Omega.Obj} {A : Subset.{u}} (h : IsSmall A) : send x ≠ h.code := by
  cases x <;> first | exact node_group | exact atom_group

theorem send_inj : Function.Injective send.{u} := by
  intro x y
  induction x generalizing y with
  | base v h =>
    cases y with
    | base w k => intro e; obtain rfl := atom_eq.mp e; rfl
    | _ => exact fun e => (atom_node e).elim
  | box i X =>
    cases y with
    | base => exact fun e => (node_atom e).elim
    | pair => exact fun e => (send_naked _ (node_eq.mp e).2.symm).elim
    | box j Y =>
      intro e
      have m := num_eq.mp (node_eq.mp e).1
      subst j
      exact congrArg (Omega.Obj.box i)
        (follow_eq (injective i) ((IsSmall.eq ..).mp (node_eq.mp e).2))
  | pair l r a b =>
    cases y with
    | base => exact fun e => (node_atom e).elim
    | box => exact fun e => (send_naked _ (node_eq.mp e).2).elim
    | pair => intro e; rw [a (node_eq.mp e).1,b (node_eq.mp e).2]

@[simp] theorem send_eq {x y} : send.{u} x = send y ↔ x = y := ⟨fun e => send_inj e,congrArg _⟩

@[simp] theorem send_runtime (v : Val) : send.{u} (Omega.runtime v) = runtime v := by
  cases v with
  | cons a b => rw [Omega.runtime,send,send_runtime a,send_runtime b]; rfl
  | _ => rfl

@[simp] theorem send_embed (i : Nat) (x : Domain i) :
    send.{u} (Omega.embed i x) = embed i x := by
  cases i with
  | zero => exact send_runtime _
  | succ i =>
    change Tier (Domain i) at x
    induction x with
    | box X => rfl
    | pair a b h k =>
      change node (send (Omega.embed (i+1) a)) (send (Omega.embed (i+1) b)) = _
      rw [h,k]; rfl

end
end ProofSTT.Foundation.Universe.Limit
