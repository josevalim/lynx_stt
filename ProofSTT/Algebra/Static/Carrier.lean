import ProofSTT.Algebra.Static.Enumeration

/-!
The bare fragment distinguishes nil, pair structure and no other leaves.
A pairing-preserving bijection lets us transfer this fragment from the
runtime domain to the static one. The bijection is used only in the proof.
-/
namespace ProofSTT.Algebra.Static.Carrier
open Ty

structure Iso (α β : Type) where
  to : α → β
  back : β → α
  left : ∀ a, back (to a) = a
  right : ∀ b, to (back b) = b

section
variable {α β : Type} (f : α → β) (g : β → α)

inductive Forward : α → Prop
  | start {x} : (¬ ∃ y, g y = x) → Forward x
  | step {x} : Forward x → Forward (g (f x))

def Link (x : α) (y : β) := (Forward f g x ∧ f x = y) ∨ (¬ Forward f g x ∧ g y = x)

variable (hf : Function.Injective f) (hg : Function.Injective g)

theorem links (x : α) : ∃ y, Link f g x y := by
  by_cases a : Forward f g x
  · exact ⟨_,.inl ⟨a,rfl⟩⟩
  · have e := Classical.byContradiction (fun h => a (.start h))
    obtain ⟨y,k⟩ := e
    exact ⟨y,.inr ⟨a,k⟩⟩

include hg in
theorem covers (y : β) : ∃ x, Link f g x y := by
  by_cases a : Forward f g (g y)
  · generalize e : g y = w at a
    cases a with
    | start h => exact (h ⟨y,e⟩).elim
    | step h => exact ⟨_,.inl ⟨h,(hg e).symm⟩⟩
  · exact ⟨_,.inr ⟨a,rfl⟩⟩

include hf in
theorem uniqueL {x w y} (a : Link f g x y) (b : Link f g w y) : x = w := by
  rcases a with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · rcases b with ⟨_,e⟩ | ⟨n,rfl⟩
    · exact (hf e).symm
    · exact (n (.step m)).elim
  · rcases b with ⟨n,rfl⟩ | ⟨_,rfl⟩
    · exact (m (.step n)).elim
    · rfl

include hg in
theorem uniqueR {x y z} (a : Link f g x y) (b : Link f g x z) : y = z := by
  rcases a with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · rcases b with ⟨_,rfl⟩ | ⟨n,_⟩
    · rfl
    · exact (n m).elim
  · rcases b with ⟨n,_⟩ | ⟨_,e⟩
    · exact (m n).elim
    · exact (hg e).symm

noncomputable def bijection (i : Function.Injective f) (j : Function.Injective g) : Iso α β where
  to a := Classical.choose (links f g a)
  back b := Classical.choose (covers f g j b)
  left a := uniqueL f g i (Classical.choose_spec (covers f g j _)) (Classical.choose_spec (links f g a))
  right b := uniqueR f g j (Classical.choose_spec (links f g _)) (Classical.choose_spec (covers f g j b))
end

def opaqueV : Val → Prop
  | .nil | .cons _ _ => False
  | _ => True

def opaqueD : Value → Prop
  | .nil | .pair _ _ => False
  | _ => True

abbrev LeafV := {v : Val // opaqueV v}
abbrev LeafD := {v : Value // opaqueD v}

def ticks : Nat → Edges
  | 0 => .nil
  | n+1 => .add .marker .marker (ticks n)

theorem ticks_len (n : Nat) : (ticks n).get.length = n := by
  induction n <;> simp [ticks,Edges.get, *]

def toGraph (x : LeafV) : LeafD := ⟨.graph (ticks (Upper.value x.val)),trivial⟩
def toClosure (x : LeafD) : LeafV := ⟨.closure (.var (code x.val)) [],trivial⟩

theorem graph_inj : Function.Injective toGraph := by
  intro x y h
  have e := congrArg Subtype.val h
  simp only [toGraph,Value.graph.injEq] at e
  have u := congrArg (fun g => g.get.length) e
  simp only [ticks_len,Upper.value_eq] at u
  exact Subtype.ext u

theorem closure_inj : Function.Injective toClosure := by
  intro x y h
  have e := congrArg Subtype.val h
  simp only [toClosure,Val.closure.injEq,Expr.var.injEq,and_true] at e
  exact Subtype.ext (code_inj e)

noncomputable def leaves := bijection toGraph toClosure graph_inj closure_inj

noncomputable def embed : Val → Value
  | .nil => .nil
  | .cons a b => .pair (embed a) (embed b)
  | .atom a => (leaves.to ⟨.atom a,trivial⟩).val
  | .closure a b => (leaves.to ⟨.closure a b,trivial⟩).val
  | .recList a b c => (leaves.to ⟨.recList a b c,trivial⟩).val

noncomputable def back : Value → Val
  | .nil => .nil
  | .pair a b => .cons (back a) (back b)
  | .atom a => (leaves.back ⟨.atom a,trivial⟩).val
  | .observer => (leaves.back ⟨.observer,trivial⟩).val
  | .graph g => (leaves.back ⟨.graph g,trivial⟩).val

theorem embed_leaf (x : LeafV) : embed x.val = (leaves.to x).val := by
  obtain ⟨v,h⟩ := x
  cases v <;> first | rfl | contradiction

theorem back_leaf (x : LeafD) : back x.val = (leaves.back x).val := by
  obtain ⟨v,h⟩ := x
  cases v <;> first | rfl | contradiction

@[simp] theorem back_embed (v : Val) : back (embed v) = v := by
  cases v with
  | nil => rfl
  | cons a b => rw [embed,back,back_embed a,back_embed b]
  | _ => rw [embed,back_leaf,leaves.left]

@[simp] theorem embed_back (v : Value) : embed (back v) = v := by
  cases v with
  | nil => rfl
  | pair a b => rw [back,embed,embed_back a,embed_back b]
  | _ => rw [back,embed_leaf,leaves.right]

def image (A : SetV) : SetD := fun v => A (back v)
def pull (B : SetD) : SetV := fun v => B (embed v)

@[simp] theorem pull_image (A : SetV) : pull (image A) = A := by
  funext v; simp [image,pull]
@[simp] theorem image_pull (B : SetD) : image (pull B) = B := by
  funext v; simp [image,pull]

@[simp] theorem image_inclusion (A B : SetV) : image A ⊑ image B ↔ A ⊑ B := by
  constructor
  · intro h x
    simpa [image] using h (embed x)
  · exact fun h x => h _

theorem image_nil : image (one .nil) = one .nil := by
  funext x
  exact propext ⟨fun h => (embed_back x).symm.trans (congrArg embed h), by rintro rfl; rfl⟩

theorem image_pair (A B : SetV) : image (pair A B) = product (image A) (image B) := by
  funext x
  cases x with
  | pair => rfl
  | nil => rfl
  | atom a | graph a | observer =>
    change pair A B (leaves.back _).val = False
    have e (x : LeafV) : pair A B x.val = False := by
      obtain ⟨v,h⟩ := x
      cases v <;> first | rfl | contradiction
    exact e _

end ProofSTT.Algebra.Static.Carrier
