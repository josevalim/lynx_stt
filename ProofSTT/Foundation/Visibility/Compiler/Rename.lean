import ProofSTT.Foundation.Visibility.Compiler.Indices

/-! Lift the index operation through the grammar. Under a binder, the
renaming fixes the newly bound variable. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open Ty T
open Point (idFn member singleton swap)
open Decision (blank Permitted Selected)
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}

def unaryRule (M : VTy) (tag : Nat) (change : Val → Val) :=
  ∀ c x y, terms M (change c) x y → terms M c (unary tag x) (unary tag y)

def binaryRule (M : VTy) (tag : Nat) (change : Val → Val) :=
  ∀ c x y u v, terms M c x u → terms M (change c) y v →
    terms M c (binary tag x y) (binary tag u v)

structure Rename (M : VTy) : Prop where
  bot : ∀ c, terms M c (code .bot) (code .bot)
  lit : ∀ c v, terms M c (unary 1 v) (unary 1 v)
  var : ∀ c x y, indices M c x y → terms M c (unary 2 x) (unary 2 y)
  neg : unaryRule M 3 id
  all : unaryRule M 4 lift
  join : binaryRule M 5 id
  meet : binaryRule M 6 id
  prod : binaryRule M 7 id
  arr : binaryRule M 8 id
  iUnion : binaryRule M 9 lift

theorem rename_solution : Rename intended where
  bot c := ⟨.bot,rfl,rfl⟩
  lit c v := ⟨.lit v,rfl,rfl⟩
  var := by rintro c x y ⟨n,rfl,rfl⟩; exact ⟨.var n,rfl,rfl⟩
  neg := by rintro c x y ⟨t,rfl,rfl⟩; exact ⟨.neg t,rfl,rfl⟩
  all := by rintro c x y ⟨t,rfl,rfl⟩; exact ⟨.all t,rfl,rfl⟩
  join := by rintro c x y u v ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩; exact ⟨.join a b,rfl,rfl⟩
  meet := by rintro c x y u v ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩; exact ⟨.meet a b,rfl,rfl⟩
  prod := by rintro c x y u v ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩; exact ⟨.prod a b,rfl,rfl⟩
  arr := by rintro c x y u v ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩; exact ⟨.arr a b,rfl,rfl⟩
  iUnion := by rintro c x y u v ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩; exact ⟨.iUnion a b,rfl,rfl⟩

theorem Rename.correct (h : Rename M) (i : Indices M) {c : Val} (q : Command c) (a : T) :
    terms M c (code a) (code (a.rename (act c))) := by
  induction a generalizing c with
  | bot => exact h.bot _
  | lit => exact h.lit _ _
  | var n => exact h.var _ _ _ (i.correct q n)
  | neg _ ih => exact h.neg _ _ _ (ih q)
  | all _ ih => exact h.all _ _ _ (ih (.lift q))
  | join _ _ l r => exact h.join _ _ _ _ _ (l q) (r q)
  | meet _ _ l r => exact h.meet _ _ _ _ _ (l q) (r q)
  | prod _ _ l r => exact h.prod _ _ _ _ _ (l q) (r q)
  | arr _ _ l r => exact h.arr _ _ _ _ _ (l q) (r q)
  | iUnion _ _ l r => exact h.iUnion _ _ _ _ _ (l q) (r (.lift q))

theorem uniqueness (h : terms intended f (code a) y) : y = code (a.rename (act f)) := by
  obtain ⟨b,k,d⟩ := h
  have e := congrArg parse k
  simp at e
  exact e.symm ▸ d

end ProofSTT.Foundation.Boundary.Visibility.Compiler
