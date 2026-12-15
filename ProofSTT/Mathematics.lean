import ProofSTT.Deduction

namespace ProofSTT.Math
open Ty

universe u v

/-- All four kinds of binder occur in a single proof term. -/
def transportSection : Judgment.{u,v} [] (∀ (A : Type u) (B : A → Type v)
    (f : ∀ x, B x) (x y : A) (h : x = y), (h ▸ f x) = f y) :=
  .big fun _ => .family fun _ => .sectionFn fun f => .gen fun x =>
    .eqInd (x := x) (fun y h => (h ▸ f x) = f y) (.reflTarget _)

def sectionsEqual : Judgment.{u,v} [] (∀ (A : Type u) (B : A → Type v)
    (f g : ∀ x, B x), (∀ x, f x = g x) → f = g) :=
  .big fun _ => .family fun _ => .sectionFn fun _ => .sectionFn fun _ => .intro (.extFamily .here)

def predicatesEqual : D.{u} [] (∀ (A : Type u) (P Q : A → Prop),
    (∀ x, P x ↔ Q x) → P = Q) :=
  .big fun _ => .gen fun _ => .gen fun _ =>
    .intro (.predExt (.gen fun x => .propExt (.inst .here x)))

/-- Mutual semantic inclusion yields an equality usable in any motive. -/
def antisymm {A : Type u} {S T : Ty A} {Γ}
    (l : D.{u} Γ (S ⊑ T)) (r : D.{u} Γ (T ⊑ S)) : D.{u} Γ (S = T) :=
  .predExt (.gen fun x => .propExt (.iff (.inst l x) (.inst r x)))

def rewriteType : D.{u} [] (∀ (A : Type u) (S T : Ty A) (P : Ty A → Prop),
    S ⊑ T → T ⊑ S → P S → P T) :=
  .big fun _ => .gen fun _ => .gen fun _ => .gen fun P =>
    .intro (.intro (.intro (.subst P (antisymm .third .second) .here)))

def hidden : D.{0} [] (∃ A : Type, ∃ x y : A, x ≠ y) :=
  .hide Bool (.witness true (.witness false .trueNeFalse))

/-- The witness cannot escape its scope. The consumer must handle every A. -/
def consumeHidden : D.{0} [] (∀ P : Prop, (∀ A : Type, ∀ x y : A, x ≠ y → P) →
    (∃ A : Type, ∃ x y : A, x ≠ y) → P) := by
  refine .gen fun P => .intro (.intro (.openBig (P := fun A : Type => ∃ x y : A, x ≠ y)
    .here (fun A => .unpack (P := fun x : A => ∃ y : A, x ≠ y) .here
      (fun x => .unpack (P := fun y => x ≠ y) .here (fun y => ?_)))))
  have k := Judgment.hyp (p := ∀ A : Type, ∀ x y : A, x ≠ y → P)
    (Γ := [x ≠ y,∃ z, x ≠ z,∃ a b : A, a ≠ b,∃ B : Type, ∃ a b : B, a ≠ b,
      ∀ B : Type, ∀ a b : B, a ≠ b → P]) (by simp)
  exact .mp (.inst (.inst (.useBig k A) x) y) .here

/-- Packages retain data. An existential proof alone cannot be projected
into a computational witness. -/
def packedType := Space.sigma Space.universeOfTypes.{0} Space.decode
def package : packedType.El :=
  Space.pair (B := Space.decode) (Space.code (Space.full Nat)) ⟨(7 : Nat),trivial⟩
def packageBeta : D.{0} [] ((Space.snd package).val = (7 : Nat)) := .refl _

/-- Use a single explicitly typed polymorphic section at two carriers. -/
def polymorphic := Space.pi Space.universeOfTypes.{0}
  (fun a => Space.pi (Space.decode a) (fun _ => Space.decode a))
def useTwice (f : polymorphic.El) : Nat × Bool :=
  ((Space.app (Space.app f (Space.code (Space.full Nat))) ⟨(7 : Nat),trivial⟩).val,
   (Space.app (Space.app f (Space.code (Space.full Bool))) ⟨true,trivial⟩).val)
def twiceBeta : D.{0} [] (useTwice Space.polyId = (7,true)) := .refl _

/-- A proof-carrying record is a semantic refinement of its fields. -/
def record (Fields : Type u) (laws : Fields → Prop) : Space := ⟨Fields,laws⟩
def certify {Fields : Type u} {laws : Fields → Prop} (data : Fields)
    (d : D.{v} [] (laws data)) : (record Fields laws).El := ⟨data,d.check⟩

abbrev Operation (F : Type u → Type v) :=
  (A B : Type u) → (A → B) → F A → F B

def identityLaw (F : Type u → Type v) (op : Operation F) : Prop :=
  ∀ (A : Type u) (xs : F A), op A A id xs = xs

def Mapper (F : Type u → Type v) := record (Operation F) (identityLaw F)
def mapList : Operation List.{u} := fun _ _ f => List.map f

def listLaw : D.{u} [] (identityLaw List.{u} mapList) :=
  .big fun A => .listInd (fun xs : List A => List.map id xs = xs)
    (.refl _) (fun x _ => .congr (List.cons x) .here)

def listMapper : (Mapper List.{u}).El := certify mapList listLaw

/-- Abstract over a type constructor, an arbitrary operation and its law. -/
def mapIdentity : Judgment.{u,v} [] (∀ (F : Type u → Type v) (op : Operation F),
    identityLaw F op → ∀ A : Type u, op A A id = id) :=
  .constructorFn fun _ => .operations fun _ => .intro (.big fun A =>
    .extTarget (.useBig .here A))

def listMapIdentity : D.{u} [] (∀ A : Type u, List.map (@id A) = id) :=
  .mp (.atOperation (.atConstructor mapIdentity List) mapList) listLaw

end ProofSTT.Math
