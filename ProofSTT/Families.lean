import ProofSTT.Core

/-! The mathematical layer. A code packages a carrier with a semantic type.
Boolean operations at a fixed carrier are exactly those of the runtime layer. -/
namespace ProofSTT
open Ty
universe u v w

structure Space where
  carrier : Type u
  accepts : Ty carrier

namespace Space
def El (A : Space) := Subtype A.accepts
def full (D : Type u) : Space := ⟨D,Ty.any⟩
def universeOfTypes : Space.{u+1} := full Space.{u}
def code (A : Space.{u}) : universeOfTypes.El := ⟨A,trivial⟩
def decode (a : universeOfTypes.El) : Space := a.val
theorem decode_code (A : Space) : decode (code A) = A := rfl

variable {A : Space.{u}} {B : A.El → Space.{v}}

def pi (A : Space.{u}) (B : A.El → Space.{v}) : Space.{max u v} :=
  ⟨(x : A.El) → (B x).carrier, fun f => ∀ x, (B x).accepts (f x)⟩

def lam (f : ∀ x, (B x).El) : (pi A B).El :=
  ⟨fun x => (f x).val,fun x => (f x).property⟩
def app (f : (pi A B).El) (x : A.El) : (B x).El :=
  ⟨f.val x,f.property x⟩
theorem beta (f : ∀ x, (B x).El) (x : A.El) : app (lam f) x = f x := rfl
theorem eta (f : (pi A B).El) : lam (app f) = f := rfl

def sigma (A : Space.{u}) (B : A.El → Space.{v}) : Space.{max u v} :=
  ⟨(x : A.El) × (B x).carrier, fun p => (B p.1).accepts p.2⟩

def pair (x : A.El) (y : (B x).El) : (sigma A B).El := ⟨⟨x,y.val⟩,y.property⟩
def fst (p : (sigma A B).El) : A.El := p.val.1
def snd (p : (sigma A B).El) : (B (fst p)).El := ⟨p.val.2,p.property⟩
theorem pair_eta (p : (sigma A B).El) : pair (fst p) (snd p) = p := rfl

/-- Propositions are represented by subtypes of the unit carrier. -/
def holds (p : Prop) : Space := ⟨Unit,fun _ => p⟩
theorem true_iff (p : Prop) : Nonempty (holds p).El ↔ p :=
  ⟨fun ⟨x⟩ => x.property,fun h => ⟨⟨(),h⟩⟩⟩

def eq (x y : A.El) := holds (x = y)
def refl (x : A.El) : (eq x x).El := ⟨(),rfl⟩

def J {x : A.El} (C : (y : A.El) → (eq x y).El → Space.{w})
    (base : (C x (refl x)).El) (y : A.El) (e : (eq x y).El) : (C y e).El := by
  have h : x = y := e.property
  subst y
  exact base
theorem J_beta {x : A.El} (C : (y : A.El) → (eq x y).El → Space.{w})
    (base : (C x (refl x)).El) : J C base x (refl x) = base := rfl

/-- Polymorphic identity quantifies over the preceding universe. -/
def polyId : (pi universeOfTypes.{u} fun a => pi (decode a) fun _ => decode a).El :=
  lam fun _ => lam fun x => x

theorem polyId_beta (x : A.El) : app (app polyId (code A)) x = x := rfl

/-- A semantic inclusion induces a coercion preserving the underlying datum. -/
def cast {D : Type u} {S T : Ty D} (h : S ⊑ T) (x : (mk D S).El) : (mk D T).El :=
  ⟨x.val,h _ x.property⟩
theorem coherent {D : Type u} {R S T : Ty D} (f : R ⊑ S) (g : S ⊑ T)
    (h : R ⊑ T) (x : (mk D R).El) : cast g (cast f x) = cast h x := rfl

/-- The domain of a dependent section is restricted to *members*. No default
element of a possibly empty fiber outside that domain is needed. -/
def restrict {D : Type u} {S T : Ty D} (h : S ⊑ T)
    {F : (mk D T).El → Space.{v}} (f : (pi (mk D T) F).El) :
    (pi (mk D S) fun x => F (cast h x)).El :=
  lam fun x => app f (cast h x)

end Space
end ProofSTT
