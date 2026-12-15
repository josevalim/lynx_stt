import ProofSTT

/-! Companion to ROADMAP.md. Baseline uses ProofSTT today. Targets are Lean
reference proofs, not evidence that the object checker can replay them. -/
namespace Expressiveness
universe u v

namespace Baseline
open ProofSTT Ty

-- A semantic encoding can always hide the entire proof obligation in Lean.
theorem opaqueClaim (p : Prop) :
    Nonempty (Proof [] (.mem () (fun _ : Unit => p))) ↔ p :=
  ⟨fun ⟨d⟩ => d.check, fun h => ⟨.member h⟩⟩

-- Predicate quantification already works inside the natural deduction system.
def inclusionRefl {D : Type u} :
    Proof [] (.types fun A : Ty D => .incl A A) :=
  .poly fun _ => .gen fun _ => .here

-- One closure that works for every predicate, including singletons.
def uniform : VTy := fun f => ∀ A : VTy, (A ⇛ A) f

theorem uniform_iff : uniform = dep Ty.any one := by
  apply Ty.ext
  · intro f h
    exact ⟨(h Ty.any).1, fun x _ => (h (one x)).2 x rfl⟩
  · intro f h A
    exact ⟨h.1, fun x a => (h.2 x trivial).weaken
      (fun y e => (show y = x from e).symm ▸ a)⟩

-- This particular intersection even has an equivalent portable spelling.
theorem uniform_code (M : Portable.Model) :
    uniform = (Portable.Code.pi .top (.param 0)).den M := uniform_iff

-- The quantified type can participate in Boolean expressions.
theorem excludeWrong (x y : Val) (ne : x ≠ y) :
    uniform ⊑ ∼ₜ (one x ⇛ one y) := by
  intro f h bad
  obtain ⟨v, r, e⟩ := (h (one x)).2 x rfl
  have wrong : v = y := (bad.2 x rfl).result r
  exact ne ((show v = x from e).symm.trans wrong)
end Baseline

namespace Targets

-- 1. Quantification over propositions.
theorem compose : ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R :=
  fun _ _ _ f g x => g (f x)

-- 2. A polymorphic argument used at two different types.
def useTwice (f : ∀ A : Type, A → A) : Nat × Bool := (f Nat 7, f Bool true)
example : useTwice (fun _ x => x) = (7, true) := rfl

-- 3. Quantifying over a type, a family and a section in one statement.
theorem transportSection (A : Type u) (B : A → Type v)
    (f : (x : A) → B x) {x y : A} (h : x = y) : (h ▸ f x) = f y := by
  cases h
  rfl

-- 4. A constructor of types with a polymorphic operation and a law.
structure Mapper (F : Type u → Type v) where
  map : {A B : Type u} → (A → B) → F A → F B
  identity : ∀ {A : Type u} (xs : F A), map id xs = xs

def listMapper : Mapper List := ⟨List.map, fun xs => List.map_id xs⟩

-- 5. Existential type witnesses and data-carrying packages.
theorem hidden : ∃ A : Type, ∃ x y : A, x ≠ y :=
  ⟨Bool, true, false, by decide⟩

def package : Σ A : Type, A := ⟨Nat, 7⟩
example : package.2 = (7 : Nat) := rfl

-- 6. Equality at function and proposition types.
theorem sectionsEqual {A : Type u} {B : A → Type v} {f g : (x : A) → B x}
    (h : ∀ x, f x = g x) : f = g := funext h

theorem predicatesEqual {A : Type u} {P Q : A → Prop}
    (h : ∀ x, P x ↔ Q x) : P = Q := funext fun x => propext (h x)

-- 7. Indexed data with a constructor that rules out the empty case.
inductive Vec (A : Type u) : Nat → Type u where
  | nil : Vec A 0
  | cons {n} : A → Vec A n → Vec A (n+1)

def head {A : Type u} {n} : Vec A (n+1) → A
  | .cons x _ => x

example {A : Type u} {n} (x : A) (xs : Vec A n) : head (.cons x xs) = x := rfl

-- 8. An inductively generated proposition and induction over its evidence.
inductive Reach {A : Type u} (R : A → A → Prop) (x : A) : A → Prop where
  | refl : Reach R x x
  | step {y z} : Reach R x y → R y z → Reach R x z

theorem invariant {A : Type u} {R : A → A → Prop} {P : A → Prop} {x y : A}
    (keep : ∀ a b, P a → R a b → P b) (h : Reach R x y) (px : P x) : P y := by
  induction h with
  | refl => exact px
  | step _ edge ih => exact keep _ _ ih edge

-- 9. Recursion justified by decrease rather than a constructor argument.
def gcd (a b : Nat) : Nat :=
  if _h : b = 0 then a else gcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

example : gcd 21 14 = 7 := by decide +kernel

-- 10. Quotient formation, equality and a well-defined eliminator.
def sameParity (x y : Nat) : Prop := x % 2 = y % 2
def parity : Quot sameParity → Nat :=
  Quot.lift (fun x => x % 2) (fun _ _ h => h)
example : Quot.mk sameParity 2 = Quot.mk sameParity 4 := Quot.sound rfl
example : parity (Quot.mk sameParity 5) = 1 := rfl

end Targets
end Expressiveness

/-! Compare the representations for arbitrary inputs. These tests run only
after the independently constructed derivations have been checked. -/
namespace Expressiveness.Correspondence
open ProofSTT.Math
universe u

variable {A : Type u}
def encode {n : Nat} : Targets.Vec A n → Vector.Vec A n
  | .nil => Vector.nil
  | .cons x xs => Vector.cons x (encode xs)

def decode {n : Nat} (xs : Vector.Vec A n) : Targets.Vec A n :=
  ProofSTT.Math.Vector.rec (Targets.Vec A) .nil (fun _ x _ ih => .cons x ih) n xs

theorem decode_encode {n} (xs : Targets.Vec A n) : decode (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Targets.Vec.cons x) ih

theorem encode_decode {n} (xs : Vector.Vec A n) : encode (decode xs) = xs := by
  refine (Vector.signature A).casesInd (fun _ v => encode (decode v) = v) ?_ n xs
  intro i s h f ih
  cases i <;> cases s
  · have e : f = (fun p => PEmpty.elim p) := by funext p; exact PEmpty.elim p
    rw [e]
    rfl
  · exact False.elim h
  · exact False.elim h
  · rename_i k x
    exact congrArg (Vector.cons x) (ih PUnit.unit)

theorem head_agrees {n} (xs : Targets.Vec A (n+1)) :
    ProofSTT.Math.Vector.head (encode xs) = Targets.head xs := by
  cases xs
  rfl

theorem reach_iff (R : A → A → Prop) (x y : A) :
    Relation.Reach R x y ↔ Targets.Reach R x y := by
  constructor
  · intro h
    exact Relation.invariant.check A R (Targets.Reach R x) x
      (fun _ _ path edge => .step path edge) y h .refl
  · intro h
    induction h with
    | refl => exact (Relation.refl R x).check
    | @step a b _ edge ih =>
      exact (Relation.signature R x).introduce b (some a) edge (fun _ => ih)

theorem gcd_agrees (a b : Nat) : Euclid.run a b = Targets.gcd a b := by
  have eq : Euclid.gcd a b = Targets.gcd a b := by
    induction b using Nat.strongRecOn generalizing a with
    | ind b ih =>
      cases b with
      | zero => rw [(Euclid.zero a).check,Targets.gcd]; rfl
      | succ k =>
        rw [(Euclid.reduce a k).check,Targets.gcd]
        exact ih _ (Nat.mod_lt _ (Nat.succ_pos k)) _
  exact (Euclid.algorithm.correct (a,b)).trans eq

theorem parity_agrees (q : Quot Targets.sameParity) : Parity.parity q = Targets.parity q := by
  induction q using Quot.ind
  rfl
end Expressiveness.Correspondence
