import ProofSTT.Foundation

namespace ProofSTT.Foundation.Hierarchy.Tests
open Term Ty

example : (Term.all 0 (.box (.var 0))).valid [] 1 := by decide
example : ¬(Term.all 1 (.box (.var 0))).valid [] 1 := by decide
example : ¬(Term.arr .bot .bot).valid [] 1 := by decide
example : ¬(Term.box .bot).valid [] 0 := by decide
example : (Term.all 1 (.box (.var 1))).inst truth = .all 1 (.box truth) := rfl
example : (Term.iUnion 0 truth (.box (.var 1))).inst (.var 0) =
    .iUnion 0 truth (.box (.var 1)) := rfl
example : Certificate.check ⟨1,.lit .nil,.lit .nil,[.order .refl]⟩ = false := by decide
example : Certificate.check ⟨1,.box truth,.box top,[.bridge .box,.order .top,.order .refl]⟩ =
    false := by decide
example : Certificate.check ⟨0,truth,ex 1 truth,[.bind (.exR truth),.order .refl]⟩ = false := by decide
example : Certificate.check ⟨0,truth,truth,[.order (.cut 1 truth truth),.order .refl,.order .refl]⟩ =
    false := by decide
example : Certificate.check ⟨0,truth,truth,
    [.order (.replace 1 (.var 0) truth truth),.order .refl,.order .refl]⟩ = false := by decide
example : (Term.iUnion 1 (.box (.var 0)) .bot).positive = false := by decide
example : (Term.iUnion 1 (.box .bot) (.neg (.var 0))).positive := by decide
example : badBox.valid [0] 0 ∧ recursive? 0 badBox = none := ⟨bad_valid,bad_rejected⟩
example (X : SetAt 0) : eval (add X zero) 0 badBox ≠ X := bad_no_solution zero X
example (i : Nat) (a b : Term) :
    eval zero (i+1) (.box a) ⊑ eval zero (i+1) (power i b) ↔ eval zero i a ⊑ eval zero i b :=
  subset_iff ..
example : (Cantor.certificate 1).check := Cantor.checked
example : (Recursive.widen 0).check := Recursive.widen_checked
example : Diagonal.claim.valid [] 0 ∧ holds zero Diagonal.claim :=
  ⟨Diagonal.valid,Diagonal.separation _⟩
example : Reals.completeness.valid [] 0 ∧ holds zero Reals.completeness :=
  ⟨Reals.valid,Reals.complete _⟩
example : Truth.numeric.valid [] 0 ∧ Truth.numeric.bounded 1 ∧
    ¬∃ p : Algebra.Arithmetic.Formula, ∀ n,
      eval zero 0 Truth.numeric (Algebra.T.encode n) ↔ Truth.test p n :=
  ⟨Truth.valid_numeric,Truth.bounded_numeric,fun ⟨p,h⟩ => Truth.beyond_second_order zero p h⟩

-- General level changes, a typed polymorphic section, and proof replay.
example {i k} (p : Promotion i k) (t : Term) :
    eval zero i (p.back (p.send t)) = eval zero i t := p.recover _ _
example (i : Nat) (a b : Term) :
    Mixed.pi (.id (i := i)) .id a b = piSpace i a b := rfl
example : (Polymorphism.parametric 0).check := Polymorphism.checked
example : (Packages.elimination 0).check := Packages.checked
example : (Families.powersets 1).check := Families.checked
example (i : Nat) : eval zero (i+2) (Polymorphism.specification i) =
    eval zero (i+2) (Polymorphism.polymorphic i) := Polymorphism.unique _ _
example (i : Nat) (a x : Term) (X : Domain i) (m : eval zero i a X) (s : eval zero i x = one X) :
    eval zero i (applyTo i (Polymorphism.instantiate i (Polymorphism.polymorphic i) a) x) =
      eval zero i x := Polymorphism.compute _ _ _ _ m s
example : Higher.inductionProof.check := Higher.checked_induction
example : ∀ P : Nat → Prop, P 0 → (∀ n, P n → P (n+1)) → ∀ n, P n :=
  Higher.induction_replayed
example : ∀ A B : Nat → Prop, ∀ P : (Nat → Prop) → Prop, A = B → P A → P B :=
  Higher.replayed

-- The proofs work for symbolic levels, with no numerical bound on them.
example (a b : Higher.Kind) : (Higher.idProof a).check ∧ (Higher.etaProof a b).check ∧
    (Higher.leibnizProof a).check :=
  ⟨Higher.identity_checked a,Higher.eta_checked a b,Higher.leibniz_checked a⟩
example (i : Nat) : (Recursive.introduction i).check ∧ (Recursive.unfolding i).check ∧
    (Recursive.widen i).check := ⟨Recursive.fold_all i,Recursive.unroll_all i,Recursive.widen_all i⟩
example (i : Nat) : Recursive.extra.positive = false ∧
    (Recursive.fixedProof i).certificate.check := ⟨Recursive.rejected,(Recursive.fixedProof i).accepted⟩
example (i) (t : Term) (s : t.valid [i] i) (h : t.positive) :
    (Derivation.fold (Scoped.nil []) s h).certificate.check ∧
      (Derivation.unroll (Scoped.nil []) s h).certificate.check :=
  ⟨(Derivation.fold _ s h).accepted,(Derivation.unroll _ s h).accepted⟩

-- Test both directions. The ranks of bound variables can exceed the
-- result rank, even in a sentence about natural numbers.
example (p : Higher.Form [] .prop) :
    (Higher.Reverse.query 0 truth p.statement).value Higher.emptyEnv ↔ p.value Higher.emptyEnv :=
  Higher.Reverse.round_trip p
example (i) (a b : Term) (h : a.valid [] i) (k : b.valid [] i) :
    (∀ ρ, eval ρ 0 truth ⊑ eval ρ 0 (Higher.Reverse.query i a b).statement) ↔
      ∀ ρ, eval ρ i a ⊑ eval ρ i b := Higher.Reverse.reflect_inclusion h k
example : ∃ p : Higher.Reverse.Unary, ∀ q : Algebra.Arithmetic.Formula,
    ¬∀ n, Higher.Reverse.test p n ↔ Truth.test q n := Higher.Reverse.beyond_second_order

-- Rank separation is about the subjects of the quantifiers, even
-- though the resulting tests of numerals all return at rank zero.
example (n) : (Rank.self n).valid [] 0 ∧ (Rank.self n).bounded (n+1) :=
  ⟨(Rank.Safe.self n).valid,(Rank.Safe.self (Γ := []) n).bounded⟩
example (n) : Rank.Numeric.Defines (n+1) (Rank.Numeric.witness n) ∧
    ¬Rank.Numeric.Defines n (Rank.Numeric.witness n) := Rank.Numeric.strict n
example (n m : Nat) : (∀ P, Rank.Numeric.Defines n P → Rank.Numeric.Defines m P) ↔ n ≤ m :=
  Rank.Numeric.order_iff ..
example (p) : ¬∀ n, Higher.Reverse.test p n ↔ Rank.missing n := Rank.beyond_finite_types p

-- Quoting open terms must retain both the binder rank and the captured
-- environment. The pure fragment can still define the same numerical set.
def annotated := Term.iUnion 2 (.box (.box truth))
  (.meet (.lit Regression.captured) (.arr truth truth))
example : annotated.valid [] 0 ∧ annotated.bounded 2 ∧ ¬annotated.bounded 1 := by decide
example : Rank.parse (Rank.code annotated) = annotated := Rank.parse_code _
example (n) : eval zero 0 (Rank.Numeric.numbers annotated) (Algebra.T.encode n) ↔
    eval zero 0 annotated (Algebra.T.encode n) :=
  Rank.Numeric.closed_iff (by decide) _ _

open Rank.Verification in
example (n m) : (∃ r, ClosedAt m r ∧ Sound n r ∧ Complete n r) ↔ n < m :=
  exact_rank n m

open Rank.Verification in
example (f : Val) (s : ∀ a b : T, a.scopedAt 0 → b.scopedAt 0 → Checks f a b →
    ∀ ρ, a.den ρ ⊑ b.den ρ) :
    ∃ a b : T, a.scopedAt 0 ∧ b.scopedAt 0 ∧ (∀ ρ, a.den ρ ⊑ b.den ρ) ∧ ¬Checks f a b :=
  no_complete_base f s

end ProofSTT.Foundation.Hierarchy.Tests
