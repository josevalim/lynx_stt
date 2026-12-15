import ProofSTT.Algebra.Arithmetic.Open

/-!
Right addition by zero. The available recursion equations operate on
the *left* argument. The proof uses comprehension to choose the set of
numbers satisfying the equation and instantiates second-order induction
with that set. All definitions here build source derivations.
-/
namespace ProofSTT.Algebra.Arithmetic

namespace Proof
variable {Γ : List Formula} {p q : Formula}

def atN (d : Proof Γ (.allNum p)) (x : Num) : Proof Γ (p.instNum x) := .numE x d
def atS (d : Proof Γ (.allSet p)) (i : Nat) : Proof Γ (p.instSet i) := .setE i d

def andL (d : Proof Γ (p.conj q)) : Proof Γ p :=
  .impE (.impI (.classical (.impE (.hyp 1 rfl)
    (.impI (.impI (.impE (.hyp 2 rfl) (.hyp 1 rfl))))))) d

def andR (d : Proof Γ (p.conj q)) : Proof Γ q :=
  .impE (.impI (.classical (.impE (.hyp 1 rfl)
    (.impI (.impI (.impE (.hyp 2 rfl) (.hyp 0 rfl))))))) d

end Proof

namespace Examples
def property (x : Num) : Formula := .eq (.add x .zero) x
def member (x : Num) : Formula := .mem x 0
def witness : Formula := .allNum (Formula.iffF (member (.var 0)) (property (.var 0)))
def statement : Formula := .allNum (property (.var 0))

variable {Γ : List Formula}

def base : Proof (witness::Γ) (member .zero) := by
  let d : Proof (witness::Γ) witness := .hyp 0 rfl
  exact .impE (d.atN .zero).andR (Proof.zero_add.atN .zero)

def step : Proof (witness::Γ)
    (.allNum (.imp (member (.var 0)) (member (.succ (.var 0))))) := by
  refine .numI (.impI ?_)
  let Δ := member (.var 0)::witness::Γ.map Formula.upNum
  let f : Proof Δ witness := .hyp 1 rfl
  let x := Num.var 0
  let ih : Proof Δ (property x) := .impE (f.atN x).andL (.hyp 0 rfl)
  let law : Proof Δ (.eq (.add (.succ x) .zero) (.succ (.add x .zero))) :=
    (Proof.succ_add.atN x).atN .zero
  let motive := Formula.eq (.add (.succ (.var 1)) .zero) (.succ (.var 0))
  let next : Proof Δ (property (.succ x)) := .subst motive ih law
  exact .impE (f.atN x.succ).andR next

def members : Proof (witness::Γ) (.allNum (member (.var 0))) :=
  .impE (.impE (Proof.induction.atS 0) base) step

def allValues : Proof (witness::Γ) statement := by
  refine .numI ?_
  let Δ := witness::Γ.map Formula.upNum
  let f : Proof Δ witness := .hyp 0 rfl
  exact .impE (f.atN (.var 0)).andL ((members (Γ := Γ.map Formula.upNum)).atN (.var 0))

def addZero : Proof [] statement :=
  .classical (.impE (.comprehend (property (.var 0)))
    (.setI (.impI (.impE (.hyp 1 rfl) allValues))))

theorem checked : addZero.certificate.check = true := addZero.accepted

theorem equality : ∀ n : Nat, n + 0 = n := addZero.sound

/-- This substitution has to prove that a product of two numbers is a
number before instantiating the universal quantifier. -/
def product : Proof [] (.allNum (.allNum
    (.eq (.add .zero (.mul (.var 1) (.var 0))) (.mul (.var 1) (.var 0))))) :=
  .numI (.numI (Proof.zero_add.atN (.mul (.var 1) (.var 0))))

/-- Comprehension with a numerical parameter, a set parameter and an
internal quantifier over sets. -/
def parameterized : Formula :=
  .allSet (.imp (.mem (.var 0) 0) (.imp (.mem (.var 1) 0) (.mem (.var 0) 1)))

def comprehension := (Proof.comprehend (Γ := []) parameterized).close

end Examples
end ProofSTT.Algebra.Arithmetic
