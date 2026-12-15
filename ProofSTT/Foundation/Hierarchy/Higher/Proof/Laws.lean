import ProofSTT.Foundation.Hierarchy.Higher.Proof.ClosureTheorem
import ProofSTT.Foundation.Hierarchy.Higher.Examples

/-! Worked examples in the typed source. No semantic assumptions. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Deduction

def propExtLaw : Form [] .prop :=
  let p : Form [.prop,.prop] .prop := .var (.next .here)
  let q : Form [.prop,.prop] .prop := .var .here
  .every .prop (.every .prop (.implies (.implies p q) (.implies (.implies q p) (.equal p q))))

def propExtProof : Deduction [] propExtLaw :=
  .allI (.allI (.intro (.intro (.propext (.hyp 1 rfl) (.hyp 0 rfl)))))

def funExtLaw (a b : Kind) : Form [] .prop :=
  let f : Form [.fn a b,.fn a b] (.fn a b) := .var (.next .here)
  let g : Form [.fn a b,.fn a b] (.fn a b) := .var .here
  let points := Form.every a (.equal (.app f.up (.var .here)) (.app g.up (.var .here)))
  .every (.fn a b) (.every (.fn a b) (.implies points (.equal f g)))

def funExtProof (a b : Kind) : Deduction [] (funExtLaw a b) :=
  let f : Form [.fn a b,.fn a b] (.fn a b) := .var (.next .here)
  let g : Form [.fn a b,.fn a b] (.fn a b) := .var .here
  let points := Form.every a (.equal (.app f.up (.var .here)) (.app g.up (.var .here)))
  let inside : Deduction (rise [points] a) (points.up (b := a)) := .hyp 0 rfl
  .allI (.allI (.intro (.funext f g (.allE inside (.var .here)))))

def tautology : Form [] .prop := .implies .absurd .absurd
def propId : Form [.prop] .prop := .implies (.var .here) (.var .here)
def specializeProof : Deduction [] (.implies tautology tautology) :=
  let h : Deduction (Γ := []) [] (.every .prop propId) := .allI (.intro (.hyp 0 rfl))
  .allE h tautology

def addZero : Form [] .prop :=
  .every .num (.equal (.plus (.var .here) (.num 0)) (.var .here))

/-- Induct on n, then substitute the induction hypothesis into the
checked equation for addition on a successor. -/
def addZeroProof : Deduction [] addZero :=
  let n : Form [.num] .num := .var .here
  let p := Form.equal (.plus n (.num 0)) n
  let q : Form [.num,.num] .prop := .equal (.plus (.succ (.var (.next .here))) (.num 0))
    (.succ (.var .here))
  let ih : Deduction [p] p := .hyp 0 rfl
  .induction p (.zeroAdd (.num 0)) (.intro (.subst q ih (.succAdd n (.num 0))))

theorem algebra_add_zero : ∀ n : Nat, n + 0 = n := addZeroProof.sound
theorem prop_ext : ∀ p q : Prop, (p → q) → (q → p) → p = q := propExtProof.sound
theorem fn_ext (a b : Kind) : ∀ f g : a.meaning → b.meaning, (∀ x, f x = g x) → f = g :=
  (funExtProof a b).sound

def examples : List Examples.Checked := [
  ⟨"propExt",propExtProof.certificate,propExtProof.accepted⟩,
  ⟨"funExt",(funExtProof .num .prop).certificate,(funExtProof .num .prop).accepted⟩,
  ⟨"specialize",specializeProof.certificate,specializeProof.accepted⟩,
  ⟨"addZero",addZeroProof.certificate,addZeroProof.accepted⟩]

end ProofSTT.Foundation.Hierarchy.Higher.Deduction
