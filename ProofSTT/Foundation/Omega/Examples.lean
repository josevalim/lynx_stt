import ProofSTT.Foundation.Omega.Kernel
import ProofSTT.Foundation.Hierarchy.Examples

/-! The index in each universal example below is a bound numeral.
The script proves one theorem over all levels, with no external loop. -/
namespace ProofSTT.Foundation.Omega.Examples
open Term Check

abbrev Script := List Rule
def refl : Script := [.order .refl]
def hyp (n : Nat) : Script := [.order (.hyp n)]
def both (p q : Script) := Rule.order .both :: (p ++ q)
def universal (p : Script) := both refl (.bind .interR :: p)
def generalize (p : Script) := both refl (.bind .allR :: p)
def typedHyp (k : Nat) (a b : Term) :=
  both (hyp k) (.derived (.internal a b) :: hyp (k+1))
def input (k i : Nat) := typedHyp k (.var i) numbers

def each (r : Universe) : Certificate :=
  ⟨truth,every numbers (r.claim (.var 0)),universal (.universe (.var 0) r :: input 0 0)⟩

def eachSet (r : Universe) : Certificate :=
  ⟨truth,every numbers (everyType (r.claim (.var 1))),
    universal (generalize (.universe (.var 1) r :: input 0 1))⟩

def close : Certificate :=
  let r := Check.Universe.closeBox (.var 0)
  ⟨truth,every numbers (every (universeAt (rankAt (.var 0))) (r.claim (.var 1))),
    universal (universal (.universe (.var 1) r ::
      (input 2 1 ++ typedHyp 0 (.var 0) (universeAt (rankAt (.var 1))))))⟩

def identityRule := Check.MapRule.intro (.var 0) (.var 1) (.var 0)
def identitySteps := Rule.map (.var 1) identityRule ::
  (input 0 1 ++ typedHyp 0 (.var 0) (.meet (rankAt (.var 2)) (.var 1)))

def identity : Certificate :=
  ⟨truth,every numbers (everyType (identityRule.claim (rankAt (.var 1)))),
    universal (generalize identitySteps)⟩

def eta : Certificate :=
  let f := lambda (rankAt (.var 1)) (.var 0) (.var 0)
  let r := Check.MapRule.eta (.var 0) (.var 1) f
  ⟨truth,every numbers (everyType (r.claim (rankAt (.var 1)))),
    universal (generalize (.map (.var 1) r :: (input 0 1 ++ identitySteps)))⟩

def beta : Certificate :=
  let r := Check.MapRule.beta (.var 1) (.var 0) (.var 0)
  ⟨truth,every numbers (everyType (every (.meet (rankAt (.var 1)) (.var 0))
    (r.claim (rankAt (.var 2))))),universal (generalize (universal
      (.map (.var 2) r :: (input 2 2 ++ typedHyp 0 (.var 0)
        (.meet (rankAt (.var 2)) (.var 1))))))⟩

def application : Certificate :=
  let f := lambda (rankAt (.var 2)) (.var 1) (.var 0)
  let r := Check.MapRule.apply (.var 1) (.var 2) f (.var 0)
  let l := Check.MapRule.intro (.var 1) (.var 2) (.var 0)
  ⟨truth,every numbers (everyType (every (.meet (rankAt (.var 1)) (.var 0))
    (r.claim (rankAt (.var 2))))),universal (generalize (universal
      ([.map (.var 2) r] ++ input 2 2 ++ [.map (.var 2) l] ++ input 2 2 ++
        typedHyp 0 (.var 0) (.meet (rankAt (.var 3)) (.var 2)) ++
        typedHyp 0 (.var 0) (.meet (rankAt (.var 2)) (.var 1)))))⟩

def choose (i : Nat) : Certificate :=
  let j := Term.lit (T.encode i)
  ⟨truth,(Check.Universe.codes.claim j),[.universe j .codes,.order .both,
    .order (.literal (T.encode i)),.derived (.internal j numbers),.numeral]⟩

def fixed : Certificate :=
  let t := ladder (.var 0)
  ⟨truth,eqv ranks (t.inst ranks),[.derived (.fixed t),.derived (.positive t)]⟩

def induction : Certificate :=
  let t := Term.join truth (.prod truth (.var 0))
  ⟨t.mu,top,[.derived (.induct t),.derived (.positive t),.order .top]⟩

def extensionality : Certificate :=
  let f := lambda (rankAt (.var 1)) (.var 0) (.var 0)
  let r := Check.MapRule.ext (.var 0) (.var 1) f f
  let body := app f.up (.var 0)
  let p : Script := [.derived (.internal body body),.order .refl]
  ⟨truth,every numbers (everyType (r.claim (rankAt (.var 1)))),
    universal (generalize (.map (.var 1) r ::
      (input 0 1 ++ identitySteps ++ identitySteps ++ both p p)))⟩

structure Checked where
  name : String
  value : Certificate
  accepted : value.check

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def examples : List Checked := [
  ⟨"successor",each .successor,by decide +kernel⟩,
  ⟨"stepUp",each .stepUp,by decide +kernel⟩,
  ⟨"region",each .region,by decide +kernel⟩,
  ⟨"tower",each .codes,by decide +kernel⟩,
  ⟨"distinct",each .distinct,by decide +kernel⟩,
  ⟨"box",eachSet (.boxed (.var 0)),by decide +kernel⟩,
  ⟨"decode",eachSet (.openBox (.var 0)),by decide +kernel⟩,
  ⟨"rebox",close,by decide +kernel⟩,
  ⟨"promote",eachSet (.lower (.var 0)),by decide +kernel⟩,
  ⟨"sum",eachSet (.boundedSigma (.var 0) (.var 0)),by decide +kernel⟩,
  ⟨"space",eachSet (.boundedPi (.var 0) (.var 0)),by decide +kernel⟩,
  ⟨"identity",identity,by decide +kernel⟩,
  ⟨"eta",eta,by decide +kernel⟩,
  ⟨"beta",beta,by decide +kernel⟩,
  ⟨"apply",application,by decide +kernel⟩,
  ⟨"ext",extensionality,by decide +kernel⟩,
  ⟨"index",choose 8,by decide +kernel⟩,
  ⟨"fixed",fixed,by decide +kernel⟩,
  ⟨"induction",induction,by decide +kernel⟩,
  ⟨"graph",.direct Hierarchy.Examples.graph,(Certificate.direct_iff _).mpr (by decide +kernel)⟩,
  ⟨"quote",.quote (Hierarchy.Examples.member 3),(Certificate.quote_iff _).mpr (by decide +kernel)⟩]

end ProofSTT.Foundation.Omega.Examples
