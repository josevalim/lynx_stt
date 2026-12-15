import ProofSTT.Algebra.Recursion.Transfer
import ProofSTT.Algebra.Indexed.Match
import ProofSTT.Algebra.Dependent.Examples
import ProofSTT.Algebra.Sharing
import ProofSTT.Algebra.Reversal
import ProofSTT.Algebra.Contracts
import ProofSTT.Algebra.Arithmetic.Examples
import ProofSTT.Algebra.Static
import ProofSTT.Algebra.Rewriting
import ProofSTT.Algebra.Logic
import ProofSTT.Algebra.Boundary
import ProofSTT.Algebra.SourceExamples
import ProofSTT.Algebra.Incompleteness
import ProofSTT.Algebra.Math

namespace ProofSTT.Algebra

def examples : List (String × Certificate) := Examples.names ++ [
  ("cantor",Cantor.certificate),
  ("composition",Contracts.composition),
  ("map",Contracts.map),
  ("duplicate",Contracts.duplicate),
  ("tree",Signature.treeCert),
  ("arithmetic",Arithmetic.inductionCert),
  ("zeroNe",Arithmetic.Peano.zero_ne_cert),
  ("injective",Arithmetic.Peano.injective_cert),
  ("zeroAdd",Arithmetic.Peano.zero_add_cert),
  ("zeroMul",Arithmetic.Peano.zero_mul_cert),
  ("succAdd",Arithmetic.Peano.succ_add_cert),
  ("succMul",Arithmetic.Peano.succ_mul_cert),
  ("typedId",Source.identityCert),
  ("twins",Source.twinCert),
  ("comprehension",Comprehension.sample),
  ("existsMap",Logic.Examples.pushProof.certificate),
  ("substitute",Logic.Examples.replaceProof.certificate),
  ("classical",Logic.Examples.exclude)]

/-- Larger proofs have compositional verification theorems and use
the optional shared wire representation by default. -/
def sharedExamples : List (String × Certificate) := [
  ("transfer", Recursion.Transfer.certificate),
  ("transferUnfold", Recursion.Transfer.transfer.unfoldProof.certificate),
  ("indexNatural", Indexed.Alternating.indexCert),
  ("countTotal", Recursion.Plan.certificate Indexed.Alternating.decreases),
  ("countUnfold", Indexed.Alternating.count.unfoldProof.certificate),
  ("depWitness", Dependent.Examples.witness.certificate),
  ("depProject", Dependent.Examples.projectFamily.certificate),
  ("depApply", Dependent.Examples.applyFamily.certificate),
  ("depBeta", Dependent.Examples.beta.certificate),
  ("depJ", Dependent.Examples.based.certificate),
  ("depElim", Dependent.Examples.eliminate.certificate),
  ("depProjectBeta", Dependent.Examples.projBeta.certificate),
  ("reversal", Reversal.certificate),
  ("addZero", Arithmetic.Examples.addZero.certificate),
  ("product", Arithmetic.Examples.product.certificate),
  ("comprehend", Arithmetic.Examples.comprehension.certificate)]

end ProofSTT.Algebra
