import ProofSTT.Foundation.Hierarchy.Recursor.Examples
import ProofSTT.Foundation.Map.Length
import ProofSTT.Foundation.Hierarchy.Higher.Order.Exact
import ProofSTT.Foundation.Hierarchy.Higher.Proof.Examples
import ProofSTT.Foundation.Hierarchy.Higher.Proof.Laws
import ProofSTT.Foundation.Hierarchy.Sharing.Encode
import ProofSTT.Foundation.Hierarchy.Tarski.Examples
import ProofSTT.Foundation.Hierarchy.Proof
import ProofSTT.Foundation.Hierarchy.Diagonal
import ProofSTT.Foundation.Hierarchy.Completeness
import ProofSTT.Foundation.Hierarchy.Examples
import ProofSTT.Foundation.Hierarchy.Truth.Numbers
import ProofSTT.Foundation.Hierarchy.Recursion
import ProofSTT.Foundation.Hierarchy.Universes
import ProofSTT.Foundation.Hierarchy.Induction
import ProofSTT.Foundation.Hierarchy.Packages
import ProofSTT.Foundation.Hierarchy.Instances
import ProofSTT.Foundation.Hierarchy.Higher.Induction
import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Strict
import ProofSTT.Foundation.Hierarchy.Rank.Programs

namespace ProofSTT.Foundation.Hierarchy
def examples : List Examples.Checked := Examples.examples ++ Polymorphism.examples ++
  Packages.examples ++ Higher.examples ++ Higher.Peano.examples ++ Higher.Deduction.examples ++
  Tarski.examples ++ Recursor.Demo.examples ++ Vectors.examples ++ [
  Map.exampleProof,
  ⟨"manualFixed",(Recursive.fixedProof 0).certificate,(Recursive.fixedProof 0).accepted⟩,
  ⟨"powersets",Families.powersets 1,Families.checked⟩,
  ⟨"higherInduction",Higher.inductionProof,Higher.checked_induction⟩,
  ⟨"cantor",Cantor.certificate 1,Cantor.checked⟩,
  ⟨"fold",Recursive.introduction 0,Recursive.fold_checked⟩,
  ⟨"unroll",Recursive.unfolding 0,Recursive.unroll_checked⟩,
  ⟨"induction",Recursive.widen 0,Recursive.widen_checked⟩]
end ProofSTT.Foundation.Hierarchy
