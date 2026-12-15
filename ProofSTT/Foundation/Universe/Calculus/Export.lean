import ProofSTT.Foundation.Universe.Calculus.QuotientExamples
import ProofSTT.Foundation.Universe.Indexed.Source
import ProofSTT.Foundation.Universe.Indexed.Proof
import ProofSTT.Foundation.Universe.Indexed.Fan

/-! Feed the dependent source examples into the existing universe
wire protocol. A compiled proof is accompanied by acceptance evidence. -/
namespace ProofSTT.Foundation.Universe.Calculus.Export
open Omega.Term (top)
open Calculus.Examples

abbrev Verified := {c : Certificate // c.check}

def ofProof {h j} (d : Deriv h [] j) : Verified := ⟨d.certificate,d.accepted⟩
def ofType {h t a} (d : Deriv h [] (.typed t a)) : Verified := ⟨d.typeCert,d.type_checked⟩
def ofFact {a} (p : Fact 0 (Check.declarations (Check.levels 0)) a) : Verified :=
  ⟨p.certificate,p.accepted⟩

def checked : List (String × Verified) :=
  let p := polyId (Nat.le_refl 0)
  let d := polyId (Nat.le_refl 1)
  let k := proofMotive .nil
  let z := forget .nil (.atom "ok")
  let s := Scoped.header 0 0
  [("propSort",ofProof (Deriv.universe (Γ := []) (Nat.le_refl 0))),
   ("proofId",ofProof p), ("proofIdType",ofType p),
   ("dataId",ofProof d), ("dataIdType",ofType d),
   ("specialize",ofProof (idSpecialize .nil)), ("applyId",ofProof (idPoint .nil)),
   ("package",ofProof (package .nil)), ("unpack",ofProof (unpack .nil)),
   ("motive",ofProof k), ("motiveType",ofType k),
   ("forget",ofProof z), ("forgetType",ofType z),
   ("forgetBeta",ofProof (forgetBeta .nil (.atom "ok"))),
   ("indexedFan",⟨Indexed.Fan.formation,Indexed.Fan.accepted⟩),
   ("vecLengthCorrect",⟨Indexed.Vectors.Portable.certificate,Indexed.Vectors.Portable.accepted⟩),
   ("vectorType",ofType Indexed.Vectors.Source.constructor),
   ("vector",ofProof Indexed.Vectors.Source.constructor),
   ("lengthFn",ofProof Indexed.Vectors.Source.function),
   ("lengthApp",ofProof Indexed.Vectors.Source.application),
   ("lengthAppType",ofType Indexed.Vectors.Source.application),
   ("lengthBeta",ofProof Indexed.Vectors.Source.equation),
   ("quotient",ofType ExampleQuotient.element),
   ("sameClass",ofProof ExampleQuotient.identified),
   ("classOf",ofProof ExampleQuotient.element),
   ("compatible",ofProof ExampleQuotient.compatible),
   ("liftClass",ofProof ExampleQuotient.descended),
   ("classBeta",ofProof ExampleQuotient.computed),
   ("allProofs",ofFact (Sorts.Laws.irrelProof s)),
   ("allRefl",ofFact (Sorts.Laws.reflexivity s (a := top) rfl)),
   ("erasedBeta",ofFact (Sorts.Laws.idBeta (Sorts.Laws.truthSort s) (Sorts.Laws.point s))),
   ("graphBeta",ofFact (Sorts.Laws.idBeta (Sorts.Laws.oneData s) (Sorts.Laws.point s))),
   ("recoverOne",ofFact (Sorts.Laws.recoverOne s))]

def scripts := checked.map fun p => (p.1,p.2.val)

theorem accepted : scripts.all (fun c => c.2.check) := by
  apply List.all_eq_true.mpr
  intro c e
  obtain ⟨⟨_,u⟩,_,rfl⟩ := List.mem_map.mp e
  exact u.property

end ProofSTT.Foundation.Universe.Calculus.Export
