import ProofSTT.Algebra.Rewriting
import ProofSTT.Algebra.Static

/-! The two static reachability encodings have independent data formats.
Run the membership algorithm on both, including invalid samples. -/
namespace ProofSTT.Algebra.Rewriting
open Static Ty

def singleStep : System := [(.nil,.atom "stop")]
def byHistory := query singleStep .nil (.atom "stop")
def byGraph := Cuts.query singleStep .nil (.atom "stop")

def finishAt (x : Value) := Value.pair (.pair x .nil) .nil

def record (x y : Value) (tail : Value) := Value.pair (.pair x y) tail

def sample (xs : List Value) := Value.graph (.of (Cuts.graph xs))

#guard byHistory.member (record .nil (.atom "stop") (finishAt (.atom "stop")))
#guard !(byHistory.member (finishAt .nil))
#guard !(byHistory.member (record .nil .nil (finishAt (.atom "stop"))))

-- The two individual steps exist, but the result of the first differs
-- from the input required by the second.
def broken : System := [(.nil,.atom "a"),(.atom "b",.atom "stop")]
def path := record .nil (.atom "a") (record (.atom "b") (.atom "stop") (finishAt (.atom "stop")))

#guard !((query broken .nil (.atom "stop")).member path)
#guard byGraph.member (sample [.nil,.atom "stop",.pair .nil (.atom "stop")])
#guard !(byGraph.member (sample [.nil,.atom "stop"]))
#guard !(byGraph.member (sample [.pair .nil (.atom "stop")]))
#guard !(byGraph.member (.graph (.add .marker .marker .nil)))
#guard !((Cuts.query broken .nil (.atom "stop")).member
    (sample [.nil,.atom "stop",.pair .nil (.atom "a"),.pair (.atom "b") (.atom "stop")]))

def duplicate := Tree.pair (.var 3) (.var 3)
#guard duplicate.compile.static.member (.pair .nil .nil)
#guard !(duplicate.compile.static.member (.pair .nil (.atom "other")))

namespace Tape
def blank : Config := ⟨0,[],0,[]⟩
def turn : Machine := [⟨0,0,1,.right,1⟩,⟨1,0,0,.left,2⟩,⟨2,1,1,.stay,3⟩]

#guard Observer.simple 0 (graphs turn blank 3)
#guard (graphs [] blank 0).member (sample [blank.code])
#guard !((graphs [] blank 1).member (sample [blank.code]))

example : Accepts turn blank 3 :=
  ⟨_, .step (.head _) ⟨rfl,rfl⟩ (.step (.tail _ (.head _)) ⟨rfl,rfl⟩
    (.step (.tail _ (.tail _ (.head _))) ⟨rfl,rfl⟩ .done)), rfl⟩

example (ρ : Assignment) : (graphs [] blank 1).den ρ ⊑ empty := by
  apply ((reduction ..).2.2.2).mpr
  rintro ⟨_,h,k⟩
  cases h with
  | done => contradiction
  | step h => contradiction

end Tape

example (ρ : Model) (a b : Form) :
    Internal.relation.den ρ (Gap.output a b) ↔ ∀ n, refutes a b n = false :=
  (Internal.represents ..).trans (subtype_iff ..)

example (M : System) : (graph M).logical := graph_logical M
example (M : System) (x y : Val) (ρ : Model) : (graph M).den ρ (.cons x y) ↔ outputs M x y :=
  graph_iff ..

end ProofSTT.Algebra.Rewriting
