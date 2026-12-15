import ProofSTT.Foundation.RelationalMap
import ProofSTT.Foundation.InductiveCalls

/-!
Preservation for a relation means it contains no row in X × ¬Y.
A counterexample to the second coordinate would give such a row.
-/
namespace ProofSTT.Foundation
open T

def T.respects (r x y : T) := inc r (.neg (.prod x (.neg y)))

namespace D
variable {Γ : Context} {a b x y r : T}

def headApart (u : D Γ a (.neg b)) {c d : T} :
    D Γ (.prod a c) (.neg (.prod b d)) := one (.order (.prodApart true)) u rfl

def avoid (u : D Γ a b) {c d : T} : D Γ (.prod c a) (.neg (.prod d (.neg b))) :=
  tailApart u.neg.disjoint

def output (s : D Γ truth (single x)) (h : D Γ x a)
    (d : D Γ (.prod x y) (.neg (.prod a (.neg b)))) : D Γ y b := by
  apply cut (s.both (h.reflect.both d.reflect))
  apply split y b (hyp 0)
  let Δ := extend ((truth,.meet (single x) (.meet (inc x a)
    (inc (.prod x y) (.neg (.prod a (.neg b))))))::Γ) (diff y b)
  have old : D Δ truth (.meet (single x.up) (.meet (inc x.up a.up)
      (inc (.prod x.up y.up) (.neg (.prod a.up (.neg b.up)))))) :=
    hyp 2 (by rw [← up_single]; rfl)
  let v := old.projectR
  let row := ((refl _).prod (bound _ _).projectL).trans v.projectR.read
  let bad := v.projectL.read.prod (bound _ _).projectR
  exact empty (paired old.projectL (fresh _ _)) (bad.contradiction row)

def respectsAt (s : D Γ truth (single x)) (h : D Γ x a)
    (u : D Γ truth (respects r a b)) : D Γ (fiber r x) b := by
  apply cut (s.both (h.reflect.both u))
  let Δ := extend ((truth,.meet (single x) (.meet (inc x a) (respects r a b)))::Γ) (fiber r x)
  have old : D Δ truth (.meet (single x.up) (.meet (inc x.up a.up)
      (respects r.up a.up b.up))) := hyp 2 (by rw [← up_single]; rfl)
  have e : (fiber r x).up = fiber r.up x.up := by
    change iUnion top (whenTrue (inc (.prod x.up.under (.var 0)) r.up.under) (.var 0)) = _
    rw [up_under,up_under]; rfl
  have v := bound ((truth,.meet (single x) (.meet (inc x a) (respects r a b)))::Γ) (fiber r x)
  rw [e] at v
  exact value (output old.projectL old.projectR.projectL.read
    ((fiberOut (fresh _ _) v).trans old.projectR.projectR.read))

end D
end ProofSTT.Foundation
