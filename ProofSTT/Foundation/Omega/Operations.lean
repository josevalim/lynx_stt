import ProofSTT.Foundation.Omega.Equations

/-!
Access operations in the object language. A section of a family of
boxes at a particular rank is a singleton, even for the empty set.
-/
namespace ProofSTT.Foundation.Omega
open Ty Term
open Hierarchy (SetAt Domain)

def boxIn (d t : Term) := Term.meet (next d) (.box t)
def extend (d t e : Term) := Term.prod (boxIn d t) e
def fetch (r e c : Term) := fiber (fiber r e) c

theorem eval_boxIn {ρ : Env} {d : Term} {j} (h : eval ρ d = carrier j) (t : Term) :
    eval ρ (boxIn d t) = one (.box j (slice j (eval ρ t))) := by
  rw [boxIn,eval_meet,next_level h,eval_box]
  funext v; apply propext
  constructor
  · rintro ⟨⟨x,rfl⟩,m⟩
    have e : slice (j+1) (boxes (eval ρ t)) x := m
    rw [slice_boxes] at e
    exact congrArg (embed (j+1)) e
  · rintro rfl; exact ⟨belongs (Hierarchy.box _),j,rfl⟩

theorem eval_extend {ρ : Env} {d : Term} {j} {t e X z}
    (h : eval ρ d = carrier j) (k : eval ρ t = spread (i := j) X) (m : eval ρ e = one z) :
    eval ρ (extend d t e) = one (cons X z) := by
  rw [extend,eval_prod,eval_boxIn h,k,m,slice_spread,product_one]; rfl

def query (R E C : Subset) : Subset :=
  fun y => product C (one y) ⊑ (fun w => product E (one w) ⊑ R)

theorem eval_fiber_any (ρ r e) :
    eval ρ (fiber r e) = (fun z => product (eval ρ e) (one z) ⊑ eval ρ r) := by
  funext z; apply propext
  rw [fiber,eval_collect,holds_inc,eval_prod,eval_up,eval_up]; rfl

theorem eval_fetch (ρ r e c) :
    eval ρ (fetch r e c) = query (eval ρ r) (eval ρ e) (eval ρ c) := by
  rw [fetch,eval_fiber_any,eval_fiber_any]; rfl

theorem query_one (R e c) : query R (one e) (one (runtime c)) = get R e c := by
  funext y
  simp only [query,product_one,Hierarchy.one_le]; rfl

theorem product_runtime (x y) :
    product (one (runtime x)) (one (runtime y)) = one (runtime (.cons x y)) :=
  product_one ..

theorem holds_forSets {ρ : Env} {d j} (h : eval ρ d = carrier j) (b : Term) :
    holds ρ (forSets d b) ↔ ∀ X : SetAt j, holds (push (spread X) ρ) b :=
  eval_forSets h b _

end ProofSTT.Foundation.Omega
