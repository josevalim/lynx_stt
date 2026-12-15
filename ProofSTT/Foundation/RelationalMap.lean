import ProofSTT.Foundation.Parity
import ProofSTT.Foundation.RefinementProof

/-!
Pointwise list lifting of any relation R. Both the relation itself
and the entire family x ↦ {y | (x,y) ∈ R} are represented inside
the runtime algebra. There is no host predicate in the certificate.
-/
namespace ProofSTT.Foundation
open T

namespace D
variable {Γ : Context} {r a b : T}

def fiberIn (s : D Γ truth (single b)) (d : D Γ (.prod a b) r) :
    D Γ b (fiber r a) := by
  apply collectIn _ s
  change D _ _ (inc (.prod (a.up.inst b) b) (r.up.inst b))
  rw [inst_up,inst_up]
  exact d.reflect

def fiberOut (s : D Γ truth (single b)) (d : D Γ b (fiber r a)) :
    D Γ (.prod a b) r := by
  have v := extractInc s d
  change D Γ (.prod (a.up.inst b) b) (r.up.inst b) at v
  rwa [inst_up,inst_up] at v

end D

namespace RelationalMap
open D

/-- Under the four value binders, from newest to oldest, the
variables name output tail, input tail, output head, input head. -/
def layer (r : Nat) :=
  T.join (.prod nil nil)
    (.iUnion top (.iUnion (fiber (.var (r+2)) (.var 0))
      (.iUnion top (.iUnion (fiber (.var 3) (.var 0))
        (.prod (.prod (.var 3) (.var 1)) (.prod (.var 2) (.var 0)))))))

def graph (r : Nat) := mu (layer r)
def mapped (r : Nat) (xs : T) := fiber (graph r) xs
theorem positive (r : Nat) : (layer r).positive := rfl

variable {Γ : Context}

def empty (r : Nat) : D Γ nil (mapped r nil) :=
  fiberIn (literal .nil) ((refl _).inl.trans (fold (layer r) (positive r)))

def emit (r x xs y ys : Nat)
    (u : D Γ truth (single (.var x))) (v : D Γ truth (single (.var xs)))
    (p : D Γ truth (single (.var y))) (q : D Γ truth (single (.var ys)))
    (a : D Γ (.var y) (fiber (.var r) (.var x))) (b : D Γ (.var ys) (mapped r (.var xs))) :
    D Γ (.prod (.var y) (.var ys)) (mapped r (.prod (.var x) (.var xs))) := by
  apply fiberIn (paired p q)
  apply trans _ (fold (layer r) (positive r))
  apply D.inr
  apply unionR _ u (greatest _)
  apply unionR _ p a
  apply unionR _ v (greatest _)
  apply unionR _ q b
  exact refl _

def cons (r : Nat) : D (extend (extend Γ (T.listOf (.var r))) (.var (r+1)))
    (.prod (fiber (.var (r+1)) (.var 0)) (mapped (r+1) (.var 1)))
    (mapped (r+1) (.prod (.var 0) (.var 1))) := by
  apply unpack
  exact emit (r+3) 2 3 1 0 (hyp 4) (hyp 6) (hyp 2) (hyp 0) (hyp 3) (hyp 1)

/-- The captured function is variable 3 in the step, after the
recursive result, head and tail. The erasure is the original map. -/
def plan := Plan.recList (.var 2) (mapped 2 (.var 0)) .nil
  (.cons (.app (.var 3) (.var 1) (fiber (.var 3) (.var 0))) (.var 0))

def statement :=
  T.all (.all (.pi (.pi (.var 1) (fiber (.var 1) (.var 0)))
    (.pi (.listOf (.var 2)) (mapped 2 (.var 0)))))

def stepCtx := extend (extend (extend [] (.pi (.var 1) (fiber (.var 1) (.var 0))))
    (T.listOf (.var 2))) (.var 3)

def call : D stepCtx (.var 2) (.total (.var 0) (fiber (.var 3) (.var 0))) :=
  piElim (a := .var 4) (b := fiber (.var 4) (.var 0)) (x := .var 0)
    (hyp 5) (hyp 0) (hyp 1)

def proof : D [] (.lam plan.erase) statement := by
  apply allR; apply allR
  apply program (.pi (.var 1) (fiber (.var 1) (.var 0))) plan [] (refl _)
  exact .cons (empty 1) (.cons (cons 2) (.cons call .nil))

theorem accepted : proof.certificate.check := proof.checked rfl rfl

end RelationalMap
end ProofSTT.Foundation
