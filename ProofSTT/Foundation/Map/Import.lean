import ProofSTT.Foundation.Map.End
import ProofSTT.Foundation.Hierarchy.Recursor.Length

/-!
Bringing the three closed, independently replayable runtime lemmas
into the ranked calculus. R, B, A occupy the bottom three names.
-/
namespace ProofSTT.Foundation.Hierarchy.Map
open Term Derivation Higher Higher.Peano
open RelationalMap (fn)

abbrev types : Scope := [0,0,0]
def list (m : Nat) := Term.base (T.listOf (.var (m+2)))
def rel (m : Nat) := Term.base (RelationalMap.graph m)

def inv (m : Nat) (x y : Term) :=
  Term.meet (inc 0 x (list m)) (inc 0 (rel m) (.neg (.prod x (.neg y))))

def target (m : Nat) (x y : Term) :=
  inc 0 (.lit fn) (total (total (.var (m+2)) (.var (m+1))) (total x y))

def allowed (m : Nat) := Term.prod Term.top (.var (m+1))
def matchesR (m : Nat) := eqv 0 (.var m) (allowed m)
def before (m : Nat) := inc 0 (.var m) (allowed m)
def after (m : Nat) := inc 0 (allowed m) (.var m)

def stepAt (m : Nat) (x y : Term) :=
  imp (before m) (imp (inv m x y) (inv m (.prod (.var (m+2)) x) (.prod (.var (m+1)) y)))
def endAt (m : Nat) (x y : Term) :=
  imp (after m) (imp (inv m x y) (target m x y))

def twoTypes (p : Term) := everyType 0 (everyType 0 p)

variable {Γ : Scope} {Δ : Context} {i : Nat} {p x y : Term}

def openType (d : Proof Γ Δ (everyType i p)) :
    Proof (i::Γ) (liftCtx Δ) p :=
  let v : Proof _ _ (everyType i p.under) := d.shift i
  (v.instantiate (valid_here ..)).convert rfl (here p)

def importLemma {p : T} (d : D [] T.truth (T.everyType (T.everyType (T.everyType p))))
    (e : d.certificate.check) : Proof types [] (Term.base p) := by
  let c : Bundle := ⟨[],d.certificate⟩
  have v : c.check := e
  have t : Proof [] [] (everyType 0 (everyType 0 (everyType 0 (Term.base p)))) :=
    Derivation.base (u := c) (Scoped.nil []) v
  exact openType (openType (openType t))

def start : Proof types [] (inv 0 truth truth) :=
  importLemma RelationalMap.baseProof RelationalMap.start_checked

def preserve : Proof types [] (twoTypes (stepAt 2 (.var 1) (.var 0))) :=
  importLemma RelationalMap.preserveProof RelationalMap.preserve_checked

def finish : Proof types [] (twoTypes (endAt 2 (.var 1) (.var 0))) :=
  importLemma RelationalMap.finishProof RelationalMap.finish_checked

def specializePair (u : Proof Γ Δ (twoTypes p)) (a : x.valid Γ 0) (b : y.valid Γ 0) :
    Proof Γ Δ (p.bind (push y (push x Term.var))) :=
  ((u.instantiate a).instantiate b).convert rfl (Recursor.apply_eq p x y)

abbrev quant (m : Nat) (p : Term) :=
  let x := Vectors.vec 0 (.var (m+2)) p
  let y := Vectors.vec 0 (.var (m+1)) p
  inv m x y

abbrev goal (m : Nat) (p : Term) :=
  target m (Vectors.vec 0 (.var (m+2)) p) (Vectors.vec 0 (.var (m+1)) p)

def ctx := [Claim.mk 0 truth (matchesR 0)]
def nums := extend ctx 0 numbers

theorem sorted : Scoped types ctx := rfl
theorem inNat : Scoped (0::types) nums := sorted.extend (numbersValid _)

def inside : Proof (0::types) nums (matchesR 1) := hyp inNat 2

def advance (a : x.valid (0::types) 0) (b : y.valid (0::types) 0) :
    Proof (0::types) nums (imp (inv 1 x y) (inv 1 (.prod (.var 3) x) (.prod (.var 2) y))) :=
  let rule : Proof (0::types) nums (twoTypes (stepAt 3 (.var 1) (.var 0))) :=
    (preserve.insert (d := truth) (e := matchesR 0) rfl rfl).weaken (numbersValid _)
  (specializePair rule a b).mp inside.projectL

def done (a : x.valid (0::types) 0) (b : y.valid (0::types) 0) :
    Proof (0::types) nums (imp (inv 1 x y) (target 1 x y)) :=
  let rule : Proof (0::types) nums (twoTypes (endAt 3 (.var 1) (.var 0))) :=
    (finish.insert (d := truth) (e := matchesR 0) rfl rfl).weaken (numbersValid _)
  (specializePair rule a b).mp inside.projectR

end ProofSTT.Foundation.Hierarchy.Map
