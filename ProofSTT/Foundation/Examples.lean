import ProofSTT.Foundation.RelationalMap
import ProofSTT.Foundation.Selective
import ProofSTT.Foundation.Growing
import ProofSTT.Foundation.StaticGap
import ProofSTT.Foundation.RecursiveGap
import ProofSTT.Foundation.Regression
import ProofSTT.Foundation.Extensional
import ProofSTT.Foundation.Behavior.Spinners
import ProofSTT.Foundation.Transfer
import ProofSTT.Foundation.Visibility.Certificate
import ProofSTT.Algebra.Contracts

/-! Every example in this file has a portable, checked proof stream.
The generators are erased at the verifier boundary. -/
namespace ProofSTT.Foundation.Examples
open T D
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

section Recursive
open Regression

def okIn : D [] ok tree := (D.refl _).inl.trans (D.fold body)
def argIn : D [] input tree :=
  ((D.refl ok).prod okIn).inl.inr.trans (D.fold body)
def arrowIn : D [] (.arr input tree) tree := (D.refl _).inr.inr.trans (D.fold body)
def identityIn : D [] (.lit ident) tree := (D.identity [] argIn).trans arrowIn

def inductionProp : T := everyType (imp (inc .nil (.var 0))
  (imp (inc (.prod .nil (.meet T.nat (.var 0))) (.var 0)) (inc T.nat (.var 0))))

def inductionProof : D [] truth inductionProp := by
  apply generalize; apply introH; apply introH; apply reflect
  apply D.induction natBody (.var 0) _ rfl
  exact casesOnJoin (read (hyp 1)) (read (hyp 0))

def nested := T.join .nil (.iUnion (.var 0) (.prod (.var 0) (.var 1)))

/-- The conservative polarity test can be bypassed only with a proof.
Here the body is constantly empty, by the Boolean algebra alone. -/
def mixed := T.diff (.var 0) (.var 0)
theorem syntactically_negative : mixed.recursive? = none := rfl
def mixedMono : D [] truth mixed.increasing :=
  generalize (generalize (introH (reflect ((contra (.var 1)).trans (absurd _)))))
def mixedFixed := reflectEq (D.foldOf mixed mixedMono) (D.unrollOf mixed mixedMono)

end Recursive

def logic : D [] truth (everyType (imp (.var 0) (.var 0))) :=
  generalize (introH (hyp 0))

def excludedMiddle : D [] truth (everyType (orP (.var 0) (notP (.var 0)))) :=
  generalize (law truth (orP (.var 0) (notP (.var 0))) [.var 0])

def inclusionTrans : D [] truth (everyType (everyType (everyType
    (imp (inc (.var 2) (.var 1)) (imp (inc (.var 1) (.var 0)) (inc (.var 2) (.var 0))))))) := by
  apply generalize; apply generalize; apply generalize; apply introH; apply introH
  exact reflect ((read (hyp 1)).trans (read (hyp 0)))

def allWitness : D [] truth (everyType (every (.var 0) (existsV (.var 1)
    (same (.var 1) (.var 0))))) := by
  apply generalize
  apply universal
  exact witness (same (.var 1) (.var 0)) (fresh _ _) (bound _ _)
    (member (fresh _ _) (refl _))

def beta : D [] truth (typed (image (.lam (.var 0)) (.atom "ok")) (.atom "ok")) :=
  application (a := top) (b := .var 0)
    ((literal _).both (idPi top).reflect)
    ((literal _).both (greatest _).reflect)

def transportLaw : D [] truth (everyType (everyType (imp (eqv (.var 1) (.var 0))
    (eqv (.prod (.var 1) (.neg (.var 1))) (.prod (.var 0) (.neg (.var 0))))))) := by
  apply generalize; apply generalize; apply introH
  exact congruence (.prod (.var 0) (.neg (.var 0))) (hyp 0)

def dependentWitness : D [] (.lam (.cons (.var 0) .nil))
    (.all (.pi (.var 0) (.sigma (.var 1) (same (.var 0) (.var 1))))) := by
  apply allR
  apply program (.var 0) (.cons (.var 0) .nil) [] _ .nil
  apply piMono (refl _)
  apply sigmaIntro (same (.var 0) (.var 1)) (fresh _ _) (bound _ _)
  exact member (fresh _ _) (refl _)

def project : D [] (.sigma top (.var 0)) (.prod top top) :=
  sigmaElim ((greatest _).prod (greatest _))

def listCopy := Plan.applyDep (.recList .top (.var 0) .nil (.cons (.var 1) (.var 0)))
  (.var 0) (.var 0)

def copy : D [] (.lam listCopy.erase) (.pi top.listOf (.var 0)) :=
  program top.listOf listCopy [] (refl _)
    (.cons (piMono (bound _ _) (refl _)) (.cons (fresh _ _)
      (.cons (refl _) (.cons (refl _) .nil))))

/-- Two nested closure binders, two fresh variables in the recursor.
The step calls the function captured by the outer closure. -/
def mapBody : Plan :=
  let step := Plan.cons (.app (.var 4) (.var 1) (.var 4)) (.var 0)
  let loop := Plan.recList (.var 3) (.listOf (.var 3)) .nil step
  .lam (.listOf (.var 2)) (.applyDep loop (.var 0) (.listOf (.var 3)))

def mapStatement :=
  T.all (.all (.pi (.total (.var 1) (.var 0))
    (.pi (.listOf (.var 2)) (.listOf (.var 2)))))

def map : D [] (.lam mapBody.erase) mapStatement := by
  apply allR; apply allR
  apply program (.total (.var 1) (.var 0)) mapBody [] (refl _)
  exact .cons (piMono (bound _ _) (refl _)) (.cons (fresh _ _)
    (.cons ((refl _).inl.trans (D.fold (.listBody (.var 2))))
      (.cons ((refl _).inr.trans (D.fold (.listBody (.var 4))))
        (.cons ((hyp 7).trans (D.total (hyp 1) (refl _))) .nil))))

theorem mapTotal (A B : VTy) (f : Val) (hf : (A ⇛ B) f) :
    ∃ g, (Cmd.call (.closure mapBody.erase []) f).Runs g ∧ (lists A ⇛ lists B) g := by
  have good := map.proves.valid (fun _ => Ty.empty) (by simp [Satisfies]) _ rfl A B
  let ρ := push B (push A (fun _ => Ty.empty))
  have ft : (T.total (.var 1) (.var 0)).den ρ f := by rw [den_total]; exact hf
  obtain ⟨g,k,h⟩ := T.pi_elim ρ _ _ _ good ft
  change (T.pi (.listOf (.var 2)) (.listOf (.var 2))).den (push (Ty.one f) ρ) g at h
  rw [den_pi,den_listOf] at h
  refine ⟨g,k,h.1,fun v m => ?_⟩
  have out := h.2 v m
  simp only [den_listOf] at out
  exact out

def branch := Plan.ifNil (.var 0) (.atom "empty") (.atom "other")
def branches : D [] (.lam branch.erase) (.pi top (.join (.atom "empty") (.atom "other"))) :=
  program top branch [] (refl _) (.cons (fresh _ _) .nil)

def captured : D [] (.lam (.var 1) [.atom "bound"]) (.pi top (.atom "bound")) :=
  program top (.var 1) [.atom "bound"] (refl _) .nil

/-- A nontrivial input for totality compilation. The domain contains
all unary naturals, and includes a value other than the empty list. -/
def wideDomain : D [] truth (squash (diff T.nat .nil)) :=
  squashIntro (paired (literal .nil) (literal .nil))
    (((D.refl .nil).prod ((D.refl .nil).inl.trans (D.fold natBody))).inr.trans
        (D.fold natBody) |>.both (disjoint nilApart))

def emptyDomain : D [] (diff T.nat T.nat) .bot :=
  contradiction (left (D.refl _)) (right (D.refl _))

structure Checked where
  name : String
  value : Bundle
  accepted : value.check

def cert {a b : T} (name : String) (d : D [] a b)
    (ha : a.scopedAt 0 := by decide) (hb : b.scopedAt 0 := by decide) : Checked :=
  ⟨name,⟨[],d.certificate⟩,d.checked ha hb⟩

open Execution in
def examples : List Checked := [
  cert "infinite" Static.witness,
  cert "descent" Static.Descent.separate,
  cert "arrowIn" arrowIn,
  cert "identityIn" identityIn,
  cert "unfold" (D.unroll Regression.body),
  cert "nested" (D.unroll nested),
  cert "mixed" mixedFixed,
  cert "induction" inductionProof,
  cert "parity" Parity.proof,
  cert "logic" logic,
  cert "excludedMiddle" excludedMiddle,
  cert "inclusionTrans" inclusionTrans,
  cert "witness" allWitness,
  cert "transport" transportLaw,
  cert "sigma" dependentWitness,
  cert "project" project,
  cert "constantBody" (Boundary.lower project),
  cert "readIdentity" (D.fromIdentity (D.identity [] (D.greatest .nil))),
  cert "beta" beta,
  cert "piTotal" (piTotal top top),
  cert "totalPi" (totalPi top top),
  cert "totalLaw" (generalize (generalize (D.totalLaw (.var 1) (.var 0)))),
  cert "piLaw" (generalize (D.piLaw (.var 0) (.prod (.var 0) (.var 0)))),
  cert "exactDomain" (generalize (generalize (D.exactDomain (.var 1) (.var 0)))),
  cert "successStrong" (generalize (generalize (D.successStrong (.var 1) (.var 0)).reflect)),
  cert "behavior" (D.separate (σ := []) (τ := [.nil]) (by decide)),
  cert "growing" Growing.proof,
  cert "growingAt" (Growing.atPoint .nil),
  cert "strictDomain" Selective.success,
  cert "strictCodomain" Selective.strong,
  cert "onlyNil" Selective.exact,
  cert "wideDomain" wideDomain,
  cert "emptyDomain" emptyDomain,
  cert "plainTotal" (D.totalCase .wide T.nat wideDomain),
  cert "coinduction" Behavior.Spinners.infinite,
  cert "force" Behavior.Spinners.force,
  cert "contextual" Behavior.Spinners.compare,
  cert "simulation" (Behavior.Spinners.roundTrip [] [.nil]),
  cert "thunks" Thunks.total,
  cert "thunksLoop" Thunks.cyclic,
  cert "thunksTwo" Thunks.computes,
  cert "idTotal" (idTotal (refl top)),
  cert "copy" copy,
  cert "map" map,
  cert "pointwiseMap" RelationalMap.proof,
  cert "branches" branches,
  cert "capture" captured,
  cert "distribute" (D.distribute (literal .nil) .nil (.atom "ok")),
  cert "return" (D.returns 2 (.closure (.var 1) [.atom "v"]) .nil (.atom "v")),
  cert "error" (D.fails 3 bad .nil),
  cert "loop" (D.cycle 1 0 2 delta delta),
  cert "forever" (D.cycle 1 2 2 forever .nil),
  cert "separation" Separation.impossibleBefore,
  ⟨"oldMap",Bundle.transfer Algebra.Contracts.map,
    (Bundle.transfer_iff _).mpr Algebra.Contracts.map_checked⟩]

end ProofSTT.Foundation.Examples
