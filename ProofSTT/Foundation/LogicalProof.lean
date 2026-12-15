import ProofSTT.Foundation.Derivation

/-! Classical deduction using cuts, counterexamples and singleton rules.
In particular, reflecting and reading an inclusion use *only* elementary
rules. The kernel has no rule for evaluating a proposition. -/
namespace ProofSTT.Foundation

theorem T.up_single (a : T) : a.single.up = a.up.single := by
  have e : a.up.rename (liftRen Nat.succ) = a.up.up := by
    simp only [up,rename_comp]; rfl
  change T.iUnion a.up (inc (a.up.rename (liftRen Nat.succ)) (.var 0)) = _
  rw [e]; rfl

namespace D
open T

variable {Γ : Context} {a b c d p q x y : T}

def unique (s : D Γ truth (single a)) (t : D Γ truth (single b)) (u : D Γ b a) :
    D Γ a b := three (.order .unique) s t u rfl

def squashIntro (s : D Γ truth (single x)) (u : D Γ x a) : D Γ truth (squash a) :=
  unionR truth s u (refl _)

def squashEmpty (u : D Γ a .bot) : D Γ (squash a) .bot :=
  cut u (unionL (empty (fresh _ _) ((bound _ _).trans (hyp 2))))

def reflect (u : D Γ a b) : D Γ truth (inc a b) :=
  let v : D Γ (diff a b) .bot := contradiction u.left (refl _).right
  (refl _).both ((squashEmpty v).trans (absurd _)).disjoint

def read (u : D Γ truth (inc a b)) : D Γ a b := by
  apply cut u
  apply split a b (hyp 0)
  have no : D (extend ((truth,inc a b)::Γ) (diff a b)) truth (inc a.up b.up) := hyp 2
  exact empty (literal .nil) ((squashIntro (fresh _ _) (bound _ _)).contradiction no.projectR)

def reflectEq (u : D Γ a b) (v : D Γ b a) : D Γ truth (eqv a b) := u.reflect.both v.reflect

def readEq (u : D Γ truth (eqv a b)) : D Γ a b := u.projectL.read

def congruence (p : T) (u : D Γ truth (eqv a b)) : D Γ truth (eqv (p.inst a) (p.inst b)) :=
  reflectEq (replace p u.readEq u.projectR.read) (replace p u.projectR.read u.readEq)

def transport (p : T) (u : D Γ truth (eqv a b)) (v : D Γ x (p.inst a)) :
    D Γ x (p.inst b) := v.trans (replace p u.readEq u.projectR.read)

def introH (u : D ((truth,p)::Γ) truth q) : D Γ truth (imp p q) := by
  apply split truth p u.inr
  let v : D (extend Γ (diff truth p)) _ _ :=
    unique (literal .nil) (fresh _ _) (bound _ _).projectL
  exact ((refl truth).both (v.trans (bound _ _).projectR)).inl

def mp (u : D Γ truth (imp p q)) (v : D Γ truth p) : D Γ truth q :=
  u.trans (casesOnJoin ((contradiction (left v) (right (refl _))).trans (absurd _)) (refl _))

def byContra (u : D ((truth,notP p)::Γ) truth .bot) : D Γ truth p :=
  (introH u).trans (law (.join (.meet truth (.neg (.meet truth (.neg (.var 0))))) .bot)
    (.var 0) [p])

def orCases (u : D Γ truth (orP p q)) (v : D ((truth,p)::Γ) truth a)
    (w : D ((truth,q)::Γ) truth a) : D Γ truth a := by
  exact ((u.both (introH v)).both (introH w)).trans
    (law (.meet (.meet (.join (.var 0) (.var 1)) (imp (.var 0) (.var 2)))
      (imp (.var 1) (.var 2))) (.var 2) [p,q,a] (by decide))

def generalize (u : D (liftCtx Γ) truth p) : D Γ truth (everyType p) :=
  (refl _).both (allR u)

def instantiate (u : D Γ truth (everyType p)) (a : T) : D Γ truth (p.inst a) :=
  u.projectR.specialize a

def universal (u : D (extend Γ a) truth p) : D Γ truth (every a p) :=
  (refl _).both (interR u)

def specializeV (u : D Γ truth (every a p)) (s : D Γ truth (single x)) (m : D Γ x a) :
    D Γ truth (p.inst x) := u.projectR.trans (interL p s m (refl _))

def witness (p : T) (s : D Γ truth (single x)) (m : D Γ x a) (u : D Γ truth (p.inst x)) :
    D Γ truth (existsV a p) := unionR p s m u

def member (s : D Γ truth (single x)) (u : D Γ x a) : D Γ truth (mem x a) :=
  squashIntro s ((refl _).both u)

def extract (s : D Γ truth (single x)) (u : D Γ truth (mem x a)) : D Γ x a := by
  apply cut (s.both u)
  apply split x a (hyp 0)
  have old : D (extend ((truth,.meet (single x) (mem x a)) :: Γ) (diff x a)) truth
      (.meet (single x.up) (mem x.up a.up)) := hyp 2 (by rw [← T.up_single]; rfl)
  have n := (unique old.projectL (fresh _ _) (bound _ _).projectL).trans (bound _ _).projectR
  have k := contradiction (right (refl a.up)) n.left
  exact empty (literal .nil) (old.projectR.trans (squashEmpty k))

def whenIntro (u : D Γ truth p) (a : T) : D Γ a (whenTrue p a) :=
  unionR _ (literal .nil) u (by rw [inst_up]; exact refl _)

end D
end ProofSTT.Foundation
