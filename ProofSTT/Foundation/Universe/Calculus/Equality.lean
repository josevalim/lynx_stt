import ProofSTT.Foundation.Universe.Calculus.Pairs

/-! Literal types, equality, transport, mere existence and coherent
data elimination. None of these change the target grammar. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Sequent

variable {Γ Δ : List E} {a b c d t x y f g p q r : E}
  {i j k n h : Nat} {s : Judgment}

def void (v : Good h Γ) : Form h Γ .void 0 :=
  (Sequent.absurd v (a := truth) rfl).proposition.asCode

def singleton (v : Good h Γ) (x : Val) : Form h Γ (.singleton x) 1 :=
  (namedLit (Sequent.closed v 0) (Scope.valid_inner 0 _) x).asCode

def point (v : Good h Γ) (x : Val) : Has h Γ (.point x) (.singleton x) :=
  let d := (namedLit (Sequent.closed v 0) (Scope.valid_inner 0 _) x).smallOf
  term (literal v x) d.decode.snd.read

def proofIrrel (d : Form h Γ a 0) (u : Has h Γ x a) (v : Has h Γ y a) : Equal h Γ x y :=
  irrelevant d.nameOf.ofProp u v

def equality (u : Has h Γ x a) (v : Has h Γ y a) : Form h Γ (.equal x y) 0 :=
  (idBound u.sub.src v.sub.src u.ctx).proposition.asCode

def readId (u : Has h Γ x a) (v : Has h Γ y a) :
    Fact Γ.length (context h Γ) (eqv (E.equal x y).el (identity x.term y.term)) :=
  (idBound u.sub.src v.sub.src u.ctx).provedSmall.decode

def equalIntro (u : Has h Γ x a) (v : Has h Γ y a) (e : Equal h Γ x y) :
    Has h Γ .trivial (.equal x y) :=
  let proof := squashIntro (term u.fst ((refl u.ctx u.sub.src).both e.fst.read))
  proof.fromProof.weaken (readId u v).snd.read

def equalElim (u : Has h Γ x a) (v : Has h Γ y a) (p : Has h Γ t (.equal x y)) :
    Equal h Γ x y :=
  idRead u.fst v.fst (truthOf (idBound u.sub.src v.sub.src u.ctx) (p.weaken (readId u v).fst.read))

def eliminate (s : b.scopedAt (Γ.length+2)) (u : Has h Γ x a) (v : Has h Γ y a)
    (e : Has h Γ p (.equal x y)) (d : Has h Γ t (b.motive x .trivial)) :
    Has h Γ t (b.motive y p) := by
  rw [Has,E.el_motive] at d ⊢
  exact Sequent.J (b := b.el) (by simp [E.el,E.typed_scope s]) u v
    (e.weaken (readId u v).fst.read) d

def trunc (d : Form h Γ a i) : Form h Γ (.trunc a) 0 :=
  (squashBound d.ctx (validEl d)).proposition.asCode

def readTrunc (d : Form h Γ a i) :
    Fact Γ.length (context h Γ) (eqv (E.trunc a).el (squash a.el)) :=
  (squashBound d.ctx (validEl d)).provedSmall.decode

def witness (d : Form h Γ a i) (u : Has h Γ x a) : Has h Γ .trivial (.trunc a) :=
  (squashIntro u).fromProof.weaken (readTrunc d).snd.read

abbrev Constant (h : Nat) (Γ : List E) (a t : E) :=
  Fact Γ.length (context h Γ) (Sorts.coherent a.el t.term)

def proofBranches (p : Form h (a::Γ) b 0) (u : Has h (a::Γ) t b) : Constant h Γ a t :=
  proofsCohere p.nameOf.ofProp u

def factors (u : Equal h (a::Γ) x.shift t) : Constant h Γ a t := by
  rw [Equal,E.term_shift] at u
  exact coherentOf (universal u)

def collapse (s : b.scopedAt (Γ.length+1)) (d : Form h Γ a i)
    (e : Has h Γ p (.trunc a)) (u : Has h (a::Γ) t ((b.inst .trivial).shift))
    (c : Constant h Γ a t) : Has h Γ (.collapse a t) (b.inst p) := by
  rw [Has,E.el_shift,E.el_inst] at u
  rw [Has,E.el_inst]
  exact truncElim (b := b.el) (by simp [E.el,E.typed_scope s]) (e.weaken (readTrunc d).fst.read) u c

def collapseBeta (u : Has h Γ x a) (c : Constant h Γ a t) :
    Equal h Γ (.collapse a t) (t.inst x) := by
  rw [Equal,E.term_inst]
  exact truncBeta c u

end ProofSTT.Foundation.Universe.Calculus
