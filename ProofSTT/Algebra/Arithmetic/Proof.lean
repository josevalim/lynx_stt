import ProofSTT.Algebra.Arithmetic.Environment

/-!
A second-order arithmetic proof language with two sorts of bound variables.
The source has its own classical deduction rules, Peano axioms, induction
and an impredicative comprehension schema. No source rule imports a Lean
proof of its conclusion. Every theorem compiles to a finite certificate.
-/
namespace ProofSTT.Algebra.Arithmetic
open T

namespace Formula

def neg (p : Formula) : Formula := .imp p .falsum
def conj (p q : Formula) : Formula := .neg (.imp p q.neg)
def iffF (p q : Formula) : Formula := .conj (.imp p q) (.imp q p)
def existsSet (p : Formula) : Formula := .neg (.allSet p.neg)

/-- In p, number zero is the element. The newly quantified set must not
capture any of the set parameters of p. -/
def comprehension (p : Formula) : Formula :=
  existsSet (.allNum (iffF (.mem (.var 0) 0) p.upSet))

theorem lift_set_holds (p : Formula) (ν : Numbers) (σ : Sets) (A : Ty Nat) :
    p.upSet.holds ν (push A σ) ↔ p.holds ν σ := by
  let env : Model := fun i => image (σ i)
  let nums : Subst := fun i => numeral (ν i)
  let sets := T.var
  have hn : NumbersMatch env ν nums := fun _ => numeral_den _ _
  have hs : SetsMatch env σ sets := fun _ _ => image_iff _ _
  rw [← p.correct .nil hn hs,← p.upSet.correct .nil (hn.lifted (image A))
    (hs.bound (image A) A (image_iff A)),upSet_compile,den_up]

theorem comprehension_holds (p : Formula) (ν : Numbers) (σ : Sets) :
    p.comprehension.holds ν σ ↔
      ∃ A : Ty Nat, ∀ n : Nat, A n ↔ p.holds (push n ν) σ := by
  simp [comprehension,existsSet,neg,iffF,conj,holds,Num.value,push,lift_set_holds]
  apply exists_congr
  intro A
  apply forall_congr'
  intro n
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

end Formula

namespace Compile
variable {Γ : Context} {p q : T}

def implies (d : D Γ p q) : D Γ top (imp p q) := D.into (D.right d)

def biconditional (f : D Γ p q) (g : D Γ q p) :
    D Γ top (imp (imp (imp p q) (imp (imp q p) .bot)) .bot) :=
  ((implies f).both (implies g)).trans
    (D.law (.meet (.var 0) (.var 1)) (imp (imp (.var 0) (imp (.var 1) .bot)) .bot)
      [imp p q,imp q p])

def membership (hp : p.uniform) (s : D Γ top (single (.var 0))) :
    let a := inc (.var 0) p.collect.up
    D Γ top (imp (imp (imp a p) (imp (imp p a) .bot)) .bot) := by
  intro a
  have f := D.collect_out (p := p.under) (uniform_rename hp _) s
  have g := D.collect_in (p := p.under) (uniform_rename hp _) s
  rw [here] at f g
  exact biconditional f g

def comprehension (p : Formula) (e s : Subst) (Δ : Context) :
    D Δ top (p.comprehension.compile e s) := by
  let body := p.compile (extend e) (lift s)
  let a := inc (.var 0) (.var 1)
  let iffTy := imp (imp (imp a body.under) (imp (imp body.under a) .bot)) .bot
  let q := every nat iffTy
  let test := T.all (imp q .bot)
  simp only [Formula.comprehension,Formula.existsSet,Formula.neg,Formula.iffF,Formula.conj,
    Formula.compile,Formula.under_set,Num.compile]
  change D Δ top (imp test .bot)
  have hp : body.uniform := Comprehension.uniform p _ _
  have un : test.uniform := by
    have hu : body.under.uniform := uniform_rename hp _
    simp [test,q,iffTy,a,imp,inc,every,T.uniform,hu]
    rfl
  refine D.introH un ?_
  have h : D ((top,test)::Δ) top test := D.hyp 0
  have n := h.specialize body.collect
  change D _ top (imp (q.inst body.collect) .bot) at n
  refine n.mp ?_
  rw [show q = every nat iffTy from rfl,inst,bind_every,closed_bind (scoped_nat 0)]
  refine D.allR (D.introH (b := bounded nat) rfl ?_)
  let Θ := (top,bounded nat)::liftCtx ((top,test)::Δ)
  have u : D Θ top (single (.var 0)) := D.projectL (D.hyp (a := top) (b := bounded nat) 0)
  simp only [iffTy,a,imp,inc,T.bind,inst_under]
  exact membership hp u

end Compile

/-- The arithmetic axioms used here have already been proved by scripts.
Comprehension is a schema indexed by an arbitrary source formula, which
may contain more number and set quantifiers, including parameters. -/
inductive Proof : List Formula → Formula → Type where
  | hyp (i : Nat) (found : Γ[i]? = some p) : Proof Γ p
  | absurd : Proof Γ .falsum → Proof Γ p
  | classical : Proof (p.neg :: Γ) .falsum → Proof Γ p
  | impI : Proof (p::Γ) q → Proof Γ (.imp p q)
  | impE : Proof Γ (.imp p q) → Proof Γ p → Proof Γ q
  | numI : Proof (Γ.map Formula.upNum) p → Proof Γ (.allNum p)
  | numE (x : Num) : Proof Γ (.allNum p) → Proof Γ (p.instNum x)
  | setI : Proof (Γ.map Formula.upSet) p → Proof Γ (.allSet p)
  | setE (i : Nat) : Proof Γ (.allSet p) → Proof Γ (p.instSet i)
  | refl (x : Num) : Proof Γ (.eq x x)
  | subst (p : Formula) : Proof Γ (.eq x y) → Proof Γ (p.instNum x) → Proof Γ (p.instNum y)
  | zero_ne : Proof Γ Peano.zero_ne
  | injective : Proof Γ Peano.injective
  | zero_add : Proof Γ Peano.zero_add
  | succ_add : Proof Γ Peano.succ_add
  | zero_mul : Proof Γ Peano.zero_mul
  | succ_mul : Proof Γ Peano.succ_mul
  | induction : Proof Γ Arithmetic.induction
  | comprehend (p : Formula) : Proof Γ p.comprehension

namespace Proof

variable {Γ : List Formula} {p : Formula}

def compile {Γ : List Formula} {p : Formula} (d : Proof Γ p) {Δ : Context} {e s : Subst}
    (env : Environment Δ e s Γ) : D Δ top (p.compile e s) :=
  match d with
  | .hyp _ h => D.assumption (env.facts _ (List.mem_of_getElem? h))
  | .absurd u => (u.compile env).trans (D.absurd _)
  | @Proof.classical _ a u =>
    (D.introH (b := a.neg.compile e s) (Comprehension.uniform a.neg _ _)
      (u.compile (env.assume a.neg))).trans
        (D.law (imp (imp (.var 0) .bot) .bot) (.var 0) [a.compile e s])
  | @Proof.impI a _ _ u =>
    D.introH (Comprehension.uniform a _ _) (u.compile (env.assume a))
  | .impE u v => D.mp (u.compile env) (v.compile env)
  | .numI u => D.allR (D.introH (b := bounded nat) rfl (u.compile env.num))
  | .numE x u => by
    rw [Formula.instNum_compile]
    exact (u.compile env).atValue (env.term x).single (env.term x).member
  | .setI u => D.allR (u.compile env.set)
  | .setE i u => by
    rw [Formula.instSet_compile]
    exact (u.compile env).specialize (s i)
  | .refl x => D.reflexive (x.compile e)
  | @Proof.subst _ x y q u v => by
    rw [Formula.instNum_compile]
    have w := v.compile env
    rw [Formula.instNum_compile] at w
    have eq := u.compile env
    exact w.trans (D.replace (q.compile (extend e) (lift s)) eq.forward eq.backward)
  | .zero_ne => D.lemmaOf Peano.zero_ne_checked
  | .injective => D.lemmaOf Peano.injective_checked
  | .zero_add => D.lemmaOf Peano.zero_add_checked
  | .succ_add => D.lemmaOf Peano.succ_add_checked
  | .zero_mul => D.lemmaOf Peano.zero_mul_checked
  | .succ_mul => D.lemmaOf Peano.succ_mul_checked
  | .induction => D.lemmaOf induction_checked
  | .comprehend q => Compile.comprehension q e s Δ

def certificate (d : Proof [] p) := (d.compile Environment.init).certificate

theorem accepted (d : Proof [] p) : d.certificate.check = true :=
  (d.compile Environment.init).checked rfl (closed p)

theorem sound (d : Proof [] p) : p.holds (fun _ => 0) (fun _ => Ty.empty) :=
  (reduction p (fun _ => Ty.empty)).mp (Certificate.sound d.accepted _)

theorem consistent (d : Proof [] .falsum) : False := d.sound

end Proof
end ProofSTT.Algebra.Arithmetic
