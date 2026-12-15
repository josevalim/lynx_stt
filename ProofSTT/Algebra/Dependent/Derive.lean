import ProofSTT.Algebra.Dependent.Context

/-!
Verified generators for the dependent typing rules. Every generator here
returns evidence for an inclusion. Shared premises are replayed once and
made available as local hypotheses with cut.
-/
namespace ProofSTT.Algebra.Dependent
open T

abbrev Has (Γ : Context) (x a : T) := D Γ top (typed x a)
def ident (x y : T) := T.meet .nil (eqv x y)

namespace Derive

variable {Γ : Context} {v x y f p a b c : T}

def use (s : Fact) (u : D Γ top s.premise) : D Γ top s.claim :=
  D.one (.fact s) u (by simp [Rule.step])

def le (d : Has Γ v a) : D Γ v a := d.projectR.read

def cast (d : Has Γ v a) (k : D Γ a b) : Has Γ v b := by
  refine D.cut (d.both k.reflect) ?_
  let h : D ((top,.meet (typed v a) (inc a b))::Γ) top (.meet (typed v a) (inc a b)) := D.hyp 0
  exact h.projectL.projectL.both (((le h.projectL).trans h.projectR.read).reflect)

def exactType (d : Has Γ v a) : Has Γ v v := d.projectL.both (D.refl v).reflect

def promote (hp : p.uniform) (s : D Γ top v.single) (m : D Γ v p) : D Γ top p := by
  refine D.cut (s.both m.reflect) (D.byContra hp ?_)
  let facts := T.meet v.single (inc v p)
  let Δ := (top,T.neg p)::(top,facts)::Γ
  let k : D Δ top facts := D.hyp 1
  let n : D Δ v (.neg p) := (D.greatest v).trans (D.hyp 0)
  exact (k.projectR.read.contradiction n).reflect.contradiction k.projectL.projectL

def singleton_eq (d : Has Γ x y) (s : D Γ top y.single) : D Γ top (eqv x y) := by
  let facts := T.meet (typed x y) (.join (inc y x) (inc y (.neg x)))
  let k : D ((top,facts)::Γ) top facts := D.hyp 0
  refine D.cut (d.both (s.splitAt x)) (k.projectL.projectR.both ?_)
  refine D.orCases k.projectR rfl rfl (D.hyp 0) ?_
  let Δ := (top,inc y (.neg x))::(top,facts)::Γ
  let t : D Δ top facts := D.hyp 1
  let n : D Δ y (.neg x) := D.read (D.hyp 0)
  let z := (le t.projectL).contradiction n.flipNeg
  exact (z.reflect.contradiction t.projectL.projectL.projectL).trans (D.absurd _)

def bound (d : Has Γ x a) : D Γ top ((bounded a).inst x) := by
  change D Γ top (.meet x.single (inc x (a.up.inst x)))
  rwa [inst_up]

def fnAt (d : D Γ f (pi a b)) (u : Has Γ x a) :
    D Γ f (.arr x (b.inst x)) := by
  let z := d.specialize x
  exact z.trans (D.casesOnJoin (bound u).exclude (D.refl _))

def invoke (d : Has Γ f (pi a b)) (u : Has Γ x a) :
    Has Γ (call f x) (b.inst x) := by
  let facts := T.meet (typed f (pi a b)) (typed x a)
  let k : D ((top,facts)::Γ) top facts := D.hyp 0
  refine D.cut (d.both u) ?_
  exact use (.invoke f x (b.inst x))
    (k.projectL.projectL.both (k.projectR.projectL.both (fnAt (le k.projectL) k.projectR).reflect))

def packPair (d : Has Γ x a) (u : Has Γ y (b.inst x)) :
    Has Γ (tuple x y) (sum a b) := by
  let facts := T.meet (typed x a) (typed y (b.inst x))
  let k : D ((top,facts)::Γ) top facts := D.hyp 0
  refine D.cut (d.both u) (D.both (D.single_pair k.projectL.projectL
    (D.single_pair k.projectR.projectL D.single_nil)) (D.reflect ?_))
  refine D.exR (.meet (bounded a) (.prod (.var 0) (.prod b .nil))) x ?_
  exact D.both ((D.greatest _).trans (bound k.projectL))
    (D.pair (D.refl x) (D.pair (le k.projectR) (D.refl _)))

def first (u : Has Γ p (sum a b)) : Has Γ (fst p) a :=
  (use (.unpack p a b) u).projectL

def second (u : Has Γ p (sum a b)) : Has Γ (snd p) (b.inst (fst p)) :=
  (use (.unpack p a b) u).projectR.projectL

def eta (u : Has Γ p (sum a b)) : D Γ top (eqv p (tuple (fst p) (snd p))) :=
  (use (.unpack p a b) u).projectR.projectR

def equal (u : D Γ top (eqv x y)) : Has Γ .nil (ident x y) :=
  D.single_nil.both (D.reflect (D.both (D.refl _) ((D.greatest _).trans u)))

def readEq (u : Has Γ p (ident x y)) : D Γ top (eqv x y) := by
  let k : Has ((top,typed p (ident x y))::Γ) p (ident x y) := D.hyp 0
  exact D.cut u (promote rfl k.projectL (le k).projectR)

def transport (motive : T) (u : Has Γ p (ident x y)) (d : Has Γ v (motive.inst x)) :
    Has Γ v (motive.inst y) :=
  cast d (D.congruence motive (readEq u)).forward

def arr (u : D Γ a b) (v : D Γ c p) : D Γ (.arr b c) (.arr a p) :=
  D.two .arr u v rfl

variable {s : Scope} {e : Term}

def abstraction (d : Has (s.value a).ctx ((s.value a).name e) b) :
    Has s.ctx (s.name (.lam e)) (pi a b) := by
  let ts := T.var 0 :: s.env.map T.up
  have t := (s.value a).names
  rw [Scope.name,Scope.env_value,Scope.ctx_value] at d
  rw [Scope.env_value,Scope.ctx_value] at t
  refine D.both (use (.capture s.env e.erase) s.names) (D.reflect (D.allR (D.introH rfl ?_)))
  change D _ (T.close s.env e.erase).up (.arr (.var 0) b)
  rw [up_close]
  let facts := T.meet (named ts) (typed (e.out ts) b)
  let Δ := (top,facts)::(top,bounded a)::liftCtx s.ctx
  let k : D Δ top facts := D.hyp 0
  refine D.cut (t.both d) ?_
  let h := use (.evaluate (s.env.map T.up) e (.var 0)) (k.projectL.both k.projectR.projectL)
  exact h.read.trans (arr (D.refl _) (le k.projectR))

def quantify (d : Has s.type.ctx (s.type.name e) a) :
    Has s.ctx (s.name e) (.all a) := by
  rw [Scope.ctx_type,Scope.name_type] at d
  have l := d.projectL
  rw [← up_single] at l
  let proof := D.allR (Γ := s.ctx) (a := top) l
  let one := proof.specialize .bot
  rw [inst_up] at one
  exact one.both (D.allR (le d)).reflect

def instantiate (d : Has Γ v (.all a)) (x : T) : Has Γ v (a.inst x) :=
  cast d (D.allL _ _ (D.refl _))

def substitute (d : Has (s.value a).ctx ((s.value a).name e) b) (u : Has s.ctx x a) :
    Has s.ctx (e.out (x :: s.env)) (b.inst x) := by
  rw [Scope.ctx_value] at d
  have h : D s.ctx top (every a (typed ((s.value a).name e) b)) :=
    D.allR (D.introH rfl d)
  let r := D.atValue h u.projectL (le u)
  change D s.ctx top ((typed _ _).bind _) at r
  rw [bind_typed] at r
  change Has s.ctx (((s.value a).name e).inst x) (b.inst x) at r
  rwa [Scope.name_inst] at r

def beta (d : Has (s.value a).ctx ((s.value a).name e) b) (u : Has s.ctx x a) :
    D s.ctx top (eqv (call (s.name (.lam e)) x) (e.out (x :: s.env))) := by
  let h := invoke (abstraction (exactType d)) u
  rw [Scope.name_inst] at h
  exact singleton_eq h (substitute d u).projectL

end Derive
end ProofSTT.Algebra.Dependent
