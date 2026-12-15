import ProofSTT.Algebra.Syntax

/-!
Every definition returning T below expands to the eleven constructors in Syntax.
Propositions are uniform subsets of the value domain. Quantified propositions
and quantified data types use the very same intersection binder.
-/
namespace ProofSTT.Algebra.T
open Ty

def top : T := .neg .bot
def imp (p q : T) : T := .join (.neg p) q
def ex (b : T) : T := .neg (.all (.neg b))
def inc (a b : T) : T := .arr (.meet a (.neg b)) .bot
def eqv (a b : T) : T := .meet (inc a b) (inc b a)
def prop (p : T) : T := .join (inc p .bot) (inc top p)
def everyProp (b : T) : T := .all (imp (prop (.var 0)) b)

/-- A nonempty type which no type variable can split. -/
def single (a : T) : T :=
  .meet (.neg (inc a .bot))
    (.all (.join (inc a.up (.var 0)) (inc a.up (.neg (.var 0)))))

def bounded (a : T) : T := .meet (single (.var 0)) (inc (.var 0) a.up)
def every (a b : T) : T := .all (imp (bounded a) b)
def someVal (a b : T) : T := ex (.meet (bounded a) b)
def pi (a b : T) : T := every a (.arr (.var 0) b)
def sigma (a b : T) : T := someVal a (.prod (.var 0) b)
def collect (p : T) : T := someVal top (.meet p (.var 0))
def fiber (r x : T) : T := collect (inc (.prod x.up (.var 0)) r.up)
def applyTo (f x : T) : T := collect (inc f.up (.arr x.up (.var 0)))
def diagonal : T := .all (.join (.prod (.var 0) (.var 0))
                                  (.prod (.neg (.var 0)) (.neg (.var 0))))
/-- Intersection of all pre-fixed points. Only positive bodies are eligible
for the fixed point rules. Leastness itself needs no positivity. -/
def mu (body : T) : T := .all (imp (inc body (.var 0)) (.var 0))

variable (ρ : Model) (a b : T) (v : Val)

theorem interp_bot (r : Behavior) : bot.interp r ρ = empty := rfl

@[simp] theorem den_bot : bot.den ρ = empty :=
  interp_bot ρ runtime

theorem interp_top (r : Behavior) : top.interp r ρ = any := by
  funext x
  exact propext ⟨fun _ => trivial, fun _ h => h⟩

@[simp] theorem den_top : top.den ρ = any :=
  interp_top ρ runtime

theorem interp_var (r : Behavior) (i : Nat) : (var i).interp r ρ = ρ i := rfl

@[simp] theorem den_var (i : Nat) : (var i).den ρ = ρ i :=
  interp_var ρ runtime i

theorem interp_meet (r : Behavior) : (meet a b).interp r ρ v ↔ a.interp r ρ v ∧ b.interp r ρ v := Iff.rfl

@[simp] theorem den_meet : (meet a b).den ρ v ↔ a.den ρ v ∧ b.den ρ v :=
  interp_meet ρ a b v runtime

theorem interp_join (r : Behavior) : (join a b).interp r ρ v ↔ a.interp r ρ v ∨ b.interp r ρ v := Iff.rfl

@[simp] theorem den_join : (join a b).den ρ v ↔ a.den ρ v ∨ b.den ρ v :=
  interp_join ρ a b v runtime

theorem interp_neg (r : Behavior) : (neg a).interp r ρ v ↔ ¬a.interp r ρ v := Iff.rfl

@[simp] theorem den_neg : (neg a).den ρ v ↔ ¬a.den ρ v :=
  interp_neg ρ a v runtime

theorem interp_imp (r : Behavior) : (imp a b).interp r ρ v ↔ (a.interp r ρ v → b.interp r ρ v) := by
  change (¬ a.interp r ρ v ∨ b.interp r ρ v) ↔ _
  exact ⟨fun h x => h.elim (fun n => (n x).elim) id, fun h =>
    (Classical.em (a.interp r ρ v)).elim (fun ha => .inr (h ha)) Or.inl⟩

@[simp] theorem den_imp : (imp a b).den ρ v ↔ (a.den ρ v → b.den ρ v) :=
  interp_imp ρ a b v runtime

theorem interp_all (r : Behavior) : (all b).interp r ρ v ↔ ∀ X : SetV, b.interp r (push X ρ) v := Iff.rfl

@[simp] theorem den_all : (all b).den ρ v ↔ ∀ X : SetV, b.den (push X ρ) v :=
  interp_all ρ b v runtime

theorem interp_ex (r : Behavior) : (ex b).interp r ρ v ↔ ∃ X : SetV, b.interp r (push X ρ) v := by
  simp only [ex,interp_neg,interp_all,Classical.not_forall,Classical.not_not]

@[simp] theorem den_ex : (ex b).den ρ v ↔ ∃ X : SetV, b.den (push X ρ) v :=
  interp_ex ρ b v runtime

/-- Reflection of semantic inclusion into a uniform truth value. No search
for counterexamples or decision procedure for inclusion is used. -/
theorem interp_inc (r : Behavior) : (inc a b).interp r ρ v ↔ a.interp r ρ ⊑ b.interp r ρ := by
  rw [Ty.sub_iff_empty]
  constructor
  · intro h x hx
    obtain ⟨_,_,e⟩ := h x hx
    exact e
  · intro h x hx
    exact False.elim (h x hx)

@[simp] theorem den_inc : (inc a b).den ρ v ↔ a.den ρ ⊑ b.den ρ :=
  interp_inc ρ a b v runtime

@[simp] theorem den_eqv : (eqv a b).den ρ v ↔ a.den ρ = b.den ρ := by
  rw [eqv, den_meet, den_inc, den_inc]
  exact ⟨fun h => Ty.ext h.1 h.2, fun e => e ▸ ⟨Ty.refl _, Ty.refl _⟩⟩

@[simp] theorem den_prop : (prop a).den ρ v ↔ a.den ρ = empty ∨ a.den ρ = any := by
  rw [prop, den_join, den_inc, den_inc, den_bot, den_top]
  exact or_congr
    ⟨fun e => Ty.ext e (fun _ f => False.elim f), fun e => e ▸ Ty.refl _⟩
    ⟨fun e => Ty.ext (fun _ _ => trivial) e, fun e => e ▸ Ty.refl _⟩

/-- This binder quantifies precisely over the two classical truth values. -/
theorem den_everyProp : (everyProp b).den ρ v ↔
    b.den (push empty ρ) v ∧ b.den (push any ρ) v := by
  simp only [everyProp, den_all, den_imp, den_prop, den_var, push]
  exact ⟨fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩, by
    rintro ⟨h,k⟩ _ (rfl | rfl) <;> assumption⟩

theorem atom_iff (A : SetV) :
    (¬ A ⊑ empty) ∧ (∀ X : SetV, A ⊑ X ∨ A ⊑ (∼ₜ X)) ↔ ∃ x, A = one x := by
  constructor
  · rintro ⟨h,p⟩
    have ne : ∃ x, A x := by
      apply Classical.byContradiction
      intro e
      exact h (fun x u => e ⟨x,u⟩)
    obtain ⟨x,hx⟩ := ne
    rcases p (one x) with sub | disj
    · exact ⟨x,Ty.ext sub (by rintro _ rfl; exact hx)⟩
    · exact (disj x hx rfl).elim
  · rintro ⟨x,rfl⟩
    refine ⟨fun h => h x rfl,fun X => ?_⟩
    by_cases h : X x
    · exact .inl (by rintro _ rfl; exact h)
    · exact .inr (by rintro _ rfl; exact h)

theorem interp_single (r : Behavior) : (single a).interp r ρ v ↔ ∃ x, a.interp r ρ = one x := by
  rw [← atom_iff]
  simp only [single, interp_meet, interp_neg, interp_inc, interp_bot, interp_all,
    interp_join, interp_up, interp_var]
  rfl

@[simp] theorem den_single : (single a).den ρ v ↔ ∃ x, a.den ρ = one x :=
  interp_single ρ a v runtime

theorem interp_bounded (r : Behavior) (X : SetV) : (bounded a).interp r (push X ρ) v ↔
    ∃ x, X = one x ∧ a.interp r ρ x := by
  simp only [bounded, interp_meet, interp_single, interp_inc, interp_var, interp_up, push]
  constructor
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,rfl,h x rfl⟩
  · rintro ⟨x,rfl,h⟩
    exact ⟨⟨x,rfl⟩,by rintro _ rfl; exact h⟩

theorem den_bounded (X : SetV) : (bounded a).den (push X ρ) v ↔
    ∃ x, X = one x ∧ a.den ρ x :=
  interp_bounded ρ a v runtime X

@[simp] theorem den_every : (every a b).den ρ v ↔
    ∀ x, a.den ρ x → b.den (push (one x) ρ) v := by
  simp only [every, den_all, den_imp, den_bounded]
  exact ⟨fun h x hx => h _ ⟨x,rfl,hx⟩, by
    rintro h _ ⟨x,rfl,hx⟩
    exact h x hx⟩

@[simp] theorem den_someVal : (someVal a b).den ρ v ↔
    ∃ x, a.den ρ x ∧ b.den (push (one x) ρ) v := by
  simp only [someVal, den_ex, den_meet, den_bounded]
  constructor
  · rintro ⟨_,⟨x,rfl,hx⟩,h⟩
    exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,⟨x,rfl,hx⟩,h⟩

theorem den_pi : (pi a b).den ρ v ↔
    ∀ x, a.den ρ x → (Cmd.call v x).Has (b.den (push (one x) ρ)) := by
  rw [pi, den_every]
  constructor
  · exact fun h x hx => h x hx x rfl
  · intro h x hx y hy
    change y = x at hy
    exact hy.symm ▸ h x hx

theorem den_sigma : (sigma a b).den ρ v ↔
    ∃ x y, v = .cons x y ∧ a.den ρ x ∧ b.den (push (one x) ρ) y := by
  rw [sigma,den_someVal]
  cases v <;> simp [den,eval,pair,push,one]
  constructor
  · rintro ⟨_,h,rfl,k⟩
    exact ⟨_,_,⟨rfl,rfl⟩,h,k⟩
  · rintro ⟨_,_,⟨rfl,rfl⟩,h,k⟩
    exact ⟨_,h,rfl,k⟩

@[simp] theorem den_collect : (collect b).den ρ v ↔ b.den (push (one v) ρ) v := by
  simp only [collect, den_someVal, den_top, den_meet, den_var, push, any, one]
  simp

theorem one_sub (x : Val) (A : SetV) : one x ⊑ A ↔ A x :=
  ⟨fun h => h _ rfl, fun h => by rintro _ rfl; exact h⟩

theorem pair_one (x y : Val) : pair (one x) (one y) = one (.cons x y) := by
  funext z
  cases z <;> simp [pair,one]

theorem den_fiber {x : Val} (h : b.den ρ = one x) :
    (fiber a b).den ρ v ↔ a.den ρ (.cons x v) := by
  rw [fiber,den_collect,den_inc,den_up]
  change pair (b.up.den (push (one v) ρ)) (one v) ⊑ _ ↔ _
  rw [den_up,h,pair_one,one_sub]

theorem den_applyTo {f x : Val} (hf : a.den ρ = one f) (hx : b.den ρ = one x) :
    (applyTo a b).den ρ v ↔ (Cmd.call f x).Runs v := by
  rw [applyTo,den_collect,den_inc,den_up,hf,one_sub]
  change contract (b.up.den _) (one v) f ↔ _
  rw [den_up,hx]
  constructor
  · intro h
    obtain ⟨_,r,e⟩ := h x rfl
    exact (show _ = v from e) ▸ r
  · intro h y e
    exact ⟨v,(show y = x from e).symm ▸ h,rfl⟩

theorem den_eq_value (x y : Val) :
    (eqv (.var 1) (.var 0)).den (push (one y) (push (one x) ρ)) v ↔ x = y := by
  rw [den_eqv]
  change one x = one y ↔ _
  exact ⟨fun h => (show one y x by rw [← h]; rfl), fun e => e ▸ rfl⟩

/-- Equality as indiscernibility. Even the contract arrow is unnecessary here. -/
theorem eval_diagonal (op : SetV → SetV → SetV) (x y : Val) :
    eval op ρ diagonal (.cons x y) ↔ x = y := by
  change (∀ X : SetV, (X x ∧ X y) ∨ (¬ X x ∧ ¬ X y)) ↔ _
  constructor
  · intro h
    rcases h (one y) with a | b
    · exact a.1
    · exact (b.2 rfl).elim
  · rintro rfl X
    by_cases h : X x
    · exact .inl ⟨h,h⟩
    · exact .inr ⟨h,h⟩

theorem interp_mu (r : Behavior) : (mu b).interp r ρ v ↔
    ∀ X : SetV, b.interp r (push X ρ) ⊑ X → X v := by
  simp only [mu,interp_all,interp_imp,interp_inc,interp_var,push]

theorem den_mu : (mu b).den ρ v ↔
    ∀ X : SetV, b.den (push X ρ) ⊑ X → X v :=
  interp_mu ρ b v runtime

end ProofSTT.Algebra.T
