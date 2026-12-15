import ProofSTT.Deduction

/-! Portable second-order propositional natural deduction. Proposition
parameters use indices independent of type and program variables. -/
namespace ProofSTT.Portable
open Math Ty

inductive Sentence where
  | var (i : Nat)
  | bot
  | imp (a b : Sentence)
  | conj (a b : Sentence)
  | disj (a b : Sentence)
  | all (body : Sentence)
  | ex (body : Sentence)
  | types (body : Sentence)
  | existsType (body : Sentence)
  | incl (lhs rhs : Code)
  | has (expr : Expr) (type : Code)
  deriving DecidableEq, Repr

namespace Sentence
abbrev Assignment := Nat → Prop
def den : Model → Assignment → Sentence → Prop
  | _, v, .var i => v i
  | _, _, .bot => False
  | M, v, .imp a b => den M v a → den M v b
  | M, v, .conj a b => den M v a ∧ den M v b
  | M, v, .disj a b => den M v a ∨ den M v b
  | M, v, .all b => ∀ p : Prop, den M (extend p v) b
  | M, v, .ex b => ∃ p : Prop, den M (extend p v) b
  | M, v, .types b => ∀ A : VTy, den (extend A M) v b
  | M, v, .existsType b => ∃ A : VTy, den (extend A M) v b
  | M, _, .incl a b => a.den M ⊑ b.den M
  | M, _, .has e a => (Cmd.eval [] e).Has (a.den M)

/-- Substitution in the type namespace. A proposition binder leaves the
type namespace alone. -/
def bindTypes : (Nat → Code) → Sentence → Sentence
  | s, .imp a b => .imp (bindTypes s a) (bindTypes s b)
  | s, .conj a b => .conj (bindTypes s a) (bindTypes s b)
  | s, .disj a b => .disj (bindTypes s a) (bindTypes s b)
  | s, .all b => .all (bindTypes s b)
  | s, .ex b => .ex (bindTypes s b)
  | s, .types b => .types (bindTypes (Code.liftSub s) b)
  | s, .existsType b => .existsType (bindTypes (Code.liftSub s) b)
  | s, .incl a b => .incl (a.bind s) (b.bind s)
  | s, .has e a => .has e (a.bind s)
  | _, a => a

theorem den_bindTypes (M : Model) (a : Sentence) (v : Assignment) (s : Nat → Code) :
    (a.bindTypes s).den M v = a.den (fun i => (s i).den M) v := by
  induction a generalizing M v s <;> simp [den,bindTypes,Code.den_bind, *]
  all_goals
    have h (A : VTy) : (fun i => (Code.liftSub s i).den (extend A M)) =
        extend A (fun i => (s i).den M) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact Code.den_up (s i) _ _
    simp [h]

def upTypes := bindTypes (fun i => .param (i+1))
def instType (b : Sentence) (a : Code) := b.bindTypes (extend a Code.param)
theorem den_upTypes (M : Model) (a : Sentence) (v : Assignment) (A : VTy) :
    a.upTypes.den (extend A M) v = a.den M v := by
  rw [upTypes,den_bindTypes]
  rfl
theorem den_instType (M : Model) (v : Assignment) (b : Sentence) (a : Code) :
    (b.instType a).den M v = b.den (extend (a.den M) M) v := by
  rw [instType,den_bindTypes]
  congr 1
  funext i; cases i <;> rfl

def rename : (Nat → Nat) → Sentence → Sentence
  | r, .var i => .var (r i)
  | r, .imp a b => .imp (rename r a) (rename r b)
  | r, .conj a b => .conj (rename r a) (rename r b)
  | r, .disj a b => .disj (rename r a) (rename r b)
  | r, .types b => .types (rename r b)
  | r, .existsType b => .existsType (rename r b)
  | r, .all b => .all (rename (Code.liftRen r) b)
  | r, .ex b => .ex (rename (Code.liftRen r) b)
  | _, a => a

def up := rename Nat.succ
theorem den_rename (M : Model) (a : Sentence) (v : Assignment) (r : Nat → Nat) :
    (a.rename r).den M v = a.den M (v ∘ r) := by
  induction a generalizing M v r <;> simp [den,rename, *]
  all_goals
    have h (p : Prop) : extend p v ∘ Code.liftRen r = extend p (v ∘ r) := by
      funext i; cases i <;> rfl
    simp [h]

theorem den_up (M : Model) (a : Sentence) (v : Assignment) (p : Prop) :
    a.up.den M (extend p v) = a.den M v := den_rename M a _ _

def lift (s : Nat → Sentence) := extend (.var 0) (fun i => (s i).up)
def bind : (Nat → Sentence) → Sentence → Sentence
  | s, .var i => s i
  | s, .imp a b => .imp (bind s a) (bind s b)
  | s, .conj a b => .conj (bind s a) (bind s b)
  | s, .disj a b => .disj (bind s a) (bind s b)
  | s, .types b => .types (bind (fun i => (s i).upTypes) b)
  | s, .existsType b => .existsType (bind (fun i => (s i).upTypes) b)
  | s, .all b => .all (bind (lift s) b)
  | s, .ex b => .ex (bind (lift s) b)
  | _, a => a

theorem den_bind (M : Model) (a : Sentence) (v : Assignment) (s : Nat → Sentence) :
    (a.bind s).den M v = a.den M (fun i => (s i).den M v) := by
  induction a generalizing M v s <;> simp [den,bind,den_upTypes, *]
  all_goals
    have h (p : Prop) : (fun i => (lift s i).den M (extend p v)) =
        extend p (fun i => (s i).den M v) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact den_up M (s i) v p
    simp [h]

def inst (body arg : Sentence) := body.bind (extend arg Sentence.var)
theorem den_inst (M : Model) (v : Assignment) (body arg : Sentence) :
    (body.inst arg).den M v = body.den M (extend (arg.den M v) v) := by
  unfold inst
  rw [den_bind]
  congr 1
  funext i; cases i <;> rfl
end Sentence

end ProofSTT.Portable

namespace ProofSTT.Math.Judgment
open Ty

def weakenHas {Γ} {c : Cmd} {A B : VTy}
    (p : D.{0} Γ (c.Has A)) (q : D.{0} Γ (A ⊑ B)) : D.{0} Γ (c.Has B) :=
  .cut q (.cut (.weakenContext p)
    (.unpack (P := fun v => c.Runs v ∧ A v) .here fun x =>
      .witness x (.pair (.left .here) (.mp (.inst .third x) (.right .here)))))

def composeSub {Γ} {A B C : VTy}
    (p : D.{0} Γ (A ⊑ B)) (q : D.{0} Γ (B ⊑ C)) : D.{0} Γ (A ⊑ C) :=
  .gen fun x => .intro (.mp (.inst (.weakenContext q) x) (.mp (.inst (.weakenContext p) x) .here))

def arrows {Γ} {A B C E : VTy}
    (dom : D.{0} Γ (C ⊑ A)) (cod : D.{0} Γ (B ⊑ E)) :
    D.{0} Γ ((A ⇛ B) ⊑ (C ⇛ E)) :=
  .gen fun _ => .intro (.pair (.left .here) (.gen fun x => .intro
    (.weakenHas (.mp (.inst (.right .second) x)
      (.mp (.inst (.weakenContext (.weakenContext dom)) x) .here))
      (.weakenContext (.weakenContext cod)))))

end ProofSTT.Math.Judgment
namespace ProofSTT.Portable
open Math Ty
inductive Deduction where
  | hyp (index : Nat)
  | absurd (p : Deduction)
  | intro (p : Deduction)
  | mp (premise : Sentence) (fn arg : Deduction)
  | pair (l r : Deduction)
  | left (other : Sentence) (p : Deduction)
  | right (other : Sentence) (p : Deduction)
  | inl (p : Deduction)
  | inr (p : Deduction)
  | split (a b : Sentence) (p l r : Deduction)
  | gen (p : Deduction)
  | spec (body arg : Sentence) (p : Deduction)
  | witness (arg : Sentence) (p : Deduction)
  | unpack (body : Sentence) (p continuation : Deduction)
  | generalize (p : Deduction)
  | specialize (body : Sentence) (arg : Code) (p : Deduction)
  | hide (arg : Code) (p : Deduction)
  | openType (body : Sentence) (p continuation : Deduction)
  | program (d : Deriv)
  | cast (src : Code) (programProof inclusionProof : Deduction)
  | arrows (dom cod : Deduction)
  | trans (mid : Code) (l r : Deduction)
  | inclusion (d : Sub)
  deriving Repr

namespace Deduction
open Sentence

def check : Deduction → List Sentence → Sentence → Bool
  | .hyp i, Γ, a => decide (Γ[i]? = some a)
  | .absurd p, Γ, _ => check p Γ .bot
  | .intro p, Γ, .imp a b => check p (a :: Γ) b
  | .mp a p q, Γ, b => check p Γ (.imp a b) && check q Γ a
  | .pair p q, Γ, .conj a b => check p Γ a && check q Γ b
  | .left b p, Γ, a => check p Γ (.conj a b)
  | .right a p, Γ, b => check p Γ (.conj a b)
  | .inl p, Γ, .disj a _ => check p Γ a
  | .inr p, Γ, .disj _ b => check p Γ b
  | .split a b p l r, Γ, c => check p Γ (.disj a b) && check l (a :: Γ) c && check r (b :: Γ) c
  | .gen p, Γ, .all b => check p (Γ.map up) b
  | .spec b a p, Γ, c => check p Γ (.all b) && decide (c = b.inst a)
  | .witness a p, Γ, .ex b => check p Γ (b.inst a)
  | .unpack b p k, Γ, c => check p Γ (.ex b) && check k (b :: Γ.map up) c.up
  | .generalize p, Γ, .types b => check p (Γ.map upTypes) b
  | .specialize b a p, Γ, c => check p Γ (.types b) && decide (c = b.instType a)
  | .hide a p, Γ, .existsType b => check p Γ (b.instType a)
  | .openType b p k, Γ, c => check p Γ (.existsType b) && check k (b :: Γ.map upTypes) c.upTypes
  | .program p, _, .has e a => p.check [] e a
  | .cast a p q, Γ, .has e b => check p Γ (.has e a) && check q Γ (.incl a b)
  | .arrows p q, Γ, .incl (.arr a b) (.arr c d) => check p Γ (.incl c a) && check q Γ (.incl b d)
  | .trans c p q, Γ, .incl a b => check p Γ (.incl a c) && check q Γ (.incl c b)
  | .inclusion p, _, .incl a b => p.check a b
  | _, _, _ => false

private theorem shifted (M : Model) (v : Assignment) (Γ : List Sentence) (p : Prop) :
    (Γ.map up).map (den M (extend p v)) = Γ.map (den M v) := by
  simp [List.map_map,Function.comp_def,den_up]

private theorem shiftedTypes (M : Model) (v : Assignment) (Γ : List Sentence) (A : VTy) :
    (Γ.map upTypes).map (den (extend A M) v) = Γ.map (den M v) := by
  simp [List.map_map,Function.comp_def,den_upTypes]

theorem reconstruct {M : Model} (v : Assignment) {d : Deduction} {Γ : List Sentence}
    {a : Sentence} (ok : d.check Γ a = true) :
    Nonempty (D.{0} (Γ.map (den M v)) (a.den M v)) := by
  induction d generalizing M Γ a v with
  | hyp i =>
    simp [check] at ok
    exact ⟨.hyp (List.mem_map_of_mem (List.mem_of_getElem? ok))⟩
  | absurd _ i => exact ⟨.absurd (Classical.choice (i _ ok))⟩
  | intro _ i =>
    cases a <;> try contradiction
    exact ⟨.intro (Classical.choice (i _ ok))⟩
  | mp _ _ _ i j =>
    simp [check] at ok
    exact ⟨.mp (Classical.choice (i _ ok.1)) (Classical.choice (j _ ok.2))⟩
  | pair _ _ i j =>
    cases a <;> simp [check] at ok
    exact ⟨.pair (Classical.choice (i _ ok.1)) (Classical.choice (j _ ok.2))⟩
  | left _ _ i => exact ⟨.left (Classical.choice (i _ ok))⟩
  | right _ _ i => exact ⟨.right (Classical.choice (i _ ok))⟩
  | inl _ i =>
    cases a <;> try contradiction
    exact ⟨.inl (Classical.choice (i _ ok))⟩
  | inr _ i =>
    cases a <;> try contradiction
    exact ⟨.inr (Classical.choice (i _ ok))⟩
  | split _ _ _ _ _ i j k =>
    simp [check] at ok
    exact ⟨.split (Classical.choice (i _ ok.1.1))
      (Classical.choice (j _ ok.1.2)) (Classical.choice (k _ ok.2))⟩
  | gen _ i =>
    cases a <;> try contradiction
    refine ⟨.gen fun p => Classical.choice ?_⟩
    have h := i (M := M) (extend p v) ok
    rwa [shifted] at h
  | spec b arg _ i =>
    simp [check] at ok
    rw [ok.2,den_inst]
    exact ⟨.inst (P := fun p => b.den M (extend p v)) (Classical.choice (i _ ok.1)) _⟩
  | witness arg _ i =>
    cases a <;> try contradiction
    have h := i (M := M) v ok
    rw [den_inst] at h
    exact ⟨.witness (arg.den M v) (Classical.choice h)⟩
  | unpack b _ _ i j =>
    simp [check] at ok
    refine ⟨.unpack (P := fun p => b.den M (extend p v)) (Classical.choice (i _ ok.1))
      fun p => Classical.choice ?_⟩
    have h := j (M := M) (extend p v) ok.2
    rwa [List.map_cons,shifted,den_up] at h
  | generalize _ i =>
    cases a <;> try contradiction
    refine ⟨.gen fun A => Classical.choice ?_⟩
    have h := i (M := extend A M) v ok
    rwa [shiftedTypes] at h
  | specialize b arg _ i =>
    simp [check] at ok
    rw [ok.2,den_instType]
    exact ⟨.inst (P := fun A => b.den (extend A M) v) (Classical.choice (i _ ok.1)) _⟩
  | hide arg _ i =>
    cases a <;> try contradiction
    have h := i (M := M) v ok
    rw [den_instType] at h
    exact ⟨.witness (arg.den M) (Classical.choice h)⟩
  | openType b _ _ i j =>
    simp [check] at ok
    refine ⟨.unpack (P := fun A => b.den (extend A M) v) (Classical.choice (i _ ok.1))
      fun A => Classical.choice ?_⟩
    have h := j (M := extend A M) v ok.2
    rwa [List.map_cons,shiftedTypes,den_upTypes] at h
  | program d =>
    cases a <;> try contradiction
    exact ⟨.program d M ok⟩
  | cast src _ _ i j =>
    cases a <;> simp [check] at ok
    exact ⟨.weakenHas (Classical.choice (i _ ok.1)) (Classical.choice (j _ ok.2))⟩
  | arrows _ _ i j =>
    cases a <;> try contradiction
    rename_i a b
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    exact ⟨.arrows (Classical.choice (i _ ok.1)) (Classical.choice (j _ ok.2))⟩
  | trans mid _ _ i j =>
    cases a <;> simp [check] at ok
    exact ⟨.composeSub (Classical.choice (i _ ok.1)) (Classical.choice (j _ ok.2))⟩
  | inclusion d =>
    cases a <;> try contradiction
    exact ⟨.inclusion d M ok⟩

theorem sound {d : Deduction} {a : Sentence} (ok : d.check [] a = true)
    (M : Model) (v : Assignment) : a.den M v :=
  (Classical.choice (reconstruct (M := M) v ok)).check
end Deduction

def composeClaim : Sentence :=
  .all (.all (.all (.imp (.imp (.var 2) (.var 1)) (.imp (.imp (.var 1) (.var 0))
    (.imp (.var 2) (.var 0))))))

def composeProof : Deduction :=
  .gen (.gen (.gen (.intro (.intro (.intro (.mp (.var 1) (.hyp 1)
    (.mp (.var 2) (.hyp 2) (.hyp 0))))))))

theorem composeChecked : composeProof.check [] composeClaim = true := by decide
theorem compose : ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R :=
  Deduction.sound composeChecked (fun _ => Ty.any) (fun _ => False)

/-- Mix local assumptions, type and proposition binders, polymorphism and
program typing. For every A below B and P, (id : A → B implies P) implies P. -/
def mixedClaim : Sentence :=
  .types (.types (.imp (.incl (.param 1) (.param 0)) (.all
    (.imp (.imp (.has Programs.identity (.arr (.param 1) (.param 0))) (.var 0)) (.var 0)))))

def mixedProof : Deduction :=
  .generalize (.generalize (.intro (.gen (.intro
    (.mp (.has Programs.identity (.arr (.param 1) (.param 0))) (.hyp 0)
      (.cast endo (.program polyId)
        (.trans (.arr (.param 1) (.param 1))
          (.inclusion (.allL (.param 1) .refl))
          (.arrows (.inclusion .refl) (.hyp 1)))))))))

theorem mixedChecked : mixedProof.check [] mixedClaim = true := by decide
theorem mixed (A B : VTy) (h : A ⊑ B) (P : Prop) :
    ((Cmd.eval [] Programs.identity).Has (A ⇛ B) → P) → P :=
  Deduction.sound mixedChecked (fun _ => Ty.any) (fun _ => False) A B h P
end ProofSTT.Portable
