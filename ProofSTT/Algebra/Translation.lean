import ProofSTT.Algebra.Terms
import ProofSTT.Algebra.Kernel

/-!
A source language with separate value and type binders, given a direct
semantics before translation. Families, equality, membership, propositions,
dependent products and sums all disappear during elaboration.
-/
namespace ProofSTT.Algebra.Source
open Ty

inductive F where
  | empty
  | param (i : Nat)
  | singleton (t : Term)
  | union (a b : F)
  | inter (a b : F)
  | compl (a : F)
  | product (a b : F)
  | arrow (a b : F)
  | pi (a body : F)
  | sigma (a body : F)
  | atIndex (relation : F) (index : Term)
  | sub (a b : F)
  | belongs (t : Term) (a : F)
  | equal (s t : Term)
  | implies (p q : F)
  | forallVal (a body : F)
  | existsVal (a body : F)
  | forallType (body : F)
  | existsType (body : F)
  | least (body : F)
  deriving Repr, DecidableEq

namespace F
def den (τ : Model) (σ : Env) : F → SetV
  | .empty => Ty.empty
  | .param i => τ i
  | .singleton t => t.results σ
  | .union a b => den τ σ a ⋓ den τ σ b
  | .inter a b => den τ σ a ⋒ den τ σ b
  | .compl a => ∼ₜ (den τ σ a)
  | .product a b => pair (den τ σ a) (den τ σ b)
  | .arrow a b => contract (den τ σ a) (den τ σ b)
  | .pi a b => fun f => ∀ x, den τ σ a x → (Cmd.call f x).Has (den τ (x::σ) b)
  | .sigma a b => fun v => ∃ x y, v = .cons x y ∧ den τ σ a x ∧ den τ (x::σ) b y
  | .atIndex r t => fun v => ∃ x, t.results σ x ∧ den τ σ r (.cons x v)
  | .sub a b => fun _ => den τ σ a ⊑ den τ σ b
  | .belongs t a => fun _ => ∃ x, t.results σ x ∧ den τ σ a x
  | .equal s t => fun _ => ∃ x, s.results σ x ∧ t.results σ x
  | .implies p q => fun v => den τ σ p v → den τ σ q v
  | .forallVal a b => fun v => ∀ x, den τ σ a x → den τ (x::σ) b v
  | .existsVal a b => fun v => ∃ x, den τ σ a x ∧ den τ (x::σ) b v
  | .forallType b => fun v => ∀ A : SetV, den (push A τ) σ b v
  | .existsType b => fun v => ∃ A : SetV, den (push A τ) σ b v
  | .least b => fun v => ∀ A : SetV, den (push A τ) σ b ⊑ A → A v

def next (r : Nat → Nat) (i : Nat) := (r i).succ
def bindVal (ts : List T) : List T := .var 0 :: ts.map T.up

def member (t a : T) : T := T.someVal t (T.inc (.var 0) a.up)

def compile (r : Nat → Nat) (ts : List T) : F → T
  | .empty => .bot
  | .param i => .var (r i)
  | .singleton t => t.compile ts
  | .union a b => .join (compile r ts a) (compile r ts b)
  | .inter a b => .meet (compile r ts a) (compile r ts b)
  | .compl a => .neg (compile r ts a)
  | .product a b => .prod (compile r ts a) (compile r ts b)
  | .arrow a b => .arr (compile r ts a) (compile r ts b)
  | .pi a b => T.pi (compile r ts a) (compile (next r) (bindVal ts) b)
  | .sigma a b => T.sigma (compile r ts a) (compile (next r) (bindVal ts) b)
  | .atIndex a t =>
    T.someVal (t.compile ts) (T.fiber (compile r ts a).up (.var 0))
  | .sub a b => T.inc (compile r ts a) (compile r ts b)
  | .belongs t a => member (t.compile ts) (compile r ts a)
  | .equal s t => member (s.compile ts) (t.compile ts)
  | .implies a b => T.imp (compile r ts a) (compile r ts b)
  | .forallVal a b => T.every (compile r ts a) (compile (next r) (bindVal ts) b)
  | .existsVal a b => T.someVal (compile r ts a) (compile (next r) (bindVal ts) b)
  | .forallType b => .all (compile (T.liftRen r) (ts.map T.up) b)
  | .existsType b => T.ex (compile (T.liftRen r) (ts.map T.up) b)
  | .least b => T.mu (compile (T.liftRen r) (ts.map T.up) b)

theorem member_iff (ρ : Model) (a b : T) (v : Val) :
    (member a b).den ρ v ↔ ∃ x, a.den ρ x ∧ b.den ρ x := by
  simp only [member,T.den_someVal,T.den_inc,T.den_var,push,T.den_up,T.one_sub]

/-- Equivalence, even for open types, free term variables and partial programs. -/
theorem correct (a : F) (r : Nat → Nat) {ρ : Model} {ts : List T} {σ : Env}
    (n : T.Names ρ ts σ) : (a.compile r ts).den ρ = a.den (ρ ∘ r) σ := by
  induction a generalizing r ρ ts σ with
  | empty | param => rfl
  | singleton t => exact t.correct n
  | union a b i j | inter a b i j | product a b i j | arrow a b i j =>
    have u := i r n
    have w := j r n
    simp only [compile,T.den,T.eval] at u w ⊢
    rw [u,w]; rfl
  | compl a i =>
    change (∼ₜ ((a.compile r ts).den ρ)) = _
    rw [i r n]; rfl
  | sub a b i j =>
    funext v
    rw [compile]
    exact propext ((T.den_inc ..).trans (by rw [i r n,j r n]; rfl))
  | implies a b i j =>
    funext v
    simp only [compile,T.den_imp,i r n,j r n,den]
  | belongs t a i =>
    funext v
    simp only [compile,member_iff,t.correct n,i r n,den]
  | equal s t =>
    funext v
    simp only [compile,member_iff,s.correct n,t.correct n,den]
  | atIndex a t i =>
    funext v
    have k (x : Val) :
        (T.fiber (a.compile r ts).up (.var 0)).den (push (one x) ρ) v ↔
        a.den (ρ ∘ r) σ (.cons x v) := by
      rw [T.den_fiber _ _ _ _ (x := x) rfl, T.den_up,i r n]
    simp only [compile,T.den_someVal,t.correct n,k,den]
  | pi a b i j | sigma a b i j | forallVal a b i j | existsVal a b i j =>
    have k (x : Val) : (b.compile (next r) (bindVal ts)).den (push (one x) ρ) =
        b.den (ρ ∘ r) (x::σ) := j _ (n.extend x)
    funext v
    first
      | simp only [compile,T.den_pi,i r n,k,den] <;> rfl
      | simp only [compile,T.den_sigma,i r n,k,den] <;> rfl
      | simp only [compile,T.den_every,i r n,k,den] <;> rfl
      | simp only [compile,T.den_someVal,i r n,k,den] <;> rfl
  | forallType b i | existsType b i | least b i =>
    have k (A : SetV) : (b.compile (T.liftRen r) (ts.map T.up)).den (push A ρ) =
        b.den (push A (ρ ∘ r)) σ := by
      rw [i _ (n.lift _)]
      have e : push A ρ ∘ T.liftRen r = push A (ρ ∘ r) := by
        funext j
        cases j <;> rfl
      rw [e]
    funext v
    first
      | simp only [compile,T.den_all,k,den] <;> rfl
      | simp only [compile,T.den_ex,k,den] <;> rfl
      | simp only [compile,T.den_mu,k,den] <;> rfl

end F

/-- Each declaration may depend on all earlier values. The newest declaration
is at the head, as in the program environment. -/
def Satisfies (τ : Model) : List F → Env → Prop
  | [], [] => True
  | a::Γ, x::σ => Satisfies τ Γ σ ∧ a.den τ σ x
  | _, _ => False

def close : List F → F → F
  | [], a => a
  | b::Γ, a => close Γ (.forallVal b a)

theorem close_iff (τ : Model) (Γ : List F) (p : F) (v : Val) :
    (close Γ p).den τ [] v ↔ ∀ σ, Satisfies τ Γ σ → p.den τ σ v := by
  induction Γ generalizing p with
  | nil =>
    exact ⟨by rintro h (_|_) _ <;> first | exact h | contradiction,
      fun h => h [] trivial⟩
  | cons a Γ i =>
    rw [close,i]
    constructor
    · intro h σ e
      cases σ with
      | nil => contradiction
      | cons x σ => exact h σ e.1 x e.2
    · exact fun h σ e x hx => h (x::σ) ⟨e,hx⟩

def elaborate (Γ : List F) (p : F) : T := (close Γ p).compile id []

def HasType (Γ : List F) (t : Term) (a : F) : Prop :=
  ∀ τ σ, Satisfies τ Γ σ → ∃ x, t.results σ x ∧ a.den τ σ x

theorem elaborate_iff (Γ : List F) (p : F) (τ : Model) (v : Val) :
    (elaborate Γ p).den τ v ↔ ∀ σ, Satisfies τ Γ σ → p.den τ σ v := by
  rw [elaborate,F.correct _ _ (ρ := τ) .nil]
  exact close_iff ..

theorem typing_iff (Γ : List F) (t : Term) (a : F) :
    HasType Γ t a ↔ ∀ τ, T.top.den τ ⊑ (elaborate Γ (.belongs t a)).den τ := by
  constructor
  · intro h τ v _
    exact (elaborate_iff ..).mpr (h τ)
  · intro h τ
    exact (elaborate_iff ..).mp (h τ .nil (fun k => k))

def request (Γ : List F) (t : Term) (a : F) (rs : List Rule) : Certificate :=
  ⟨T.top,elaborate Γ (.belongs t a),rs⟩

theorem request_sound {Γ : List F} {t : Term} {a : F} {rs : List Rule}
    (h : (request Γ t a rs).check) : HasType Γ t a :=
  (typing_iff ..).mpr (Certificate.sound h)

end ProofSTT.Algebra.Source
