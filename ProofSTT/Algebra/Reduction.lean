import ProofSTT.Algebra.Recursive

/-! Computational rules have a one-way specification. Resource exhaustion
never proves a negative fact, in particular it cannot prove divergence. -/
namespace ProofSTT.Algebra.T
open Ty

def uniform : T → Bool
  | .bot | .arr _ .bot => true
  | .neg a | .all a => uniform a
  | .join a b | .meet a b => uniform a && uniform b
  | _ => false

theorem uniform_sound (R : Behavior) {t : T} (h : t.uniform) (ρ : Model) (x y : Val) :
    t.interp R ρ x → t.interp R ρ y := by
  induction t generalizing ρ x y with
  | bot => exact id
  | join a b i j =>
    simp [uniform] at h
    exact Or.imp (i h.1 _ _ _) (j h.2 _ _ _)
  | meet a b i j =>
    simp [uniform] at h
    exact fun m => ⟨i h.1 _ _ _ m.1,j h.2 _ _ _ m.2⟩
  | neg a i => exact fun m n => m (i h _ _ _ n)
  | all b i => exact fun m X => i h _ _ _ (m X)
  | arr a b =>
    cases b <;> try contradiction
    intro m z a
    obtain ⟨_,_,e⟩ := m z a
    exact False.elim e
  | _ => contradiction

def ground : T → Option Val
  | .nil => some .nil
  | .atom a => some (.atom a)
  | .lam b => some (.closure b [])
  | .prod a b => return .cons (← ground a) (← ground b)
  | _ => none

theorem ground_sound (R : Behavior) {t : T} {x : Val} (h : t.ground = some x) (ρ : Model) :
    t.interp R ρ = one x := by
  induction t generalizing x <;> simp [ground,Option.bind_eq_some_iff] at h
  all_goals try (subst x; rfl)
  rename_i a b i j
  obtain ⟨_,l,_,r,rfl⟩ := h
  change pair (a.interp R ρ) (b.interp R ρ) = _
  rw [i l,j r,pair_one]

def matchesVal : T → Val → Bool
  | .nil, .nil => true
  | .atom a, .atom b => decide (a = b)
  | .lam a, .closure b [] => decide (a = b)
  | .prod a b, .cons x y => matchesVal a x && matchesVal b y
  | _, _ => false

theorem matches_sound (R : Behavior) {t : T} {x : Val} (h : t.matchesVal x) (ρ : Model) :
    t.interp R ρ x := by
  induction t generalizing x with
  | nil => cases x <;> try contradiction
           rfl
  | atom a =>
    cases x <;> try contradiction
    simp [matchesVal] at h
    subst a; rfl
  | lam e =>
    cases x <;> try contradiction
    rename_i f env
    cases env <;> try contradiction
    simp [matchesVal] at h
    subst e; rfl
  | prod a b i j =>
    cases x <;> try contradiction
    simp [matchesVal] at h
    exact ⟨i h.1,j h.2⟩
  | _ => cases x <;> contradiction

def computes (fuel : Nat) (f a b : T) : Bool :=
  match f.ground, a.ground with
  | some g, some x =>
    match Cmd.run fuel (.call g x) with
    | some y => b.matchesVal y
    | none => false
  | _, _ => false

theorem computes_sound (R : Behavior) {n : Nat} {f a b : T} (h : computes n f a b) (ρ : Model) :
    f.interp R ρ ⊑ (arr a b).interp R ρ := by
  unfold computes at h
  split at h <;> try contradiction
  rename_i g x hf ha
  split at h <;> try contradiction
  rename_i y r
  change f.interp R ρ ⊑ R.arrow (a.interp R ρ) (b.interp R ρ)
  rw [ground_sound R hf,ground_sound R ha,one_sub]
  rintro _ rfl
  exact ⟨y,R.includes ⟨n,r⟩,matches_sound R h ρ⟩

/-- A small conversion relation. It is intentionally weaker than type
equivalence, which is expressed as two inclusion goals. -/
def notNF : T → T
  | .neg a => a
  | a => .neg a

def joinNF (a b : T) : T :=
  if a = bot then b else if b = bot ∨ a = b then a else join a b

def meetNF (a b : T) : T :=
  if a = top then b else if b = top ∨ a = b then a
  else if a = bot ∨ b = bot then bot else meet a b

def nf : T → T
  | .neg a => notNF (nf a)
  | .join a b => joinNF (nf a) (nf b)
  | .meet a b => meetNF (nf a) (nf b)
  | .prod a b => .prod (nf a) (nf b)
  | .arr a b => .arr (nf a) (nf b)
  | .all b => .all (nf b)
  | t => t

theorem notNF_den (R : Behavior) (ρ : Model) (a : T) : a.notNF.interp R ρ = ∼ₜ (a.interp R ρ) := by
  cases a <;> try rfl
  funext v
  exact propext ⟨fun h k => k h,Classical.byContradiction⟩

theorem joinNF_den (R : Behavior) (ρ : Model) (a b : T) :
    (joinNF a b).interp R ρ = a.interp R ρ ⋓ b.interp R ρ := by
  unfold joinNF
  split
  · subst a; funext v; simp [Ty.join,interp_bot,empty]
  · split
    · rename_i h
      rcases h with rfl | rfl <;> funext v <;> simp [Ty.join,interp_bot,empty]
    · rfl

theorem meetNF_den (R : Behavior) (ρ : Model) (a b : T) :
    (meetNF a b).interp R ρ = a.interp R ρ ⋒ b.interp R ρ := by
  unfold meetNF
  split
  · subst a; funext v; simp [Ty.meet,interp_top,any]
  · split
    · rename_i h
      rcases h with rfl | rfl <;> funext v <;> simp [Ty.meet,interp_top,any]
    · split
      · rename_i h
        rcases h with rfl | rfl <;> funext v <;> simp [Ty.meet,interp_bot,empty]
      · rfl

theorem nf_den (R : Behavior) (t : T) (ρ : Model) : t.nf.interp R ρ = t.interp R ρ := by
  induction t generalizing ρ with
  | neg a i => rw [nf,notNF_den,i]; rfl
  | meet a b i j => rw [nf,meetNF_den,i,j]; rfl
  | join a b i j => rw [nf,joinNF_den,i,j]; rfl
  | all b i =>
    funext x
    simp only [nf,interp_all,i]
  | prod a b i j =>
    change pair (a.nf.interp R ρ) (b.nf.interp R ρ) = _
    rw [i,j]
    rfl
  | arr a b i j =>
    change R.arrow (a.nf.interp R ρ) (b.nf.interp R ρ) = _
    rw [i,j]
    rfl
  | _ => rfl

end ProofSTT.Algebra.T

namespace ProofSTT.Algebra.T

/-- A structural disjointness test for the disjoint value constructors.
No conclusion is drawn from a failed comparison of function *contracts*. -/
def apart : T → T → Bool
  | .bot, _ | _, .bot => true
  | .atom x, .atom y => x != y
  | .lam x, .lam y => x != y
  | .prod a b, .prod c d => apart a c || apart b d
  | .nil, .atom _ | .nil, .lam _ | .nil, .prod _ _
  | .atom _, .nil | .atom _, .lam _ | .atom _, .prod _ _
  | .lam _, .nil | .lam _, .atom _ | .lam _, .prod _ _
  | .prod _ _, .nil | .prod _ _, .atom _ | .prod _ _, .lam _ => true
  | _, _ => false

theorem apart_sound (R : Behavior) (ρ : Model) {a b : T} (h : apart a b) :
    ∀ x, a.interp R ρ x → b.interp R ρ x → False := by
  induction a generalizing b with
  | prod a c i j =>
    cases b <;> try contradiction
    all_goals intro x h₁ h₂; cases x <;> try contradiction
    all_goals try cases h₂
    simp only [apart,Bool.or_eq_true] at h
    exact h.elim (fun p => i p _ h₁.1 (by assumption)) (fun p => j p _ h₁.2 (by assumption))
  | _ =>
    cases b <;> try contradiction
    all_goals intro x h₁ h₂
    all_goals try contradiction
    all_goals cases h₁
    all_goals try contradiction
    all_goals cases h₂
    all_goals simp [apart] at h

end ProofSTT.Algebra.T
