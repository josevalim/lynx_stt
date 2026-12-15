import ProofSTT.Foundation.Hierarchy.Lifting

/-! Explicit mixed-level proof obligations. Context entries themselves
are subtyping judgments, each with its own rank. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

structure Claim where
  level : Nat
  lhs : Term
  rhs : Term
  deriving Repr, DecidableEq

def Claim.up (c : Claim) : Claim := ⟨c.level,c.lhs.up,c.rhs.up⟩
def Claim.sorted (Γ : Scope) (c : Claim) := c.lhs.valid Γ c.level && c.rhs.valid Γ c.level
def Claim.Valid (ρ : Assignment) (c : Claim) := eval ρ c.level c.lhs ⊑ eval ρ c.level c.rhs

abbrev Context := List Claim
def liftCtx (Δ : Context) := Δ.map Claim.up
def extend (Δ : Context) (i : Nat) (a : Term) : Context :=
  ⟨0,truth,single i (.var 0)⟩ :: ⟨i,.var 0,a.up⟩ :: liftCtx Δ

structure Goal where
  scope : Scope
  ctx : Context
  level : Nat
  lhs : Term
  rhs : Term
  deriving Repr

def Goal.sorted (g : Goal) : Bool :=
  g.lhs.valid g.scope g.level && g.rhs.valid g.scope g.level && g.ctx.all (Claim.sorted g.scope)

def Satisfies (ρ : Assignment) (Δ : Context) := ∀ c ∈ Δ, Claim.Valid ρ c

def Goal.Valid (g : Goal) :=
  ∀ ρ, Satisfies ρ g.ctx → eval ρ g.level g.lhs ⊑ eval ρ g.level g.rhs

def Ready (gs : List Goal) := ∀ g ∈ gs, g.Valid
def Solved : Option (List Goal) → Prop
  | none => False
  | some gs => Ready gs

theorem solved_one (g : Goal) : Solved (some [g]) ↔ g.Valid := by simp [Solved,Ready]
theorem solved_two (g h : Goal) : Solved (some [g,h]) ↔ g.Valid ∧ h.Valid := by
  simp [Solved,Ready]
theorem solved_three (g h k : Goal) :
    Solved (some [g,h,k]) ↔ g.Valid ∧ h.Valid ∧ k.Valid := by simp [Solved,Ready]

variable {Γ : Scope} {Δ : Context} {ρ : Assignment} {a b x : Term} {i : Nat}
theorem Satisfies.cons (h : Satisfies ρ Δ) (k : eval ρ i a ⊑ eval ρ i b) :
    Satisfies ρ (⟨i,a,b⟩::Δ) := by
  intro c m
  rcases List.mem_cons.mp m with rfl|e
  · exact k
  · exact h c e

theorem Satisfies.lift (h : Satisfies ρ Δ) (X : SetAt i) : Satisfies (add X ρ) (liftCtx Δ) := by
  intro c m
  obtain ⟨⟨j,u,v⟩,k,rfl⟩ := List.mem_map.mp m
  simp only [Claim.Valid,Claim.up,eval_up]
  exact h ⟨j,u,v⟩ k

theorem Satisfies.extend (h : Satisfies ρ Δ) {v : Domain i} (k : eval ρ i a v) :
    Satisfies (add (one v) ρ) (Hierarchy.extend Δ i a) := by
  apply Satisfies.cons
  · apply (h.lift _).cons
    rw [eval_var,add_here,eval_up,one_le]; exact k
  · rw [eval_truth,one_le]
    exact (holds_single ..).mpr ⟨v,by simp⟩

theorem Goal.fact (h : Goal.Valid ⟨Γ,Δ,0,truth,a⟩) (k : Satisfies ρ Δ) :
    holds ρ a := h ρ k Val.nil rfl

theorem Goal.witness (s : Goal.Valid ⟨Γ,Δ,0,truth,single i x⟩)
    (u : Goal.Valid ⟨Γ,Δ,i,x,a⟩) (k : Satisfies ρ Δ) :
    ∃ v, eval ρ i x = one v ∧ eval ρ i a v := by
  obtain ⟨v,h⟩ := (holds_single ..).mp (Goal.fact s k)
  exact ⟨v,h,u ρ k v (by change eval ρ i x v; rw [h]; rfl)⟩

end ProofSTT.Foundation.Hierarchy
