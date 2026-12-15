import ProofSTT.Foundation.Omega.Computation

/-! A goal is a sequent of inclusions. `truth ⊆ p` means the singleton
witness belongs to p. A premise of this form is itself a proof obligation. -/
namespace ProofSTT.Foundation.Omega.Check
open Ty Term

abbrev Context := List (Term × Term)
def liftCtx (Γ : Context) : Context := Γ.map fun (a,b) => (a.up,b.up)
def extend (Γ : Context) (a : Term) : Context :=
  (truth,single (.var 0)) :: (.var 0,a.up) :: liftCtx Γ

structure Goal where
  depth : Nat
  ctx : Context
  lhs : Term
  rhs : Term
  deriving Repr

def Goal.valid (g : Goal) : Bool :=
  g.lhs.valid g.depth && g.rhs.valid g.depth &&
  g.ctx.all (fun c => c.1.valid g.depth && c.2.valid g.depth)

def Satisfies (ρ : Env) (Γ : Context) :=
  ∀ c ∈ Γ, eval ρ c.1 ⊑ eval ρ c.2

def Goal.Valid (g : Goal) :=
  ∀ ρ, Satisfies ρ g.ctx → eval ρ g.lhs ⊑ eval ρ g.rhs

def Solved : Option (List Goal) → Prop
  | none => False
  | some gs => ∀ g ∈ gs, g.Valid

theorem solved_one (g : Goal) : Solved (some [g]) ↔ g.Valid := by
  simp [Solved]

theorem solved_two (g h : Goal) :
    Solved (some [g,h]) ↔ g.Valid ∧ h.Valid := by simp [Solved]

theorem solved_three (g h k : Goal) :
    Solved (some [g,h,k]) ↔ g.Valid ∧ h.Valid ∧ k.Valid := by simp [Solved]

variable {n : Nat} {Γ : Context} {ρ : Env} {a b x : Term}

theorem Satisfies.cons (h : Satisfies ρ Γ) (k : eval ρ a ⊑ eval ρ b) :
    Satisfies ρ ((a,b)::Γ) := by
  intro c m
  rcases List.mem_cons.mp m with rfl|e
  · exact k
  · exact h c e

theorem Satisfies.lift (h : Satisfies ρ Γ) (X : Subset) :
    Satisfies (push X ρ) (liftCtx Γ) := by
  intro c m
  obtain ⟨⟨u,v⟩,k,rfl⟩ := List.mem_map.mp m
  simp only [eval_up]; exact h (u,v) k

theorem Satisfies.extend (h : Satisfies ρ Γ) {v : Obj} (k : eval ρ a v) :
    Satisfies (push (one v) ρ) (Check.extend Γ a) := by
  apply Satisfies.cons
  · apply (h.lift _).cons
    rw [eval_up]; exact (Hierarchy.one_le ..).mpr k
  · exact (Hierarchy.one_le ..).mpr ((holds_single ..).mpr ⟨v,rfl⟩)

theorem Goal.fact (h : Goal.Valid ⟨n,Γ,truth,a⟩) (k : Satisfies ρ Γ) :
    holds ρ a := h ρ k (runtime .nil) rfl

theorem Goal.witness (s : Goal.Valid ⟨n,Γ,truth,single x⟩)
    (u : Goal.Valid ⟨n,Γ,x,a⟩) (k : Satisfies ρ Γ) :
    ∃ v, eval ρ x = one v ∧ eval ρ a v := by
  obtain ⟨v,h⟩ := (holds_single ..).mp (Goal.fact s k)
  exact ⟨v,h,u ρ k v (by change eval ρ x v; rw [h]; rfl)⟩

theorem prove (h : holds ρ a) : eval ρ truth ⊑ eval ρ a := (Hierarchy.one_le ..).mpr h

theorem Goal.input (h : Goal.Valid ⟨n+1,extend Γ a,truth,b⟩) (k : Satisfies ρ Γ)
    {x} (u : eval ρ a x) : holds (push (one x) ρ) b := Goal.fact h (k.extend u)

end ProofSTT.Foundation.Omega.Check
