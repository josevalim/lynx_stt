import ProofSTT.Foundation.Logic

/-! A goal is a sequent of inclusions. `truth ⊆ p` means the singleton
witness belongs to p. A premise of this form is itself a proof obligation. -/
namespace ProofSTT.Foundation
open Ty T

abbrev Context := List (T × T)
def liftCtx (Γ : Context) : Context := Γ.map fun (a,b) => (a.up,b.up)
def extend (Γ : Context) (a : T) : Context :=
  (truth,single (.var 0)) :: (.var 0,a.up) :: liftCtx Γ

structure Goal where
  ctx : Context
  lhs : T
  rhs : T
  deriving Repr

def Satisfies (op : Arrow) (ρ : Model) (Γ : Context) :=
  ∀ c ∈ Γ, eval op ρ c.1 ⊑ eval op ρ c.2

def Goal.Valid (g : Goal) (op : Arrow := ordinary) :=
  ∀ ρ, Satisfies op ρ g.ctx → eval op ρ g.lhs ⊑ eval op ρ g.rhs

def Solved (op : Arrow) : Option (List Goal) → Prop
  | none => False
  | some gs => ∀ g ∈ gs, g.Valid op

theorem solved_one (op : Arrow) (g : Goal) : Solved op (some [g]) ↔ g.Valid op := by
  simp [Solved]

theorem solved_two (op : Arrow) (g h : Goal) :
    Solved op (some [g,h]) ↔ g.Valid op ∧ h.Valid op := by simp [Solved]

theorem solved_three (op : Arrow) (g h k : Goal) :
    Solved op (some [g,h,k]) ↔ g.Valid op ∧ h.Valid op ∧ k.Valid op := by simp [Solved]

variable {Γ : Context} {op : Arrow} {ρ : Model} {a b x : T}

theorem Satisfies.cons (h : Satisfies op ρ Γ) (k : eval op ρ a ⊑ eval op ρ b) :
    Satisfies op ρ ((a,b)::Γ) := by
  intro c m
  rcases List.mem_cons.mp m with rfl|e
  · exact k
  · exact h c e

theorem Satisfies.lift (h : Satisfies op ρ Γ) (X : VTy) :
    Satisfies op (push X ρ) (liftCtx Γ) := by
  intro c m
  obtain ⟨⟨u,v⟩,k,rfl⟩ := List.mem_map.mp m
  simp only [eval_up]; exact h (u,v) k

theorem Satisfies.extend (h : Satisfies op ρ Γ) {v : Val} (k : eval op ρ a v) :
    Satisfies op (push (one v) ρ) (Foundation.extend Γ a) := by
  apply Satisfies.cons
  · apply (h.lift _).cons
    rw [eval_up]; exact (one_sub ..).mpr k
  · exact (one_sub ..).mpr ((holds_single ..).mpr ⟨v,rfl⟩)

theorem Goal.fact (h : Goal.Valid ⟨Γ,truth,a⟩ op) (k : Satisfies op ρ Γ) :
    holds op ρ a := h ρ k .nil rfl

theorem Goal.witness (s : Goal.Valid ⟨Γ,truth,single x⟩ op)
    (u : Goal.Valid ⟨Γ,x,a⟩ op) (k : Satisfies op ρ Γ) :
    ∃ v, eval op ρ x = one v ∧ eval op ρ a v := by
  obtain ⟨v,h⟩ := (holds_single ..).mp (Goal.fact s k)
  exact ⟨v,h,u ρ k v (by change eval op ρ x v; rw [h]; rfl)⟩

end ProofSTT.Foundation
