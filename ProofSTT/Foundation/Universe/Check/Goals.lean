import ProofSTT.Foundation.Universe.W.Depth
import ProofSTT.Foundation.Omega.Order
import ProofSTT.Foundation.Omega.Binders
import ProofSTT.Foundation.Omega.Derived

/-!
The unranked syntax and structural proof instructions are shared
with the first limit. Soundness is proved again for this model.
-/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

def Satisfies (ρ : Env.{u}) (Γ : Context) :=
  ∀ c ∈ Γ, eval ρ c.1 ⊑ eval ρ c.2

def Valid (g : Goal) :=
  ∀ ρ : Env.{u}, Satisfies ρ g.ctx → eval ρ g.lhs ⊑ eval ρ g.rhs

def Solved : Option (List Goal) → Prop
  | none => False
  | some gs => ∀ g ∈ gs, Valid.{u} g

theorem solved_one (g : Goal) : Solved.{u} (some [g]) ↔ Valid.{u} g := by
  simp [Solved]

theorem solved_two (g h : Goal) :
    Solved.{u} (some [g,h]) ↔ Valid.{u} g ∧ Valid.{u} h := by simp [Solved]

theorem solved_three (g h k : Goal) :
    Solved.{u} (some [g,h,k]) ↔ Valid.{u} g ∧ Valid.{u} h ∧ Valid.{u} k := by simp [Solved]

variable {n : Nat} {Γ : Context} {ρ : Env.{u}} {a b x : Term}

theorem Satisfies.cons (h : Satisfies ρ Γ) (k : eval ρ a ⊑ eval ρ b) :
    Satisfies ρ ((a,b)::Γ) := by
  intro c m
  rcases List.mem_cons.mp m with rfl|e
  · exact k
  · exact h c e

theorem Satisfies.lift (h : Satisfies ρ Γ) (X : Subset.{u}) :
    Satisfies (push X ρ) (liftCtx Γ) := by
  intro c m
  obtain ⟨⟨u,v⟩,k,rfl⟩ := List.mem_map.mp m
  simp only [eval_up]; exact h (u,v) k

theorem Satisfies.extend (h : Satisfies ρ Γ) {v : Obj.{u}} (k : eval ρ a v) :
    Satisfies (push (one v) ρ) (Omega.Check.extend Γ a) := by
  apply Satisfies.cons
  · apply (h.lift _).cons
    rw [eval_up]; exact (one_le ..).mpr k
  · exact (one_le ..).mpr ((holds_single ..).mpr ⟨v,rfl⟩)

theorem Valid.fact (h : Valid.{u} ⟨n,Γ,truth,a⟩) (k : Satisfies ρ Γ) :
    holds ρ a := h ρ k (runtime .nil) rfl

theorem Valid.witness (s : Valid.{u} ⟨n,Γ,truth,single x⟩)
    (u : Valid.{u} ⟨n,Γ,x,a⟩) (k : Satisfies ρ Γ) :
    ∃ v, eval ρ x = one v ∧ eval ρ a v := by
  obtain ⟨v,h⟩ := (holds_single ..).mp (Valid.fact s k)
  exact ⟨v,h,u ρ k v (by change eval ρ x v; rw [h]; rfl)⟩

theorem prove (h : holds ρ a) : eval ρ truth ⊑ eval ρ a := (one_le ..).mpr h

theorem Valid.input (h : Valid.{u} ⟨n+1,extend Γ a,truth,b⟩) (k : Satisfies ρ Γ)
    {x} (u : eval ρ a x) : holds (push (one x) ρ) b := Valid.fact h (k.extend u)

def fact (n : Nat) (Γ : Context) (p : Term) : Goal := ⟨n,Γ,truth,p⟩

end ProofSTT.Foundation.Universe.Check
