import ProofSTT.Foundation.Universe.Check.Common

/-!
Conclusions and premises remain inclusions of expanded syntax. A rule
can only replace the precise conclusion specified by its schema.
-/
namespace ProofSTT.Foundation.Universe

open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x a : Term}

theorem holds_typed : holds ρ (typed x a) ↔ ∃ v, eval ρ x = one v ∧ eval ρ a v := by
  rw [typed,holds_both,holds_single,holds_inc]
  constructor
  · rintro ⟨⟨v,e⟩,h⟩; rw [e,one_le] at h; exact ⟨v,e,h⟩
  · rintro ⟨v,e,h⟩; rw [e,one_le]; exact ⟨⟨v,rfl⟩,h⟩

namespace Check

theorem solved_four (g h j k : Goal) :
    Solved.{u} (some [g,h,j,k]) ↔ Valid.{u} g ∧ Valid.{u} h ∧ Valid.{u} j ∧ Valid.{u} k :=
  by simp [Solved]

theorem solved_five (g h j k l : Goal) :
    Solved.{u} (some [g,h,j,k,l]) ↔
      Valid.{u} g ∧ Valid.{u} h ∧ Valid.{u} j ∧ Valid.{u} k ∧ Valid.{u} l :=
  by simp [Solved]

theorem solved_cons {g : Goal} {gs : List Goal} :
    Solved.{u} (some (g :: gs)) ↔ Valid.{u} g ∧ Solved.{u} (some gs) := by
  simp [Solved]

def underValue (n : Nat) (Γ : Context) (a p : Term) :=
  fact (n+1) (extend Γ a) p

def claim (g : Goal) (title : Term) (ps : List Goal) : Option (List Goal) :=
  if g.lhs = truth ∧ g.rhs = title then some ps else none

theorem claim_sound {g : Goal} {p ps} (h : Solved.{u} (claim g p ps))
    (rule : ∀ ρ : Env.{u}, Satisfies ρ g.ctx → Solved.{u} (some ps) → holds ρ p) :
    Valid.{u} g := by
  unfold claim at h
  split at h <;> try contradiction
  obtain ⟨l,r⟩ := ‹g.lhs = _ ∧ g.rhs = _›
  intro σ e; rw [l,r]; exact prove (rule _ e h)

theorem under_typed {n Γ b t} (k : Satisfies ρ Γ)
    (h : Valid.{u} (underValue n Γ a (typed t b))) :
    W.Total (eval ρ a) (family ρ b) (family ρ t) :=
  fun _ m => holds_typed.mp (Valid.input h k m)

theorem under_named {n Γ b d} (k : Satisfies ρ Γ)
    (h : Valid.{u} (underValue n Γ a (named d.up b))) :
    ∀ x, eval ρ a x → InU (eval ρ d) (family ρ b x) := by
  intro x m
  have t := (holds_named ..).mp (Valid.input h k m)
  rwa [eval_up] at t

end Check
end ProofSTT.Foundation.Universe
