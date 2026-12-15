import ProofSTT.Algebra.Dependent.Proof

/-!
Semantic preservation for the executable fragment. A successful replay
of the translated sequent gives a unique, terminating machine result at
every assignment to the source telescope.
-/
namespace ProofSTT.Algebra.Dependent
open Ty T

inductive Assignment : Scope → Model → Env → Prop where
  | root (ρ : Model) : Assignment .root ρ []
  | value {s ρ σ a x} : Assignment s ρ σ → a.den ρ x →
      Assignment (s.value a) (push (one x) ρ) (x::σ)
  | type {s ρ σ} (X : SetV) : Assignment s ρ σ → Assignment s.type (push X ρ) σ

variable {s : Scope} {ρ : Model} {σ : Env} {t : Term} {a : T}

theorem Assignment.names (h : Assignment s ρ σ) : Names runtime ρ s.env σ := by
  have lift {ρ σ ts} (k : Names runtime ρ ts σ) (X : SetV) :
      Names runtime (push X ρ) (ts.map T.up) σ := by
    induction k with
    | nil => exact .nil
    | cons h _ i => exact .cons ((interp_up ..).trans h) i
  induction h with
  | root => exact .nil
  | type _ _ i => rw [Scope.env_type]; exact lift i _
  | value _ _ i => rw [Scope.env_value]; exact .cons rfl (lift i _)

theorem Assignment.openAt (h : Assignment s ρ σ) {p : T} (x : Val)
    (u : ∀ τ, (s.close p).den τ x) : p.den ρ x := by
  induction h generalizing p with
  | root => exact u _
  | @type s τ _ X _ i => exact i (p := .all p) u X
  | @value s τ _ b v _ m i => exact (den_every ..).mp (i (p := every b p) u) v m

theorem Typing.exact_result (d : Typing s t a) (h : Assignment s ρ σ) :
    ∃ v, (s.name t).den ρ = one v ∧ (Cmd.eval σ t.erase).Runs v ∧ a.den ρ v := by
  have p := h.openAt (p := typed (s.name t) a) .nil ((s.discharge d.compile).export_valid .nil)
  obtain ⟨v,e,u⟩ := (typed_iff ..).mp p
  have k : (s.name t).den ρ v := by rw [show (s.name t).den ρ = one v from e]; rfl
  exact ⟨v,e,runs (t := t) h.names k,u⟩

theorem Typing.terminates (d : Typing s t a) (h : Assignment s ρ σ) :
    (Cmd.eval σ t.erase).Has (a.den ρ) := by
  obtain ⟨v,_,r,u⟩ := d.exact_result h
  exact ⟨v,r,u⟩

theorem Typing.preserves (d : Typing s t a) (h : Assignment s ρ σ)
    {v} (r : (Cmd.eval σ t.erase).Runs v) : a.den ρ v :=
  (d.terminates h).result r

theorem Typing.consistent (d : Typing .root t .bot) : False := by
  obtain ⟨_,_,u⟩ := d.terminates (.root (fun _ => empty))
  exact u

end ProofSTT.Algebra.Dependent
