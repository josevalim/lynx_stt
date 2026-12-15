import ProofSTT.Foundation.Hierarchy.Higher.Proof.Rules

/-!
Translate a list of typed, open hypotheses into a ranked context.
A value binder contributes two new claims and weakens all old ones.
An implication contributes one claim and leaves the variables alone.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Derivation

abbrev Hypotheses (Γ : List Kind) := List (Form Γ .prop)

def rise {Γ} (ps : Hypotheses Γ) (a : Kind) : Hypotheses (a::Γ) :=
  ps.map fun p => p.up

structure ContextMap {Γ : List Kind} (ps : Hypotheses Γ) (Δ : Context) where
  vars : Layout Γ Δ
  pos : Nat → Nat
  hit : ∀ {p} n, ps[n]? = some p → Δ[pos n]? = some ⟨0,truth,p.statement⟩

namespace ContextMap
variable {Γ : List Kind} {ps : Hypotheses Γ} {Δ : Context}

def empty : ContextMap (Γ := []) [] [] where
  vars := Layout.empty
  pos := id
  hit := by simp

def push (m : ContextMap ps Δ) (p : Form Γ .prop) :
    ContextMap (p::ps) (⟨0,truth,p.statement⟩::Δ) where
  vars := m.vars.push (s := truth) rfl p.valid_statement
  pos
    | 0 => 0
    | n+1 => m.pos n + 1
  hit := by
    rintro q (_|n) h
    · cases h; rfl
    · exact m.hit n h

def extend (m : ContextMap ps Δ) (a : Kind) :
    ContextMap (rise ps a) (Hierarchy.extend Δ a.level a.carrier) where
  vars := m.vars.extend a
  pos n := m.pos n + 2
  hit := by
    intro q n h
    rw [rise,List.getElem?_map] at h
    cases e : ps[n]? with
    | none => rw [e] at h; contradiction
    | some p =>
      rw [e] at h
      cases h
      change (liftCtx Δ)[m.pos n]? = some _
      rw [liftCtx,List.getElem?_map,m.hit n e]
      simp only [Option.map,Claim.up,Form.statement_up]; rfl

def lookup (m : ContextMap ps Δ) {p : Form Γ .prop} (n : Nat) (h : ps[n]? = some p) :
    Evidence Δ p := hyp m.vars.ok (m.pos n) (m.hit n h)

end ContextMap
end ProofSTT.Foundation.Hierarchy.Higher
