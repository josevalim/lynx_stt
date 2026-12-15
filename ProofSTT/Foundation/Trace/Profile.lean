import ProofSTT.Boolean

/-! Agreement on all Boolean inclusions is exactly mutual realizability
of finite truth assignments to atoms. The carriers can differ. -/
namespace ProofSTT.Foundation.Trace
open Ty

variable {α D E : Type}

def atoms : BExpr α → List α
  | .top => []
  | .atom t => [t]
  | .and a b | .or a b => atoms a ++ atoms b
  | .not a => atoms a

theorem agree_at {d : D} {e : E} {ρ : α → Ty D} {σ : α → Ty E}
    (a : BExpr α) (k : ∀ t ∈ atoms a, ρ t d ↔ σ t e) :
    a.denote ρ d ↔ a.denote σ e := by
  induction a with
  | top => rfl
  | atom t => exact k t (.head _)
  | not a ih => exact not_congr (ih k)
  | and a b ih jh =>
    exact and_congr (ih fun t e => k t (List.mem_append_left _ e))
      (jh fun t e => k t (List.mem_append_right _ e))
  | or a b ih jh =>
    exact or_congr (ih fun t e => k t (List.mem_append_left _ e))
      (jh fun t e => k t (List.mem_append_right _ e))

open Classical in
noncomputable def describe (p : α → Prop) : List α → BExpr α
  | [] => .top
  | t::ts => .and (if p t then .atom t else .not (.atom t)) (describe p ts)

theorem atoms_describe (p : α → Prop) (ts : List α) : atoms (describe p ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [describe,atoms,ih]
    split <;> rfl

theorem describe_iff (ρ : α → Ty D) (p : α → Prop) (ts : List α) (x : D) :
    (describe p ts).denote ρ x ↔ ∀ t ∈ ts, ρ t x ↔ p t := by
  induction ts with
  | nil => simp [describe,BExpr.denote,any]
  | cons t ts ih =>
    rw [describe,BExpr.denote]
    split <;> simp_all [BExpr.denote,Ty.meet,Ty.neg]

def SubIn (A : Ty D) (ρ : α → Ty D) (a b : BExpr α) :=
  (A ⋒ a.denote ρ) ⊑ b.denote ρ

theorem profile (A : Ty D) (B : Ty E) (ρ : α → Ty D) (σ : α → Ty E) :
    (∀ a b, SubIn A ρ a b → SubIn B σ a b) ↔
      ∀ ts : List α, ∀ e, B e → ∃ d, A d ∧ ∀ t ∈ ts, ρ t d ↔ σ t e := by
  constructor
  · intro k ts e m
    apply Classical.byContradiction
    intro no
    let p t := σ t e
    have s : SubIn A ρ (describe p ts) (.not .top) := by
      intro d h
      exact fun _ => no ⟨d,h.1,(describe_iff ..).mp h.2⟩
    exact k _ _ s e ⟨m,(describe_iff ..).mpr (fun _ _ => Iff.rfl)⟩ trivial
  · intro k a b h e m
    obtain ⟨d,c,w⟩ := k (atoms a ++ atoms b) e m.1
    have l : a.denote ρ d ↔ a.denote σ e := agree_at a fun t r => w t (List.mem_append_left _ r)
    have r : b.denote ρ d ↔ b.denote σ e := agree_at b fun t r => w t (List.mem_append_right _ r)
    exact r.mp (h d ⟨c,l.mpr m.2⟩)

end ProofSTT.Foundation.Trace
