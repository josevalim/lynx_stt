import ProofSTT.Foundation.Omega.Presentation
import ProofSTT.Foundation.Omega.Order
import ProofSTT.Foundation.Omega.Binders
import ProofSTT.Foundation.Omega.Maps
import ProofSTT.Foundation.Omega.Bridge

/-! Independent finite proof checker for the limit experiment. -/
namespace ProofSTT.Foundation.Omega
open Ty Term Check

inductive Rule where
  | order (rule : Check.Order)
  | bind (move : Check.Binder)
  | derived (rule : Derived)
  | universe (index : Term) (rule : Check.Universe)
  | map (index : Term) (rule : Check.MapRule)
  | numeral
  | bridge (rule : Check.Bridge)
  | presentation (rule : Presentation)

def Rule.step : Rule → Check.Goal → Option (List Check.Goal)
  | .order r => r.step
  | .bind r => r.step
  | .derived r => r.step
  | .universe j r => r.step j
  | .map j r => r.step j
  | .bridge r => r.step
  | .presentation r => r.step
  | .numeral => fun g => match g.lhs with
    | .lit v => if g.rhs = numbers ∧ v = T.encode (Hierarchy.Truth.index v) then some [] else none
    | _ => none

theorem Rule.sound (r : Rule) (g : Check.Goal) (h : Check.Solved (r.step g)) : g.Valid := by
  cases r with
  | order r => exact r.sound _ h
  | bind r => exact r.sound _ h
  | derived r => exact r.sound _ h
  | «universe» j r => exact r.sound j _ h
  | map j r => exact r.sound j _ h
  | bridge r => exact r.sound _ h
  | presentation r => exact r.sound _ h
  | numeral =>
    obtain ⟨n,Γ,a,b⟩ := g
    simp only [step] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i v k
    obtain ⟨rfl,e⟩ := k
    intro ρ _
    exact (Hierarchy.one_le ..).mpr ((eval_numbers ..).mpr ⟨_,congrArg runtime e⟩)

def replay : List Rule → List Check.Goal → Bool
  | [], gs => gs.isEmpty
  | _::_, [] => false
  | r::rs, g::gs =>
    g.valid && match r.step g with
      | none => false
      | some ps => replay rs (ps ++ gs)

theorem replay_sound {rs : List Rule} {gs : List Check.Goal} (h : replay rs gs) :
    ∀ g ∈ gs, g.valid ∧ g.Valid := by
  induction rs generalizing gs with
  | nil => simp [replay] at h; simp [h]
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [replay,Bool.and_eq_true] at h
      obtain ⟨s,h⟩ := h
      split at h <;> try contradiction
      rename_i ps p
      have u := ih h
      intro a k
      rcases List.mem_cons.mp k with rfl|e
      · exact ⟨s,r.sound _ (by
          rw [p]; exact fun b m => (u b (List.mem_append_left _ m)).2)⟩
      · exact u a (List.mem_append_right _ e)

structure Certificate where
  lhs : Term
  rhs : Term
  proof : List Rule

namespace Certificate

def check (c : Certificate) := replay c.proof [⟨0,[],c.lhs,c.rhs⟩]

theorem sorted {c : Certificate} (h : c.check) :
    c.lhs.valid 0 ∧ c.rhs.valid 0 := by
  have t := (replay_sound h _ (List.mem_singleton_self _)).1
  simpa [Check.Goal.valid] using t

theorem sound {c : Certificate} (h : c.check) (ρ : Env) :
    eval ρ c.lhs ⊑ eval ρ c.rhs :=
  (replay_sound h _ (List.mem_singleton_self _)).2 ρ (by simp [Check.Satisfies])

theorem consistent (rs : List Rule) : check ⟨truth,.bot,rs⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h; exact sound h emptyEnv (runtime Val.nil) rfl

def direct (c : Hierarchy.Certificate) : Certificate :=
  ⟨atRank c.level c.lhs,atRank c.level c.rhs,[.bridge (.direct (.pack c))]⟩

def quote (c : Hierarchy.Certificate) : Certificate :=
  ⟨.lit (Hierarchy.Rank.code (statement c)),reflects,[.bridge (.quote (.pack c))]⟩

theorem direct_iff (c : Hierarchy.Certificate) : (direct c).check ↔ c.check := by
  have e : translated (atRank c.level c.lhs) (atRank c.level c.rhs) c :=
    (translated_iff ..).mpr ⟨rfl,rfl⟩
  by_cases k : c.check
  · have l : (atRank c.level c.lhs).valid 0 := valid_at (Hierarchy.Certificate.sorted k).1
    have r : (atRank c.level c.rhs).valid 0 := valid_at (Hierarchy.Certificate.sorted k).2
    simp [direct,check,replay,Rule.step,Check.Bridge.step,Check.Bridge.accept,
      Hierarchy.Packed.round_trip,e,k,Check.Goal.valid,l,r]
  · simp [direct,check,replay,Rule.step,Check.Bridge.step,Check.Bridge.accept,
      Hierarchy.Packed.round_trip,k]

theorem quote_iff (c : Hierarchy.Certificate) : (quote c).check ↔ c.check := by
  simp [quote,check,replay,Rule.step,Check.Bridge.step,Check.Bridge.accept,
    Hierarchy.Packed.round_trip,reflected,quoted_iff,Check.Goal.valid,reflects_valid,Term.valid]
  split <;> simp_all

def hide (c : Certificate) : Certificate :=
  ⟨truth,Reduction.query c.lhs c.rhs,.presentation (.hide c.lhs c.rhs)::c.proof⟩

theorem plain (c : Certificate) : Reduction.plain c.hide.lhs ∧ Reduction.plain c.hide.rhs :=
  ⟨rfl,Reduction.plain_query ..⟩

theorem hide_iff (c : Certificate) : c.hide.check ↔ c.check := by
  have e : c.hide.check = ((Reduction.query c.lhs c.rhs).valid 0 && c.check) := by
    simp [hide,check,replay,Rule.step,Presentation.step,Check.Goal.valid,truth,Term.valid]
  rw [e,Bool.and_eq_true]
  exact ⟨And.right,fun h => ⟨Reduction.valid_query (sorted h).1 (sorted h).2,h⟩⟩

def restore (x y : Term) (rs : List Rule) : Certificate :=
  ⟨x,y,.presentation .restore :: rs⟩

theorem restore_iff {x y : Term} (s : x.valid 0) (k : y.valid 0) (rs : List Rule) :
    (restore x y rs).check ↔ check ⟨truth,Reduction.query x y,rs⟩ := by
  simp [restore,check,replay,Rule.step,Presentation.step,Check.Goal.valid,s,k]

theorem provable_iff {x y : Term} (s : x.valid 0) (k : y.valid 0) :
    (∃ rs, check ⟨x,y,rs⟩) ↔ ∃ rs, check ⟨truth,Reduction.query x y,rs⟩ := by
  constructor
  · rintro ⟨rs,h⟩; exact ⟨_,(hide_iff ⟨x,y,rs⟩).mpr h⟩
  · rintro ⟨rs,h⟩; exact ⟨_,(restore_iff s k rs).mpr h⟩

end Certificate
end ProofSTT.Foundation.Omega
