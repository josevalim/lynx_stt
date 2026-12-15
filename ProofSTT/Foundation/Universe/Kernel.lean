import ProofSTT.Foundation.Universe.Check.Classes
import ProofSTT.Foundation.Universe.Check.Inductive
import ProofSTT.Foundation.Universe.Check.Presentation
import ProofSTT.Foundation.Universe.Check.Import
import ProofSTT.Foundation.Universe.Check.Reflection

/-!
A finite proof stream for the larger universe interpretation. No
semantic sets cross the checker boundary. Both declarations and
theorems are exact finite syntax.
-/
namespace ProofSTT.Foundation.Universe
open Ty Check
open Omega (Term)
open Omega.Term (truth inc imp)
universe u

inductive Rule where
  | order (rule : Omega.Check.Order)
  | bind (move : Omega.Check.Binder)
  | derived (rule : Omega.Check.Derived)
  | naming (rule : Naming)
  | formation (domain : Term) (rule : Formation)
  | map (rule : Omega.Check.MapRule)
  | data (rule : Data)
  | tree (rule : Tree)
  | classes (rule : Classes)
  | indexed (decl : Indexed.Decl) (domain : Term) (rule : FamilyRule)
  | program (rule : Check.Execution)
  | layer (rule : Check.Layer)
  | reflect (rule : Check.Reflection)
  | presentation (rule : Check.Presentation)
  | numeral
  | lower (rule : Import)

def Rule.step : Rule → Omega.Check.Goal → Option (List Omega.Check.Goal)
  | .order r => r.step
  | .bind r => r.step
  | .derived r => derivedStep r
  | .naming r => r.step
  | .formation d r => r.step d
  | .map r => mapStep r
  | .data r => r.step
  | .tree r => r.step
  | .classes r => r.step
  | .indexed d u r => r.step d u
  | .program r => r.step
  | .layer r => r.step
  | .reflect r => r.step
  | .presentation r => r.step
  | .lower r => r.step
  | .numeral => fun g => match g.lhs with
    | .lit v => if g.rhs = numbers ∧ v = T.encode (Hierarchy.Truth.index v) then some [] else none
    | _ => none

theorem Rule.sound (r : Rule) (g : Omega.Check.Goal)
    (h : Check.Solved.{u} (r.step g)) : Check.Valid.{u} g := by
  cases r with
  | order r => exact order_sound _ _ h
  | bind r => exact binder_sound _ _ h
  | derived r => exact derived_sound _ _ h
  | naming r => exact r.sound _ h
  | formation d r => exact r.sound d _ h
  | map r => exact map_sound _ _ h
  | data r => exact r.sound _ h
  | tree r => exact r.sound _ h
  | classes r => exact r.sound _ h
  | indexed d u r => exact r.sound d u _ h
  | program r => exact r.sound _ h
  | layer r => exact r.sound _ h
  | reflect r => exact r.sound _ h
  | presentation r => exact r.sound _ h
  | lower r => exact r.sound _ h
  | numeral =>
    obtain ⟨n,Γ,a,b⟩ := g
    simp only [step] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i v k
    obtain ⟨rfl,e⟩ := k
    intro ρ _
    change eval ρ (.lit v) ⊑ eval ρ numbers
    rw [eval_lit,eval_numbers,one_le]
    exact ⟨_,congrArg runtime e⟩

def replay : List Rule → List Omega.Check.Goal → Bool
  | [], gs => gs.isEmpty
  | _::_, [] => false
  | r::rs, g::gs =>
    g.valid && match r.step g with
      | none => false
      | some ps => replay rs (ps ++ gs)

theorem replay_sound {rs : List Rule} {gs : List Omega.Check.Goal} (h : replay rs gs) :
    ∀ g ∈ gs, g.valid ∧ Check.Valid.{u} g := by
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
  levels : List Term
  lhs : Term
  rhs : Term
  proof : List Rule

structure Envelope where
  universes : Certificate

namespace Certificate

def check (c : Certificate) := levelsFrom (inner 0) c.levels &&
  replay c.proof [⟨0,declarations c.levels,c.lhs,c.rhs⟩]

theorem sorted {c : Certificate} (h : c.check) :
    c.lhs.valid 0 ∧ c.rhs.valid 0 := by
  have t := (replay_sound.{0} (Bool.and_eq_true_iff.mp h).2 _ (List.mem_singleton_self _)).1
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1

theorem sound {c : Certificate} (h : c.check) (ρ : Env.{u})
    (k : Supports.{u} c.levels.length) : eval ρ c.lhs ⊑ eval ρ c.rhs := by
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
  exact (replay_sound t _ (List.mem_singleton_self _)).2 ρ (declares_zero ρ s k)

/-- The explicit theorem, including any host height requirement. -/
def statement (c : Certificate) :=
  imp (requirement c.levels.length) (inc c.lhs c.rhs)

theorem checked {c : Certificate} (h : c.check) (ρ : Env.{u}) : holds ρ c.statement := by
  rw [statement,holds_imp,holds_inc,required]
  exact sound h ρ

theorem three_levels {c : Certificate} (h : c.check) (d : c.levels.length ≤ 3)
    (ρ : Env.{u+3}) : eval ρ c.lhs ⊑ eval ρ c.rhs :=
  sound h ρ (third.drop d)

theorem consistent {us : List Term} (k : Supports.{u} us.length) (rs : List Rule) :
    check ⟨us,truth,.bot,rs⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h; exact sound h emptyEnv k (runtime .nil) rfl

def program (c : Bundle) : Certificate :=
  ⟨[],Program.base c.main.lhs,Program.base c.main.rhs,[.lower (.runtime c)]⟩

theorem program_iff (c : Bundle) : (program c).check ↔ c.check := by
  by_cases k : c.check
  · have s := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).2).1)
    have l := Program.base_valid s.1
    have r := Program.base_valid s.2
    simp [program,check,replay,Rule.step,Import.step,Import.test,k,Omega.Check.Goal.valid,
      l,r,levelsFrom,declarations]
  · simp [program,check,replay,Rule.step,Import.step,Import.test,k]

def direct (c : Omega.Certificate) : Certificate :=
  ⟨[],Limit.translate c.lhs,Limit.translate c.rhs,[.lower (.direct c)]⟩

def quote (c : Omega.Certificate) : Certificate :=
  ⟨[],.lit (Limit.code (inc c.lhs c.rhs)),Limit.reflects,[.lower (.quote c)]⟩

theorem direct_iff (c : Omega.Certificate) : (direct c).check ↔ c.check := by
  by_cases k : c.check
  · have l := Limit.translate_valid (Omega.Certificate.sorted k).1
    have r := Limit.translate_valid (Omega.Certificate.sorted k).2
    simp [direct,check,replay,Rule.step,Import.step,Import.test,k,Omega.Check.Goal.valid,
      l,r,levelsFrom,declarations]
  · simp [direct,check,replay,Rule.step,Import.step,Import.test,k]

theorem quote_iff (c : Omega.Certificate) : (quote c).check ↔ c.check := by
  simp [quote,check,replay,Rule.step,Import.step,Import.test,Omega.Check.Goal.valid,
    Limit.reflects_valid,Term.valid,levelsFrom,declarations]
  split <;> simp_all

def hide (c : Certificate) : Certificate :=
  ⟨[],truth,expose c.levels c.lhs c.rhs,.presentation (.hide c.levels c.lhs c.rhs)::c.proof⟩

theorem plain (c : Certificate) : c.hide.levels = [] ∧
    Omega.Reduction.plain c.hide.lhs ∧ Omega.Reduction.plain c.hide.rhs :=
  ⟨rfl,rfl,Reduction.plain_query ..⟩

theorem hide_iff (c : Certificate) : c.hide.check ↔ c.check := by
  by_cases k : levelsFrom (inner 0) c.levels
  · have e : c.hide.check = ((expose c.levels c.lhs c.rhs).valid 0 && c.check) := by
      simp [hide,check,replay,Rule.step,Presentation.step,k,Omega.Check.Goal.valid,
        levelsFrom,truth,Omega.Term.valid,show declarations [] = [] from rfl]
    rw [e,Bool.and_eq_true]
    exact ⟨And.right,fun h => ⟨expose_valid _ (sorted h).1 (sorted h).2,h⟩⟩
  · simp [hide,check,replay,Rule.step,Presentation.step,k]

def restore (us : List Term) (x y : Term) (rs : List Rule) : Certificate :=
  ⟨us,x,y,.presentation (.restore us)::rs⟩

theorem restore_iff {us : List Term} {x y : Term} (k : levelsFrom (inner 0) us)
    (s : (Omega.Check.Goal.mk 0 (declarations us) x y).valid) (rs : List Rule) :
    (restore us x y rs).check ↔ check ⟨[],truth,expose us x y,rs⟩ := by
  simp [restore,check,replay,Rule.step,Presentation.step,k,s,levelsFrom,show declarations [] = [] from rfl]

theorem provable_iff {us : List Term} {x y : Term} (k : levelsFrom (inner 0) us)
    (s : (Omega.Check.Goal.mk 0 (declarations us) x y).valid) :
    (∃ rs, check ⟨us,x,y,rs⟩) ↔ ∃ rs, check ⟨[],truth,expose us x y,rs⟩ := by
  constructor
  · rintro ⟨rs,h⟩; exact ⟨_,(hide_iff ⟨us,x,y,rs⟩).mpr h⟩
  · rintro ⟨rs,h⟩; exact ⟨_,(restore_iff k s rs).mpr h⟩

end Certificate
end ProofSTT.Foundation.Universe
