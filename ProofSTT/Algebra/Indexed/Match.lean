import ProofSTT.Algebra.Indexed.Proof
import ProofSTT.Algebra.Recursion.Equations

/-!
Checked constructor dispatch for recursive definitions. The decision tree
uses ordinary tests. Exhaustiveness and uniqueness are proved for every
inhabitant of the declared block. Each branch can call the whole definition.
-/
namespace ProofSTT.Algebra.Indexed
open Ty T Recursion

structure Arm where
  key : Key
  action : Plan
  deriving Repr, DecidableEq

abbrev Arms := List Arm

def matchesKey (k : Key) : Test :=
  .pair (.atom k.1) (.pair (.atom k.2) (.pair .any .any))

theorem key_iff (k : Key) (s t : String) (i p : Val) :
    (matchesKey k).accepts (node s t i p) ↔ (s,t) = k := by
  cases k
  simp [matchesKey,Test.accepts,node]

def covers (cs : Block) (as : Arms) : Bool :=
  decide (as.map Arm.key).Nodup &&
    cs.all (fun c => (as.map Arm.key).contains c.key) &&
    as.all (fun a => (cs.map Clause.key).contains a.key)

def dispatch : Arms → Plan
  | [] => .pure .nil
  | a::as => .branch (matchesKey a.key) a.action (dispatch as)

variable {cs : Block} {n : Nat} {ρ : Model} {as : Arms} {v : Val}

theorem coverage (h : check n cs) (k : covers cs as) (u : (data cs).den ρ v) :
    ∃ a ∈ as, (matchesKey a.key).accepts v ∧
      ∀ b ∈ as, (matchesKey b.key).accepts v → b = a := by
  obtain ⟨c,m,i,p,rfl,_⟩ := (cases_iff h ..).mp u
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,List.mem_map] at k
  obtain ⟨a,e,z⟩ := k.1.2 c m
  refine ⟨a,e,(key_iff ..).mpr z.symm,?_⟩
  intro b g o
  have eq : a.key = b.key := z.trans ((key_iff ..).mp o)
  have nd := k.1.1
  clear k m h u
  induction as with
  | nil => contradiction
  | cons t ts ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp e with rfl|ha <;> rcases List.mem_cons.mp g with rfl|hb
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,hb,eq.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,ha,eq⟩)).elim
    · exact ih ha hb nd.2

theorem dispatch_eval (h : check n cs) (k : covers cs as) (u : (data cs).den ρ v)
    (f : Val → Option Val) :
    ∃ a ∈ as, (matchesKey a.key).accepts v ∧
      (dispatch as).eval f v = a.action.eval f v := by
  obtain ⟨a,m,e,-⟩ := coverage h k u
  clear h k u
  induction as with
  | nil => contradiction
  | cons b bs ih =>
    rw [dispatch,Plan.eval]
    split
    · exact ⟨b,.head _,by assumption,rfl⟩
    · have l : a ∈ bs := (List.mem_cons.mp m).resolve_left (by rintro rfl; contradiction)
      obtain ⟨c,t,z,w⟩ := ih l
      exact ⟨c,.tail _ t,z,w⟩

def structural (n : Nat) (cs : Block) (as : Arms) :=
  check n cs && covers cs as && (dispatch as).structural

theorem structural_sound (h : structural n cs as) (u : (data cs).den ρ v) :
    ∃ a ∈ as, (matchesKey a.key).accepts v ∧ ∃ x,
      (dispatch as).Runs v x ∧ ∀ z, (dispatch as).graph.den ρ (.cons v z) ↔ z = x := by
  simp only [structural,Bool.and_eq_true] at h
  obtain ⟨a,m,w,_⟩ := coverage h.1.1 h.1.2 u
  exact ⟨a,m,w,((dispatch as).unique ρ _).mp (((dispatch as).domain_iff ρ _).mpr
    (Plan.structural_total h.2 v))⟩

namespace Alternating
def countStep := Plan.pair (.pure .nil) (.down [.right,.right,.right])
def countArms : Arms := [⟨("odd","succ"),countStep⟩,⟨("even","zero"),.pure .nil⟩,
  ⟨("even","succ"),countStep⟩]
def count := dispatch countArms
theorem count_ok : structural 0 block countArms := by decide
theorem count_covered : covers block countArms := by decide
theorem decreases : count.structural := by decide

theorem run_count (n : Nat) : count.run (n+1) (chain n) = some (encode n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : owner (n+1) = "even" ∨ owner (n+1) = "odd" := by
      unfold owner other; split <;> simp
    rw [Plan.run,chain]
    rcases h with e|e <;> rw [e] <;>
      change (do return Val.cons .nil (← count.run (n+1) (chain n))) = _ <;>
      rw [ih] <;> rfl

theorem count_correct (ρ : Model) (s : String) (n : Nat) (x y : Val)
    (u : (atIndex block s (numeral n)).den ρ x) :
    count.graph.den ρ (.cons x y) ↔ y = encode n := by
  obtain ⟨_,rfl⟩ := (at_iff ..).mp u
  rw [Plan.computes]
  have h : count.Runs (chain n) (encode n) := ⟨n+1,run_count n⟩
  exact ⟨fun p => Plan.deterministic p h,by rintro rfl; exact h⟩

end Alternating
end ProofSTT.Algebra.Indexed
