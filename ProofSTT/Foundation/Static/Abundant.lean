import ProofSTT.Foundation.Static.Carrier
import ProofSTT.Foundation.Static.Common

/-!
For finite relations a supply of arbitrarily many different allowed
edges replaces repetition. Use one edge with larger index than the
entire current graph. The maximum edge identifies the closure.
-/
namespace ProofSTT.Foundation.Static.Relation
open Ty Algebra.Static
open Tests (allows getEdges within funTest depth_bound)

def Abundant (ts : List Test) :=
  ∀ n : Nat, ∃ e, n < index e ∧ Valid e ∧ allows ts e

def Preserves (ts : List Test) (ρ : Model) (σ : Assignment) :=
  ∀ a b, within ts a → within ts b → Sub σ a b →
    (convert a).den ρ ⊑ (convert b).den ρ

structure Marks (ts : List Test) where
  tag : Nat → Edge
  high : ∀ n, n < index (tag n)
  valid : ∀ n, Valid (tag n)
  safe : ∀ n, allows ts (tag n)
  inj : Function.Injective tag

noncomputable def Abundant.marks {ts} (h : Abundant ts) : Marks ts := by
  let next := fun n => Classical.choose (h n)
  have pick (n) := Classical.choose_spec (h n)
  let m := Nat.rec (motive := fun _ => Edge) (next 0)
    (fun n e => next (max (n+1) (index e)))
  have good (n) : n < index (m n) ∧ Valid (m n) ∧ allows ts (m n) := by
    cases n with
    | zero => exact pick 0
    | succ n =>
      have k := pick (max (n+1) (index (m n)))
      exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left ..) k.1,k.2⟩
  have up (n) : index (m n) < index (m (n+1)) :=
    Nat.lt_of_le_of_lt (Nat.le_max_right ..) (pick (max (n+1) (index (m n)))).1
  have mono {n k} (l : n < k) : index (m n) < index (m k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : n = k
      · subst n; exact up _
      · exact Nat.lt_trans (ih (by omega)) (up k)
  refine ⟨m,fun i => (good i).1,fun i => (good i).2.1,fun i => (good i).2.2,?_⟩
  intro i j k
  rcases Nat.lt_trichotomy i j with l|l|l
  · have a := mono l; rw [k] at a; exact False.elim (Nat.lt_irrefl _ a)
  · exact l
  · have a := mono l; rw [k] at a; exact False.elim (Nat.lt_irrefl _ a)

theorem canonical_edges {v} (h : Canonical v) :
    Ordered (getEdges v) ∧ ∀ e ∈ getEdges v, Valid e := by
  cases h with
  | graph g u => simp only [getEdges,Edges.get_of]; exact ⟨g,u⟩
  | _ => exact ⟨List.Pairwise.nil,fun _ e => False.elim (List.not_mem_nil e)⟩

namespace Marks
variable {ts : List Test} (m : Marks ts) (f : Val → Value)

def number (x : Callable) :=
  Algebra.Upper.pack ((getEdges (f x.val)).map index).sum (Algebra.Upper.value x.val)

def mark (x : Callable) : Leaf :=
  ⟨.graph (.of (m.tag (number f x) :: getEdges (f x.val))),trivial⟩

theorem injective : Function.Injective (mark m f) := by
  intro x y h
  have k := congrArg (fun z : Leaf => getEdges z.val) h
  simp only [mark,getEdges,Edges.get_of,List.cons.injEq] at k
  have u := (Algebra.Upper.pack_eq.mp (m.inj k.1)).2
  apply Subtype.ext; simpa only [Algebra.Upper.value_eq] using u

theorem valid_mark (w : ∀ v, Canonical (f v)) (x : Callable) : Canonical (mark m f x).val := by
  obtain ⟨k,l⟩ := canonical_edges (w x.val)
  apply Canonical.graph
  · refine List.pairwise_cons.mpr ⟨?_,k⟩
    intro e h
    have le (g : Graph Value) (z : e ∈ g) : index e ≤ (g.map index).sum := by
      induction g with
      | nil => contradiction
      | cons a g ih =>
        simp only [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp z with rfl|u
        · omega
        · have b := ih u; omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans (le _ h) (Nat.le_add_left _ _)) (m.high (number f x))
  · intro e a
    rcases List.mem_cons.mp a with rfl|p
    · exact m.valid _
    · exact l e p

theorem preserved (t : Test) (h : t ∈ ts) (x : Callable) (σ : Assignment)
    (k : funTest.den σ (f x.val)) :
    t.form.den σ (f x.val) ↔ t.form.den σ (mark m f x).val := by
  let e := m.tag (number f x)
  have u := m.safe (number f x) t h σ
  change _ ↔ arrow _ _ (.graph (.of (e :: getEdges (f x.val))))
  generalize f x.val = v at k ⊢
  cases v with
  | graph g =>
    rw [arrow,Edges.get_of]
    constructor
    · intro p i o l
      rcases List.mem_cons.mp l with j|j
      · have d : Graph.accepts (t.input.den σ) e.1 → Graph.returns (t.output.den σ) e.2 := u
        rw [← j] at d
        exact d
      · exact p i o j
    · exact fun p i o l => p i o (.tail _ l)
  | _ => contradiction

end Marks

theorem sufficient (ts : List Test) (ρ : Model) (σ : Assignment) (h : Abundant ts) :
    Preserves ts ρ σ := by
  let us := funTest :: ts.map Test.form
  obtain ⟨f,c,w⟩ := simulate_canonical us ((us.map depth).sum+1) (by
    intro t k
    refine ⟨?_,depth_bound us t k⟩
    rcases List.mem_cons.mp k with rfl|z
    · rfl
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp z
      exact r.ok)
  let g := h.marks.mark f
  have matchTest (t : Test) (k : t ∈ ts) : AgreesAt (embed g) t.form := by
    intro u v x
    by_cases q : callable x
    · have p : (convert funTest).den u x := ⟨q,fun _ l => False.elim l⟩
      have call := (w funTest (.head _) u v x).mp p
      have id : embed g x = (g ⟨x,q⟩).val := by cases x <;> first | contradiction | rfl
      rw [id]
      exact (w _ (List.mem_cons_of_mem _ (List.mem_map_of_mem k)) u v x).trans
        (h.marks.preserved f t k ⟨x,q⟩ v call)
    · cases x with
      | nil | atom | cons => exact ⟨fun z => z.1,fun z => False.elim z⟩
      | _ => exact False.elim (q trivial)
  have m (a) (k : within ts a) (x) : (convert a).den ρ x ↔ a.den σ (embed g x) := by
    refine preserves k.1 (by intro j l; omega)
      (fun _ => @embed_injective g (h.marks.injective f)) ?_ x
    intro b d l
    obtain ⟨t,z,e⟩ := List.mem_map.mp (k.2 _ l)
    rw [← e]
    exact matchTest t z
  intro a b ha hb sub x p
  exact (m b hb x).mpr (sub _ (canonical_embed (h.marks.valid_mark f c) x) ((m a ha x).mp p))

end ProofSTT.Foundation.Static.Relation
