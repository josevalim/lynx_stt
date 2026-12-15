import ProofSTT.Algebra.Math.Sorting

/-! Graphs for split, merge, sort, ascending order and multiplicity. The
five judgments share one set of tagged tuples. -/
namespace ProofSTT.Algebra.Math.Sorting
open Arithmetic Upper
abbrev Facts := Ty Nat

def splitAt (S : Facts) (l a b : Items) := S (pack 0 (pack (encode l) (pack (encode a) (encode b))))
def mergeAt (S : Facts) (a b l : Items) := S (pack 1 (pack (encode a) (pack (encode b) (encode l))))
def sortAt (S : Facts) (a b : Items) := S (pack 2 (pack (encode a) (encode b)))
def orderedAt (S : Facts) (l : Items) := S (pack 3 (encode l))
def countAt (S : Facts) (l : Items) (k n : Nat) := S (pack 4 (pack (encode l) (pack k n)))

structure Rules (S : Facts) : Prop where
  split0 : splitAt S [] [] []
  splitS (x l a b) : splitAt S l a b → splitAt S (x::l) (x::b) a
  mergeL (l) : mergeAt S [] l l
  mergeR (l) : mergeAt S l [] l
  mergeY (x a y b c) : x ≤ y → mergeAt S a (y::b) c → mergeAt S (x::a) (y::b) (x::c)
  mergeN (x a y b c) : y < x → mergeAt S (x::a) b c → mergeAt S (x::a) (y::b) (y::c)
  sort0 : sortAt S [] []
  sort1 (x) : sortAt S [x] [x]
  sort2 (x y l a b u v w) : splitAt S l a b → sortAt S (x::a) u → sortAt S (y::b) v →
    mergeAt S u v w → sortAt S (x::y::l) w
  ord0 : orderedAt S []
  ord1 (x) : orderedAt S [x]
  ord2 (x y l) : x ≤ y → orderedAt S (y::l) → orderedAt S (x::y::l)
  count0 (k) : countAt S [] k 0
  countY (x l n) : countAt S l x n → countAt S (x::l) x (n+1)
  countN (x k l n) : x ≠ k → countAt S l k n → countAt S (x::l) k n

namespace Rules
variable {S : Facts} (r : Rules S)
include r

theorem splits (l : Items) : splitAt S l (halves l).1 (halves l).2 := by
  induction l with
  | nil => exact r.split0
  | cons x l i => exact r.splitS _ _ _ _ i

theorem merges (a b : Items) : mergeAt S a b (merge a b) := by
  match a,b with
  | [],l => rw [merge_l]; exact r.mergeL _
  | l,[] => rw [merge_r]; exact r.mergeR _
  | x::xs,y::ys =>
    by_cases h : x ≤ y
    · rw [merge_yes _ _ _ _ h]
      exact r.mergeY _ _ _ _ _ h (merges xs (y::ys))
    · have k := Nat.lt_of_not_ge h
      rw [merge_no _ _ _ _ k]
      exact r.mergeN _ _ _ _ _ k (merges (x::xs) ys)
termination_by a.length+b.length
decreasing_by all_goals simp

theorem sorts (l : Items) : sortAt S l (sort l) := by
  induction l using sort.induct with
  | case1 => rw [sort]; exact r.sort0
  | case2 => rw [sort]; exact r.sort1 _
  | case3 x y xs i j =>
    rw [sort]
    exact r.sort2 _ _ _ _ _ _ _ _ (r.splits _) i j (r.merges _ _)

theorem ordered (l : Items) (h : Ordered l) : orderedAt S l := by
  induction l with
  | nil => exact r.ord0
  | cons x xs ih =>
    cases xs with
    | nil => exact r.ord1 _
    | cons y ys =>
      rw [push_iff] at h
      exact r.ord2 _ _ _ h.1 (ih h.2)

theorem counted (l : Items) (k : Nat) : countAt S l k (l.count k) := by
  induction l with
  | nil => exact r.count0 k
  | cons x xs i =>
    by_cases e : x = k
    · subst x
      rw [List.count_cons_self]
      exact r.countY _ _ _ i
    · rw [List.count_cons_of_ne e]
      exact r.countN _ _ _ _ e i

end Rules

def outcomes : Facts := fun n =>
  (∃ l, n = pack 0 (pack (encode l) (pack (encode (halves l).1) (encode (halves l).2)))) ∨
  (∃ a b, n = pack 1 (pack (encode a) (pack (encode b) (encode (merge a b))))) ∨
  (∃ l, n = pack 2 (pack (encode l) (encode (sort l)))) ∨
  (∃ l, n = pack 3 (encode l) ∧ Ordered l) ∨
  (∃ l k, n = pack 4 (pack (encode l) (pack k (l.count k))))

theorem split_iff (l a b) :
    splitAt outcomes l a b ↔ a = (halves l).1 ∧ b = (halves l).2 := by simp [splitAt,outcomes]

theorem merge_iff (a b l) : mergeAt outcomes a b l ↔ l = merge a b := by simp [mergeAt,outcomes]
theorem sort_iff (a b) : sortAt outcomes a b ↔ b = sort a := by simp [sortAt,outcomes]
theorem ordered_iff (l) : orderedAt outcomes l ↔ Ordered l := by simp [orderedAt,outcomes]
theorem count_iff (l k n) : countAt outcomes l k n ↔ n = l.count k := by simp [countAt,outcomes]

theorem outcomes_closed : Rules outcomes := by
  constructor <;> simp only [split_iff,merge_iff,sort_iff,ordered_iff,count_iff]
  · exact ⟨rfl,rfl⟩
  · rintro _ _ _ _ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · exact fun _ => (merge_l _).symm
  · exact fun _ => (merge_r _).symm
  · rintro _ _ _ _ _ h rfl
    exact (merge_yes _ _ _ _ h).symm
  · rintro _ _ _ _ _ h rfl
    exact (merge_no _ _ _ _ h).symm
  · rw [sort]
  · intro; rw [sort]
  · rintro _ _ _ _ _ _ _ _ ⟨rfl,rfl⟩ rfl rfl rfl
    rw [sort]
  · exact .nil
  · intro; simp [Ordered]
  · exact fun _ _ _ k u => (push_iff ..).mpr ⟨k,u⟩
  · exact fun _ => rfl
  · rintro _ _ _ rfl; rw [List.count_cons_self]
  · rintro _ _ _ _ e rfl; rw [List.count_cons_of_ne e]

end ProofSTT.Algebra.Math.Sorting
