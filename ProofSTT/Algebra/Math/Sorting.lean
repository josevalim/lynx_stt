import ProofSTT.Algebra.Math.Language

/-! Merge sort with an alternating split. The recursion decreases on both
nonempty sublists. Its result agrees with the library reference sort. -/
namespace ProofSTT.Algebra.Math.Sorting
open Arithmetic Upper
abbrev Items := List Nat

def halves : Items → Items × Items
  | [] => ([],[])
  | x::xs => (x::(halves xs).2, (halves xs).1)

theorem sizes (xs : Items) :
    (halves xs).1.length + (halves xs).2.length = xs.length ∧
    (halves xs).2.length ≤ (halves xs).1.length ∧
    (halves xs).1.length ≤ (halves xs).2.length + 1 := by
  induction xs with
  | nil => decide
  | cons x xs i => simp only [halves,List.length_cons]; omega

theorem rearrange (xs : Items) : ((halves xs).1 ++ (halves xs).2).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs i => exact .cons a (List.perm_append_comm.trans i)

abbrev cmp (a b : Nat) := decide (a ≤ b)
def merge (xs ys : Items) := List.merge xs ys cmp

theorem merge_l (xs : Items) : merge [] xs = xs := List.nil_merge _
theorem merge_r (xs : Items) : merge xs [] = xs := by simp [merge]
theorem merge_yes (x y : Nat) (xs ys : Items) (h : x ≤ y) :
    merge (x::xs) (y::ys) = x :: merge xs (y::ys) := by
  unfold merge
  rw [List.merge]
  simp [cmp,h]
theorem merge_no (x y : Nat) (xs ys : Items) (h : y < x) :
    merge (x::xs) (y::ys) = y :: merge (x::xs) ys := by
  unfold merge
  rw [List.merge]
  simp [cmp,Nat.not_le.mpr h]

def sort : Items → Items
  | [] => []
  | [x] => [x]
  | x::y::xs => merge (sort (x::(halves xs).1)) (sort (y::(halves xs).2))
termination_by xs => xs.length
decreasing_by all_goals have h := sizes xs; simp; omega

def Ordered (xs : Items) := xs.Pairwise (· ≤ ·)

theorem push_iff (a b : Nat) (xs : Items) :
    Ordered (a::b::xs) ↔ a ≤ b ∧ Ordered (b::xs) := by
  simp only [Ordered,List.pairwise_cons,List.mem_cons,forall_eq_or_imp]
  grind

theorem merge_ordered {xs ys} (a : Ordered xs) (b : Ordered ys) : Ordered (merge xs ys) := by
  have t : ∀ a b c, cmp a b → cmp b c → cmp a c := by simp [cmp]; intros; omega
  have l : ∀ a b, cmp a b || cmp b a := by simp [cmp]; intros; omega
  have s (zs : Items) : Ordered zs ↔ zs.Pairwise (fun i j => cmp i j = true) := by
    simp [Ordered,cmp]
  exact (s _).mpr (List.pairwise_merge t l _ _ ((s _).mp a) ((s _).mp b))

theorem sort_props (xs : Items) : (sort xs).Perm xs ∧ Ordered (sort xs) := by
  induction xs using sort.induct with
  | case1 => rw [sort]; exact ⟨.nil,.nil⟩
  | case2 => rw [sort]; simp [Ordered]
  | case3 x y xs i j =>
    rw [sort]
    exact ⟨(List.merge_perm_append cmp).trans
      ((i.1.append j.1).trans (rearrange (x::y::xs))),merge_ordered i.2 j.2⟩

theorem reference (xs : Items) : sort xs = xs.mergeSort cmp := by
  have t : ∀ a b c, cmp a b → cmp b c → cmp a c := by simp [cmp]; intros; omega
  have l : ∀ a b, cmp a b || cmp b a := by simp [cmp]; intros; omega
  have ref : Ordered (xs.mergeSort cmp) := by
    simpa [Ordered,cmp] using List.pairwise_mergeSort t l xs
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (sort_props xs).2 ref ((sort_props xs).1.trans (List.mergeSort_perm xs cmp).symm)

def encode : Items → Nat
  | [] => 0
  | x::xs => (pack x (encode xs)).succ

@[simp] theorem encode_eq (xs ys : Items) : encode xs = encode ys ↔ xs = ys := by
  induction xs generalizing ys <;> cases ys <;> simp [encode, *]

def con (x xs : N) : N := .succ (tuple x xs)
def listRules : F := conj (.mem .zero 0)
  (.allNum (.allNum (.imp (.mem (nv 0) 0) (.mem (con (nv 1) (nv 0)) 0))))
def isList (x : N) : F := .allSet (.imp listRules (.mem x 0))
def allL (p : F) : F := .allNum (.imp (isList (nv 0)) p)
def exL (p : F) : F := existsN (conj (isList (nv 0)) p)

theorem list_iff (ν : Numbers) (σ : Sets) (x : N) :
    (isList x).holds ν σ ↔ ∃ xs, x.value ν = encode xs := by
  simp only [isList,listRules,Formula.holds,conj_iff,nv,con,Num.value,tuple_val,push]
  constructor
  · intro h
    apply h (fun n => ∃ xs, n = encode xs)
    exact ⟨⟨[],rfl⟩,by rintro y _ ⟨ys,rfl⟩; exact ⟨y::ys,rfl⟩⟩
  · rintro ⟨xs,e⟩ S ⟨hz,hs⟩
    rw [e]
    clear e
    induction xs with
    | nil => exact hz
    | cons x xs i => exact hs x _ i

theorem allL_iff (ν : Numbers) (σ : Sets) (p : F) :
    (allL p).holds ν σ ↔ ∀ xs, p.holds (push (encode xs) ν) σ := by
  simp only [allL,Formula.holds,list_iff,nv,Num.value,push]
  exact ⟨fun h xs => h _ ⟨xs,rfl⟩,by rintro h _ ⟨xs,rfl⟩; exact h xs⟩

theorem exL_iff (ν : Numbers) (σ : Sets) (p : F) :
    (exL p).holds ν σ ↔ ∃ xs, p.holds (push (encode xs) ν) σ := by
  simp only [exL,existsN_iff,conj_iff,list_iff,nv,Num.value,push]
  exact ⟨by rintro ⟨_,⟨l,rfl⟩,k⟩; exact ⟨l,k⟩,fun ⟨l,k⟩ => ⟨_,⟨l,rfl⟩,k⟩⟩

end ProofSTT.Algebra.Math.Sorting
