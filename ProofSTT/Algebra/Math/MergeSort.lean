import ProofSTT.Algebra.Math.SortGraph

/-! A closed inclusion for totality, sortedness and exact multiplicity
preservation. Sortedness and counts have their own rules, independent of
the rules defining the graph of merge sort. -/
namespace ProofSTT.Algebra.Math.Sorting
open Arithmetic Upper

def splitF (l a b : N) : F := .mem (key 0 (tuple l (tuple a b))) 0
def mergeF (a b l : N) : F := .mem (key 1 (tuple a (tuple b l))) 0
def sortF (a b : N) : F := .mem (key 2 (tuple a b)) 0
def orderedF (l : N) : F := .mem (key 3 l) 0
def countF (l x n : N) : F := .mem (key 4 (tuple l (tuple x n))) 0

def clauses : F :=
  let a := nv 0
  let b := nv 1
  let c := nv 2
  let d := nv 3
  let e := nv 4
  let f := nv 5
  let g := nv 6
  let h := nv 7
  both [
    splitF .zero .zero .zero,
    .allNum (allL (allL (allL (.imp (splitF c b a) (splitF (con d c) (con d a) b))))),
    allL (mergeF .zero a a),
    allL (mergeF a .zero a),
    .allNum (allL (.allNum (allL (allL (.imp (neg (lt c e))
      (.imp (mergeF d (con c b) a) (mergeF (con e d) (con c b) (con e a)))))))),
    .allNum (allL (.allNum (allL (allL (.imp (lt c e)
      (.imp (mergeF (con e d) b a) (mergeF (con e d) (con c b) (con c a)))))))),
    sortF .zero .zero,
    .allNum (sortF (con a .zero) (con a .zero)),
    .allNum (.allNum (allL (allL (allL (allL (allL (allL
      (.imp (splitF f e d) (.imp (sortF (con h e) c) (.imp (sortF (con g d) b)
        (.imp (mergeF c b a) (sortF (con h (con g f)) a)))))))))))),
    orderedF .zero,
    .allNum (orderedF (con a .zero)),
    .allNum (.allNum (allL (.imp (neg (lt b c)) (.imp (orderedF (con b a))
      (orderedF (con c (con b a))))))),
    .allNum (countF .zero a .zero),
    .allNum (allL (.allNum (.imp (countF b c a) (countF (con c b) c (.succ a))))),
    .allNum (.allNum (allL (.allNum (.imp (neg (.eq d c))
      (.imp (countF b c a) (countF (con d b) c a))))))]

theorem clauses_iff (ν : Numbers) (σ : Sets) :
    clauses.holds ν σ ↔ Rules (σ 0) := by
  simp only [clauses,both,List.foldr,conj_iff,allL_iff,neg,Formula.holds,lt_iff,splitF,
    mergeF,sortF,orderedF,countF,con,key_val,tuple_val,nv,Num.value,push,imp_self,
    imp_false,Nat.not_lt,and_true]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩

def least (p : F) : F := .allSet (.imp clauses p)

theorem graph_iff {a b : N} (ν : Numbers) (σ : Sets) {xs ys}
    (h : a.value ν = encode xs) (k : b.value ν = encode ys) :
    (least (sortF a b)).holds ν σ ↔ ys = sort xs := by
  simp only [least,Formula.holds,clauses_iff,sortF,key_val,tuple_val,push,h,k]
  exact ⟨fun m => (sort_iff ..).mp (m _ outcomes_closed),by rintro rfl _ l; exact l.sorts _⟩

theorem order_iff {a : N} (ν : Numbers) (σ : Sets) {xs}
    (h : a.value ν = encode xs) :
    (least (orderedF a)).holds ν σ ↔ Ordered xs := by
  simp only [least,Formula.holds,clauses_iff,orderedF,key_val,push,h]
  exact ⟨fun m => (ordered_iff ..).mp (m _ outcomes_closed),fun m _ l => l.ordered _ m⟩

theorem multiplicity_iff {a : N} (ν : Numbers) (σ : Sets) {xs}
    (h : a.value ν = encode xs) (k n : N) :
    (least (countF a k n)).holds ν σ ↔ n.value ν = xs.count (k.value ν) := by
  simp only [least,Formula.holds,clauses_iff,countF,key_val,tuple_val,push,h]
  exact ⟨fun m => (count_iff ..).mp (m _ outcomes_closed),
    fun e _ l => by rw [e]; exact l.counted _ _⟩

def sameCounts : F := .allNum (.allNum
  (equiv (least (countF (nv 3) (nv 1) (nv 0))) (least (countF (nv 2) (nv 1) (nv 0)))))

theorem sameCounts_iff (ν : Numbers) (σ : Sets) (xs ys : Items) :
    sameCounts.holds (push (encode ys) (push (encode xs) ν)) σ ↔ xs.Perm ys := by
  rw [sameCounts,Formula.holds,List.perm_iff_count]
  apply forall_congr'
  intro k
  rw [Formula.holds]
  have e (n : Nat) :
      (equiv (least (countF (nv 3) (nv 1) (nv 0))) (least (countF (nv 2) (nv 1) (nv 0)))).holds
        (push n (push k (push (encode ys) (push (encode xs) ν)))) σ ↔
      (n = xs.count k ↔ n = ys.count k) := by
    rw [equiv_iff]
    apply iff_congr
    · exact multiplicity_iff (xs := xs) _ _ rfl _ _
    · exact multiplicity_iff (xs := ys) _ _ rfl _ _
  simp only [e]
  exact ⟨fun p => (p _).mp rfl,fun h _ => by rw [h]⟩

def succeeds : F := least (sortF (nv 1) (nv 0))
def statement : F := allL (conj (exL succeeds)
  (allL (.imp succeeds (conj (least (orderedF (nv 0))) sameCounts))))

theorem meaning (ν : Numbers) (σ : Sets) :
    statement.holds ν σ ↔
      ∀ xs, (∃ ys, ys = sort xs) ∧ ∀ ys, ys = sort xs → Ordered ys ∧ xs.Perm ys := by
  rw [statement,allL_iff]
  apply forall_congr'
  intro xs
  have g (ys) : succeeds.holds (push (encode ys) (push (encode xs) ν)) σ ↔ ys = sort xs :=
    graph_iff (a := nv 1) (b := nv 0) _ _ rfl rfl
  have o (ys) : (least (orderedF (nv 0))).holds (push (encode ys) (push (encode xs) ν)) σ ↔
      Ordered ys := order_iff _ _ rfl
  simp only [conj_iff,exL_iff,allL_iff,Formula.holds,g,o,sameCounts_iff]

theorem correctness : Theorem statement := by
  rw [theorem_iff,TrueInNat,meaning]
  intro xs
  exact ⟨⟨_,rfl⟩,by rintro _ rfl; exact ⟨(sort_props xs).2,(sort_props xs).1.symm⟩⟩

end ProofSTT.Algebra.Math.Sorting
