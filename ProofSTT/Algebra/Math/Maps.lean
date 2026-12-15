import ProofSTT.Algebra.Data

/-! Finite maps with natural keys and arbitrary values. Shadowing is
intentional. The result uses [] for absence and [v] for presence. -/
namespace ProofSTT.Algebra.Program

/-- Branch on whether the first result is a pair while retaining the input. -/
def casePair (test yes no : Program) : Program :=
  .thenDo (.pair test .input) (.fold (.thenDo .second no) (.thenDo param yes))

theorem case_nil (test yes no : Program) (v : Val) (e : test.run v = .nil) :
    (casePair test yes no).run v = no.run v := by
  rw [casePair,run,run,run,e,fold_nil]; rfl

theorem case_cons (test yes no : Program) (v : Val) {x y : Val} (e : test.run v = .cons x y) :
    (casePair test yes no).run v = yes.run v := by
  rw [casePair,run,run,run,e,fold_cons]; rfl

def ifLE (a b yes no : Program) : Program :=
  casePair (.thenDo (.pair b a) sub) no yes

theorem le_run (a b yes no : Program) (v : Val) {x y : Nat}
    (h : a.run v = T.encode x) (k : b.run v = T.encode y) :
    (ifLE a b yes no).run v = if x ≤ y then yes.run v else no.run v := by
  have cmp : (thenDo (.pair b a) sub).run v = T.encode (x-y) := by
    change sub.run (.cons (b.run v) (a.run v)) = _
    rw [k,h,run_sub]
  rw [ifLE]
  split
  · rename_i u
    exact case_nil _ _ _ _ (by rw [cmp,Nat.sub_eq_zero_of_le u]; rfl)
  · rename_i u
    cases e : x-y with
    | zero => omega
    | succ n => rw [e] at cmp; exact case_cons _ _ _ _ cmp

def ifEq (a b yes no : Program) : Program := ifLE a b (ifLE b a yes no) no

theorem eq_run (a b yes no : Program) (v : Val) {x y : Nat}
    (h : a.run v = T.encode x) (k : b.run v = T.encode y) :
    (ifEq a b yes no).run v = if x = y then yes.run v else no.run v := by
  rw [ifEq,le_run _ _ _ _ _ h k,le_run _ _ _ _ _ k h]
  split <;> split <;> (try split) <;> first | rfl | omega

end ProofSTT.Algebra.Program

namespace ProofSTT.Algebra.Math.Maps
open Ty Program

abbrev Dict := List (Nat × Val)
def entry (p : Nat × Val) := Val.cons (T.encode p.1) p.2
def encode (l : Dict) := encodeList (l.map entry)

def find (k : Nat) : Dict → Val
  | [] => .nil
  | (n,v)::xs => if n = k then .cons v .nil else find k xs

def entryTy : T := .prod T.nat T.top
def mapTy := T.listOf entryTy
def updateTy := T.prod mapTy entryTy

def getStep := ifEq (.thenDo .first .first) param (.pair (.thenDo .first .second) .nil) ih
def get : Program := .fold .nil getStep
def put : Program := .pair .second .first

theorem get_run (l : Dict) (k : Nat) :
    get.run (.cons (encode l) (T.encode k)) = find k l := by
  induction l with
  | nil => rw [get,encode,List.map_nil,encodeList,fold_nil]; rfl
  | cons p xs i =>
    obtain ⟨n,v⟩ := p
    rw [get,encode,List.map_cons,encodeList,fold_cons,getStep,
      eq_run _ _ _ _ _ (x := n) (y := k) rfl rfl,find]
    split
    · rfl
    · exact i

theorem put_run (l : Dict) (k : Nat) (v : Val) :
    put.run (.cons (encode l) (entry (k,v))) = encode ((k,v)::l) := rfl

theorem entries (ρ : Model) (v : Val) : mapTy.den ρ v ↔ ∃ l, v = encode l := by
  rw [mapTy,Guarded.list_agrees]
  constructor
  · apply lists.induction
    · exact ⟨[],rfl⟩
    · rintro e _ a _ ⟨l,rfl⟩
      cases e <;> try contradiction
      obtain ⟨n,rfl⟩ := (T.nat_den ..).mp a.1
      rename_i y
      exact ⟨(n,y)::l,rfl⟩
  · rintro ⟨l,rfl⟩
    induction l with
    | nil => exact lists.nil _
    | cons p l i => exact lists.cons (x := entry p) ⟨(T.nat_den ..).mpr ⟨p.1,rfl⟩,fun h => h⟩ i

theorem input (ρ : Model) (v : Val) (h : updateTy.den ρ v) :
    ∃ l k y, v = .cons (encode l) (entry (k,y)) := by
  cases v <;> try contradiction
  rename_i a p
  obtain ⟨l,rfl⟩ := (entries ..).mp h.1
  have hp := h.2
  cases p <;> try contradiction
  obtain ⟨k,rfl⟩ := (T.nat_den ..).mp hp.1
  exact ⟨l,k,_,rfl⟩

def same : T := equation updateTy
  (.thenDo (.pair put (.thenDo .second .first)) get)
  (.pair (.thenDo .second .second) .nil)

theorem read_after_write (ρ : Model) : T.top.den ρ ⊑ same.den ρ := by
  intro v _
  rw [same,equation_iff]
  intro a m
  obtain ⟨l,k,y,rfl⟩ := input ρ a m
  change get.run (.cons (encode ((k,y)::l)) (T.encode k)) = .cons y .nil
  simp [get_run,find]

def otherTy := T.sigma updateTy (.meet T.nat (.neg (T.var 0).second.first))
def other : T := equation otherTy
  (.thenDo (.pair (.thenDo .first put) .second) get)
  (.thenDo (.pair (.thenDo .first .first) .second) get)

theorem read_other (ρ : Model) : T.top.den ρ ⊑ other.den ρ := by
  intro v _
  rw [other,equation_iff]
  intro a m
  obtain ⟨z,x,rfl,u,h,n⟩ := (T.den_sigma ..).mp m
  obtain ⟨l,k,y,rfl⟩ := input ρ z u
  obtain ⟨j,rfl⟩ := (T.nat_den ..).mp h
  have ne : k ≠ j := by
    rintro rfl
    apply n
    apply (T.den_first ..).mpr
    exact ⟨y,(T.den_second ..).mpr ⟨encode l,rfl⟩⟩
  change get.run (.cons (encode ((k,y)::l)) (T.encode j)) =
      get.run (.cons (encode l) (T.encode j))
  simp [get_run,find,ne]

end ProofSTT.Algebra.Math.Maps
