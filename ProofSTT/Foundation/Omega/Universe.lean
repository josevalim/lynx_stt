import ProofSTT.Foundation.Omega.Operations
import ProofSTT.Foundation.Hierarchy.Relations

/-!
Types as values with a variable rank. The universe at a rank is the
set of *all* its boxes. Decoding a collection takes the union of the
contents of its boxes, even when they have different finite ranks.
-/
namespace ProofSTT.Foundation.Omega
open Ty Term
open Hierarchy (SetAt Domain)

def restrictTo (i : Nat) (A : Subset) := carrier i ⋒ A
theorem restrict_eq (i : Nat) (A : Subset) : restrictTo i A = spread (slice i A) := by
  funext v; apply propext
  constructor
  · rintro ⟨⟨x,rfl⟩,k⟩; exact ⟨x,k,rfl⟩
  · rintro ⟨x,k,rfl⟩; exact ⟨belongs _,k⟩

def types := ex (.box (.var 0))
def universeAt (d : Term) := Term.meet (next d) types
def member (d a f : Term) := inc (boxIn d a) f
def readAt (d f : Term) := ex (select (member d.up (.var 0) f.up) (.meet d.up (.var 0)))
def decode (f : Term) := Term.iUnion numbers (readAt (rankAt (.var 0)) f.up)
def power (d a : Term) :=
  ex (select (inc (.var 0) (.meet d.up a.up)) (boxIn d.up (.var 0)))
def raise (d a : Term) :=
  Term.iUnion (.meet d a) (boxIn d.up (.var 0))
def typed (a b : Term) := Term.meet (single a) (inc a b)

theorem holds_typed (ρ a b) :
    holds ρ (typed a b) ↔ ∃ z, eval ρ a = one z ∧ eval ρ b z := by
  rw [typed,holds_both,holds_single,holds_inc]
  constructor
  · rintro ⟨⟨x,h⟩,k⟩; rw [h,Hierarchy.one_le] at k; exact ⟨x,h,k⟩
  · rintro ⟨x,h,k⟩; exact ⟨⟨x,h⟩,by rwa [h,Hierarchy.one_le]⟩

theorem types_iff (ρ v) : eval ρ types v ↔ ∃ i, ∃ X : SetAt i, v = .box i X := by
  simp only [types,eval_ex,eval_box,eval_var,push,boxes]
  constructor
  · rintro ⟨_,i,rfl⟩; exact ⟨i,_,rfl⟩
  · rintro ⟨i,X,rfl⟩; exact ⟨spread X,i,by rw [slice_spread]⟩

variable {ρ : Env} {d : Term} {i : Nat} (h : eval ρ d = carrier i)
include h

theorem universe_iff (v) : eval ρ (universeAt d) v ↔ ∃ X : SetAt i, v = .box i X := by
  simp only [universeAt,eval_meet,next_level h,Ty.meet,types_iff]
  constructor
  · rintro ⟨m,j,X,rfl⟩
    obtain rfl := Nat.succ.inj (unique m (belongs (Hierarchy.box X)))
    exact ⟨X,rfl⟩
  · rintro ⟨X,rfl⟩; exact ⟨belongs (Hierarchy.box X),i,X,rfl⟩

theorem quantify (p) : holds ρ (every (universeAt d) p) ↔
    ∀ X : SetAt i, holds (push (one (.box i X)) ρ) p := by
  simp [holds_every,universe_iff h]

theorem member_iff (a f) : holds ρ (member d a f) ↔
    eval ρ f (.box i (slice i (eval ρ a))) := by
  rw [member,holds_inc,eval_boxIn h,Hierarchy.one_le]

theorem readAt_iff (f v) : eval ρ (readAt d f) v ↔
    ∃ X : SetAt i, eval ρ f (.box i X) ∧ spread X v := by
  rw [readAt,eval_ex]
  have eq (A : Subset) : eval (push A ρ) d.up = carrier i := (eval_up ..).trans h
  simp only [eval_select,member_iff (eq _),eval_up,eval_var,push,eval_meet,h]
  constructor
  · rintro ⟨A,m,k⟩
    exact ⟨_,m,by rw [← restrict_eq]; exact k⟩
  · rintro ⟨X,m,k⟩
    exact ⟨spread X,by rwa [slice_spread],spread_in _ v k,k⟩

theorem eval_power (a v) : eval ρ (power d a) v ↔
    ∃ X : SetAt i, X ⊑ slice i (eval ρ a) ∧ v = .box i X := by
  rw [power,eval_ex]
  have eq (A : Subset) : eval (push A ρ) d.up = carrier i := (eval_up ..).trans h
  simp only [eval_select,holds_inc,eval_up,eval_var,push,eval_meet,h,eval_boxIn (eq _)]
  constructor
  · rintro ⟨A,m,rfl⟩; exact ⟨_,fun x p => (m _ p).2,rfl⟩
  · rintro ⟨X,m,rfl⟩
    refine ⟨spread X,?_,?_⟩
    · rintro _ ⟨x,p,rfl⟩; exact ⟨belongs _,m x p⟩
    · rw [slice_spread]; rfl

theorem eval_raise (a v) : eval ρ (raise d a) v ↔
    ∃ x : Domain i, eval ρ a (embed i x) ∧ v = .box i (one x) := by
  rw [raise,eval_union,eval_meet,h]
  have at_x (x : Domain i) :
      eval (push (one (embed i x)) ρ) (boxIn d.up (.var 0)) = one (.box i (one x)) := by
    rw [eval_boxIn ((eval_up ..).trans h),eval_var,push,← spread_one,slice_spread]
  constructor
  · rintro ⟨_,⟨⟨x,rfl⟩,m⟩,k⟩
    rw [at_x] at k; exact ⟨x,m,k⟩
  · rintro ⟨x,m,rfl⟩; exact ⟨_,⟨belongs _,m⟩,by rw [at_x]; rfl⟩

omit h in
theorem decode_iff (ρ f v) : eval ρ (decode f) v ↔ ∃ z, eval ρ f z ∧ contents z v := by
  have eq (n) : eval (push (one (num n)) ρ) (rankAt (.var 0)) = carrier n := rank_eq rfl
  simp only [decode,eval_union,eval_numbers]
  constructor
  · rintro ⟨_,⟨n,rfl⟩,m⟩
    rw [readAt_iff (eq n),eval_up] at m
    obtain ⟨X,u,k⟩ := m; exact ⟨_,u,k⟩
  · rintro ⟨z,m,k⟩
    cases z with
    | box j X =>
      refine ⟨_,⟨j,rfl⟩,?_⟩
      rw [readAt_iff (eq j),eval_up]; exact ⟨X,m,k⟩
    | _ => contradiction

omit h in
theorem decode_one {a : Term} {x} (u : eval ρ a = one x) : eval ρ (decode a) = contents x := by
  funext v; simp [decode_iff,u,one]

theorem unbox (a : Term) :
    eval ρ (decode (boxIn d a)) = eval ρ (.meet d a) := by
  rw [decode_one (eval_boxIn h _),eval_meet,h]; exact (restrict_eq i _).symm

theorem rebox {s} (m : holds ρ (typed s (universeAt d))) :
    eval ρ (boxIn d (decode s)) = eval ρ s := by
  obtain ⟨z,k,u⟩ := (holds_typed ..).mp m
  obtain ⟨X,rfl⟩ := (universe_iff h _).mp u
  rw [eval_boxIn h,decode_one k,contents,slice_spread,k]

theorem unraise (a : Term) :
    eval ρ (decode (raise d a)) = eval ρ (.meet d a) := by
  funext v
  simp only [decode_iff,eval_raise h,eval_meet,h,Ty.meet]
  apply propext
  constructor
  · rintro ⟨_,⟨x,m,rfl⟩,k⟩
    rw [contents,spread_one] at k
    cases k; exact ⟨belongs _,m⟩
  · rintro ⟨⟨x,rfl⟩,m⟩
    exact ⟨_,⟨x,m,rfl⟩,by rw [contents,spread_one]; rfl⟩

theorem next_universe :
    holds ρ (typed (boxIn (next d) (universeAt d)) (universeAt (next d))) := by
  rw [holds_typed,eval_boxIn (next_level h)]
  exact ⟨_,rfl,(universe_iff (next_level h) _).mpr ⟨_,rfl⟩⟩

theorem disjoint {e j z} (k : eval ρ e = carrier j) (u : eval ρ (universeAt d) z)
    (v : eval ρ (universeAt e) z) : i = j := by
  rw [universeAt,eval_meet,next_level h] at u
  rw [universeAt,eval_meet,next_level k] at v
  exact Nat.succ.inj (unique u.1 v.1)

end ProofSTT.Foundation.Omega
