import ProofSTT.Foundation.Hierarchy.Relations

/-!
Iterated element lifting. Moving a type to a higher rank maps each
element to a boxed singleton. Boxing the whole type instead would
collapse it to one point. Complement must be relativized to the image.
-/
namespace ProofSTT.Foundation.Hierarchy
open Ty Term

inductive Promotion (i : Nat) : Nat → Type where
  | id : Promotion i i
  | step {k : Nat} (lower : Promotion i k) : Promotion i (k+1)

namespace Promotion
variable {i j k : Nat}

def iterate (i : Nat) : (n : Nat) → Promotion i (i+n)
  | 0 => .id
  | n+1 => .step (iterate i n)

def ofLE (h : i ≤ j) : Promotion i j :=
  (Nat.add_sub_of_le h) ▸ iterate i (j-i)

def left (i j : Nat) : Promotion i (max i j) := ofLE (Nat.le_max_left ..)
def right (i j : Nat) : Promotion j (max i j) := ofLE (Nat.le_max_right ..)

def point : {k : Nat} → Promotion i k → Domain i → Domain k
  | _, .id, x => x
  | _, .step p, x => lift (p.point x)

def send : {k : Nat} → Promotion i k → Term → Term
  | _, .id, a => a
  | _, .step (k := k) p, a => liftSet k (p.send a)

def back : {k : Nat} → Promotion i k → Term → Term
  | _, .id, a => a
  | _, .step (k := k) p, a => p.back (decodeSet k a)

variable (p : Promotion i k)

theorem inj {x y : Domain i} (h : p.point x = p.point y) : x = y := by
  induction p with
  | id => exact h
  | step _ ih => exact ih (lift_inj h)

include p in
theorem le : i ≤ k := by
  induction p with
  | id => exact Nat.le_refl _
  | step _ ih => exact Nat.le_succ_of_le ih

theorem unique (q : Promotion i k) : p = q := by
  induction p with
  | id =>
    generalize h : i = k at q
    cases q with
    | id => rfl
    | step r => have := r.le; omega
  | step r ih =>
    cases q with
    | id => have := r.le; omega
    | step t => rw [ih t]

variable {Γ : Scope} {a : Term}

theorem valid_send (h : a.valid Γ i) : (p.send a).valid Γ k := by
  induction p with
  | id => exact h
  | step _ ih => exact valid_lift ih

theorem valid_back (h : a.valid Γ k) : (p.back a).valid Γ i := by
  induction p generalizing a with
  | id => exact h
  | step _ ih => exact ih (valid_decode h)

variable (ρ : Assignment) (a b : Term)

theorem image (z : Domain k) :
    eval ρ k (p.send a) z ↔ ∃ x, eval ρ i a x ∧ z = p.point x := by
  induction p with
  | id => simp [send,point]
  | step r ih =>
    rw [send,eval_lift]
    constructor
    · rintro ⟨y,h,rfl⟩
      obtain ⟨x,m,rfl⟩ := (ih _).mp h
      exact ⟨x,m,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨_,(ih _).mpr ⟨x,h,rfl⟩,rfl⟩

theorem at_point (x : Domain i) : eval ρ k (p.send a) (p.point x) ↔ eval ρ i a x := by
  rw [image]
  exact ⟨by rintro ⟨y,m,e⟩; exact (p.inj e).symm ▸ m,fun m => ⟨x,m,rfl⟩⟩

theorem singleton {x : Domain i} (h : eval ρ i a = one x) :
    eval ρ k (p.send a) = one (p.point x) := by
  funext z; simp [image,h,one]

theorem back_single {x : Domain i} (h : eval ρ k a = one (p.point x)) :
    eval ρ i (p.back a) = one x := by
  induction p generalizing a with
  | id => exact h
  | step r ih =>
    rw [back]
    apply ih
    rw [eval_decode,h]
    exact union_one _

theorem back_congr {s t : Term} {σ : Assignment} (h : eval ρ k s = eval σ k t) :
    eval ρ i (p.back s) = eval σ i (p.back t) := by
  induction p generalizing s t with
  | id => exact h
  | step r ih =>
    rw [back,back]; apply ih; rw [eval_decode,eval_decode,h]

theorem recover : eval ρ i (p.back (p.send a)) = eval ρ i a := by
  induction p with
  | id => rfl
  | step r ih =>
    rw [send,back,← ih]
    apply back_congr
    rw [eval_decode]
    funext y; apply propext
    constructor
    · rintro ⟨A,h,m⟩
      obtain ⟨x,n,e⟩ := (eval_lift ..).mp h
      have u := (box_eq ..).mp e
      subst A
      cases m; exact n
    · intro h
      exact ⟨one y,(eval_lift ..).mpr ⟨y,h,rfl⟩,rfl⟩

theorem order : eval ρ k (p.send a) ⊑ eval ρ k (p.send b) ↔ eval ρ i a ⊑ eval ρ i b := by
  constructor
  · intro h x m; exact (p.at_point ..).mp (h _ ((p.at_point ..).mpr m))
  · intro h z m
    obtain ⟨x,u,rfl⟩ := (p.image ..).mp m
    exact (p.at_point ..).mpr (h x u)

theorem relative_complement :
    eval ρ k (p.send (.neg a)) = eval ρ k (diff (p.send top) (p.send a)) := by
  funext x; apply propext
  rw [eval_diff]
  constructor
  · intro m
    obtain ⟨v,h,rfl⟩ := (p.image ..).mp m
    exact ⟨(p.at_point ..).mpr (eval_top _ _ _),fun q => h ((p.at_point ..).mp q)⟩
  · rintro ⟨h,n⟩
    obtain ⟨v,_,rfl⟩ := (p.image ..).mp h
    exact (p.at_point ..).mpr (fun m => n ((p.at_point ..).mpr m))

end Promotion
end ProofSTT.Foundation.Hierarchy
