import ProofSTT.Foundation.Hierarchy.Logic

/-! No primitive projection or membership test. Quantifying over the
preceding rank and comparing boxes gives union, decoding and powersets. -/
namespace ProofSTT.Foundation.Hierarchy
open Ty

def unionOf {i} (F : SetAt (i+1)) : SetAt i := fun x => ∃ A : SetAt i, F (box A) ∧ A x

@[simp] theorem union_one {i} (A : SetAt i) : unionOf (one (box A)) = A := by
  funext x; simp [unionOf,one,box_eq (i := i)]

theorem union_left {i} {A : SetAt i} {F : SetAt (i+1)} (h : F (box A)) :
    A ⊑ unionOf F := fun _ k => ⟨A,h,k⟩

theorem union_le {i} (F : SetAt (i+1)) (B : SetAt i) :
    unionOf F ⊑ B ↔ ∀ A : SetAt i, F (box A) → A ⊑ B :=
  ⟨fun h _ k x a => h x (union_left k _ a),by rintro h x ⟨A,q,k⟩; exact h A q x k⟩

namespace Term

def memberOf (i : Nat) (a f : Term) := inc (i+1) (.box a) f
def universeOf (i : Nat) := ex i (.box (.var 0))
def decodeSet (i : Nat) (f : Term) := ex i (select (memberOf i (.var 0) f.up) (.var 0))
def power (i : Nat) (a : Term) := ex i (select (inc i (.var 0) a.up) (.box (.var 0)))
def liftSet (i : Nat) (a : Term) := iUnion i a (.box (.var 0))

variable (ρ : Assignment) (i : Nat) (a b f p : Term) (z : Domain (i+1))

@[simp] theorem holds_member : holds ρ (memberOf i a f) ↔
    eval ρ (i+1) f (Hierarchy.box (eval ρ i a)) := by simp [memberOf,one_le]

@[simp] theorem eval_universe :
    eval ρ (i+1) (universeOf i) z ↔ ∃ A : SetAt i, z = Hierarchy.box A := by
  simp [universeOf,one]

@[simp] theorem eval_decode : eval ρ i (decodeSet i f) = unionOf (eval ρ (i+1) f) := by
  funext x
  simp [decodeSet,unionOf]

@[simp] theorem eval_unbox : eval ρ i (decodeSet i (.box a)) = eval ρ i a := by
  rw [eval_decode,eval_box,union_one]

theorem eval_rebox {x : Term} (h : eval ρ (i+1) x = one z)
    (u : eval ρ (i+1) (universeOf i) z) :
    eval ρ (i+1) (.box (decodeSet i x)) = eval ρ (i+1) x := by
  obtain ⟨A,rfl⟩ := (eval_universe ..).mp u
  rw [eval_box,eval_decode,h,union_one]

theorem quantification :
    holds ρ (every (i+1) (universeOf i) p) ↔
      ∀ A : SetAt i, holds (add (one (Hierarchy.box A)) ρ) p := by
  rw [holds_every]
  constructor
  · exact fun h A => h _ ((eval_universe ..).mpr ⟨A,rfl⟩)
  · intro h x u
    obtain ⟨A,rfl⟩ := (eval_universe ..).mp u
    exact h A

theorem extensionality : eval ρ (i+1) (.box a) ⊑ eval ρ (i+1) (.box b) ↔
    eval ρ i a = eval ρ i b := by rw [eval_box,eval_box,one_le]; exact box_eq _ _

@[simp] theorem eval_power :
    eval ρ (i+1) (power i a) z ↔ ∃ A : SetAt i, A ⊑ eval ρ i a ∧ z = Hierarchy.box A := by
  simp [power,one]

theorem power_le : eval ρ (i+1) (power i a) ⊑ eval ρ (i+1) (universeOf i) := by
  intro v hv
  obtain ⟨A,_,e⟩ := (eval_power ..).mp hv
  exact (eval_universe ..).mpr ⟨A,e⟩

theorem power_top : eval ρ (i+1) (power i top) = eval ρ (i+1) (universeOf i) := by
  apply Ty.ext (power_le ρ i top)
  intro x h
  obtain ⟨A,e⟩ := (eval_universe ..).mp h
  exact (eval_power ..).mpr ⟨A,fun _ _ => eval_top ρ i _,e⟩

theorem power_member (A : SetAt i) :
    eval ρ (i+1) (power i a) (Hierarchy.box A) ↔ A ⊑ eval ρ i a := by
  simp [box_eq (i := i)]

theorem subset_iff :
    eval ρ (i+1) (.box b) ⊑ eval ρ (i+1) (power i a) ↔ eval ρ i b ⊑ eval ρ i a := by
  rw [eval_box,one_le,power_member]

theorem power_order :
    eval ρ (i+1) (power i a) ⊑ eval ρ (i+1) (power i b) ↔ eval ρ i a ⊑ eval ρ i b := by
  constructor
  · intro h
    exact (power_member ..).mp (h _ ((power_member ..).mpr (Ty.refl _)))
  · intro h x k
    obtain ⟨A,w,rfl⟩ := (eval_power ..).mp k
    exact (power_member ..).mpr fun a u => h a (w a u)

theorem power_union :
    eval ρ i (decodeSet i (power i a)) = eval ρ i a := by
  rw [eval_decode]
  apply Ty.ext
  · exact (union_le ..).mpr fun A h => (power_member ..).mp h
  · exact union_left ((power_member ..).mpr (Ty.refl _))

theorem eval_lift : eval ρ (i+1) (liftSet i a) z ↔
    ∃ x, eval ρ i a x ∧ z = lift x := by simp [liftSet,lift,one]

theorem lift_order :
    eval ρ (i+1) (liftSet i a) ⊑ eval ρ (i+1) (liftSet i b) ↔ eval ρ i a ⊑ eval ρ i b := by
  constructor
  · intro h x u
    obtain ⟨y,k,e⟩ := (eval_lift ..).mp (h _ ((eval_lift ..).mpr ⟨x,u,rfl⟩))
    exact (lift_inj e).symm ▸ k
  · intro h z u
    obtain ⟨x,k,e⟩ := (eval_lift ..).mp u
    exact (eval_lift ..).mpr ⟨x,h x k,e⟩

variable {Γ : Scope} {a f : Term} {i : Nat}

theorem valid_box (h : a.valid Γ i) : a.box.valid Γ (i+1) := h
theorem valid_here (Γ : Scope) (i : Nat) : (var 0).valid (i::Γ) i := by simp [valid]
theorem valid_member (h : a.valid Γ i) (k : f.valid Γ (i+1)) :
    (memberOf i a f).valid Γ 0 := valid_inc (valid_box h) k

theorem valid_universe (Γ : Scope) (i : Nat) :
    (universeOf i).valid Γ (i+1) := valid_ex (valid_box (valid_here Γ i))

theorem valid_decode (h : f.valid Γ (i+1)) : (decodeSet i f).valid Γ i :=
  valid_ex (valid_select (valid_member (valid_here Γ i) (valid_up h i)) (valid_here Γ i))

theorem valid_power (h : a.valid Γ i) : (power i a).valid Γ (i+1) :=
  valid_ex (valid_select (valid_inc (valid_here Γ i) (valid_up h i)) (valid_box (valid_here Γ i)))

theorem valid_lift (h : a.valid Γ i) : (liftSet i a).valid Γ (i+1) := by
  simp [liftSet,valid,h]

/-- A rank can be lifted arbitrarily often in the syntax. -/
def tower (a : Term) : Nat → Term
  | 0 => a
  | j+1 => power j (tower a j)

theorem valid_tower (h : a.valid Γ 0) (n : Nat) : (tower a n).valid Γ n := by
  induction n with
  | zero => exact h
  | succ _ ih => exact valid_power ih

end Term
end ProofSTT.Foundation.Hierarchy
