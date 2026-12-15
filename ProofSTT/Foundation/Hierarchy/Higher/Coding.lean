import ProofSTT.Foundation.Hierarchy.Maps

/-!
Semantic representation of full function types. Every member of a
carrier has a unique source meaning. A definable carrier may therefore
contain many values which themselves have no finite name. Its elements
are available to value binders regardless of whether they have names.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

structure Coding (α : Type) (i : Nat) (a : Term) where
  encode : α → Domain i
  injective : ∀ {x y}, encode x = encode y → x = y
  valid : a.valid [] i
  full : ∀ ρ z, eval ρ i a z ↔ ∃ x, z = encode x

namespace Coding
variable {α β : Type} {i j k : Nat} {a b : Term}
variable (A : Coding α i a) (B : Coding β j b)

theorem mem (ρ : Assignment) (x : α) : eval ρ i a (A.encode x) :=
  (A.full ..).mpr ⟨x,rfl⟩

theorem typed (ρ : Assignment) (x : α) {t : Term} (h : eval ρ i t = one (A.encode x)) :
    holds ρ (Term.typed i t a) := (holds_typed ..).mpr ⟨_,h,A.mem ..⟩

theorem equality (ρ : Assignment) {x y : α} {s t : Term}
    (l : eval ρ i s = one (A.encode x)) (r : eval ρ i t = one (A.encode y)) :
    holds ρ (eqv i s t) ↔ x = y := by
  rw [holds_eqv,l,r]
  exact ⟨fun h => A.injective (show one (A.encode y) (A.encode x) by rw [← h]; rfl),
    by rintro rfl; rfl⟩

theorem quantify (ρ : Assignment) (p : Term) :
    holds ρ (every i a p) ↔ ∀ x : α, holds (add (one (A.encode x)) ρ) p := by
  rw [holds_every]
  constructor
  · exact fun h x => h _ (A.mem ρ x)
  · intro h z u
    obtain ⟨x,rfl⟩ := (A.full ..).mp u
    exact h x

variable (u : Promotion i k) (v : Promotion j k)
include A B in
theorem pair_inj (x x' : α) (y y' : β) :
    Mixed.pair u v (A.encode x) (B.encode y) = Mixed.pair u v (A.encode x') (B.encode y') ↔
      x = x' ∧ y = y' := by
  rw [Mixed.pair_inj]
  exact ⟨fun h => ⟨A.injective h.1,B.injective h.2⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

def table (f : α → β) : SetAt k :=
  fun z => ∃ x, z = Mixed.pair u v (A.encode x) (B.encode (f x))

theorem row (f : α → β) (x : α) :
    atInput (table A B u v f) (u.point (A.encode x)) = one (v.point (B.encode (f x))) := by
  funext y; apply propext
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨e,m⟩ := (node_inj ..).mp h
    cases A.injective (u.inj e)
    exact m
  · rintro rfl; exact ⟨x,rfl⟩

theorem table_inj {f g : α → β} (h : table A B u v f = table A B u v g) : f = g := by
  funext x
  have e := row A B u v f x
  rw [h,row] at e
  apply B.injective; apply v.inj
  change one _ _
  rw [e]; rfl

theorem bounded (ρ : Assignment) (f : α → β) :
    table A B u v f ⊑ eval ρ k (Mixed.sum u v a b.up) := by
  rintro _ ⟨x,rfl⟩
  apply (Mixed.sum_at ..).mpr
  exact ⟨A.mem _ _,by rw [Mixed.family,eval_up]; exact B.mem ..⟩

theorem full_product (ρ : Assignment) (z : Domain (k+1)) :
    eval ρ (k+1) (Mixed.pi u v a b.up) z ↔
      ∃ f : α → β, z = Hierarchy.box (table A B u v f) := by
  rw [Mixed.full]
  constructor
  · rintro ⟨G,rfl⟩
    have output (x : α) : ∃ y, (G ⟨_,A.mem ρ x⟩).val = B.encode y := by
      apply (B.full ρ _).mp
      have m := (G ⟨_,A.mem ρ x⟩).property
      change eval (add (one (A.encode x)) ρ) j b.up _ at m
      rwa [eval_up] at m
    let f := fun x => Classical.choose (output x)
    refine ⟨f,congrArg Hierarchy.box (Ty.ext ?_ ?_)⟩
    · rintro _ ⟨⟨z,m⟩,rfl⟩
      obtain ⟨x,rfl⟩ := (A.full ..).mp m
      exact ⟨x,congrArg (Mixed.pair u v (A.encode x)) (Classical.choose_spec (output x))⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨⟨_,A.mem ρ x⟩,congrArg (Mixed.pair u v (A.encode x))
        (Classical.choose_spec (output x)).symm⟩
  · rintro ⟨f,rfl⟩
    let r := table A B u v f
    have rows : ∀ x, eval ρ i a x → ∃ y, atInput r (u.point x) = one y := by
      intro x m
      obtain ⟨w,rfl⟩ := (A.full ..).mp m
      exact ⟨_,row ..⟩
    have witness : holds (add r ρ) (Mixed.isSection u v (.var 0) a.up b.up.under) := by
      rw [Mixed.isSection,holds_meet,holds_inc,holds_every]
      simp only [holds_single,Mixed.row,eval_var,add_here,eval_up]
      refine ⟨?_,rows⟩
      rintro _ ⟨x,rfl⟩
      rw [Mixed.sum_at,eval_up,Mixed.family,eval_under,eval_up]
      exact ⟨A.mem ..,B.mem ..⟩
    have member := (Mixed.section_iff ..).mp witness
    rw [eval_var,add_here,eval_up,Mixed.under] at member
    obtain ⟨G,e⟩ := member
    exact ⟨G,congrArg Hierarchy.box e⟩

def arrow : Coding (α → β) (k+1) (Mixed.pi u v a b.up) where
  encode f := Hierarchy.box (table A B u v f)
  injective h := table_inj A B u v ((box_eq ..).mp h)
  valid := Mixed.valid_pi _ _ A.valid (valid_up B.valid i)
  full := full_product A B u v

theorem application (ρ : Assignment) {f x : Term} {F : α → β} {X : α}
    (hf : eval ρ (k+1) f = one ((arrow A B u v).encode F))
    (hx : eval ρ i x = one (A.encode X)) :
    eval ρ j (Mixed.app u v f x) = one (B.encode (F X)) :=
  v.back_single _ _ ((Term.application _ _ hf (u.singleton _ _ hx)).trans (row A B u v F X))

theorem abstraction (ρ : Assignment) {t : Term} {F : α → β}
    (h : ∀ x, eval (add (one (A.encode x)) ρ) j t = one (B.encode (F x))) :
    eval ρ (k+1) (Mixed.lam u v a t) = one ((arrow A B u v).encode F) := by
  rw [Mixed.lam,eval_box]
  apply congrArg one; apply congrArg Hierarchy.box
  apply Ty.ext
  · intro z m
    obtain ⟨x,y,rfl,n,k⟩ := (Mixed.eval_sum ..).mp m
    obtain ⟨w,rfl⟩ := (A.full ..).mp n
    rw [Mixed.family,h] at k
    cases k; exact ⟨w,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact (Mixed.sum_at ..).mpr ⟨A.mem ..,by rw [Mixed.family,h]; rfl⟩

end Coding
end ProofSTT.Foundation.Hierarchy
