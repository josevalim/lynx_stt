import ProofSTT.Foundation.Hierarchy.Reals

/-!
Arbitrary families of Dedekind reals, and their least upper bounds.
The family variable ranges over a full powerset. There is no enumeration
or countability hypothesis on its elements.
-/
namespace ProofSTT.Foundation.Hierarchy.Reals
open Term Ty Algebra.Math.Cuts

abbrev Real := { P : Pred // Cut P }
def collection (F : Ty Real) : SetAt 1 := fun z => ∃ r : Real, F r ∧ z = val r.val
def setsOfReals := power 1 reals

theorem collect_real (F : Ty Real) (r : Real) : collection F (val r.val) ↔ F r := by
  constructor
  · rintro ⟨s,h,e⟩
    exact (Subtype.ext (val_inj e) : r = s).symm ▸ h
  · exact fun h => ⟨r,h,rfl⟩

theorem injective {F G : Ty Real} (h : collection F = collection G) : F = G := by
  funext r
  apply propext
  rw [← collect_real F r,← collect_real G r,h]

variable (ρ : Assignment)

theorem bounded_by_reals (F : Ty Real) : collection F ⊑ eval ρ 1 reals := by
  rintro _ ⟨r,_,rfl⟩; exact (eval_val ..).mpr r.property

theorem full (C : SetAt 1) : C ⊑ eval ρ 1 reals ↔ ∃ F, C = collection F := by
  constructor
  · intro h
    refine ⟨fun r => C (val r.val),Ty.ext ?_ ?_⟩
    · intro z k
      obtain ⟨P,u,rfl⟩ := (eval_reals ..).mp (h z k)
      exact ⟨⟨P,u⟩,k,rfl⟩
    · rintro _ ⟨_,u,rfl⟩; exact u
  · rintro ⟨F,rfl⟩; exact bounded_by_reals ρ F

theorem valid_sets (Γ : Scope) : setsOfReals.valid Γ 2 := valid_power (valid_reals Γ)

theorem all_collections (z : Domain 2) :
    eval ρ 2 setsOfReals z ↔ ∃ F : Ty Real, z = Hierarchy.box (collection F) := by
  rw [setsOfReals,eval_power]
  constructor
  · rintro ⟨C,h,rfl⟩
    obtain ⟨F,rfl⟩ := (full ..).mp h
    exact ⟨F,rfl⟩
  · rintro ⟨F,rfl⟩; exact ⟨_,bounded_by_reals ρ F,rfl⟩

theorem quantify_collections (p : Term) :
    holds ρ (every 2 setsOfReals p) ↔
      ∀ F : Ty Real, holds (add (i := 2) (one (Hierarchy.box (collection F))) ρ) p := by
  rw [holds_every]
  constructor
  · exact fun h F => h _ ((all_collections ..).mpr ⟨F,rfl⟩)
  · intro h z e
    obtain ⟨F,rfl⟩ := (all_collections ..).mp e
    exact h F

def unionCut (F : Ty Real) : Pred := fun x => ∃ r : Real, F r ∧ r.val x

theorem union_collection (F : Ty Real) : unionOf (collection F) = code (unionCut F) := by
  apply Ty.ext
  · rintro z ⟨A,⟨r,m,e⟩,u⟩
    have := (box_eq (i := 0) A (code r.val)).mp e
    subst A
    obtain ⟨x,rfl,h⟩ := u
    exact ⟨x,rfl,r,m,h⟩
  · rintro z ⟨x,rfl,r,m,h⟩
    exact ⟨code r.val,⟨r,m,rfl⟩,x,rfl,h⟩

theorem union_bound (F : Ty Real) (P : Pred) :
    unionOf (collection F) ⊑ code P ↔ ∀ r : Real, F r → r.val ⊑ P := by
  rw [union_collection,code_order]
  exact ⟨fun h r u x m => h x ⟨r,u,m⟩,by rintro h x ⟨r,u,m⟩; exact h r u x m⟩

/-- The nonempty family supplies a member. The bound supplies a missing
rational, and both downward closure and roundness are inherited locally. -/
theorem union_cut {F : Ty Real} (h : ∃ r, F r)
    (k : ∃ b : Real, ∀ r : Real, F r → r.val ⊑ b.val) : Cut (unionCut F) := by
  obtain ⟨r,m⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨x,hx⟩ := r.property.1
  obtain ⟨y,hy⟩ := b.property.2.1
  refine ⟨⟨x,r,m,hx⟩,?_,?_,?_⟩
  · exact ⟨y,by rintro ⟨s,l,p⟩; exact hy (hb s l _ p)⟩
  · rintro a c u ⟨s,l,p⟩
    exact ⟨s,l,s.property.2.2.1 a c u p⟩
  · rintro a ⟨s,l,p⟩
    obtain ⟨c,q,u⟩ := s.property.2.2.2 a p
    exact ⟨c,⟨s,l,q⟩,u⟩

def le (x y : Term) := inc 0 (decodeSet 0 x) (decodeSet 0 y)
def upper (f y : Term) := every 1 f (le (.var 0) y.up)
def bounded (f : Term) := Term.iUnion 1 reals (upper f.up (.var 0))
def least (f s : Term) := Term.meet (inc 1 s reals) (.meet (upper f s)
  (every 1 reals (imp (upper f.up (.var 0)) (le s.up (.var 0)))))
def sup (f : Term) := Term.box (decodeSet 0 f)
def lub (f : Term) := imp (squash 1 f) (imp (bounded f) (least f (sup f)))

/-- Quantify over actual elements of the level-two powerset. -/
def completeness := every 2 setsOfReals (lub (decodeSet 1 (.var 0)))

theorem valid_le {Γ : Scope} {x y : Term} (h : x.valid Γ 1) (k : y.valid Γ 1) :
    (le x y).valid Γ 0 := valid_inc (valid_decode h) (valid_decode k)

theorem valid_upper {Γ : Scope} {x y : Term} (h : x.valid Γ 1) (k : y.valid Γ 1) :
    (upper x y).valid Γ 0 := valid_every h (valid_le (valid_here Γ 1) (valid_up k 1))

theorem valid_imp {Γ : Scope} {p q : Term} (h : p.valid Γ 0) (k : q.valid Γ 0) :
    (imp p q).valid Γ 0 := by simp [imp,notP,diff,truth,Term.valid,h,k]

theorem valid_lub {Γ : Scope} {f : Term} (h : f.valid Γ 1) : (lub f).valid Γ 0 := by
  have b := valid_upper (valid_up h 1) (valid_here Γ 1)
  have s : (sup f).valid Γ 1 := valid_box (valid_decode h)
  unfold lub
  apply valid_imp
  · exact Bool.and_eq_true_iff.mpr ⟨h,rfl⟩
  apply valid_imp
  · exact Bool.and_eq_true_iff.mpr ⟨valid_reals Γ,b⟩
  exact Bool.and_eq_true_iff.mpr ⟨valid_inc s (valid_reals Γ),
    Bool.and_eq_true_iff.mpr ⟨valid_upper h s,valid_every (valid_reals Γ)
      (valid_imp b (valid_le (valid_up s 1) (valid_here Γ 1)))⟩⟩

theorem valid : completeness.valid [] 0 :=
  valid_every (valid_sets []) (valid_lub (valid_decode (valid_here [] 2)))

theorem le_iff {a b : Term} {P Q : Pred} (h : eval ρ 1 a = one (val P))
    (k : eval ρ 1 b = one (val Q)) : holds ρ (le a b) ↔ P ⊑ Q := by
  rw [le,holds_inc,eval_decode,eval_decode,h,k,val,val,union_one,union_one,code_order]

theorem upper_iff {f b : Term} {F : Ty Real} {Q : Pred}
    (h : eval ρ 1 f = collection F) (k : eval ρ 1 b = one (val Q)) :
    holds ρ (upper f b) ↔ ∀ r : Real, F r → r.val ⊑ Q := by
  rw [upper,holds_every,h]
  constructor
  · intro u r m
    exact (le_iff _ (a := .var 0) (P := r.val) (by simp) ((eval_up ..).trans k)).mp
      (u _ ⟨r,m,rfl⟩)
  · rintro u _ ⟨r,m,rfl⟩
    exact (le_iff _ (P := r.val) (by simp) ((eval_up ..).trans k)).mpr (u r m)

theorem bounded_iff {f : Term} {F : Ty Real} (h : eval ρ 1 f = collection F) :
    holds ρ (bounded f) ↔ ∃ b : Real, ∀ r : Real, F r → r.val ⊑ b.val := by
  rw [bounded,holds_some]
  constructor
  · rintro ⟨z,m,k⟩
    obtain ⟨Q,p,rfl⟩ := (eval_reals ..).mp m
    exact ⟨⟨Q,p⟩,(upper_iff _ ((eval_up ..).trans h) (b := .var 0) (Q := Q) (by simp)).mp k⟩
  · rintro ⟨b,k⟩
    exact ⟨val b.val,(eval_val ..).mpr b.property,
      (upper_iff _ ((eval_up ..).trans h) (Q := b.val) (by simp)).mpr k⟩

theorem sup_eq {f : Term} {F : Ty Real} (h : eval ρ 1 f = collection F) :
    eval ρ 1 (sup f) = one (val (unionCut F)) := by
  rw [sup,eval_box,eval_decode,h,union_collection]; rfl

theorem lub_holds {f : Term} {F : Ty Real} (h : eval ρ 1 f = collection F) : holds ρ (lub f) := by
  rw [lub,holds_imp,holds_squash,h,holds_imp,bounded_iff _ h,least,holds_meet,holds_inc,
    holds_meet,upper_iff _ h (sup_eq _ h),holds_every]
  rintro ⟨_,r,m,rfl⟩ k
  have g := union_cut ⟨r,m⟩ k
  refine ⟨?_,fun a u x v => ⟨a,u,v⟩,?_⟩
  · rw [sup_eq _ h,one_le,eval_val]; exact g
  · intro z hz
    obtain ⟨Q,_,rfl⟩ := (eval_reals ..).mp hz
    rw [holds_imp,upper_iff _ ((eval_up ..).trans h) (Q := Q) (by simp),
      le_iff _ ((eval_up ..).trans (sup_eq _ h)) (Q := Q) (by simp)]
    rintro u _ ⟨s,p,q⟩
    exact u s p _ q

theorem complete : holds ρ completeness := by
  rw [completeness,quantify_collections]
  intro F
  apply lub_holds _ (F := F)
  rw [eval_decode,eval_var,add_here,union_one]

end ProofSTT.Foundation.Hierarchy.Reals
