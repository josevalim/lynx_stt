import ProofSTT.Foundation.Omega.Levels
import ProofSTT.Foundation.Hierarchy.Syntax

/-!
Semantic embedding of all finite ranks, simultaneously. The same
translated term works at every output rank. Intersecting with the
chosen region gives exactly the desired image in the limit domain.
-/
namespace ProofSTT.Foundation.Omega
open Ty Term
open Hierarchy (Assignment SetAt Domain)

def split (ρ : Env) : Assignment := fun n i => slice i (ρ n)
def merge (σ : Assignment) : Env := fun n v => ∃ i x, σ n i x ∧ v = embed i x

theorem split_merge (σ : Assignment) : split (merge σ) = σ := by
  funext n i x; apply propext
  constructor
  · rintro ⟨j,y,k,e⟩
    obtain rfl := unique (belongs x) (show carrier j (embed i x) from ⟨y,e⟩)
    rwa [injective _ e]
  · exact fun h => ⟨_,x,h,rfl⟩

theorem split_push (ρ : Env) {j} (X : SetAt j) :
    split (push (spread X) ρ) = Hierarchy.add X (split ρ) := by
  funext k i x
  cases k with
  | succ => rfl
  | zero =>
    by_cases h : j = i
    · subst j
      change slice i (spread X) x = Hierarchy.slot X i x
      rw [slice_spread,Hierarchy.slot_self]
    · change spread X (embed i x) = Hierarchy.slot X i x
      simp only [Hierarchy.slot,dite_eq_right h]
      exact propext ⟨fun m => False.elim (h (unique (spread_in X _ m) (belongs _))),
        fun m => False.elim m⟩

def restrict (a b : Term) := Term.meet a b
def forSets (a b : Term) := Term.all (guard (inc (.var 0) a.up) b)
def forValues (a t b : Term) := Term.iUnion (restrict a t) b

theorem eval_forSets {ρ : Env} {a : Term} {j} (h : eval ρ a = carrier j) (b v) :
    eval ρ (forSets a b) v ↔ ∀ X : SetAt j, eval (push (spread X) ρ) b v := by
  simp only [forSets,eval_all,eval_guard,holds_inc,eval_up,eval_var,push,h]
  constructor
  · exact fun k X => k _ (spread_in X)
  · intro k X l; simpa only [spread_slice l] using k (slice j X)

theorem eval_forValues {ρ : Env} {a : Term} {j} (h : eval ρ a = carrier j) (t b v) :
    eval ρ (forValues a t b) v ↔
      ∃ x : Domain j, eval ρ t (embed j x) ∧ eval (push (spread (i := j) (one x)) ρ) b v := by
  simp only [forValues,restrict,eval_union,eval_meet,h,Ty.meet,spread_one]
  constructor
  · rintro ⟨_,⟨⟨x,rfl⟩,m⟩,u⟩; exact ⟨_,m,u⟩
  · rintro ⟨x,m,u⟩; exact ⟨_,⟨belongs _,m⟩,u⟩

def translate : Hierarchy.Term → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var n => .var n
  | .join a b => .join (translate a) (translate b)
  | .meet a b => .meet (translate a) (translate b)
  | .neg a => .neg (translate a)
  | .prod a b => .prod (translate a) (translate b)
  | .arr a b => .arr (translate a) (translate b)
  | .all j b => forSets (region j) (translate b)
  | .iUnion j a b => forValues (region j) (translate a) (translate b)
  | .box t => .box (translate t)

theorem translate_valid {t : Hierarchy.Term} {Γ i} (h : t.valid Γ i) :
    (translate t).valid Γ.length := by
  induction t generalizing i Γ <;>
    simp only [Hierarchy.Term.valid,Bool.and_eq_true,beq_iff_eq] at h <;> simp only [translate,valid]
  case var => exact decide_eq_true (List.getElem?_eq_some_iff.mp h).choose
  case arr l r => exact Bool.and_eq_true_iff.mpr ⟨l h.1.2,r h.2⟩
  case box ih => cases i <;> first | contradiction | exact ih h
  case all j b ih =>
    have w : (translate b).valid (Γ.length + 1) := ih h
    simp [forSets,Term.guard,select,inc,notP,squash,truth,diff,top,valid,valid_region,w]
  case iUnion j a b l r =>
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valid_region ..,l h.1⟩,r h.2⟩
  all_goals first | rfl | (rename_i l r; exact Bool.and_eq_true_iff.mpr ⟨l h.1,r h.2⟩) |
    (rename_i ih; exact ih h)

private theorem zero_boxes (A : Subset) : slice 0 (boxes A) = Ty.empty := by
  funext x; apply propext
  constructor
  · rintro ⟨i,e⟩
    have u := congrArg height e
    rw [height_embed,height] at u; contradiction
  · exact fun m => False.elim m

theorem translate_eval (ρ : Env) (t : Hierarchy.Term) (i : Nat) :
    slice i (eval ρ (translate t)) = Hierarchy.Term.eval (split ρ) i t := by
  induction t generalizing i ρ with
  | bot | var => rfl
  | lit v =>
    cases i with
    | zero => exact funext fun x => propext (embed_eq (i := 0) (x := x) (y := v))
    | succ i =>
      funext x; apply propext
      constructor
      · intro p
        have e : embed (i+1) x = embed 0 v := p
        exact Nat.succ_ne_zero _ (unique (belongs x) ⟨_,e⟩)
      · exact fun e => False.elim e
  | join a b l r | meet a b l r =>
    rw [Hierarchy.Term.eval,← l,← r]; rfl
  | neg a k => rw [Hierarchy.Term.eval,← k]; rfl
  | prod a b l r => rw [translate,eval_prod,slice_product,l,r]; rfl
  | arr a b l r =>
    cases i with
    | zero => rw [translate,eval_arr,arrow,slice_spread,l,r]; rfl
    | succ i =>
      funext x; apply propext
      exact ⟨fun h => Nat.succ_ne_zero _
        (unique (belongs x) (spread_in (i := 0) (ordinary _ _) _ h)),fun h => False.elim h⟩
  | box a k =>
    cases i with
    | zero => exact zero_boxes _
    | succ i => rw [translate,eval_box,slice_boxes,k]; rfl
  | all j b k =>
    funext x; apply propext
    rw [slice,translate,eval_forSets (region_eq _ _)]
    apply forall_congr'
    intro X
    exact (congrFun (k (push (spread X) ρ) i) x).to_iff.trans (by rw [split_push])
  | iUnion j a b l r =>
    funext x; apply propext
    rw [slice,translate,eval_forValues (region_eq _ _)]
    apply exists_congr
    intro z
    exact and_congr (congrFun (l ρ j) z).to_iff
      ((congrFun (r (push (spread (i := j) (one z)) ρ) i) x).to_iff.trans (by rw [split_push]))

def atRank (i : Nat) (t : Hierarchy.Term) := restrict (region i) (translate t)

theorem valid_at {t : Hierarchy.Term} {Γ i} (h : t.valid Γ i) :
    (atRank i t).valid Γ.length := Bool.and_eq_true_iff.mpr ⟨valid_region ..,translate_valid h⟩

theorem eval_at (ρ : Env) (i : Nat) (t : Hierarchy.Term) :
    eval ρ (atRank i t) = spread (Hierarchy.Term.eval (split ρ) i t) := by
  rw [atRank,restrict,eval_meet,region_eq,← translate_eval]
  funext v; apply propext
  constructor
  · rintro ⟨⟨x,rfl⟩,k⟩; exact ⟨x,k,rfl⟩
  · rintro ⟨x,k,rfl⟩; exact ⟨belongs _,k⟩

theorem inclusion (i : Nat) (a b : Hierarchy.Term) :
    (∀ ρ, eval ρ (atRank i a) ⊑ eval ρ (atRank i b)) ↔
     ∀ σ, Hierarchy.Term.eval σ i a ⊑ Hierarchy.Term.eval σ i b := by
  constructor
  · intro h σ
    have k := h (merge σ)
    rw [eval_at,eval_at,split_merge] at k
    intro x p
    have e := k _ ⟨x,p,rfl⟩
    obtain ⟨y,m,q⟩ := e
    rwa [injective _ q]
  · intro h ρ
    rw [eval_at,eval_at]
    rintro _ ⟨x,m,rfl⟩
    exact ⟨x,h _ _ m,rfl⟩

end ProofSTT.Foundation.Omega
