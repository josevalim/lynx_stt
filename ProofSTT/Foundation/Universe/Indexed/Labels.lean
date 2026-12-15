import ProofSTT.Foundation.Universe.Indexed.Declaration

/-! Constructor dispatch reads only the stored tag and the field
package. A unique tag selects exactly one branch. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u


variable {ρ : Env.{u}} {x y a b c p q t r s f g z : Term} {v w l i j o m F G : Obj.{u}}
  {d : Decl} {k k' : Constructor} {bs : List Branch} {n : Nat}

noncomputable def mark (k : Constructor) (i x : Obj.{u}) := node i (node (runtime (.atom k.tag)) x)

@[simp] theorem mark_eq :
    mark k i v = mark k' j w ↔ i = j ∧ k.tag = k'.tag ∧ v = w := by simp [mark]

theorem index_at (A : Subset.{u}) :
    product (product A any) any (node (mark k i v) F) ↔ A i := by
  simp [mark,Ty.any]

theorem eval_alternatives (ρ : Env.{u}) (f : Constructor → Term) (ks : List Constructor) (v) :
    eval ρ (alternatives f ks) v ↔ ∃ k ∈ ks, eval ρ (f k) v := by
  unfold alternatives
  induction ks with
  | nil => simp [eval_bot,Ty.empty]
  | cons k ks ih =>
    rw [List.foldr_cons,eval_join]
    simp [Ty.join,ih]

theorem Decl.nodup (d : Decl) (ok : d.valid n) : (d.constructors.map Constructor.tag).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

theorem same_tag {ks : List Constructor} (h : (ks.map Constructor.tag).Nodup)
    (l : k ∈ ks) (r : k' ∈ ks) (e : k.tag = k'.tag) : k = k' := by
  induction ks with
  | nil => contradiction
  | cons a ks ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp l with rfl|u <;> rcases List.mem_cons.mp r with rfl|v
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨_,v,e.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨_,u,e⟩)).elim
    · exact ih h.2 u v

theorem eval_dispatch (ok : d.valid n) (l : k ∈ d.constructors)
    (e : eval ρ a = one (mark k i v)) (f : Constructor → Term) :
    eval ρ (dispatch a f d.constructors) = eval ρ (f k) := by
  have t : eval ρ (tagOf a) = one (runtime (.atom k.tag)) := proj_left (proj_right e)
  funext y
  apply propext
  simp only [dispatch,eval_alternatives,eval_select,holds_inc,tagTy,t,eval_lit,one_le,one,runtime_eq,
    Val.atom.injEq]
  exact ⟨by rintro ⟨k',p,h,u⟩; rwa [same_tag (d.nodup ok) l p h], fun u => ⟨_,l,rfl,u⟩⟩

theorem eval_label (ρ : Env.{u}) (k : Constructor) (v w) :
    family ρ k.label v w ↔ ∃ i, family ρ k.result v i ∧ w = mark k i v := by
  simp only [family,Constructor.label,tagTy,eval_prod,eval_lit,eval_var,push,product_one,mark]
  exact ⟨by rintro ⟨i,_,e,m,rfl⟩; exact ⟨_,m,e⟩,by rintro ⟨i,m,e⟩; exact ⟨_,_,e,m,rfl⟩⟩

theorem eval_labels (ρ : Env.{u}) (d : Decl) (w) :
    eval ρ d.labels w ↔ ∃ k ∈ d.constructors, ∃ v, eval ρ k.fields v ∧
      ∃ i, family ρ k.result v i ∧ w = mark k i v := by
  rw [Decl.labels,eval_alternatives]
  exact exists_congr fun k => and_congr_right fun _ =>
    exists_congr fun v => and_congr_right fun _ => eval_label ..

theorem label_at (h : family ρ k.result v = one i) : family ρ k.label v = one (mark k i v) := by
  funext w
  simp [eval_label,h,one]

theorem label_inst (h : eval ρ x = one v) (e : family ρ k.result v = one i) :
    eval ρ (k.label.inst x) = one (mark k i v) := by
  rw [eval_inst,h]; exact label_at e

end ProofSTT.Foundation.Universe.Indexed
