import ProofSTT.Foundation.Omega.Reduction.Structure

/-!
For the numerical reduction, all runtime values will be represented
by numbers. The abstract boxes may use all remaining non-pair leaves
except []. The bijection used in the proof never enters the syntax.
-/
namespace ProofSTT.Foundation.Omega.Pure
open Ty Reduction
open Hierarchy (SetAt)

theorem match_labels {α β : Type u} {f : α → β} {g : β → α}
    (l : Function.Injective f) (r : Function.Injective g) :
    ∃ h : α → β, Function.Injective h ∧ Function.Surjective h := by
  let F : Ty.Operator α := {
    step := fun X a => ∀ b, a = g b → ∃ x, X x ∧ b = f x
    mono := by
      intro A B s a m b h
      obtain ⟨x,k,e⟩ := m b h
      exact ⟨x,s x k,e⟩ }
  let R (a : α) (b : β) := (F.mu a ∧ b = f a) ∨ (¬ F.mu a ∧ a = g b)
  have total (a : α) : ∃ b, R a b := by
    by_cases h : F.mu a
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    · apply Classical.byContradiction
      intro u
      apply h
      apply F.fold
      intro b e
      exact False.elim (u ⟨b,.inr ⟨h,e⟩⟩)
  let h a := Classical.choose (total a)
  have p (a) : R a (h a) := Classical.choose_spec (total a)
  have link (a b) (m : F.mu a) (e : h b = f a) (k : b = g (h b)) : F.mu b := by
    apply F.fold
    intro w q
    exact ⟨a,m,(r (q.symm.trans k)).trans e⟩
  refine ⟨h,?_,?_⟩
  · intro a b e
    rcases p a with ⟨i,u⟩|⟨i,u⟩ <;> rcases p b with ⟨j,v⟩|⟨j,v⟩
    · exact l (u.symm.trans (e.trans v))
    · exact False.elim (j (link _ _ i (e.symm.trans u) v))
    · exact False.elim (i (link _ _ j (e.trans v) u))
    · exact u.trans ((congrArg g e).trans v.symm)
  · intro b
    by_cases m : F.mu (g b)
    · obtain ⟨x,k,hx⟩ := F.unfold _ m b rfl
      exact ⟨x,((p x).resolve_right (fun v => v.1 k)).2.trans hx.symm⟩
    · exact ⟨g b,r ((p (g b)).resolve_left (fun v => m v.1)).2.symm⟩

abbrev Boxes := (i : Nat) × SetAt i
def unused : Subset := Atom ⋒ ∼ₜ one (runtime .nil)
abbrev Leaves := {z : Obj // unused z}

def label (x : Boxes) : Leaves := ⟨.box x.1 x.2,trivial,by intro h; contradiction⟩

theorem label_inj : Function.Injective label := by
  rintro ⟨i,X⟩ ⟨j,Y⟩ k
  have e : Obj.box i X = .box j Y := congrArg Subtype.val k
  cases e; rfl

theorem numbered (x : Leaves) : ∃ t : Boxes, spread t.2 = one x.val := by
  obtain ⟨i,y,h⟩ := atom_has_level x.property.1
  refine ⟨⟨i,one y⟩,?_⟩
  funext z; apply propext
  constructor
  · rintro ⟨w,e,u⟩; exact u.trans ((congrArg (embed i) (show w = y from e)).trans h.symm)
  · rintro rfl; exact ⟨y,rfl,h⟩

noncomputable def number (x : Leaves) : Boxes := Classical.choose (numbered x)

theorem number_inj : Function.Injective number := by
  have e (x) : spread (number x).2 = one x.val := Classical.choose_spec (numbered x)
  intro x y k
  apply Subtype.ext
  exact (show one y.val x.val by rw [← e,k.symm, e]; rfl)

noncomputable def labels : Boxes → Leaves :=
  Classical.choose (match_labels label_inj number_inj)

noncomputable def anonymous (x : Boxes) : Obj := (labels x).val

theorem label_frame : Frame anonymous unused := by
  have h : Function.Injective labels ∧ Function.Surjective labels :=
    Classical.choose_spec (match_labels label_inj number_inj)
  refine ⟨fun _ _ k => h.1 (Subtype.ext k),fun x => (labels x).property,?_⟩
  intro z m
  obtain ⟨x,u⟩ := h.2 ⟨z,m⟩
  exact ⟨x,congrArg Subtype.val u.symm⟩

end ProofSTT.Foundation.Omega.Pure
