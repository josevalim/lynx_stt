import ProofSTT.Foundation.Universe.Size.Table

/-! Reconstruction uses structural induction on one side and
determinacy of the path on the other. The indexing of children is
arbitrary and need not be canonical. -/
namespace ProofSTT.Foundation.Universe.Size
open Ty
universe u

variable {A D S : Subset.{u}} {x y z p d l : Obj.{u}}

def Agree (D : Subset.{u}) (x y : Obj.{u}) : Prop :=
  ∀ p l, Trace D x p l ↔ Trace D y p l

theorem Agree.symm (e : Agree D x y) : Agree D y x := fun p l => (e p l).symm

theorem Agree.label (e : Agree D x y) (t : Label x l) : Label y l :=
  Trace.root.mp ((e _ _).mp (.here t))

theorem Agree.child {a b} (e : Agree D x y) (g : Edge D x d a) (h : Edge D y d b) :
    Agree D a b := by
  intro p l
  have move {x y a b} (m : Agree D x y) (j : Edge D x d a) (k : Edge D y d b)
      (t : Trace D a p l) : Trace D b p l := by
    obtain ⟨_,u,v⟩ := Trace.child.mp ((m _ _).mp (.step j t))
    exact (u.det k) ▸ v
  exact ⟨move e g h,move e.symm h g⟩

theorem Agree.reach {a} (e : Agree D x y) (g : Edge D x d a) :
    ∃ b, Edge D y d b ∧ Agree D a b := by
  obtain ⟨_,t⟩ := Label.exists a
  obtain ⟨b,h,_⟩ := Trace.child.mp ((e _ _).mp (.step g (.here t)))
  exact ⟨b,h,e.child g h⟩

theorem Bounded.reconstruct (c : Bounded S D) (p : S x) (q : S y)
    (e : Agree D x y) : x = y := by
  induction x using structural generalizing y with
  | l a h => exact (Label.leaf h (e.label (.inl ⟨a,h,rfl,rfl⟩))).symm
  | p a b l r =>
    obtain ⟨u,v,rfl⟩ := Label.pair (e.label (.inr (.inl ⟨a,b,rfl,rfl⟩)))
    exact node_eq.mpr
      ⟨l (c.pair p).1 (c.pair q).1 (e.child (Edge.at_left ..) (Edge.at_left ..)),
       r (c.pair p).2 (c.pair q).2 (e.child (Edge.at_right ..) (Edge.at_right ..))⟩
  | g I f ih =>
    have t : codes (group f) := ⟨_,isGroup _⟩
    have r := Label.group (e.label (.inr (.inr ⟨t,rfl⟩)))
    have eq {a b} (h : contents (group f) a) (k : contents y b)
        (d : Agree D a b) : a = b := by
      have m := c.descend p _ h
      rw [contents_group] at h
      obtain ⟨i,rfl⟩ := h
      exact ih i m (c.descend q _ k) d
    suffices w : contents (group f) = contents y by
      exact box_unique (box_contents t) (w.symm ▸ box_contents r)
    apply Ty.ext
    · intro a h
      obtain ⟨_,g⟩ := c.reaches p h
      obtain ⟨_,k,d⟩ := e.reach g
      exact (eq h (k.member r) d).symm ▸ k.member r
    · intro b k
      obtain ⟨_,g⟩ := c.reaches q k
      obtain ⟨_,h,d⟩ := e.symm.reach g
      exact (eq (h.member t) k d.symm) ▸ h.member t

theorem Bounded.table_inj (c : Bounded S D) (p : S x) (q : S y)
    (e : table D x = table D y) : x = y := by
  apply c.reconstruct p q
  intro a b; rw [← table_at,e,table_at]

/-- Every definable candidate table may have arbitrary entries on
objects outside S. Within S only its restriction to B is observed. -/
def Separates (S B R : Subset.{u}) :=
  ∀ x, S x → ∀ y, S y → (∀ z, B z → (R (node x z) ↔ R (node y z))) → x = y

theorem Bounded.separate (c : Bounded S D) :
    Separates S (space D) (sums any (table D)) := by
  intro x p y q e
  apply c.table_inj p q
  funext z; apply propext
  have k : space D z → (table D x z ↔ table D y z) :=
    fun m => by simpa [Ty.any] using e _ m
  exact ⟨fun t => (k (table_bound _ _ _ t)).mp t,fun t => (k (table_bound _ _ _ t)).mpr t⟩

theorem Separates.fits {B R} (e : Separates S B R) (k : IsSmall B) :
    Fits S (power B) := by
  let row (a : Obj.{u}) := B ⋒ fiber R a
  have t (a) : IsSmall (row a) := k.sub (fun _ m => m.1)
  let f (a : Subtype S) : Subtype (power B) :=
    ⟨(t a).code,_,fun _ m => m.1,(t a).witness⟩
  refine ⟨f,fun a b d => Subtype.ext (e _ a.property _ b.property ?_)⟩
  have r : row a = row b := (IsSmall.eq (t a) (t b)).mp (congrArg Subtype.val d)
  intro z h
  have s := iff_of_eq (congrFun r z)
  simpa only [row,meet,fiber,h,true_and] using s

theorem Bounded.small (h : Bounded S D) (p : IsSmall D) : IsSmall S :=
  (h.separate.fits (space_small p)).small (space_small p).pow

/-- An intrinsic size test, with no mention of codes on the right. -/
theorem criterion (D : Subset.{u}) :
    IsSmall D ↔ ¬∃ R, Separates any (space D) R := by
  constructor
  · rintro p ⟨_,e⟩
    exact top_large ((e.fits (space_small p)).small (space_small p).pow)
  · intro h
    exact Classical.byContradiction fun n => h ⟨_,(bounded_top n).separate⟩

end ProofSTT.Foundation.Universe.Size
