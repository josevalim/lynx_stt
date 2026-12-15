import ProofSTT.Foundation.Universe.W.Relation

/-!
Existence, computation and uniqueness of dependent recursion. The
semantic assumptions on the fibers concern smallness only. The result
type may lie in a larger universe than the W-type.
-/
namespace ProofSTT.Foundation.Universe.W
open Ty

universe u

variable {A : Subset.{u}} {B P Q : Obj.{u} → Subset.{u}} {s : Step.{u}}
  {a f g x y z : Obj.{u}}

theorem singleton_maps (d : IsSmall A) (h : Total A P Q) :
    ∃ f, maps A Q = one f ∧ maps A P f := by
  let t (i : Subtype A) := h i.val i.property
  let seq : Section A P := fun i =>
    ⟨Classical.choose (t i),(Classical.choose_spec (t i)).2⟩
  have e (i : Subtype A) : Q i.val = one (seq i).val :=
    (Classical.choose_spec (t i)).1
  have m := encode_maps d seq
  refine ⟨_,Ty.ext ?_ ?_,m⟩
  · intro f p
    have r : maps A Q (encode d seq) := by
      apply m.retype
      intro b y k
      let i : Subtype A := ⟨b,(m.result k).1⟩
      exact (congrFun ((beta d seq i).trans (e i).symm) y).mp k
    apply maps.ext p r
    intro b a
    obtain ⟨y,k⟩ := p.2 b a
    have w := (p.result (x := b) ((congrFun k y).mpr rfl)).2
    have j : y = (seq ⟨b,a⟩).val := (congrFun (e ⟨b,a⟩) y).mp w
    exact k.trans ((congrArg one j).trans (beta d seq ⟨b,a⟩).symm)
  · rintro _ rfl
    apply m.retype
    intro b y k
    let i : Subtype A := ⟨b,(m.result k).1⟩
    exact (congrFun ((beta d seq i).trans (e i).symm) y).mp k

theorem branches (d : IsSmall (B a)) (q : children A B a f)
    (ih : ∀ b t, applyTo f b t → ∃ y, Q t = one y ∧ P t y) :
    ∃ g, args (B a) f Q = one g ∧ args (B a) f P g := by
  apply singleton_maps d
  intro b k
  obtain ⟨t,e⟩ := q.2 b k
  have w : applyTo f b t := (congrFun e t).mpr rfl
  obtain ⟨y,r,p⟩ := ih b t w
  refine ⟨y,?_,t,w,p⟩
  funext z; simp [unionAt,e,one,r]

theorem total (d : ∀ a, A a → IsSmall (B a)) (r : Ready A B P s) :
    Total (trees A B) P (result A B s) := by
  intro t h
  apply induction _ h
  intro a f p q ih
  obtain ⟨g,e,k⟩ := branches (d a p) q ih
  rw [equation p q e]
  exact r a f g p q k

theorem beta (d : IsSmall (B a)) (p : A a) (q : children A B a f)
    (h : Total (trees A B) P (result A B s)) (k : args (B a) f (result A B s) g) :
    result A B s (node a f) = s a f g := by
  obtain ⟨u,e,_⟩ := branches d q (fun _ _ w => h _ (q.result w).2)
  have m : g = u := (congrFun e g).mp k
  exact equation p q (e.trans (congrArg one m.symm))

def Solves (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (s : Step.{u})
    (Q : Obj.{u} → Subset.{u}) :=
  ∀ a f g, A a → children A B a f → args (B a) f Q g → Q (node a f) = s a f g

theorem solves (d : ∀ a, A a → IsSmall (B a)) (r : Ready A B P s) :
    Solves A B s (result A B s) :=
  fun _ _ _ p q k => beta (d _ p) p q (total d r) k

theorem unique (d : ∀ a, A a → IsSmall (B a)) (r : Ready A B P s)
    (w : Solves A B s Q) (t : trees A B x) : Q x = result A B s x := by
  apply induction _ t
  intro a f p q ih
  obtain ⟨g,e,_⟩ := branches (d a p) q (fun _ _ k => total d r _ (q.result k).2)
  have m : args (B a) f (result A B s) g := (congrFun e g).mpr rfl
  have k : args (B a) f Q g := by
    apply m.weaken
    rintro b _ y ⟨z,l,v⟩
    exact ⟨z,l,(congrFun (ih b z l) y).mpr v⟩
  exact (w _ _ _ p q k).trans (equation p q e).symm

theorem graph_small (h : IsSmall A) (d : ∀ a, A a → IsSmall (B a))
    (r : Ready A B P s) : IsSmall (relation A B s) := by
  have u := total d r
  let F : Section (trees A B) P := fun t =>
    ⟨Classical.choose (u t.val t.property),(Classical.choose_spec (u t.val t.property)).2⟩
  apply (Universe.graph_small (h.w d) F).sub
  intro z k
  obtain ⟨x,y,rfl,m,_⟩ := sums_iff.mp (output u _ k)
  have e : y = (F ⟨x,m⟩).val := (congrFun (Classical.choose_spec (u x m)).1 _).mp k
  exact ⟨⟨x,m⟩,congrArg (node x) e⟩

theorem function (h : IsSmall A) (d : ∀ a, A a → IsSmall (B a))
    (r : Ready A B P s) : maps (trees A B) P (graph_small h d r).code := by
  have k := graph_small h d r
  have u := total d r
  refine ⟨⟨_,output u,k.witness⟩,?_⟩
  intro x t
  obtain ⟨y,e,_⟩ := u x t
  exact ⟨y,by unfold applyTo; rw [IsSmall.decode]; exact e⟩

end ProofSTT.Foundation.Universe.W
