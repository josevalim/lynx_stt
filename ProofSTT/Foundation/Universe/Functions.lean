import ProofSTT.Foundation.Universe.Small

/-!
A mathematical function is a code for its graph. It has no off-domain
rows. Equality of codes is thus extensional, including at the empty
domain. Both directions of the correspondence use full Lean sections
in the semantics, with no definability requirement on the section.
-/
namespace ProofSTT.Foundation.Universe

open Ty

universe u

noncomputable section

def fiber (R : Subset.{u}) (x : Obj.{u}) : Subset.{u} := fun y => R (node x y)
def applyTo (f x : Obj.{u}) : Subset.{u} := fiber (contents f) x

def maps (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) : Subset.{u} := fun f =>
  power (sums A B) f ∧ ∀ x, A x → ∃ y, applyTo f x = one y

abbrev Section (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) :=
  (x : Subtype A) → Subtype (B x.val)

variable {A C : Subset.{u}} {B E : Obj.{u} → Subset.{u}} {x y f g : Obj.{u}}

theorem IsSmall.pi (h : IsSmall A) (k : ∀ x, A x → IsSmall (B x)) :
    IsSmall (maps A B) := (h.sigma k).pow.sub (fun _ m => m.1)

theorem maps.code (h : maps A B f) : codes f := (power_iff.mp h.1).1

theorem maps.typed (h : maps A B f) : contents f ⊑ sums A B := (power_iff.mp h.1).2

theorem maps.result (h : maps A B f) (p : applyTo f x y) : A x ∧ B x y :=
  sums_at.mp (h.typed _ p)

theorem maps.ext (p : maps A B f) (q : maps A B g)
    (e : ∀ x, A x → applyTo f x = applyTo g x) : f = g := by
  suffices d : contents f = contents g by
    exact box_unique (box_contents p.code) (d.symm ▸ box_contents q.code)
  apply Ty.ext
  · intro z k
    obtain ⟨x,y,rfl,a,_⟩ := sums_iff.mp (p.typed _ k)
    exact (congrFun (e x a) y).mp k
  · intro z k
    obtain ⟨x,y,rfl,a,_⟩ := sums_iff.mp (q.typed _ k)
    exact (congrFun (e x a) y).mpr k

theorem maps.weaken (h : maps A B f) (k : ∀ x, A x → B x ⊑ E x) :
    maps A E f := by
  refine ⟨power_iff.mpr ⟨h.code,?_⟩,h.2⟩
  intro z p
  obtain ⟨x,y,rfl,a,b⟩ := sums_iff.mp (h.typed _ p)
  exact sums_at.mpr ⟨a,k x a y b⟩

def graph (s : Section A B) : Subset.{u} :=
  fun z => ∃ a : Subtype A, z = node a.val (s a).val

theorem graph_sub (s : Section A B) : graph s ⊑ sums A B := by
  rintro _ ⟨a,rfl⟩; exact sums_at.mpr ⟨a.property,(s a).property⟩

theorem graph_small (h : IsSmall A) (s : Section A B) : IsSmall (graph s) := by
  refine ⟨h.Index,fun i => node (h.enum i) (s ⟨_,h.member i⟩).val,Ty.ext ?_ ?_⟩
  · rintro _ ⟨⟨a,k⟩,rfl⟩
    obtain ⟨i,rfl⟩ := h.covers k
    exact ⟨i,rfl⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨⟨_,h.member i⟩,rfl⟩

theorem graph_at (s : Section A B) (a : Subtype A) :
    fiber (graph s) a.val = one (s a).val := by
  apply Ty.ext
  · rintro y ⟨b,e⟩
    obtain ⟨p,q⟩ := node_eq.mp e
    rw [Subtype.ext p]
    exact q
  · rintro _ rfl; exact ⟨a,rfl⟩

def encode (h : IsSmall A) (s : Section A B) : Obj.{u} := (graph_small h s).code

@[simp] theorem encode_graph (h : IsSmall A) (s : Section A B) :
    contents (encode h s) = graph s := IsSmall.decode _

theorem beta (h : IsSmall A) (s : Section A B) (a : Subtype A) :
    applyTo (encode h s) a.val = one (s a).val := by
  unfold applyTo; rw [encode_graph,graph_at]

theorem encode_maps (h : IsSmall A) (s : Section A B) : maps A B (encode h s) :=
  ⟨⟨_,graph_sub s,(graph_small h s).witness⟩,fun x a => ⟨_,beta h s ⟨x,a⟩⟩⟩

theorem one_inj {x y : Obj.{u}} (e : one x = one y) : x = y := (congrFun e x).mp rfl

theorem encode_inj (h : IsSmall A) {s t : Section A B}
    (e : encode h s = encode h t) : s = t := by
  funext a
  apply Subtype.ext
  apply one_inj
  rw [← beta h s a,← beta h t a,e]

def sectionOf (p : maps A B f) : Section A B := fun a =>
  let t := p.2 a.val a.property
  ⟨Classical.choose t,(p.result (x := a.val) ((congrFun (Classical.choose_spec t) _).mpr rfl)).2⟩

theorem sectionOf_spec (p : maps A B f) (a : Subtype A) :
    applyTo f a.val = one (sectionOf p a).val := Classical.choose_spec (p.2 _ a.property)

theorem eta (h : IsSmall A) (p : maps A B f) : encode h (sectionOf p) = f := by
  apply maps.ext (encode_maps h _) p
  intro x a
  exact (beta h _ ⟨x,a⟩).trans (sectionOf_spec p ⟨x,a⟩).symm

theorem sectionOf_encode (h : IsSmall A) (s : Section A B) :
    sectionOf (encode_maps h s) = s := encode_inj h (eta h _)

/-- The graph code construction is a bijection onto the dependent product. -/
theorem full (h : IsSmall A) (f : Obj.{u}) :
    maps A B f ↔ ∃ s : Section A B, f = encode h s :=
  ⟨fun p => ⟨_,(eta h p).symm⟩,by rintro ⟨s,rfl⟩; exact encode_maps h s⟩

end
end ProofSTT.Foundation.Universe
