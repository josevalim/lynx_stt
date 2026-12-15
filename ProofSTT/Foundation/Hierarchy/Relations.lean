import ProofSTT.Foundation.Hierarchy.Lifting

/-!
Extensional functions at all finite ranks. Their values are boxes of
relations. The comparison with Lean sections is a specification theorem,
so in particular no term contains a Lean function or a typing predicate.
-/
namespace ProofSTT.Foundation.Hierarchy
open Ty

variable {i : Nat} {A : SetAt i} {B : Domain i → SetAt i} {R : SetAt i}

def pairs (A : SetAt i) (B : Domain i → SetAt i) : SetAt i :=
  fun z => ∃ x y, z = node i x y ∧ A x ∧ B x y

theorem pairs_iff (x y : Domain i) : pairs A B (node i x y) ↔ A x ∧ B x y := by
  simp [pairs,node_inj,and_assoc]

def atInput (R : SetAt i) (x : Domain i) : SetAt i := fun y => R (node i x y)

structure Functional (A : SetAt i) (B : Domain i → SetAt i) (R : SetAt i) : Prop where
  bounded : R ⊑ pairs A B
  exactFiber : ∀ x, A x → ∃ y, atInput R x = one y

theorem Functional.output (g : Functional A B R) (x : Domain i) (m : A x) :
    ∃ y, B x y ∧ atInput R x = one y := by
  obtain ⟨y,e⟩ := g.exactFiber x m
  have t : atInput R x y := by rw [e]; rfl
  exact ⟨y,((pairs_iff ..).mp (g.bounded _ t)).2,e⟩

abbrev Section (A : SetAt i) (B : Domain i → SetAt i) :=
  (x : {x // A x}) → {y // B x.val y}

def graph (f : Section A B) : SetAt i := fun z => ∃ x, z = node i x.val (f x).val

theorem graph_apply (f : Section A B) (x : {x // A x}) :
    atInput (graph f) x.val = one (f x).val := by
  funext y
  apply propext
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨a,b⟩ := (node_inj ..).mp e
    have := Subtype.ext a
    subst z
    exact b
  · rintro rfl; exact ⟨x,rfl⟩

theorem graph_functional (f : Section A B) : Functional A B (graph f) where
  bounded := by rintro _ ⟨x,rfl⟩; exact ⟨_,_,rfl,x.property,(f x).property⟩
  exactFiber := fun x h => ⟨_,graph_apply f ⟨x,h⟩⟩

theorem graph_ext (f g : Section A B) : graph f = graph g ↔ f = g := by
  refine ⟨fun h => ?_,congrArg graph⟩
  funext x
  apply Subtype.ext
  have e := graph_apply f x
  rw [h,graph_apply g x] at e
  exact (show one (g x).val (f x).val by rw [e]; rfl)

theorem Functional.represent (h : Functional A B R) : ∃ f : Section A B, R = graph f := by
  have d : ∀ x : {x // A x}, ∃ y : {y // B x.val y}, atInput R x.val = one y.val := by
    intro x
    obtain ⟨y,k,e⟩ := h.output _ x.property
    exact ⟨⟨y,k⟩,e⟩
  let f : Section A B := fun x => Classical.choose (d x)
  have e (x : {x // A x}) : atInput R x.val = one (f x).val := Classical.choose_spec (d x)
  refine ⟨f,Ty.ext ?_ ?_⟩
  · intro z k
    obtain ⟨a,b,rfl,u,_⟩ := h.bounded z k
    let x := (⟨a,u⟩ : {x // A x})
    have t : atInput R x.val b := k
    rw [e] at t
    exact ⟨x,(node_inj ..).mpr ⟨rfl,t⟩⟩
  · rintro _ ⟨x,rfl⟩
    change atInput R x.val (f x).val
    rw [e]; rfl

theorem functional_iff : Functional A B R ↔ ∃ f : Section A B, R = graph f :=
  ⟨Functional.represent,by rintro ⟨f,rfl⟩; exact graph_functional f⟩

namespace Term

def sigma (i : Nat) (a b : Term) := iUnion i a (.prod (.var 0) b)

def isMap (i : Nat) (r a b : Term) :=
  meet (inc i r (sigma i a b)) (every i a (single i (fiber i r.up (.var 0))))

/-- The dependent codomain b is under the value binder in a. -/
def piSpace (i : Nat) (a b : Term) :=
  ex i (select (isMap i (.var 0) a.up b.under) (.box (.var 0)))

def space (i : Nat) (a b : Term) := piSpace i a b.up
def applyTo (i : Nat) (f x : Term) := fiber i (decodeSet i f) x

def family (ρ : Assignment) (i : Nat) (b : Term) (x : Domain i) : SetAt i :=
  eval (add (one x) ρ) i b

variable (ρ : Assignment) (i : Nat) (a b r : Term) (z : Domain (i+1))

theorem eval_sigma : eval ρ i (sigma i a b) = pairs (eval ρ i a) (family ρ i b) := by
  funext v
  apply propext
  simp only [sigma,eval_iUnion,eval_prod,eval_var,add_here,product,one,pairs,family]
  constructor
  · rintro ⟨x,h,u,y,e,rfl,k⟩; exact ⟨_,_,e,h,k⟩
  · rintro ⟨x,y,e,h,k⟩; exact ⟨x,h,x,y,e,rfl,k⟩

theorem family_under {j} (X : SetAt j) :
    family (add X ρ) i b.under = family ρ i b := by
  funext x; exact eval_under ..

theorem family_up : family ρ i b.up = fun _ => eval ρ i b := by
  funext x; exact eval_up ..

theorem holds_isMap : holds ρ (isMap i r a b) ↔
    Functional (eval ρ i a) (family ρ i b) (eval ρ i r) := by
  rw [isMap,holds_meet,holds_inc,eval_sigma,holds_every]
  have e (x : Domain i) :
      eval (add (one x) ρ) i (fiber i r.up (.var 0)) = atInput (eval ρ i r) x := by
    funext y
    apply propext
    rw [eval_fiber _ _ _ _ _ (x := x) (by simp),eval_up]
    rfl
  simp only [holds_single,e]
  exact ⟨fun ⟨u,v⟩ => ⟨u,v⟩,fun h => ⟨h.bounded,h.exactFiber⟩⟩

theorem eval_piSpace :
    eval ρ (i+1) (piSpace i a b) z ↔ ∃ R : SetAt i,
      Functional (eval ρ i a) (family ρ i b) R ∧ z = Hierarchy.box R := by
  simp only [piSpace,eval_ex,eval_select,holds_isMap,eval_up,family_under,eval_box,eval_var,
    add_here,one]

theorem pi_member (R : SetAt i) :
    eval ρ (i+1) (piSpace i a b) (Hierarchy.box R) ↔
      Functional (eval ρ i a) (family ρ i b) R := by
  simp [eval_piSpace,box_eq (i := i)]

/-- Exactly the full dependent function space, with equality given by
pointwise equality. No computability restriction is imposed. -/
theorem pi_full :
    eval ρ (i+1) (piSpace i a b) z ↔
      ∃ f : Section (eval ρ i a) (family ρ i b), z = Hierarchy.box (graph f) := by
  rw [eval_piSpace]
  constructor
  · rintro ⟨R,h,rfl⟩
    obtain ⟨f,rfl⟩ := h.represent
    exact ⟨f,rfl⟩
  · rintro ⟨f,rfl⟩; exact ⟨_,graph_functional f,rfl⟩

theorem eval_space :
    eval ρ (i+1) (space i a b) z ↔
      ∃ f : Section (eval ρ i a) (fun _ => eval ρ i b), z = Hierarchy.box (graph f) := by
  rw [space,pi_full,family_up]

theorem application {f x : Term} {R : SetAt i} {X : Domain i}
    (hf : eval ρ (i+1) f = one (Hierarchy.box R)) (hx : eval ρ i x = one X) :
    eval ρ i (applyTo i f x) = atInput R X := by
  funext y; apply propext
  rw [applyTo,eval_fiber _ _ _ _ _ hx,eval_decode,hf,union_one]; rfl

theorem beta {f x : Term} {F : Section (eval ρ i a) (family ρ i b)}
    {X : {x // eval ρ i a x}}
    (hf : eval ρ (i+1) f = one (Hierarchy.box (graph F))) (hx : eval ρ i x = one X.val) :
    eval ρ i (applyTo i f x) = one (F X).val := (application _ _ hf hx).trans (graph_apply F X)

theorem elimination {f x : Term} {X : Domain i} {Γ}
    (hb : b.valid (i::Γ) i)
    (hf : eval ρ (i+1) f = one z) (m : eval ρ (i+1) (piSpace i a b) z)
    (hx : eval ρ i x = one X) (k : eval ρ i a X) :
    ∃ y, eval ρ i (applyTo i f x) = one y ∧ eval ρ i (b.inst x) y := by
  obtain ⟨R,u,rfl⟩ := (eval_piSpace ..).mp m
  obtain ⟨y,l,e⟩ := u.output X k
  exact ⟨y,(application _ _ hf hx).trans e,by rw [eval_inst _ hb,hx]; exact l⟩

variable {i : Nat} {a b r x f : Term} {Γ : Scope}

theorem valid_under (h : b.valid (i::Γ) i) (j : Nat) : b.under.valid (i::j::Γ) i := by
  apply valid_rename h
  rintro (_|n) _ u <;> exact u

theorem valid_sigma (h : a.valid Γ i) (k : b.valid (i::Γ) i) : (sigma i a b).valid Γ i := by
  simp [sigma,valid,h,k]

theorem valid_isMap (u : r.valid Γ i) (h : a.valid Γ i) (k : b.valid (i::Γ) i) :
    (isMap i r a b).valid Γ 0 := by
  have t := valid_every h (valid_single (valid_fiber (valid_up u i) (valid_here Γ i)))
  simp [isMap,valid,valid_inc u (valid_sigma h k),t]

theorem valid_piSpace (h : a.valid Γ i) (k : b.valid (i::Γ) i) :
    (piSpace i a b).valid Γ (i+1) :=
  valid_ex (valid_select (valid_isMap (valid_here Γ i) (valid_up h i) (valid_under k i))
    (valid_box (valid_here Γ i)))

theorem valid_space (h : a.valid Γ i) (k : b.valid Γ i) :
    (space i a b).valid Γ (i+1) := valid_piSpace h (valid_up k i)

theorem valid_apply (h : f.valid Γ (i+1)) (k : x.valid Γ i) :
    (applyTo i f x).valid Γ i := valid_fiber (valid_decode h) k

end Term
end ProofSTT.Foundation.Hierarchy
