import ProofSTT.Foundation.Hierarchy.Promotion

/-!
Extensional dependent sums and functions between arbitrary finite
ranks. Arguments and results are promoted to a common rank for pairing.
The original binder still ranges over the unpromoted argument type.
-/
namespace ProofSTT.Foundation.Hierarchy.Mixed
open Ty Term

variable {i j k : Nat} {A : SetAt i} {B : Domain i → SetAt j}
variable (u : Promotion i k) (v : Promotion j k)

abbrev Section (A : SetAt i) (B : Domain i → SetAt j) :=
  (x : {x // A x}) → {y // B x.val y}

def pair (x : Domain i) (y : Domain j) := node k (u.point x) (v.point y)

theorem pair_inj (x x' : Domain i) (y y' : Domain j) :
    pair u v x y = pair u v x' y' ↔ x = x' ∧ y = y' := by
  rw [pair,pair,node_inj]
  exact ⟨fun h => ⟨u.inj h.1,v.inj h.2⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

def graph (f : Section A B) : SetAt k :=
  fun z => ∃ x, z = pair u v x.val (f x).val

theorem graph_apply (f : Section A B) (x : {x // A x}) :
    atInput (graph u v f) (u.point x.val) = one (v.point (f x).val) := by
  funext y; apply propext
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨a,b⟩ := (node_inj ..).mp e
    have := Subtype.ext (u.inj a)
    subst z; exact b
  · rintro rfl; exact ⟨x,rfl⟩

theorem graph_ext (f g : Section A B) : graph u v f = graph u v g ↔ f = g := by
  refine ⟨fun h => ?_,congrArg (graph u v)⟩
  funext x; apply Subtype.ext; apply v.inj
  have e := graph_apply u v f x
  rw [h,graph_apply u v g x] at e
  exact (show one (v.point (g x).val) (v.point (f x).val) by rw [e]; rfl)

def sum (a b : Term) := Term.iUnion i a (.prod (u.send (.var 0)) (v.send b))
def isSection (r a b : Term) := Term.meet (inc k r (sum u v a b))
  (every i a (single k (fiber k r.up (u.send (.var 0)))))
def pi (a b : Term) := ex k
  (select (isSection u v (.var 0) a.up b.under) (.box (.var 0)))
def lam (a t : Term) := Term.box (sum u v a t)
def app (f x : Term) := v.back (applyTo k f (u.send x))

def family (ρ : Assignment) (i j : Nat) (b : Term) (x : Domain i) : SetAt j :=
  eval (add (one x) ρ) j b

variable (ρ : Assignment) (a b r : Term)

theorem eval_sum (z : Domain k) :
    eval ρ k (sum u v a b) z ↔
      ∃ x y, z = pair u v x y ∧ eval ρ i a x ∧ family ρ i j b x y := by
  rw [sum,eval_iUnion]
  have e (x : Domain i) : eval (add (one x) ρ) k (u.send (.var 0)) = one (u.point x) :=
    u.singleton _ _ (by simp)
  simp only [eval_prod,product,e,one,v.image]
  constructor
  · rintro ⟨x,m,w,t,l,rfl,y,n,rfl⟩; exact ⟨x,y,l,m,n⟩
  · rintro ⟨x,y,l,m,n⟩; exact ⟨x,m,_,_,l,rfl,y,n,rfl⟩

theorem sum_at (x : Domain i) (y : Domain j) :
    eval ρ k (sum u v a b) (pair u v x y) ↔ eval ρ i a x ∧ family ρ i j b x y := by
  simp [eval_sum,pair_inj,and_assoc]

theorem row (x : Domain i) :
    eval (add (one x) ρ) k (fiber k r.up (u.send (.var 0))) =
      atInput (eval ρ k r) (u.point x) := by
  funext y; apply propext
  rw [eval_fiber _ _ _ _ _ (x := u.point x) (u.singleton _ _ (by simp)),eval_up]; rfl

theorem section_iff :
    holds ρ (isSection u v r a b) ↔ ∃ f : Section (eval ρ i a) (family ρ i j b),
      eval ρ k r = graph u v f := by
  rw [isSection,holds_meet,holds_inc,holds_every]
  simp only [holds_single,row]
  constructor
  · rintro ⟨bound,singleton⟩
    have values (x : {x // eval ρ i a x}) :
        ∃ y : {y // family ρ i j b x.val y},
          atInput (eval ρ k r) (u.point x.val) = one (v.point y.val) := by
      obtain ⟨w,h⟩ := singleton x.val x.property
      have m : atInput (eval ρ k r) (u.point x.val) w := by rw [h]; rfl
      obtain ⟨t,z,e,_,n⟩ := (eval_sum ..).mp (bound _ m)
      obtain ⟨d,l⟩ := (node_inj ..).mp e
      have : x.val = t := u.inj d
      subst t
      exact ⟨⟨z,n⟩,by rw [h,l]⟩
    let f : Section (eval ρ i a) (family ρ i j b) := fun x => Classical.choose (values x)
    have eq (x) : atInput (eval ρ k r) (u.point x.val) = one (v.point (f x).val) :=
      Classical.choose_spec (values x)
    refine ⟨f,Ty.ext ?_ ?_⟩
    · intro z m
      obtain ⟨x,y,rfl,h,_⟩ := (eval_sum ..).mp (bound _ m)
      have p : atInput (eval ρ k r) (u.point x) (v.point y) := m
      rw [eq ⟨x,h⟩] at p
      exact ⟨⟨x,h⟩,(node_inj ..).mpr ⟨rfl,p⟩⟩
    · rintro _ ⟨x,rfl⟩
      change atInput _ (u.point x.val) _
      rw [eq]; rfl
  · rintro ⟨f,h⟩
    rw [h]
    constructor
    · rintro _ ⟨x,rfl⟩
      exact (sum_at ..).mpr ⟨x.property,(f x).property⟩
    · exact fun x k => ⟨_,graph_apply u v f ⟨x,k⟩⟩

theorem under {l} (s : SetAt l) :
    family (add s ρ) i j b.under = family ρ i j b := by
  funext x; exact eval_under ..

theorem full (z : Domain (k+1)) :
    eval ρ (k+1) (pi u v a b) z ↔ ∃ f : Section (eval ρ i a) (family ρ i j b),
      z = Hierarchy.box (graph u v f) := by
  have h (R : SetAt k) :
      holds (add R ρ) (isSection u v (.var 0) a.up b.under) ↔
      ∃ f : Section (eval ρ i a) (family ρ i j b), R = graph u v f := by
    rw [section_iff,eval_up,under,eval_var,add_here]
  simp only [pi,eval_ex,eval_select,h,eval_var,add_here,eval_box,one]
  constructor
  · rintro ⟨_,⟨f,rfl⟩,e⟩; exact ⟨f,e⟩
  · rintro ⟨f,rfl⟩; exact ⟨_,⟨f,rfl⟩,rfl⟩

theorem beta {f x : Term} (F : Section (eval ρ i a) (family ρ i j b))
    (X : {x // eval ρ i a x}) (hf : eval ρ (k+1) f = one (Hierarchy.box (graph u v F)))
    (hx : eval ρ i x = one X.val) : eval ρ j (app u v f x) = one (F X).val :=
  v.back_single _ _ ((application _ _ hf (u.singleton _ _ hx)).trans (graph_apply u v F X))

theorem elimination {f x : Term} {X : Domain i} {Γ} {z : Domain (k+1)}
    (hb : b.valid (i::Γ) j) (hf : eval ρ (k+1) f = one z)
    (m : eval ρ (k+1) (pi u v a b) z) (hx : eval ρ i x = one X) (h : eval ρ i a X) :
    ∃ y, eval ρ j (app u v f x) = one y ∧ eval ρ j (b.inst x) y := by
  obtain ⟨F,rfl⟩ := (full ..).mp m
  exact ⟨_,beta u v ρ a b F ⟨X,h⟩ hf hx,by rw [eval_inst _ hb,hx]; exact (F ⟨X,h⟩).property⟩

end ProofSTT.Foundation.Hierarchy.Mixed
