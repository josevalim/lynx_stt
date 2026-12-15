import ProofSTT.Foundation.Omega.Universe

/-!
Dependent pairs and the full space of dependent functions at a
*variable* finite rank. Restriction to the selected carrier is explicit.
The same formulas serve all ranks.
-/
namespace ProofSTT.Foundation.Omega
open Ty Term
open Hierarchy (Domain SetAt Section graph atInput pairs Functional)

def someSet (d b : Term) := Term.neg (forSets d (.neg b))
def sigma (d a b : Term) := forValues d a (.prod (.var 0) (.meet d.up b))
def isMap (d r a b : Term) := Term.meet (inc r (sigma d a b))
  (every (.meet d a) (single (fiber r.up (.var 0))))
def piSpace (d a b : Term) := someSet d
  (select (isMap d.up (.var 0) a.up b.under) (boxIn d.up (.var 0)))
def lambda (d a t : Term) := boxIn d (sigma d a t)
def app (f x : Term) := fiber (decode f) x

def source (ρ : Env) (i : Nat) (a : Term) := slice i (eval ρ a)
def family (ρ : Env) (i : Nat) (b : Term) (x : Domain i) :=
  source (push (one (embed i x)) ρ) i b

theorem family_under (ρ X i b) : family (push X ρ) i b.under = family ρ i b := by
  funext x; rw [family,source,eval_under]; rfl

theorem family_up (ρ i b) : family ρ i b.up = fun _ => source ρ i b := by
  funext x; rw [family,source,eval_up]; rfl

theorem spread_sub {i} (X Y : SetAt i) : spread X ⊑ spread Y ↔ X ⊑ Y := by
  constructor
  · intro h x m
    have k : slice i (spread Y) x := h _ ⟨x,m,rfl⟩
    rwa [slice_spread] at k
  · rintro h _ ⟨x,k,rfl⟩; exact ⟨x,h x k,rfl⟩

theorem spread_single {i} (X : SetAt i) :
    (∃ z, spread X = one z) ↔ ∃ x, X = one x := by
  constructor
  · rintro ⟨z,k⟩
    obtain ⟨x,_,rfl⟩ := (show spread X z from by rw [k]; rfl)
    rw [← spread_one] at k
    exact ⟨x,by simpa only [slice_spread] using congrArg (slice i) k⟩
  · rintro ⟨x,rfl⟩; exact ⟨_,spread_one x⟩

theorem slice_fiber {i} {ρ : Env} {r a : Term} {R : SetAt i} {x : Domain i}
    (m : eval ρ r = spread R) (n : eval ρ a = one (embed i x)) :
    eval ρ (fiber r a) = spread (atInput R x) := by
  funext v; apply propext
  rw [eval_fiber _ _ _ n,m]
  have proj (y : Domain i) (e : Obj.pair (embed i x) v = embed i y) :
      ∃ z, v = embed i z ∧ y = Hierarchy.node i x z := by
    cases i with
    | zero =>
      change Val at y
      cases y <;> try contradiction
      rename_i a b
      obtain ⟨u,t⟩ := Obj.pair.inj e
      exact ⟨b,t,congrArg (fun w => Val.cons w b) (runtime_inj u).symm⟩
    | succ i =>
      change Hierarchy.Tier (Domain i) at y
      cases y with
      | box => contradiction
      | pair a b =>
        obtain ⟨u,t⟩ := Obj.pair.inj e
        exact ⟨b,t,congrArg (fun w => Hierarchy.Tier.pair w b) (injective (i+1) u).symm⟩
  constructor
  · rintro ⟨y,h,e⟩
    obtain ⟨z,p,rfl⟩ := proj y e
    exact ⟨z,h,p⟩
  · rintro ⟨y,k,rfl⟩; exact ⟨_,k,(embed_pair i x y).symm⟩

variable {ρ : Env} {d : Term} {i : Nat} (h : eval ρ d = carrier i)
include h

theorem eval_someSet (b v) :
    eval ρ (someSet d b) v ↔ ∃ X : SetAt i, eval (push (spread X) ρ) b v := by
  change ¬eval ρ (forSets d (.neg b)) v ↔ _
  rw [eval_forSets h]
  simp [eval_neg,Ty.neg]

theorem eval_sigma (a b) :
    eval ρ (sigma d a b) = spread (pairs (source ρ i a) (family ρ i b)) := by
  funext v; apply propext
  rw [sigma,eval_forValues h]
  simp only [spread_one,eval_prod,eval_var,push,eval_meet,eval_up,h]
  constructor
  · rintro ⟨x,k,m⟩
    cases v <;> try contradiction
    obtain ⟨rfl,⟨y,rfl⟩,u⟩ := m
    exact ⟨_,⟨x,y,rfl,k,u⟩,(embed_pair i x y).symm⟩
  · rintro ⟨_,⟨x,y,rfl,k,u⟩,rfl⟩
    rw [embed_pair]
    exact ⟨x,k,rfl,belongs _,u⟩

theorem holds_isMap (a b) {r R} (k : eval ρ r = spread (i := i) R) :
    holds ρ (isMap d r a b) ↔ Functional (source ρ i a) (family ρ i b) R := by
  rw [isMap,holds_both,holds_inc,eval_sigma h,k,spread_sub,holds_every,eval_meet,h]
  have at_x (x : Domain i) :
      holds (push (one (embed i x)) ρ) (single (fiber r.up (.var 0))) ↔
      ∃ y, atInput R x = one y := by
    rw [holds_single,slice_fiber ((eval_up ..).trans k) (x := x) rfl,spread_single]
  constructor
  · exact fun ⟨p,q⟩ => ⟨p,fun x m => (at_x x).mp (q _ ⟨belongs _,m⟩)⟩
  · intro g
    refine ⟨g.bounded,?_⟩
    rintro _ ⟨⟨x,rfl⟩,m⟩
    exact (at_x x).mpr (g.exactFiber x m)

theorem eval_piSpace (a b v) :
    eval ρ (piSpace d a b) v ↔ ∃ R : SetAt i,
      Functional (source ρ i a) (family ρ i b) R ∧ v = .box i R := by
  rw [piSpace,eval_someSet h]
  apply exists_congr; intro R
  rw [eval_select,holds_isMap ((eval_up ..).trans h) _ _ (R := R) rfl,
    eval_boxIn ((eval_up ..).trans h),eval_var,push,slice_spread,family_under,source,eval_up]
  rfl

theorem pi_full (a b v) :
    eval ρ (piSpace d a b) v ↔ ∃ f : Section (source ρ i a) (family ρ i b),
      v = .box i (graph f) := by
  rw [eval_piSpace h]
  constructor
  · rintro ⟨R,k,rfl⟩
    obtain ⟨f,rfl⟩ := k.represent; exact ⟨f,rfl⟩
  · rintro ⟨f,rfl⟩; exact ⟨_,Hierarchy.graph_functional f,rfl⟩

theorem sigma_level (a b) : eval ρ (sigma d a b) ⊑ carrier i := by
  rw [eval_sigma h]; exact spread_in _

theorem pi_level (a b) : eval ρ (piSpace d a b) ⊑ carrier (i+1) := by
  intro v m
  obtain ⟨R,_,rfl⟩ := (eval_piSpace h a b v).mp m
  exact belongs (Hierarchy.box R)

theorem eval_lambda (a t) :
    eval ρ (lambda d a t) = one (.box i (pairs (source ρ i a) (family ρ i t))) := by
  rw [lambda,eval_boxIn h,eval_sigma h,slice_spread]

omit h in
theorem application {ρ f x} {i} {R : SetAt i} {X : Domain i}
    (hf : eval ρ f = one (.box i R)) (hx : eval ρ x = one (embed i X)) :
    eval ρ (app f x) = spread (atInput R X) :=
  slice_fiber (decode_one hf) hx

omit h in
theorem beta {ρ f x} {i} {A : SetAt i} {B : Domain i → SetAt i}
    {F : Section A B} {X : {x // A x}}
    (hf : eval ρ f = one (.box i (graph F))) (hx : eval ρ x = one (embed i X.val)) :
    eval ρ (app f x) = one (embed i (F X).val) := by
  rw [application hf hx,Hierarchy.graph_apply,spread_one]

end ProofSTT.Foundation.Omega
