import ProofSTT.Foundation.Hierarchy.FunctionRanks.Codec

/-!
Pack an entire dependent section into one subset of Dₖ. An input
needs a point of Dₖ, while an output can use a whole subset of Dₖ.
Thus an output from Dₖ₊₁ need not force a second level increase.
-/
namespace ProofSTT.Foundation.Hierarchy.FunctionRanks
open Term Ty

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j (k+1))
  {A : SetAt i} {B : Domain i → SetAt j}

def rows (f : Mixed.Section A B) : SetAt k := fun z =>
  ∃ x : {x // A x}, ∃ w, z = node k (u.point x.val) w ∧ tree k (v.point (f x).val) w

def code (f : Mixed.Section A B) : Domain (k+1) := Hierarchy.box (rows u v f)

theorem read_row (f : Mixed.Section A B) (x : {x // A x}) :
    atInput (rows u v f) (u.point x.val) = tree k (v.point (f x).val) := by
  funext w
  apply propext
  constructor
  · rintro ⟨y,z,e,h⟩
    obtain ⟨l,rfl⟩ := (node_inj ..).mp e
    have := Subtype.ext (u.inj l)
    subst y; exact h
  · exact fun h => ⟨x,w,rfl,h⟩

theorem code_inj {f g : Mixed.Section A B} (h : code u v f = code u v g) : f = g := by
  have t := (box_eq ..).mp h
  funext x
  apply Subtype.ext; apply v.inj; apply tree_inj k
  rw [← read_row u v f,← read_row u v g,t]

def lam (a b : Term) := Term.box
  (.iUnion i a (.prod (u.send (.var 0)) (flatten k (v.send b))))

def app (f x : Term) := v.back (expand k (applyTo k f (u.send x)))

variable {Γ : Scope} {a b d g x : Term}

theorem valid_lam (s : a.valid Γ i) (t : b.valid (i::Γ) j) : (lam u v a b).valid Γ (k+1) :=
  valid_box (valid_union s (valid_prod (u.valid_send (valid_here ..))
    (valid_flatten _ (v.valid_send t))))

theorem valid_app (s : g.valid Γ (k+1)) (t : x.valid Γ i) : (app u v g x).valid Γ j :=
  v.valid_back (valid_expand _ (valid_fiber (valid_decode s) (u.valid_send t)))

variable (ρ : Assignment)

theorem compute {f : Mixed.Section A B} (z : {x // A x}) (h : eval ρ (k+1) g = one (code u v f))
    (s : eval ρ i x = one z.val) : eval ρ j (app u v g x) = one (f z).val := by
  unfold app
  apply v.back_single
  apply expand_one
  rw [application ρ k h (u.singleton _ _ s),read_row]

theorem build (f : Mixed.Section (eval ρ i a) B)
    (s : ∀ z, eval (add (one z.val) ρ) j b = one (f z).val) :
    eval ρ (k+1) (lam u v a b) = one (code u v f) := by
  rw [lam,eval_box,code]
  apply congrArg (fun t => one (Hierarchy.box t))
  funext z; apply propext
  rw [eval_iUnion]
  have e (x : {z // eval ρ i a z}) :
      eval (add (one x.val) ρ) k (.prod (u.send (.var 0)) (flatten k (v.send b))) z ↔
      ∃ w, z = node k (u.point x.val) w ∧ tree k (v.point (f x).val) w := by
    rw [eval_prod,u.singleton _ _ (x := x.val) (by simp),eval_flatten _ _ (v.singleton _ _ (s x))]
    constructor
    · rintro ⟨_,w,r,rfl,h⟩; exact ⟨w,r,h⟩
    · rintro ⟨w,r,h⟩; exact ⟨_,w,r,rfl,h⟩
  constructor
  · rintro ⟨x,h,r⟩
    exact ⟨⟨x,h⟩,(e ⟨x,h⟩).mp r⟩
  · rintro ⟨x,r⟩
    exact ⟨x.val,x.property,(e x).mpr r⟩

/-- A singleton result at the supplied input is sufficient for β.
No other output is inspected. -/
theorem beta {X : Domain i} {Y : Domain j} (h : eval ρ i x = one X) (s : eval ρ i a X)
    (t : eval (add (one X) ρ) j b = one Y) :
    eval ρ j (app u v (lam u v a b) x) = one Y := by
  unfold app
  apply v.back_single
  apply expand_one
  rw [lam,application ρ k (eval_box ..) (u.singleton _ _ h)]
  funext w
  unfold atInput
  apply propext
  rw [eval_iUnion]
  have e (z : Domain i) :
      eval (add (one z) ρ) k (.prod (u.send (.var 0)) (flatten k (v.send b)))
        (node k (u.point X) w) ↔
      u.point X = u.point z ∧ eval (add (one z) ρ) k (flatten k (v.send b)) w := by
    rw [eval_prod,u.singleton _ _ (x := z) (by simp),at_node]; rfl
  simp only [e]
  have r := eval_flatten k _ (v.singleton _ _ t)
  constructor
  · rintro ⟨z,_,p,q⟩
    cases u.inj p; rwa [r] at q
  · exact fun l => ⟨X,s,rfl,by rw [r]; exact l⟩

end ProofSTT.Foundation.Hierarchy.FunctionRanks
