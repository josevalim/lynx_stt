import ProofSTT.Foundation.Hierarchy.FunctionRanks.Maps

/-!
Select exactly the codes of total dependent sections. Rebuilding the
table from the decoded rows excludes arbitrary junk outside the domain
and noncanonical data inside it. In particular there is exactly one
mathematical function from the empty type.
-/
namespace ProofSTT.Foundation.Hierarchy.FunctionRanks
open Term Ty

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j (k+1))

def isMap (g a b : Term) :=
  let result := app u v g.up (.var 0)
  Term.meet (eqv (k+1) g (lam u v a result)) (every i a (typed j result b))

def pi (a b : Term) := collect (k+1) (isMap u v (.var 0) a.up b.under)

variable {Γ : Scope} {a b g t x : Term}

theorem valid_map (s : a.valid Γ i) (d : b.valid (i::Γ) j) (h : g.valid Γ (k+1)) :
    (isMap u v g a b).valid Γ 0 :=
  let m := valid_app u v (valid_up h _) (valid_here ..)
  valid_meet (valid_eqv h (valid_lam u v s m)) (valid_every s (valid_typed m d))

theorem valid_pi (s : a.valid Γ i) (d : b.valid (i::Γ) j) :
    (pi u v a b).valid Γ (k+1) :=
  valid_collect (valid_map u v (valid_up s _) (valid_under_at d _) (valid_here ..))

variable (ρ : Assignment)

theorem realize {t : Term} (h : ∀ x, eval ρ i a x →
    ∃ y, Mixed.family ρ i j t x = one y ∧ Mixed.family ρ i j b x y) :
    ∃ f : Mixed.Section (eval ρ i a) (Mixed.family ρ i j b),
      eval ρ (k+1) (lam u v a t) = one (code u v f) := by
  have e (x : {x // eval ρ i a x}) := h x.val x.property
  let f : Mixed.Section (eval ρ i a) (Mixed.family ρ i j b) :=
    fun z => ⟨Classical.choose (e z),(Classical.choose_spec (e z)).2⟩
  exact ⟨f,build u v ρ f (fun z => (Classical.choose_spec (e z)).1)⟩

theorem row_at {f : Mixed.Section (eval ρ i a) (Mixed.family ρ i j b)}
    (h : eval ρ (k+1) g = one (code u v f)) (x : {z // eval ρ i a z}) :
    Mixed.family ρ i j (app u v g.up (.var 0)) x.val = one (f x).val :=
  compute u v _ x (by rw [eval_up,h]) (by simp)

theorem holds_map {z : Domain (k+1)} (h : eval ρ (k+1) g = one z) :
    holds ρ (isMap u v g a b) ↔
      ∃ f : Mixed.Section (eval ρ i a) (Mixed.family ρ i j b), z = code u v f := by
  rw [isMap,holds_meet,holds_eqv,holds_every,h]
  constructor
  · rintro ⟨e,m⟩
    obtain ⟨f,r⟩ := realize u v ρ (a := a) (b := b) (t := app u v g.up (.var 0))
      (fun x hx => (holds_typed ..).mp (m x hx))
    refine ⟨f,?_⟩
    exact (show one (code u v f) z by rw [← r,← e]; rfl)
  · rintro ⟨f,rfl⟩
    have d := row_at u v ρ h
    refine ⟨(build u v ρ f d).symm,?_⟩
    intro x hx
    let y : {x // eval ρ i a x} := ⟨x,hx⟩
    exact (holds_typed ..).mpr ⟨(f y).val,d y,(f y).property⟩

theorem full (a b : Term) (z : Domain (k+1)) :
    eval ρ (k+1) (pi u v a b) z ↔
      ∃ f : Mixed.Section (eval ρ i a) (Mixed.family ρ i j b), z = code u v f := by
  have e : Mixed.family (add (one z) ρ) i j b.under = Mixed.family ρ i j b := by
    funext w; exact eval_under ρ j b (one z) (one w)
  rw [pi,eval_collect,holds_map u v _ (z := z) (by simp),e,eval_up]

theorem intro (h : ∀ x, eval ρ i a x →
    ∃ y, Mixed.family ρ i j t x = one y ∧ Mixed.family ρ i j b x y) :
    holds ρ (typed (k+1) (lam u v a t) (pi u v a b)) := by
  obtain ⟨f,s⟩ := realize u v ρ h
  exact (holds_typed ..).mpr ⟨_,s,(full ..).mpr ⟨f,rfl⟩⟩

theorem elimination (s : b.valid (i::Γ) j) (m : holds ρ (typed (k+1) g (pi u v a b)))
    (d : holds ρ (typed i x a)) : holds ρ (typed j (app u v g x) (b.inst x)) := by
  obtain ⟨z,h,t⟩ := (holds_typed ..).mp m
  obtain ⟨f,rfl⟩ := (full ..).mp t
  obtain ⟨w,e,xw⟩ := (holds_typed ..).mp d
  let y : {z // eval ρ i a z} := ⟨w,xw⟩
  refine (holds_typed ..).mpr ⟨_,compute u v ρ y h e,?_⟩
  rw [eval_inst _ s,e]; exact (f y).property

theorem eta (m : holds ρ (typed (k+1) g (pi u v a b))) :
    eval ρ (k+1) (lam u v a (app u v g.up (.var 0))) = eval ρ (k+1) g := by
  obtain ⟨z,h,t⟩ := (holds_typed ..).mp m
  obtain ⟨f,rfl⟩ := (full ..).mp t
  exact (build u v ρ f (row_at u v ρ h)).trans h.symm

end ProofSTT.Foundation.Hierarchy.FunctionRanks
