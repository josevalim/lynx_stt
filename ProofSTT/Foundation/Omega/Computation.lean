import ProofSTT.Foundation.Omega.Sections

/-! Computation and extensionality, with a term selecting the rank. -/
namespace ProofSTT.Foundation.Omega
open Ty Term
open Hierarchy (Domain SetAt Section graph atInput pairs Functional)

def Inputs (ρ : Env) (d a : Term) (P : Env → Prop) :=
  ∀ x, eval ρ (.meet d a) x → P (push (one x) ρ)

variable {i : Nat} {ρ : Env} {d a b t x f g : Term}

theorem restrict_typed (h : eval ρ d = carrier i) (x a : Term) :
    holds ρ (typed x (.meet d a)) ↔ ∃ z, eval ρ x = one (embed i z) ∧ source ρ i a z := by
  rw [holds_typed,eval_meet,h]
  constructor
  · rintro ⟨_,u,⟨z,rfl⟩,k⟩; exact ⟨_,u,k⟩
  · rintro ⟨z,u,k⟩; exact ⟨_,u,belongs _,k⟩

theorem has_map (h : eval ρ d = carrier i) (f a b : Term) :
    holds ρ (typed f (piSpace d a b)) ↔
      ∃ F : Section (source ρ i a) (family ρ i b), eval ρ f = one (.box i (graph F)) := by
  simp only [holds_typed,pi_full h]
  constructor
  · rintro ⟨_,u,F,rfl⟩; exact ⟨F,u⟩
  · rintro ⟨F,u⟩; exact ⟨_,u,F,rfl⟩

theorem inputs_iff (h : eval ρ d = carrier i) (P : Env → Prop) :
    Inputs ρ d a P ↔ ∀ z, source ρ i a z → P (push (one (embed i z)) ρ) := by
  rw [Inputs,eval_meet,h]
  constructor
  · exact fun k z m => k _ ⟨belongs _,m⟩
  · rintro k _ ⟨⟨z,rfl⟩,m⟩; exact k z m

theorem pi_intro (h : eval ρ d = carrier i)
    (u : Inputs ρ d a fun σ => holds σ (typed t (.meet d.up b))) :
    holds ρ (typed (lambda d a t) (piSpace d a b)) := by
  rw [holds_typed,eval_lambda h]
  refine ⟨_,rfl,(eval_piSpace h ..).mpr ⟨_,?_,rfl⟩⟩
  rw [inputs_iff h] at u
  have act (z) (m : source ρ i a z) :
      ∃ w, family ρ i t z = one w ∧ family ρ i b z w := by
    obtain ⟨w,p,q⟩ := (restrict_typed ((eval_up ..).trans h) _ _).mp (u z m)
    refine ⟨_,?_,q⟩
    rw [family,source,p,← spread_one,slice_spread]
  constructor
  · rintro _ ⟨z,w,rfl,m,n⟩
    obtain ⟨y,e,q⟩ := act z m
    rw [e] at n
    cases n; exact ⟨_,_,rfl,m,q⟩
  · intro z m
    obtain ⟨w,k,_⟩ := act z m
    refine ⟨w,?_⟩
    funext y
    rw [atInput]
    exact propext ((Hierarchy.pairs_iff ..).trans (by rw [k,and_iff_right m]))

theorem pi_elim (h : eval ρ d = carrier i)
    (u : holds ρ (typed f (piSpace d a b))) (v : holds ρ (typed x (.meet d a))) :
    holds ρ (typed (app f x) (.meet d (b.inst x))) := by
  obtain ⟨F,hf⟩ := (has_map h ..).mp u
  obtain ⟨z,hx,k⟩ := (restrict_typed h ..).mp v
  let Z := (⟨z,k⟩ : {z // source ρ i a z})
  rw [restrict_typed h]
  exact ⟨_,beta (X := Z) hf hx,by rw [source,eval_inst,hx]; exact (F Z).property⟩

theorem lambda_beta (h : eval ρ d = carrier i) (t : Term)
    (v : holds ρ (typed x (.meet d a))) :
    eval ρ (app (lambda d a t) x) = eval ρ (.meet d (t.inst x)) := by
  obtain ⟨z,hx,k⟩ := (restrict_typed h ..).mp v
  rw [application (eval_lambda h ..) hx,eval_meet,h,eval_inst,hx]
  have e : atInput (pairs (source ρ i a) (family ρ i t)) z = family ρ i t z := by
    funext y; exact propext ((Hierarchy.pairs_iff ..).trans (and_iff_right k))
  rw [e]
  exact (restrict_eq i _).symm

theorem funext_iff (h : eval ρ d = carrier i) (u : holds ρ (typed f (piSpace d a b)))
    (v : holds ρ (typed g (piSpace d a b))) :
    eval ρ f = eval ρ g ↔ Inputs ρ d a
      (fun σ => eval σ (app f.up (.var 0)) = eval σ (app g.up (.var 0))) := by
  obtain ⟨F,hf⟩ := (has_map h ..).mp u
  obtain ⟨G,hg⟩ := (has_map h ..).mp v
  have eq (Z : {z // source ρ i a z}) :
      let σ := push (one (embed i Z.val)) ρ
      eval σ (app f.up (.var 0)) = eval σ (app g.up (.var 0)) ↔ F Z = G Z := by
    intro σ
    rw [beta (X := Z) ((eval_up ..).trans hf) rfl,beta (X := Z) ((eval_up ..).trans hg) rfl]
    constructor
    · intro e
      apply Subtype.ext
      exact injective i (show one (embed i (G Z).val) (embed i (F Z).val) by rw [← e]; rfl)
    · intro k; rw [k]
  rw [hf,hg,inputs_iff h]
  constructor
  · intro k z m
    have e : Obj.box i (graph F) = .box i (graph G) :=
      show one (Obj.box i (graph G)) (Obj.box i (graph F)) by rw [← k]; rfl
    have same := (Hierarchy.graph_ext F G).mp (eq_of_heq (Obj.box.inj e).2)
    exact (eq ⟨z,m⟩).mpr (congrFun same _)
  · intro k
    have same : F = G := funext fun Z => (eq Z).mp (k _ Z.property)
    rw [same]

theorem lambda_eta (h : eval ρ d = carrier i) (u : holds ρ (typed f (piSpace d a b))) :
    eval ρ (lambda d a (app f.up (.var 0))) = eval ρ f := by
  obtain ⟨F,hf⟩ := (has_map h ..).mp u
  rw [eval_lambda h,hf]
  have eq (z : Domain i) (m : source ρ i a z) :
      family ρ i (app f.up (.var 0)) z = one (F ⟨z,m⟩).val := by
    rw [family,source,beta (X := ⟨z,m⟩) ((eval_up ..).trans hf) rfl,← spread_one,slice_spread]
  congr 2
  apply Ty.ext
  · rintro _ ⟨z,w,rfl,m,n⟩
    rw [eq z m] at n
    cases n; exact ⟨⟨z,m⟩,rfl⟩
  · rintro _ ⟨Z,rfl⟩
    exact ⟨_,_,rfl,Z.property,by rw [eq _ Z.property]; rfl⟩

end ProofSTT.Foundation.Omega
