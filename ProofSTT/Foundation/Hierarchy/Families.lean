import ProofSTT.Foundation.Hierarchy.Abstraction

/-!
Types indexed by values as first-class mathematical objects. The space
of families over A contains exactly one point for every assignment
of a subset of Dⱼ to each point of A. The syntax never takes that host
assignment as an argument. An open type B(x) can be classified by
λ x : A. box(B(x)). The inverse operation applies and then decodes.
-/
namespace ProofSTT.Foundation.Hierarchy.Families
open Ty Term

variable {i j k : Nat} (u : Promotion i k) (v : Promotion (j+1) k)

def space (a : Term) := Mixed.pi u v a (universeOf j)
def classify (a b : Term) := Mixed.lam u v a (.box b)
def display (f x : Term) := decodeSet j (Mixed.app u v f x)

variable {a b x f : Term} {Γ : Scope}

theorem valid_space (h : a.valid Γ i) : (space u v a).valid Γ (k+1) :=
  Mixed.valid_pi u v h (valid_universe _ _)
theorem valid_classify (h : a.valid Γ i) (m : b.valid (i::Γ) j) :
    (classify u v a b).valid Γ (k+1) := Mixed.valid_lam u v h (valid_box m)
theorem valid_display (h : f.valid Γ (k+1)) (m : x.valid Γ i) :
    (display u v f x).valid Γ j := valid_decode (Mixed.valid_app u v h m)

variable (ρ : Assignment) (a : Term)

abbrev Over := {z // eval ρ i a z} → SetAt j

def asSection (F : Over (i := i) (j := j) ρ a) :
    Mixed.Section (eval ρ i a) (Mixed.family ρ i (j+1) (universeOf j)) :=
  fun x => ⟨Hierarchy.box (F x),(eval_universe ..).mpr ⟨F x,rfl⟩⟩

def code (F : Over (i := i) (j := j) ρ a) :=
  Hierarchy.box (Mixed.graph u v (asSection ρ a F))

theorem injective {F G : Over (i := i) (j := j) ρ a}
    (h : code u v ρ a F = code u v ρ a G) : F = G := by
  have e := (Mixed.graph_ext ..).mp ((box_eq ..).mp h)
  funext x
  exact (box_eq ..).mp (congrArg Subtype.val (congrFun e x))

theorem full (z : Domain (k+1)) :
    eval ρ (k+1) (space u v a) z ↔ ∃ F, z = code u v ρ a F := by
  rw [space,Mixed.full]
  constructor
  · rintro ⟨G,rfl⟩
    let F (x) := decode (G x).val
    have e : G = asSection ρ a F := by
      funext x
      apply Subtype.ext
      change (G x).val = Hierarchy.box (decode (G x).val)
      obtain ⟨Y,h⟩ := (eval_universe ..).mp (G x).property
      rw [h,decode_box]
    exact ⟨F,by rw [e]; rfl⟩
  · rintro ⟨F,rfl⟩; exact ⟨asSection ρ a F,rfl⟩

theorem quantify (p : Term) :
    holds ρ (every (k+1) (space u v a) p) ↔
      ∀ F, holds (add (one (code u v ρ a F)) ρ) p := by
  simp only [holds_every,full]
  exact ⟨fun h F => h _ ⟨F,rfl⟩,by rintro h _ ⟨F,rfl⟩; exact h F⟩

theorem compute (F : Over (i := i) (j := j) ρ a) (X : {z // eval ρ i a z})
    (hf : eval ρ (k+1) f = one (code u v ρ a F)) (hx : eval ρ i x = one X.val) :
    eval ρ j (display u v f x) = F X := by
  rw [display,eval_decode,Mixed.beta u v ρ a (universeOf j) (asSection ρ a F) X hf hx]
  exact union_one (F X)

theorem represents (b : Term) : eval ρ (k+1) (classify u v a b) =
    one (code u v ρ a (fun x => Mixed.family ρ i j b x.val)) := by
  rw [classify,Mixed.lam,eval_box]
  apply congrArg one
  exact congrArg Hierarchy.box (Mixed.graph_eq u v ρ a (universeOf j) (.box b)
    (asSection ρ a (fun x => Mixed.family ρ i j b x.val)) (fun _ => rfl))

theorem intro (b : Term) : eval ρ (k+1) (classify u v a b) ⊑ eval ρ (k+1) (space u v a) := by
  rw [represents,one_le,full]
  exact ⟨_,rfl⟩

theorem beta (hb : b.valid (i::Γ) j) {X : Domain i} (m : eval ρ i a X)
    (s : eval ρ i x = one X) :
    eval ρ j (display u v (classify u v a b) x) = eval ρ j (b.inst x) := by
  rw [display,classify,eval_decode,Mixed.compute u v ρ a (.box b) m s,Mixed.family,
    eval_box,union_one,eval_inst ρ hb,s]

theorem eta {z : Domain (k+1)} (hf : eval ρ (k+1) f = one z)
    (m : eval ρ (k+1) (space u v a) z) :
    eval ρ (k+1) (classify u v a (display u v f.up (.var 0))) = eval ρ (k+1) f := by
  obtain ⟨F,rfl⟩ := (full ..).mp m
  rw [represents,hf]
  apply congrArg one
  apply congrArg (code u v ρ a)
  funext x
  unfold Mixed.family display
  rw [eval_decode]
  have h : eval (add (one x.val) ρ) (k+1) f.up = one (code u v ρ a F) :=
    (eval_up ..).trans hf
  have d : eval (add (one x.val) ρ) i (.var 0) = one x.val := by simp
  have y := Term.application _ _ h (u.singleton _ _ d)
  rw [Mixed.app,v.back_single _ _ (y.trans (Mixed.graph_apply u v (asSection ρ a F) x))]
  exact union_one (F x)

end ProofSTT.Foundation.Hierarchy.Families
