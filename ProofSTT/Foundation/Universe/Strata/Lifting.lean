import ProofSTT.Foundation.Universe.Strata.WellOrder

/-!
Raising the host universe cannot manufacture an extra member
of an already supported canonical stage. The first stage after
a collapse is exactly where the upward comparison changes.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
universe u

variable {A U V : Subset.{u}} {x y : Obj.{u}}
variable {B : Obj.{u} → Subset.{u}} {W : Subset.{u+1}}

theorem lower_name : InU (lowerSet W) A ↔ IsSmall A ∧ InU W (higherSet A) := by
  constructor
  · intro p
    obtain ⟨x,k,m⟩ := p
    exact ⟨box_small k,_,higher_boxes k,m⟩
  · rintro ⟨s,h⟩
    exact ⟨_,s.witness,h.named (higher_boxes s.witness)⟩

theorem lower_closed (c : Closed W) : Closed (lowerSet W) where
  names x p := by
    obtain ⟨_,k⟩ := c.names _ p
    induction x using structural with
    | l => rw [higher_atom] at k; exact (box_atom k).elim
    | p => rw [higher_node] at k; exact (box_node k).elim
    | g => exact ⟨_,isGroup _⟩
  base := lower_name.mpr ⟨IsSmall.runtimeSet _,by rw [higher_spread]; exact c.base⟩
  down h e := lower_name.mpr ⟨h.small.sub e,c.down (lower_name.mp h).2 (higher_mono e)⟩
  prod h k := lower_name.mpr ⟨h.small.prod k.small,by
    rw [higher_product]; exact c.prod (lower_name.mp h).2 (lower_name.mp k).2⟩
  pow h := lower_name.mpr ⟨h.small.pow,by rw [higher_power h.small]; exact c.pow (lower_name.mp h).2⟩
  union {A B} h k := by
    apply lower_name.mpr
    refine ⟨h.small.union (fun x a => (k x a).small),?_⟩
    let E (y : Obj.{u+1}) : Subset.{u+1} :=
      fun z => ∃ x, y = higher x ∧ higherSet (B x) z
    have d (x) : E (higher x) = higherSet (B x) := by funext z; simp [E]
    have m : InU W (unionAt (higherSet A) E) := by
      apply c.union (lower_name.mp h).2
      rintro _ ⟨x,a,rfl⟩; rw [d]; exact (lower_name.mp (k x a)).2
    apply c.down m
    rintro _ ⟨_,⟨x,a,t⟩,rfl⟩
    exact ⟨_,at_higher.mpr a,by rw [d]; exact at_higher.mpr t⟩

theorem higher_le : higherSet U ⊑ W ↔ U ⊑ lowerSet W :=
  ⟨fun h _ p => h _ (at_higher.mpr p),by rintro h _ ⟨x,p,rfl⟩; exact h x p⟩

theorem higher_universe (U : Subset.{u}) :
    higherSet (domain U) = domain (higherSet U) := by
  apply Ty.ext
  · rintro _ ⟨x,p,rfl⟩
    change InU (higherSet U) (one (higher x))
    rw [← higher_point]
    exact higher_inU (show InU U (one x) from p)
  · intro y p
    obtain ⟨A,h,k⟩ := higher_inU_iff.mp p
    obtain ⟨x,a,rfl⟩ := (congrFun k y).mp rfl
    rw [← higher_point] at k
    have e : one x = A := by simpa only [lower_higher] using congrArg lowerSet k
    exact at_higher.mpr (show InU U (one x) by rwa [e])

theorem Hereditary.raised (c : Hereditary U) : Hereditary (higherSet U) where
  toClosed := c.toClosed.higher
  unpack := by
    intro x y h
    rw [← higher_universe] at *
    obtain ⟨z,t,k⟩ := h
    induction z using structural with
    | l => rw [higher_atom] at k; exact (node_atom k).elim
    | g => rw [higher_group] at k; exact (node_group k).elim
    | p a b =>
      rw [higher_node] at k
      obtain ⟨rfl,rfl⟩ := node_eq.mp k
      exact ⟨at_higher.mpr (c.unpack t).1,at_higher.mpr (c.unpack t).2⟩
  recognize := by
    intro x h
    rw [← higher_universe] at h
    obtain ⟨z,t,rfl⟩ := h
    intro p
    have q := (lower_closed codes_closed).names z p
    exact at_higher.mpr (c.recognize t q)

theorem higher_least (s : A ⊑ codes) :
    higherSet (least A) = least (higherSet A) := by
  apply Ty.ext
  · exact higher_le.mpr (least_le (lower_closed (least_closed
      (Ty.trans (higher_mono s) higher_codes))) (higher_le.mp (seed _)))
  · exact least_le (least_closed s).higher (higher_mono (seed _))

theorem higher_stage_sub (i : Nat) : higherSet.{u} (stage i) ⊑ stage i := by
  induction i with
  | zero => exact higher_le.mpr (least_le (lower_closed (stage_closed _)) (fun _ k => k.elim))
  | succ i ih =>
    refine higher_le.mpr (least_le (lower_closed (stage_closed (i+1))) ?_)
    rintro z (h|p)
    · exact stage_sub i _ (ih _ (at_higher.mpr h))
    · have r := stage_in (higher_small.{u} (stage i) |>.sub
        (show stage.{u+1} i ⊑ higherSet.{u} (stage i) by
          apply (stage_room (box_small p)).raised.bound))
      exact ((stage_closed _).down r ih).named (higher_boxes p)

theorem higher_stage {i : Nat} (h : Supports.{u} i) :
    higherSet.{u} (stage i) = stage i :=
  Ty.ext (higher_stage_sub _) (by
    cases i with
    | zero => exact least_le (stage_closed 0).higher (fun _ k => k.elim)
    | succ i =>
      have t := supports_iff.mp h
      exact Room.bound (U := higherSet (stage (i+1))) (n := i+1)
        ⟨(stage_closed _).higher,_,higher_mono (stage_sub i),higher_inU (stage_in t),
          (stage_room t).raised⟩)

theorem domain_lift {i} (h : Supports.{u} i) :
    higherSet.{u} (domain (stage i)) = domain (stage i) := by
  rw [higher_universe,higher_stage h]

theorem first_failure (n : Nat) (k : ¬ Supports.{u} n) :
    ∃ i < n, Supports.{u} i ∧ ¬ Supports.{u} (i+1) := by
  induction n with
  | zero => exact (k ground).elim
  | succ n ih =>
    by_cases h : Supports.{u} n
    · exact ⟨n,Nat.lt_succ_self n,h,k⟩
    obtain ⟨i,p,q⟩ := ih h
    exact ⟨i,Nat.lt_succ_of_lt p,q⟩

theorem higher_stage_iff (n : Nat) :
    higherSet.{u} (stage n) = stage n ↔ Supports.{u} n := by
  refine ⟨fun h => Classical.byContradiction fun k => ?_,higher_stage⟩
  obtain ⟨i,p,t,r⟩ := first_failure n k
  have e : stage.{u} n = stage i := (stops _ r (Nat.le_of_lt p)).trans (stops _ r (Nat.le_refl i)).symm
  rw [e,higher_stage t] at h
  exact stage_strict (supports_iff.mp t.up) p (by rw [h]; exact Ty.refl _)

theorem limit_collapse {i : Nat} (k : ¬ Supports.{u} (i+1)) :
    limit.{u} = stage i := by
  refine Ty.ext ?_ (stage_limit i)
  rw [stops _ k (Nat.le_refl _)]
  exact limit_closed.names

theorem higher_limit_sub : higherSet.{u} limit ⊑ limit := by
  refine higher_le.mpr ((limit_le (lower_closed limit_closed.toClosed)).mpr ?_)
  exact fun i => higher_le.mp (Ty.trans (higher_stage_sub i) (stage_limit i))

theorem higher_limit_iff :
    higherSet.{u} limit = limit ↔ ∀ n, Supports.{u} n := by
  constructor
  · intro h n
    apply Classical.byContradiction
    intro k
    obtain ⟨i,_,t,r⟩ := first_failure n k
    rw [limit_collapse r,higher_stage t] at h
    exact stage_strict (supports_iff.mp t.up) (Nat.lt_succ_self i) (by
      conv => rhs; rw [h]
      exact stage_limit _)
  · intro h
    refine Ty.ext higher_limit_sub ((limit_le limit_closed.toClosed.higher).mpr ?_)
    intro i
    rw [← higher_stage (h i)]
    exact higher_mono (stage_limit i)

end ProofSTT.Foundation.Universe.Strata
