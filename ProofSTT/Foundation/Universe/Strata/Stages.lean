import ProofSTT.Foundation.Universe.Strata.Closure

/-!
The internal hierarchy is exactly the external hierarchy cut off
at the observing universe. This gives a precise meaning to a size
assumption inside any stratum.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
include c

theorem local_stratum : satisfies U ρ (stratum d) ↔ Hereditary (within (domain U) ρ d) := by
  simp only [stratum,local_both,local_closed c,local_inc c,within,local_names c,
    local_top,local_domain c]
  have e : domain (within (domain U) ρ d) ⊑ domain U :=
    fun _ m => member_bound c (bound c.toClosed ρ d) m
  constructor
  · rintro ⟨h,p,r⟩
    refine ⟨h,fun t => at_node.mp (p _ ⟨t,at_node.mpr (c.unpack (e _ t))⟩),?_⟩
    exact fun t m => r _ ⟨t,c.recognize (e _ t) m⟩
  · intro h
    refine ⟨h.toClosed,?_,fun _ k => h.recognize k.1 (c.names _ k.2)⟩
    rintro _ ⟨t,_,_,rfl,_⟩; exact at_node.mpr (h.unpack t)

theorem local_least (s : within (domain U) ρ d ⊑ U) :
    within (domain U) ρ (leastTy d) = least (within (domain U) ρ d) := by
  have p := least_closed (Ty.trans s c.names)
  have e := Ty.trans (least_le c.toClosed s) (show U ⊑ domain U from fun _ => code c.toClosed)
  have r (A : Subset.{u}) (m : A ⊑ domain U) (x) :
      within (domain U) (push A ρ)
        (guard (.meet (closedTy (.var 0)) (inc d.up (.var 0))) (.var 0)) x ↔
        domain U x ∧ (Closed A ∧ within (domain U) ρ d ⊑ A → A x) := by
    rw [local_guard c,local_both,local_closed c,local_inc c,local_up,within,push,mask m]
  rw [leastTy,within]
  apply Ty.ext
  · intro x h; exact ((r _ e x).mp (h _ e)).2 ⟨p,seed _⟩
  · intro x t A m; exact (r _ m x).mpr ⟨e x t,fun h => t _ h.1 h.2⟩

theorem local_next (k : Hereditary (within (domain U) ρ d)) :
    within (domain U) ρ (nextTy d) = U ⋒ successor (within (domain U) ρ d) := by
  let V := within (domain U) ρ d
  have e : V ⊑ U := fun x m => c.recognize (bound c.toClosed _ _ x m) (k.names _ m)
  have t : within (domain U) ρ (.join d (.box d)) ⊑ U := by
    rintro _ (m|⟨u,p⟩)
    · exact e _ m
    · exact c.recognize u ⟨_,p⟩
  rw [nextTy,local_least c t,within,within]
  by_cases q : U ⊑ V
  · have h : V = U := Ty.ext e q
    change least (V ⋓ (domain U ⋒ boxes V)) = U ⋒ successor V
    rw [h]
    apply Ty.ext
    · intro x m
      have l : U x := least_le c.toClosed (fun _ z =>
        z.elim id fun z => c.recognize z.1 ⟨_,z.2⟩) _ m
      exact ⟨l,below_next _ _ l⟩
    · exact fun _ m => seed _ _ (.inl m.1)
  · have h := (strict_iff k c).mp q
    have l : boxes V ⊑ U := fun _ p => h.named p
    have m := Ty.trans l (show U ⊑ domain U from fun _ => code c.toClosed)
    change least (V ⋓ (domain U ⋒ boxes V)) = U ⋒ successor V
    rw [mask m]
    exact (mask (least_le c.toClosed (fun _ t => t.elim (e _) (l _)))).symm

theorem local_inner (i : Nat) :
    within (domain U) ρ (inner i) = U ⋒ stage i := by
  induction i with
  | zero =>
    rw [inner,local_least (d := .bot) (ρ := ρ) c (fun _ k => k.elim),within]
    exact (mask (least_le c.toClosed (fun _ k => k.elim))).symm
  | succ i ih =>
    change within _ _ (nextTy (inner i)) = _
    rcases linear c (hereditary i) with e|e
    · have l : U ⋒ stage i = U := Ty.ext (fun _ t => t.1) (fun _ t => ⟨t,e _ t⟩)
      rw [l] at ih
      rw [local_next c (by rw [ih]; exact c),ih]
      apply Ty.ext
      · exact fun _ t => ⟨t.1,stage_sub _ _ (e _ t.1)⟩
      · exact fun _ t => ⟨t.1,below_next _ _ t.1⟩
    · rw [mask e] at ih
      rw [local_next c (by rw [ih]; exact hereditary _),ih]; rfl

theorem local_support (i : Nat) :
    satisfies U ρ (small (inner i)) ↔ InU U (stage i) := by
  rw [local_small c,local_inner c]
  rcases linear (hereditary i) c with k|k
  · rw [mask k]
  · have e : U ⋒ stage i = U := Ty.ext (fun _ t => t.1) (fun _ t => ⟨t,k _ t⟩)
    rw [e]
    exact ⟨fun h => (no_universe _ h).elim,fun h => ((strict_iff (hereditary _) c).mpr h k).elim⟩

theorem nested_model (k : Hereditary (within (domain U) ρ d)) :
    within (domain U) ρ (model d a) =
      within (domain (within (domain U) ρ d)) ρ a :=
  nesting c _ (local_domain c) k _

end ProofSTT.Foundation.Universe.Strata
