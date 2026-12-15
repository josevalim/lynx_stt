import ProofSTT.Foundation.Universe.Strata.Absolute

/-! Local quantifiers and logic. The type quantifier ranges over
all subsets of the domain, including the ones with no local name. -/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)

theorem mask (t : A ⊑ D) : D ⋒ A = A := Ty.ext (fun _ h => h.2) (fun _ h => ⟨t _ h,h⟩)

theorem local_rename (D : Subset.{u}) (ρ : Env.{u}) (r : Nat → Nat) (t : Term) :
    within D ρ (t.rename r) = within D (ρ ∘ r) t := by
  have shift (ρ : Env.{u}) (r : Nat → Nat) (X) :
      (push X ρ ∘ T.liftRen r) = push X (ρ ∘ r) := by funext i; cases i <;> rfl
  induction t generalizing ρ r <;> simp only [within,Term.rename, *] <;> rfl

theorem local_up (D : Subset.{u}) (ρ : Env.{u}) (X) (t : Term) :
    within D (push X ρ) t.up = within D ρ t := local_rename _ _ _ _

def satisfies (U : Subset.{u}) (ρ : Env.{u}) (p : Term) := within (domain U) ρ p (runtime .nil)

theorem local_top : within D ρ top = D := by
  funext x; simp [top,within,Ty.meet,Ty.neg,Ty.empty]

theorem local_both : satisfies U ρ (.meet a b) ↔ satisfies U ρ a ∧ satisfies U ρ b := Iff.rfl
theorem local_type : satisfies U ρ (everyType p) ↔
    ∀ A, A ⊑ domain U → satisfies U (push A ρ) p :=
  ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

theorem local_select : within D ρ (select p a) x ↔
    within D ρ p (runtime .nil) ∧ within D ρ a x := by
  simp only [select,within,local_up,truth,Ty.meet,one]
  constructor
  · rintro ⟨_,⟨rfl,k⟩,t⟩; exact ⟨k,t⟩
  · exact fun h => ⟨_,⟨rfl,h.1⟩,h.2⟩

theorem local_squash : satisfies U ρ (squash a) ↔ ∃ x, within (domain U) ρ a x :=
  ⟨fun ⟨x,h,_⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,h,rfl⟩⟩

include c

theorem local_named : satisfies U ρ (named d a) ↔
    InU (within (domain U) ρ d) (within (domain U) ρ a) := by
  rw [named,local_squash]
  constructor
  · rintro ⟨x,p,_,k⟩; exact ⟨x,k,p⟩
  · rintro ⟨x,k,p⟩; exact ⟨x,p,bound c.toClosed ρ d _ p,k⟩

theorem local_small : satisfies U ρ (small a) ↔ InU U (within (domain U) ρ a) := by
  rw [small,local_squash]
  constructor
  · rintro ⟨x,t,h⟩; exact (c.at_code h).mp t
  · rintro ⟨x,k,t⟩; exact ⟨x,code c.toClosed t,k⟩

theorem local_not : satisfies U ρ (notP p) ↔ ¬satisfies U ρ p :=
  ⟨fun h => h.2.2,fun h => ⟨rfl,all_runtime c.toClosed _,h⟩⟩

theorem local_imp : satisfies U ρ (imp a b) ↔ (satisfies U ρ a → satisfies U ρ b) := by
  change satisfies U ρ (notP a) ∨ satisfies U ρ b ↔ _
  rw [local_not c,Classical.or_iff_not_imp_left,Classical.not_not]

theorem local_inc : satisfies U ρ (inc a b) ↔ within (domain U) ρ a ⊑ within (domain U) ρ b := by
  rw [inc,local_not c,local_squash]
  constructor
  · intro h x t
    exact Classical.byContradiction fun m => h ⟨x,t,bound c.toClosed ρ a _ t,m⟩
  · rintro h ⟨x,t,_,p⟩; exact p (h x t)

theorem local_eqv : satisfies U ρ (eqv a b) ↔ within (domain U) ρ a = within (domain U) ρ b := by
  rw [eqv,local_both,local_inc c,local_inc c]
  exact ⟨fun h => Ty.ext h.1 h.2,by intro h; rw [h]; exact ⟨Ty.refl _,Ty.refl _⟩⟩

theorem local_every : satisfies U ρ (every a p) ↔
    ∀ x, within (domain U) ρ a x → satisfies U (push (one x) ρ) p := by
  constructor
  · intro h x t
    exact Classical.byContradiction fun m => h.2.2 ⟨x,t,all_runtime c.toClosed _,m⟩
  · refine fun h => ⟨rfl,all_runtime c.toClosed _,?_⟩
    rintro ⟨x,t,_,p⟩; exact p (h x t)

theorem local_ex : within (domain U) ρ (ex b) x ↔
    ∃ A, A ⊑ domain U ∧ within (domain U) (push A ρ) b x := by
  constructor
  · intro h
    exact Classical.byContradiction fun k => h.2 fun A p => ⟨h.1,fun t => k ⟨A,p,t⟩⟩
  · rintro ⟨A,k,p⟩; exact ⟨bound c.toClosed _ _ x p,fun m => (m A k).2 p⟩

theorem local_guard : within (domain U) ρ (guard p a) x ↔
    domain U x ∧ (satisfies U ρ p → within (domain U) ρ a x) := by
  constructor
  · rintro (h|t)
    · exact ⟨h.1,fun k => (h.2 (local_select.mpr ⟨k,by rw [local_top]; exact h.1⟩)).elim⟩
    · exact ⟨bound c.toClosed _ _ x t,fun _ => t⟩
  · rintro ⟨h,k⟩
    by_cases q : satisfies U ρ p
    · exact .inr (k q)
    exact .inl ⟨h,fun m => q (local_select.mp m).1⟩

end ProofSTT.Foundation.Universe.Strata
