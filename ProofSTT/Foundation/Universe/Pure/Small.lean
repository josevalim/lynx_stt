import ProofSTT.Foundation.Universe.Pure.Eliminate

/-! Semantics of the six-constructor syntax inside a hereditary
universe. A positive nonemptiness test returns this domain, so
the local domain must also guard a negative test. -/
namespace ProofSTT.Foundation.Universe.Pure
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Omega.Pure (Small data ClosedAt)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
open Omega.Pure.Small (zero full leaves expand expand_shift join existsSet indexed atom)

include c

omit c in
theorem local_zero : within (domain U) ρ zero.expand = Ty.empty := by
  apply Ty.ext
  · intro x p; exact (p Ty.empty (fun _ k => k.elim)).2
  · exact fun _ h => h.elim

omit c in
theorem local_full : within (domain U) ρ Small.full.expand = domain U := by
  rw [Small.full,expand,within,local_zero]
  exact local_top (ρ := ρ)

theorem local_leaves : within (domain U) ρ Small.leaves.expand = domain U ⋒ leaf := by
  rw [Small.leaves,expand,within,expand,within,local_full]
  have t := local_atoms (ρ := ρ) c
  rw [Omega.Reduction.atoms,Omega.Reduction.pairs,within,within,local_top] at t
  exact t

theorem choice (s t : Small) :
    within (domain U) ρ (join s t).expand =
      within (domain U) ρ s.expand ⋓ within (domain U) ρ t.expand := by
  funext x; apply propext
  change (domain U x ∧ ¬((domain U x ∧ ¬within (domain U) ρ s.expand x) ∧
    (domain U x ∧ ¬within (domain U) ρ t.expand x))) ↔ _ ∨ _
  by_cases h : domain U x
  · simp [h,Classical.or_iff_not_imp_left]
  exact iff_of_false (fun k => h k.1) (fun k => h (k.elim
    (bound c.toClosed ρ s.expand x) (bound c.toClosed ρ t.expand x)))

omit c in
theorem test (s : Small) :
    within (domain U) ρ (Small.test s).expand x ↔
      domain U x ∧ ∃ y, within (domain U) ρ s.expand y := by
  change within (domain U) ρ (.iUnion _ Small.full.expand) x ↔ _
  rw [within]
  simp only [local_full]
  exact ⟨fun ⟨y,h,k⟩ => ⟨k,y,h⟩,fun ⟨k,y,h⟩ => ⟨y,h,k⟩⟩

omit c in
theorem atom_iff (e : A ⊑ domain U) :
    within (domain U) (push A ρ) Omega.Pure.Small.atom.expand x ↔ domain U x ∧ ∃ y, A = one y := by
  let a := Small.test (.meet (.var 1) (.var 0))
  let b := Small.test (.meet (.var 1) (.neg (.var 0)))
  let σ := push A ρ
  change (within (domain U) σ (Small.test (.var 0)).expand x ∧ ∀ X, X ⊑ domain U →
    domain U x ∧ ¬(within (domain U) (push X σ) a.expand x ∧
    within (domain U) (push X σ) b.expand x)) ↔ _
  simp only [a,b,σ,test]
  simp only [expand,within,push,mask e]
  simp only [Ty.meet,Ty.neg]
  constructor
  · rintro ⟨⟨d,y,m⟩,k⟩
    refine ⟨d,y,Ty.ext (fun z u => Classical.byContradiction fun n => ?_) ((one_le ..).mpr m)⟩
    exact (k (one y) ((one_le ..).mpr (e _ m))).2
      ⟨⟨d,y,m,e _ m,rfl⟩,d,z,u,e _ u,fun p => n p.2⟩
  · rintro ⟨d,y,rfl⟩
    exact ⟨⟨d,y,rfl⟩,fun X _ => ⟨d,by
      rintro ⟨⟨_,_,rfl,u⟩,_,_,rfl,_,n⟩; exact n u⟩⟩

theorem indexed_eq (s t : Small) :
    within (domain U) ρ (indexed s t).expand =
      within (domain U) ρ (.iUnion s.expand t.expand) := by
  funext x; apply propext
  let q := Small.test (.meet (.var 0) (.neg s.shift))
  change within (domain U) ρ (ex (.meet Omega.Pure.Small.atom.expand
    (.meet (.neg q.expand) t.expand))) x ↔ _
  have splitQ (A) (k : A ⊑ domain U) : within (domain U) (push A ρ) q.expand x ↔
      domain U x ∧ ∃ y, A y ∧ domain U y ∧ ¬ within (domain U) ρ s.expand y := by
    rw [test,expand,expand,expand,expand_shift,within,within,within,push,mask k,local_up]
    rfl
  rw [local_ex c,within]
  constructor
  · rintro ⟨A,h,m,⟨_,n⟩,k⟩
    obtain ⟨u,y,rfl⟩ := (atom_iff h).mp m
    exact ⟨y,Classical.byContradiction fun v =>
      n ((splitQ _ h).mpr ⟨u,_,rfl,h _ rfl,v⟩),k⟩
  · rintro ⟨y,p,m⟩
    have e := (one_le ..).mpr (bound c.toClosed _ _ _ p)
    have h := bound c.toClosed _ _ _ m
    refine ⟨one y,e,(atom_iff e).mpr ⟨h,_,rfl⟩,⟨h,?_⟩,m⟩
    intro w
    obtain ⟨_,_,rfl,_,n⟩ := (splitQ _ e).mp w
    exact n p

end ProofSTT.Foundation.Universe.Pure
