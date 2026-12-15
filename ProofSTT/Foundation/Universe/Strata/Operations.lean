import ProofSTT.Foundation.Universe.Strata.Nesting

/-! Local boxes name precisely the types of their own stratum. -/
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

theorem member_bound (e : V ⊑ domain U) (t : InU V A) : InU U A := by
  obtain ⟨x,p,m⟩ := t
  exact (c.at_code p).mp (e _ m)

theorem local_names : within (domain U) ρ names = U := by
  funext x; apply propext; rw [names,local_ex c]
  constructor
  · rintro ⟨_,_,p,k⟩; exact c.recognize p ⟨_,k⟩
  · intro h
    have e := inhabit c.toClosed (c.member h)
    exact ⟨_,e,code c.toClosed h,by rw [within,push,mask e]; exact box_contents (c.names _ h)⟩

theorem local_power (k : InU U (within (domain U) ρ a)) :
    within (domain U) ρ (powerTy a) = power (within (domain U) ρ a) := by
  funext x; apply propext
  rw [powerTy,local_ex c]
  constructor
  · rintro ⟨X,p,h⟩
    obtain ⟨m,_,e⟩ := local_select.mp h
    change satisfies _ _ _ at m
    rw [local_inc c,local_up] at m
    exact ⟨_,m,e⟩
  · rintro ⟨A,t,e⟩
    have p := c.down k t
    have w := inhabit c.toClosed p
    refine ⟨_,w,local_select.mpr ⟨(local_inc c).mpr ?_,(c.at_code e).mpr p,?_⟩⟩
    · rw [local_up,within,push,mask w]; exact t
    · rw [within,push,mask w]; exact e

omit c in
theorem local_collect : within (domain U) ρ (collect p) x ↔
    domain U x ∧ satisfies U (push (one x) ρ) p := by
  rw [collect,refineBy,within,local_top]
  constructor
  · rintro ⟨y,h,k⟩
    obtain ⟨t,_,e⟩ := local_select.mp k
    change x = y at e
    subst x; exact ⟨h,t⟩
  · rintro ⟨h,t⟩; exact ⟨_,h,local_select.mpr ⟨t,h,rfl⟩⟩

theorem local_domain : within (domain U) ρ (domainTy d) =
    domain (within (domain U) ρ d) := by
  funext x; apply propext
  rw [domainTy,local_collect,local_named c,local_up,within,push]
  constructor
  · rintro ⟨h,t⟩; rwa [mask ((one_le ..).mpr h)] at t
  · intro h
    have e := member_bound c (bound c.toClosed ρ d) h
    exact ⟨e,by rw [mask ((one_le ..).mpr (show domain U x from e))]; exact h⟩

theorem local_fiber (h : within (domain U) ρ j = one x) :
    within (domain U) ρ (Term.fiber a j) = fiber (within (domain U) ρ a) x := by
  funext y; apply propext
  rw [Term.fiber,local_collect,local_inc c,within,local_up,local_up,h,within,push]
  constructor
  · rintro ⟨t,k⟩
    rwa [mask ((one_le ..).mpr t),product_one,one_le] at k
  · intro m
    have p := (c.unpack (bound c.toClosed ρ a _ m)).2
    exact ⟨p,by rw [mask ((one_le ..).mpr p),product_one,one_le]; exact m⟩

theorem local_mu : within (domain U) ρ (mu b) x ↔
    ∀ A, A ⊑ domain U → within (domain U) (push A ρ) b ⊑ A → A x := by
  rw [mu,within]
  have r (A) (t : A ⊑ domain U) :
      within (domain U) (push A ρ) (guard (inc b (.var 0)) (.var 0)) x ↔
        domain U x ∧ (within (domain U) (push A ρ) b ⊑ A → A x) := by
    rw [local_guard c,local_inc c,within,push,mask t]
  constructor
  · exact fun h A t => ((r A t).mp (h A t)).2
  · intro h A t
    exact (r _ t).mpr ⟨h _ (Ty.refl _) (bound c.toClosed _ b),h _ t⟩

theorem local_leaf : within (domain U) ρ leaves x ↔ ∃ a h, x = atom a h := by
  rw [leaves,within,within,within,local_top,local_names c]
  constructor
  · intro h
    induction x using structural with
    | l a p => exact ⟨a,p,rfl⟩
    | p x y => exact (h.2 (.inl (at_node.mpr (c.unpack h.1)))).elim
    | g I f => exact (h.2 (.inr (c.recognize h.1 ⟨_,isGroup _⟩))).elim
  · rintro ⟨a,p,rfl⟩
    refine ⟨by rw [atom_runtime]; exact all_runtime c.toClosed _,?_⟩
    rintro (⟨_,_,e,_⟩|t)
    · exact atom_node e
    obtain ⟨_,k⟩ := c.names _ t
    exact box_atom k

theorem local_region : within (domain U) ρ region = spread any := by
  apply Ty.ext
  · intro x h
    have p := inhabit c.toClosed c.base
    apply (local_mu c).mp h _ p
    rw [layer,within,within,within,push,mask p]
    rintro z (h|⟨_,_,rfl,⟨x,_,rfl⟩,⟨y,_,rfl⟩⟩)
    · obtain ⟨a,k,rfl⟩ := (local_leaf c).mp h
      exact ⟨a,trivial,atom_runtime a k⟩
    · exact ⟨.cons x y,trivial,rfl⟩
  · rintro _ ⟨x,_,rfl⟩
    apply (local_mu c).mpr
    intro X e k
    rw [layer,within,within,within,push,mask e] at k
    let rec go (v : Val) : X (runtime v) := by
      apply k
      cases v with
      | cons a b => exact .inr (at_node.mpr ⟨go a,go b⟩)
      | _ => exact .inl ((local_leaf c).mpr ⟨_,_,rfl⟩)
    exact go x

end ProofSTT.Foundation.Universe.Strata
