import ProofSTT.Foundation.Universe.Relative.Binding

/-! The box-free compiler for the outer model also works inside
any hereditary universe. It uses no information about the index. -/
namespace ProofSTT.Foundation.Universe.Relative
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Reduction (Relation pull direct Frame Symmetry label)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
open Reduction (witness body query hide adjust)

def table (U : Subset.{u}) := sums U contents

include c

theorem table_sub : table U ⊑ domain U := by
  rintro _ ⟨x,h,_,_,rfl,rfl,k⟩
  have t := code c.toClosed h
  exact paired c.toClosed t (c.descend t _ k)

omit c in
theorem table_row (h : U x) : fiber (table U) x = contents x := by
  funext y; simp [table,fiber,h]

theorem table_witness : satisfies U (push (table U) ρ) witness := by
  rw [local_witness c (table_sub c)]
  have t := canonical c
  constructor
  · intro x h; rw [table_row h]; exact c.member h
  · intro A h
    have e : tag U (fiber (table U)) A = tag U contents A := by
      funext x; apply propext; apply and_congr_right; intro p; rw [table_row p]
    rw [e]; exact t.full _ h
  · intro X h e; apply t.generated _ h
    rintro z (k|k|⟨k,p⟩)
    · exact e z (.inl k)
    · exact e z (.inr (.inl k))
    · exact e z (.inr (.inr ⟨k,by rwa [table_row k]⟩))

theorem table_body :
    within (domain U) (push (table U) ρ) (Reduction.body a) = within (domain U) ρ a := by
  have t : Symmetry.{u} id := ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩,fun _ => rfl,fun _ _ => rfl⟩
  apply body_adjust (ρ := ρ) (E := table U) c t (fun _ => Iff.rfl) a
  intro A
  rw [within,push,mask (table_sub c)]
  change tag U (fiber (table U)) A = domain U ⋒ boxes A
  apply Ty.ext
  · rintro x ⟨k,e⟩; rw [table_row k] at e
    exact ⟨code c.toClosed k,e ▸ box_contents (c.names _ k)⟩
  · rintro x ⟨k,p⟩
    have h := c.recognize k ⟨_,p⟩
    exact ⟨h,by rw [table_row h]; exact contents_eq p⟩

theorem witness_body {E : Subset.{u}} (h : E ⊑ domain U)
    (w : Local U (fiber E)) (ρ : Env.{u}) (a : Term) :
    pull (ambient c w).permute (within (domain U) (push E ρ) (Reduction.body a)) =
      within (domain U) (adjust (ambient c w).permute ρ) a := by
  apply body_adjust c (ambient c w).symmetry (preserves c w)
  intro A; rw [within,push,mask h]; exact represents c w A

theorem runtime_iff (s : valid 0 a) (v : Val) :
    within (domain U) ρ (hide a) (runtime v) ↔ within (domain U) ρ a (runtime v) := by
  rw [hide,local_ex c]
  constructor
  · rintro ⟨E,h,t⟩
    obtain ⟨k,m⟩ := local_select.mp t
    have w := (local_witness c h).mp k
    have e := witness_body c h w ρ a
    rw [closed s _ ρ] at e
    exact (congrFun e _).mp (by rwa [pull,(ambient c w).runtime])
  · intro h
    exact ⟨_,table_sub c,local_select.mpr ⟨table_witness c,by rwa [table_body c]⟩⟩

theorem validity (a b : Term) :
    (∀ ρ, satisfies U ρ (query a b)) ↔
      ∀ ρ, within (domain U) ρ a ⊑ within (domain U) ρ b := by
  simp only [query,local_type,local_imp c,local_inc c]
  constructor
  · intro h ρ
    have t := h ρ _ (table_sub c) (table_witness c)
    rwa [table_body c,table_body c] at t
  · intro h ρ E m p
    have k := (local_witness c m).mp p
    rw [← (ambient c k).symmetry.sub,witness_body c m k,witness_body c m k]
    exact h _

end ProofSTT.Foundation.Universe.Relative
