import ProofSTT.Foundation.Universe.Truth.Agreement

/-! Reading a named stack entry, fetching a row, and ranging over
all possible type assignments. -/
namespace ProofSTT.Foundation.Universe.Truth
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Limit (start parts parts_pair parts_start parse parse_code get fetch tagged)
open Hierarchy.Truth (unary binary)
universe u

variable {U V A B R : Subset.{u}} {x y z s : Obj.{u}}
variable {ρ : Env.{u}} {a b d e p r t : Term}

theorem point (k : domain V x) :
    within (domain V) (push (one x) ρ) (.var 0) = one x := mask ((one_le ..).mpr k)

theorem local_inter : within (domain V) ρ (inter a b) z ↔
    domain V z ∧ ∀ x, within (domain V) ρ a x → within (domain V) (push (one x) ρ) b z := by
  constructor
  · intro p
    exact ⟨p.1,fun x k => Classical.byContradiction fun m => p.2 ⟨x,k,p.1,m⟩⟩
  · rintro ⟨h,p⟩
    exact ⟨h,by rintro ⟨x,k,_,m⟩; exact m (p x k)⟩

theorem on_runtime (c : Hereditary V) :
    satisfies V ρ (every region p) ↔
      ∀ v, satisfies V (push (one (runtime v)) ρ) p := by
  rw [local_every c,local_region c]
  exact ⟨fun h x => h _ ⟨x,trivial,rfl⟩,by rintro h _ ⟨x,_,rfl⟩; exact h x⟩

theorem current_runtime (c : Hereditary V) (ρ : Env.{u}) (v : Val) :
    within (domain V) (push (one (runtime v)) ρ) (.var 0) = one (runtime v) :=
  point (all_runtime c.toClosed v)

theorem previous_runtime (c : Hereditary V) (ρ : Env.{u}) (v : Val) (X) :
    within (domain V) (push X (push (one (runtime v)) ρ)) (.var 1) = one (runtime v) :=
  current_runtime c ρ v

theorem get_row (c : Hereditary V) {v : Val} (k : within (domain V) ρ e = one s)
    (m : within (domain V) ρ t = one (runtime v)) :
    within (domain V) ρ (fetch r e t) = get (within (domain V) ρ r) s v := by
  rw [fetch,local_fiber c m,local_fiber c k]; rfl

theorem fetch_query (c : Hereditary V) : within (domain V) ρ (fetch r e t) =
    domain V ⋒ Limit.query (within (domain V) ρ r) (within (domain V) ρ e)
      (within (domain V) ρ t) := by
  have formula {a b} : within (domain V) ρ (Term.fiber a b) =
      domain V ⋒ fun y => product (within (domain V) ρ b) (one y) ⊑ within (domain V) ρ a := by
    funext y; apply propext
    rw [Term.fiber,local_collect,local_inc c,within,local_up,local_up]
    exact and_congr_right (fun k => by rw [point k])
  rw [fetch,formula,formula]
  funext y; apply propext; apply and_congr_right; intro k
  constructor
  · exact fun m z p => (m z p).2
  · intro m z p; refine ⟨?_,m z p⟩
    obtain ⟨x,_,rfl,q,rfl⟩ := p
    exact paired c.toClosed (bound c.toClosed _ _ _ q) k

variable (h : Step U V)
include h

theorem every_set (k : within (domain V) ρ d = domain U) :
    satisfies V ρ (every (powerTy d) p) ↔ ∀ A, ∀ q : A ⊑ domain U,
      satisfies V (push (one (entry h q)) ρ) p := by
  rw [local_every h.dst,local_power h.dst (by rw [k]; exact h.space),k]
  exact ⟨fun t _ q => t _ ((power_iff h).mpr ⟨_,q,rfl⟩),by
    intro t x m; obtain ⟨_,q,rfl⟩ := (power_iff h).mp m; exact t _ q⟩

theorem read_entry (q : A ⊑ domain U) :
    within (domain V) (push (one (entry h q)) ρ) (readSet (.var 0)) = A := by
  funext y; apply propext
  rw [readSet,local_ex h.dst]
  have r (B : Subset.{u}) (e : B ⊑ domain V) :
      within (domain V) (push B (push (one (entry h q)) ρ))
        (select (named (Term.var 0).up (.var 0)) (.var 0)) y ↔ A = B ∧ B y := by
    rw [local_select]
    change satisfies _ _ _ ∧ _ ↔ _
    rw [local_named h.dst,local_up,point (entry_in h q),within,push,mask e]
    apply and_congr_left; intro _
    exact ⟨by rintro ⟨_,m,rfl⟩; exact box_ext (boxed_entry h q) m,
      by rintro rfl; exact ⟨_,boxed_entry h q,rfl⟩⟩
  constructor
  · rintro ⟨B,e,k⟩; obtain ⟨rfl,p⟩ := (r B e).mp k; exact p
  · intro m
    have e := Ty.trans q h.sub
    exact ⟨_,e,(r A e).mpr ⟨rfl,m⟩⟩

theorem singleton_name (m : domain U x) :
    within (domain V) (push (one x) ρ) (.box (.var 0)) =
    one (entry h ((one_le ..).mpr m)) := by
  rw [within,point (h.sub _ m),boxed (boxed_entry h ((one_le ..).mpr m))]
  exact mask ((one_le ..).mpr (entry_in h _))

end ProofSTT.Foundation.Universe.Truth
