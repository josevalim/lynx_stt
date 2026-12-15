import ProofSTT.Foundation.Universe.Truth.Quantifiers

/-! A finite algebraic interpreter. The lower universe is a parameter.
The result is a type, allowing both data questions and reflected
inclusion questions. A truth query supplies no certificate. -/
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

def bindType (a b : Term) := ex (select (eqv (.var 0) a.up) b)

def interpretIn (d e t : Term) :=
  bindType (domainTy d) (ex (select (equations (.var 1) (.var 0))
    (fetch (.var 0) e.up.up t.up.up)))
def interpret (d t : Term) := interpretIn d truth t
def reflects (d : Term) := refineBy region (inc truth (interpret d.up (.var 0)))

theorem bind_valid {n} (s : valid n a) (k : valid (n+1) b) : valid n (bindType a b) := by
  simp [bindType,ex,select,eqv,inc,notP,diff,squash,truth,valid,s,k]
theorem domain_valid {n} (s : valid n d) : valid n (domainTy d) := by
  simp [domainTy,collect,refineBy,select,named,squash,truth,top,valid,s]
theorem eqs_valid : (equations (.var 1) (.var 0)).valid 2 := by decide +kernel

theorem interpretIn_valid {n} (s : valid n d) (k : valid n e) (l : valid n t) :
    valid n (interpretIn d e t) := by
  have q := Term.weaken eqs_valid (show 2 ≤ n+2 by omega)
  have f : valid (n+2) (fetch (.var 0) e.up.up t.up.up) :=
    fiber_valid (fiber_valid (by simp [valid]) (Term.valid_up (Term.valid_up k)))
      (Term.valid_up (Term.valid_up l))
  apply bind_valid (domain_valid s)
  simp [ex,select,valid,truth,q,f]

theorem interpret_valid {n} (s : valid n d) (k : valid n t) :
    valid n (interpret d t) := interpretIn_valid s rfl k
theorem reflects_valid {n} (s : valid n d) : valid n (reflects d) := by
  have t := interpret_valid (Term.valid_up s) (t := .var 0) (by simp [valid])
  have k := Term.weaken region_valid (Nat.zero_le n)
  simp [reflects,refineBy,select,inc,notP,diff,squash,truth,valid,k,t]

theorem bind_eq (c : Hereditary V) : within (domain V) ρ (bindType a b) =
    within (domain V) (push (within (domain V) ρ a) ρ) b := by
  funext x; apply propext
  rw [bindType,local_ex c]
  have t (X) (p : X ⊑ domain V) :
      satisfies V (push X ρ) (eqv (.var 0) a.up) ↔ X = within (domain V) ρ a := by
    rw [local_eqv c,within,push,mask p,local_up]
  constructor
  · rintro ⟨X,p,w⟩
    obtain ⟨q,k⟩ := local_select.mp w
    rwa [((t X p).mp q)] at k
  · exact fun h => ⟨_,bound c.toClosed ρ a,
      local_select.mpr ⟨(t _ (bound c.toClosed _ _)).mpr rfl,h⟩⟩

variable (h : Step U V)
include h

theorem interpret_stack (k : within (domain V) ρ d = U) (t : Term) (st : Stack h s)
    (he : within (domain V) ρ e = one s)
    (hc : within (domain V) ρ a = one (runtime (Limit.code t))) :
    within (domain V) ρ (interpretIn d e a) = within (domain U) (lookup s) t := by
  have eq (R) (p : R ⊑ domain V) :
      satisfies V (push R (push (domain U) ρ)) (equations (.var 1) (.var 0)) ↔ Correct h R := by
    rw [equations_iff h (by rw [within,push,push,mask h.sub]),within,push,mask p]
  have row (R) (p : R ⊑ domain V) :
      within (domain V) (push R (push (domain U) ρ))
        (fetch (.var 0) e.up.up a.up.up) = get R s (Limit.code t) := by
    rw [get_row h.dst (s := s) (v := Limit.code t) (by rw [local_up,local_up,he])
      (by rw [local_up,local_up,hc]),within,push,mask p]
  funext x; apply propext
  rw [interpretIn,bind_eq h.dst,local_domain h.dst,k,local_ex h.dst]
  constructor
  · rintro ⟨R,p,w⟩
    obtain ⟨m,l⟩ := local_select.mp w
    rwa [row R p,((eq R p).mp m).agrees t st] at l
  · intro l
    exact ⟨_,table_in h,local_select.mpr ⟨(eq _ (table_in h)).mpr (exists_correct h),
      by rwa [row _ (table_in h),(exists_correct h).agrees t st]⟩⟩

theorem interpret_code (k : within (domain V) ρ d = U) (t : Term)
    (m : within (domain V) ρ a = one (runtime (Limit.code t))) :
    within (domain V) ρ (interpret d a) = within (domain U) emptyEnv t := by
  rw [interpret,interpret_stack h k t .start rfl m,lookup_start]

theorem reflects_iff (k : within (domain V) ρ d = U) (t : Term) :
    within (domain V) ρ (reflects d) (runtime (Limit.code t)) ↔ satisfies U emptyEnv t := by
  rw [reflects,Relative.local_refine h.dst,local_region h.dst,
    and_iff_right (show spread any _ from ⟨_,trivial,rfl⟩),local_inc h.dst,truth,lit,one_le,
    interpret_code h ((local_up ..).trans k) t (current_runtime h.dst _ _)]
  rfl

theorem reflects_subtyping (k : within (domain V) ρ d = U)
    (s : a.valid 0) (t : b.valid 0) :
    within (domain V) ρ (reflects d) (runtime (Limit.code (inc a b))) ↔
      ∀ σ, within (domain U) σ a ⊑ within (domain U) σ b := by
  rw [reflects_iff h k,local_inc h.src]
  exact ⟨fun p σ => by rw [Relative.closed s σ emptyEnv,Relative.closed t σ emptyEnv]
                       exact p,fun p => p emptyEnv⟩

end ProofSTT.Foundation.Universe.Truth
