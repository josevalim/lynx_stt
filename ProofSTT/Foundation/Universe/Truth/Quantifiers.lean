import ProofSTT.Foundation.Universe.Truth.Laws

/-! The two quantifiers use different domains. A type substitution may
be any subset of the smaller domain, whereas an indexed-union step
pushes a singleton containing the chosen value. -/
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

variable (h : Step U V)
include h

theorem read_all {v} (k : within (domain V) ρ d = domain U)
    (m : within (domain V) ρ e = one s) (p : within (domain V) ρ t = one (runtime v)) :
    within (domain V) ρ (readAll d r e t) = allRows h (within (domain V) ρ r) s v := by
  funext z; apply propext
  rw [readAll,local_inter,local_power h.dst (by rw [k]; exact h.space),k]
  have fetch_at (A : Subset.{u}) (q : A ⊑ domain U) :
      within (domain V) (push (one (entry h q)) ρ) (fetch r.up (.prod (.var 0) e.up) t.up) =
      get (within (domain V) ρ r) (cons h q s) v := by
    rw [get_row h.dst (s := cons h q s) (v := v)
      (by rw [pair,point (entry_in h q),local_up,m,product_one]; rfl) (by rwa [local_up]),local_up]
  constructor
  · intro l A q
    have t := l.2 _ ((power_iff h).mpr ⟨A,q,rfl⟩)
    rwa [fetch_at] at t
  · intro l
    have t := l Ty.empty (fun _ m => m.elim)
    refine ⟨(h.dst.unpack (h.dst.unpack (bound h.dst.toClosed ρ r _ t)).2).2,?_⟩
    intro x g
    obtain ⟨A,q,rfl⟩ := (power_iff h).mp g
    rw [fetch_at]; exact l _ q

theorem read_union {v w} (k : within (domain V) ρ d = domain U)
    (m : within (domain V) ρ e = one s) (p : within (domain V) ρ a = one (runtime v))
    (q : within (domain V) ρ b = one (runtime w)) :
    within (domain V) ρ (readUnion d r e a b) = someRows h (within (domain V) ρ r) s v w := by
  have fetch_at (x) (u : domain U x) :
      within (domain V) (push (one x) ρ)
        (fetch r.up (.prod (.box (.var 0)) e.up) b.up) =
        get (within (domain V) ρ r) (cons h ((one_le ..).mpr u) s) w := by
    rw [get_row h.dst (s := cons h ((one_le ..).mpr u) s) (v := w)
      (by rw [pair,singleton_name h u,local_up,m,product_one]; rfl) (by rwa [local_up]),local_up]
  rw [readUnion,within,meet,k,get_row h.dst m p]
  apply Ty.ext
  · rintro _ ⟨x,⟨u,t⟩,l⟩; exact ⟨x,u,t,by rwa [fetch_at x u] at l⟩
  · rintro _ ⟨x,u,t,l⟩; exact ⟨x,⟨u,t⟩,by rwa [fetch_at x u]⟩

theorem quantifiers_iff (k : within (domain V) ρ d = domain U)
    (m : within (domain V) ρ e = one s) :
    satisfies V ρ (quantifiers d r e) ↔ binders h (within (domain V) ρ r) s := by
  rw [quantifiers,local_both,on_runtime h.dst,on_runtime h.dst]
  apply and_congr
  · apply forall_congr'; intro v
    rw [local_eqv h.dst,read_all h ((local_up ..).trans k) ((local_up ..).trans m)
      (current_runtime h.dst _ v)]
    simp only [fetch_query h.dst,local_up,truth,tagged,pair,lit,current_runtime h.dst,
      Limit.product_runtime,m,Limit.query_one,unmask h.dst]; rfl
  · apply forall_congr'; intro v
    rw [on_runtime h.dst]
    apply forall_congr'; intro w
    rw [local_eqv h.dst,read_union h ((local_up ..).trans ((local_up ..).trans k))
      ((local_up ..).trans ((local_up ..).trans m))
      (previous_runtime h.dst _ v _) (current_runtime h.dst _ w)]
    simp only [fetch_query h.dst,local_up,truth,tagged,pair,lit,current_runtime h.dst,
      previous_runtime h.dst,Limit.product_runtime,m,Limit.query_one,unmask h.dst]; rfl

theorem equations_iff (k : within (domain V) ρ d = domain U) :
    satisfies V ρ (equations d r) ↔ Correct h (within (domain V) ρ r) := by
  simp only [equations,local_both,initial_iff h.dst,local_every h.dst,local_top]
  have step (x) (p : domain V x) :
      (satisfies V (push (one x) ρ) (basics d.up r.up (.var 0)) ∧
        satisfies V (push (one x) ρ) (slots d.up r.up (.var 0)) ∧
        satisfies V (push (one x) ρ) (quantifiers d.up r.up (.var 0))) ↔
      (basic U (within (domain V) ρ r) x ∧ variables h (within (domain V) ρ r) x ∧
        binders h (within (domain V) ρ r) x) := by
    have t := (local_up (domain V) ρ (one x) d).trans k
    rw [basics_iff h t (point p),slots_iff h t (point p),quantifiers_iff h t (point p),local_up]
  exact ⟨fun p => ⟨p.1,fun x q => ((step x q).mp (p.2 x q)).1,
      fun x q => ((step x q).mp (p.2 x q)).2.1,fun x q => ((step x q).mp (p.2 x q)).2.2⟩,
    fun p => ⟨p.init,fun x q => (step x q).mpr ⟨p.ops x q,p.vars x q,p.bind x q⟩⟩⟩

end ProofSTT.Foundation.Universe.Truth
