import ProofSTT.Foundation.Universe.Truth.Uniform

/-! No internal test for all closed inclusions, even those with a
singleton on the left. With a description of the source model, one
strict step is both necessary and sufficient. -/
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
open Omega.Pure (Small)
open Hierarchy.Truth (Serial)
open Hierarchy.Truth.Serialization (relation entry_iff)
open Limit (code tokens tokensBody serial)

theorem no_self (c : Hereditary V) (q : Term) (s : q.valid 0) :
    ¬∀ t : Term, t.valid 0 →
      (within (domain V) emptyEnv q (runtime (code t)) ↔
       within (domain V) emptyEnv t (runtime (code t))) := by
  intro h
  have bad := h (.neg q) s
  rw [neg,Ty.meet,and_iff_right (all_runtime c.toClosed _),Ty.neg] at bad
  exact (fun n => n (bad.mpr n)) (fun k => bad.mp k k)

theorem no_inclusion_test (v : Hereditary V) (q : Term) (s : q.valid 0) :
    ¬∀ (x : Val) (b : Term), b.valid 0 →
      (within (domain V) emptyEnv q (runtime (code (inc (.lit x) b))) ↔
       within (domain V) emptyEnv b (runtime x)) := by
  intro h
  let pairCode (k : Nat) (x y : Term) := tagged k (.prod x y)
  let quoteInc (x : Term) :=
    tagged 6 (.prod (.lit (code truth))
      (tagged 3 (pairCode 9 truth (.prod (pairCode 6 (tagged 1 x) (tagged 3 x))
        (.lit (code truth))))))
  let d := refineBy top (notP (inc (quoteInc (.var 0)) q.up))
  have ok : d.valid 0 := by
    simp [d,quoteInc,pairCode,tagged,refineBy,select,top,truth,notP,diff,inc,squash,valid,s]
  let c := code d
  let σ := push (one (runtime c)) emptyEnv
  have e : within (domain V) σ (quoteInc (.var 0)) = one (runtime (code (inc (.lit c) d))) := by
    simp only [quoteInc,pairCode,tagged,truth,pair,lit,σ,current_runtime v,Limit.product_runtime]
    rfl
  have m : within (domain V) emptyEnv d (runtime c) ↔
      ¬within (domain V) emptyEnv q (runtime (code (inc (.lit c) d))) := by
    conv => lhs; unfold d
    rw [Relative.local_refine v,local_top,and_iff_right (all_runtime v.toClosed _),
      local_not v,local_inc v,e,one_le,local_up]
  have z := (h c d ok).trans m
  exact (fun n => n (z.mpr n)) (fun u => z.mp u u)

def Reflects (U V : Subset.{u}) := ∃ q : Term, q.valid 0 ∧
  ∀ a b : Term, a.valid 0 → b.valid 0 →
    (within (domain V) emptyEnv q (runtime (code (inc a b))) ↔
      ∀ σ, within (domain U) σ a ⊑ within (domain U) σ b)

theorem no_reflection (v : Hereditary V) : ¬ Reflects V V := by
  rintro ⟨q,s,h⟩
  apply no_inclusion_test v q s
  intro x b k
  rw [h _ _ rfl k]
  simp only [lit,one_le]
  exact ⟨fun p => p emptyEnv,fun p σ => by rw [Relative.closed k σ emptyEnv]; exact p⟩

theorem reflection_iff (c : Hereditary U) (v : Hereditary V) (m : Described U V) :
    Reflects U V ↔ InU V U := by
  obtain ⟨d,k,q⟩ := m
  constructor
  · intro l
    apply (strict_iff c v).mp
    intro w
    have r : U ⊑ V := fun x p => v.recognize (bound v.toClosed _ d x (by rwa [q])) (c.names x p)
    apply no_reflection v; rwa [Ty.ext r w] at l
  · intro h
    exact ⟨_,reflects_valid k,fun _ _ => reflects_subtyping ⟨c,v,h⟩ q⟩

theorem finite_reflection {i j} (k : i < j) :
    Reflects.{u} (stage i) (stage j) ↔ Supports.{u} (i+1) := by
  have m := describe_stage (hereditary.{u} j) (cumulative (Nat.le_of_lt k))
  rw [reflection_iff (hereditary _) (hereditary _) m,
    ← stronger_iff (hereditary _) (hereditary _) m,finite_strict k]

theorem no_reverse (c : Hereditary U) (v : Hereditary V) (m : Described U V) :
    ¬ Reflects V U := by
  obtain ⟨d,k,q⟩ := m
  rintro ⟨t,s,h⟩
  apply no_reflection v
  refine ⟨model d t,restrict_valid (domain_valid k) s,fun a b l r => ?_⟩
  rw [nested_model v (by rw [q]; exact c),q,h a b l r]

theorem exact_reflection (i j) :
    Reflects.{u} (stage i) (stage j) ↔ i < j ∧ Supports.{u} (i+1) := by
  by_cases k : i < j
  · rw [finite_reflection k,and_iff_right k]
  · have m := describe_stage (hereditary.{u} i) (cumulative (Nat.le_of_not_gt k))
    exact iff_of_false (no_reverse (hereditary j) (hereditary i) m) (fun h => k h.1)

theorem exact_gain (i j) :
    Stronger.{u} (stage i) (stage j) ↔ i < j ∧ Supports.{u} (i+1) := by
  by_cases k : i < j
  · rw [finite_strict k,and_iff_right k]
  · refine iff_of_false ?_ (fun h => k h.1)
    rintro ⟨_,P,t,z⟩
    exact z (finite_inclusion (Nat.le_of_not_gt k) P t)

end ProofSTT.Foundation.Universe.Truth
