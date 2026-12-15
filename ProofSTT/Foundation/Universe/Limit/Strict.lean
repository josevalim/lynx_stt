import ProofSTT.Foundation.Universe.Limit.Tokens

/-!
Strict numerical separation. The same parameter-free expression in
every larger model defines a set of naturals not definable over Ω.
The proof covers every Ω expression, including closure literals,
arrows and boxes, by the earlier six-constructor comparison.
-/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u
open Omega.Pure (Small)
open Hierarchy.Truth (Serial)
open Hierarchy.Truth.Serialization (relation entry_iff)

def serializer := translate (Omega.fromBase relation)

def diagonal := refineBy numbers (notP (.iUnion tokens
  (.meet (inc (.prod (.var 0) (.var 1)) serializer)
    (inc (.var 1) (interpret (.var 0))))))

theorem serializer_valid : serializer.valid 0 :=
  translate_valid (Omega.base_valid Hierarchy.Truth.Serialization.closed)

theorem diagonal_valid : diagonal.valid 0 := by
  have t := Term.weaken tokens_valid (show 0 ≤ 1 by decide)
  have s := Term.weaken serializer_valid (show 0 ≤ 2 by decide)
  have k : (interpret (.var 0)).valid 2 := interpret_valid rfl
  simp [diagonal,refineBy,select,notP,diff,inc,squash,truth,valid,t,s,k,numbers_valid]

def witness (m : Nat) := ¬ ∃ d : Small, Serial (code d.expand) m ∧
  Term.eval Omega.emptyEnv d.expand (Omega.num m)

theorem serializer_iff (ρ : Env.{u}) (v : Val) (m) :
    eval ρ serializer (node (runtime v) (num m)) ↔ Serial v m := by
  have e : node (runtime.{u} v) (num m) =
      send (Omega.runtime (.cons v (Algebra.T.encode m))) := by
    rw [send_runtime,← Hierarchy.Higher.same_numeral]; rfl
  rw [serializer,correct,e,lift_send,Omega.base_at]
  exact entry_iff ..

theorem diagonal_iff (ρ : Env.{u}) (m) : eval ρ diagonal (num m) ↔ witness m := by
  let σ (d : Small) := push (one (runtime (code d.expand))) (push (one (num m)) ρ)
  have e (d : Small) : holds (σ d)
      (.meet (inc (.prod (.var 0) (.var 1)) serializer)
        (inc (.var 1) (interpret (.var 0)))) ↔
      Serial (code d.expand) m ∧ Term.eval Omega.emptyEnv d.expand (Omega.num m) := by
    rw [holds_both,holds_inc,holds_inc,interpret_code d.expand rfl,eval_prod]
    simp only [σ,eval_var,push,product_one,one_le,serializer_iff]
    rw [num,← send_runtime,lift_send]; rfl
  rw [diagonal,eval_refine,eval_numbers,and_iff_right (num_in m),holds_not,holds_some,witness]
  apply not_congr
  constructor
  · rintro ⟨z,k,h⟩
    obtain ⟨d,rfl⟩ := (tokens_iff ..).mp k
    exact ⟨d,(e d).mp h⟩
  · rintro ⟨d,h⟩
    exact ⟨_,(tokens_iff ..).mpr ⟨d,rfl⟩,(e d).mpr h⟩

theorem beyond_limit : ¬Omega.Defines witness := by
  intro k
  obtain ⟨d,_,h⟩ := (Small.numerical _).mp k
  obtain ⟨n,t⟩ := serial d
  have z : ¬Term.eval Omega.emptyEnv d.expand (Omega.num n) :=
    fun m => (h _).mp m ⟨d,t,m⟩
  apply z ((h n).mpr _)
  rintro ⟨c,q,r⟩
  have e := congrArg parse (Serial.injective q t)
  rw [parse_code,parse_code] at e
  exact z (e ▸ r)

def Defines (P : Ty Nat) := ∃ t : Term, t.valid 0 ∧
  ∀ m, eval emptyEnv.{u} t (num m) ↔ P m

theorem includes {P} (h : Omega.Defines P) : Defines.{u} P := by
  obtain ⟨d,k,s⟩ := h
  refine ⟨translate d,translate_valid k,fun m => ?_⟩
  rw [correct,num,← send_runtime,lift_send,Term.closed k _ Omega.emptyEnv,
    Hierarchy.Higher.same_numeral]
  exact s m

theorem strict : Defines.{u} witness ∧ ¬Omega.Defines witness :=
  ⟨⟨diagonal,diagonal_valid,diagonal_iff _⟩,beyond_limit⟩

end ProofSTT.Foundation.Universe.Limit
