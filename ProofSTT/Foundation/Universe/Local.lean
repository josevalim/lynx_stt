import ProofSTT.Foundation.Universe.Truth.Ceiling
import ProofSTT.Foundation.Omega.Local
import ProofSTT.Foundation.Parity

/-! No change in binder-free runtime behavior at *any* hereditary
universe. Restricting higher type variables to the runtime slice
recovers precisely the ordinary calculus without indexed union. -/
namespace ProofSTT.Foundation.Universe.Local
open Ty Strata LocalNumbers
open LocalNumbers.Ranked (lower lower_plain)
open LocalNumbers.Limit (localOnly)
open Omega (Term)
open Omega.Ceiling (raw)
universe u

variable {V : Subset.{u}} {t : Term}

theorem slice_prod (A B : Subset.{u}) : slice (product A B) = pair (slice A) (slice B) := by
  funext v; apply propext; cases v with
  | cons a b => exact at_node
  | _ => exact ⟨by rintro ⟨_,_,p,_⟩; exact (atom_node p).elim,fun p => p.elim⟩

theorem restrict_rt (c : Hereditary V) (p : localOnly t) (ρ : Env.{u}) :
    slice (within (domain V) ρ t) = (lower (raw t)).den (Program.model ρ) := by
  induction t generalizing ρ <;> simp only [localOnly,raw,Ranked.localOnly,
    Bool.and_eq_true] at p
  case iUnion => contradiction
  case bot => rfl
  case var i =>
    funext v; apply propext
    exact ⟨And.right,fun p => ⟨all_runtime c.toClosed _,p⟩⟩
  case lit x => exact Program.slice_one x
  case box a ih =>
    funext v; apply propext
    exact ⟨fun h => False.elim (box_runtime h.2),fun h => h.elim⟩
  case neg ih =>
    rw [raw,lower]
    change _ = ∼ₜ (lower _).den _
    rw [← ih p]
    funext v; apply propext; exact ⟨And.right,fun k => ⟨all_runtime c.toClosed _,k⟩⟩
  case join l r | meet l r | prod l r | arr l r =>
    rw [raw,lower]
    simp only [within,T.den,T.eval,← l p.1,← r p.2]
    first | rfl | exact slice_prod _ _ | exact slice_spread _
  case all b h =>
    funext v; apply propext
    rw [raw,lower,T.den,T.eval_all]
    have m (X : Subset.{u}) : within (domain V) (push X ρ) b (runtime v) ↔
        (lower (raw b)).den (Foundation.push (slice X) (Program.model ρ)) v := by
      change slice _ _ ↔ _
      rw [h p,Program.model_push]
    constructor
    · intro k X
      have z := (m (spread X)).mp
        (k _ (fun x q => inhabit c.toClosed c.base _ (Program.inside _ x q)))
      rwa [slice_spread] at z
    · exact fun k X _ => (m X).mpr (k _)

def Defines (V : Subset.{u}) (P : Ty Nat) := ∃ t : Term, t.valid 0 ∧ localOnly t ∧
  ∀ n, within (domain V) emptyEnv t (num n) ↔ P n

theorem exact_local (c : Hereditary V) (P : Ty Nat) :
    Defines V P ↔ EventuallyConstant P := by
  constructor
  · rintro ⟨t,_,p,h⟩
    change ∀ n, slice (within (domain V) emptyEnv t) (T.encode n) ↔ P n at h
    rw [restrict_rt c p] at h
    obtain ⟨k,g⟩ := finite_or_cofinite (lower_plain p)
    exact ⟨k,fun n a => (h n).symm.trans ((g n a).trans (h k))⟩
  · intro e
    obtain ⟨t,s,p,h⟩ := (exact_base P).mpr e
    have q : localOnly (Limit.base t) := by
      rw [localOnly,Limit.raw_base]; exact Ranked.base p
    refine ⟨_,Limit.valid_base s,q,fun n => ?_⟩
    change slice (within (domain V) emptyEnv (Limit.base t)) (T.encode n) ↔ _
    rw [restrict_rt c q,Limit.raw_base]
    have z := Ranked.lower_eval (Ranked.base p) Hierarchy.zero
    rw [Hierarchy.Term.base_eval] at z
    exact (iff_of_eq (congrFun z.symm (T.encode n))).trans (h n)

-- This specification is unnecessary at checker initialization.
noncomputable def even := Pure.smallify (Program.base Parity.even)
theorem even_valid : even.expand.valid 0 :=
  Pure.smallify_valid (Program.base_valid (by decide +kernel : Parity.even.scopedAt 0))

theorem essential (c : Hereditary V) :
    (∀ n, within (domain V) emptyEnv even.expand (num n) ↔ n % 2 = 0) ∧
      ¬Defines V (fun n => n % 2 = 0) := by
  refine ⟨fun n => ?_,fun k => parity ((exact_local c _).mp k)⟩
  have s : Parity.even.scopedAt 0 := by decide +kernel
  rw [even,Pure.smallify_iff c (Program.base_valid s),Truth.program c,Program.eval_base,
    num,at_runtime,Parity.even_iff]

end ProofSTT.Foundation.Universe.Local
