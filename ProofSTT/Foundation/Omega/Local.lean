import ProofSTT.Foundation.LocalNumbers
import ProofSTT.Foundation.Probe
import ProofSTT.Foundation.Omega.Ceiling

/-!
Without indexed union neither arbitrary finite ranks nor the full
limit improve numerical definability. In fact their entire runtime
sections reduce to the same binder-free fragment of the base.
-/
namespace ProofSTT.Foundation.LocalNumbers
open Ty

namespace Ranked
open Hierarchy

def localOnly : Term → Bool
  | .iUnion _ _ _ => false
  | .box t | .neg t | .all _ t => localOnly t
  | .join a b | .meet a b | .prod a b | .arr a b => localOnly a && localOnly b
  | _ => true

def lower : Term → T
  | .lit v => .lit v
  | .var n => .var n
  | .neg t => .neg (lower t)
  | .join a b => .join (lower a) (lower b)
  | .meet a b => .meet (lower a) (lower b)
  | .prod a b => .prod (lower a) (lower b)
  | .arr a b => .arr (lower a) (lower b)
  | .all 0 b => .all (lower b)
  | .all (_+1) b => (lower b).inst .bot
  | _ => .bot

theorem lower_plain {t} (h : localOnly t) : Boundary.plain (lower t) := by
  induction t <;> simp only [localOnly,Bool.and_eq_true] at h <;>
    simp only [lower,Boundary.plain,Boundary.fragment,Bool.and_eq_true]
  case all j t ih =>
    cases j
    · exact ih h
    · exact Boundary.fragment_inst (ih h) rfl
  all_goals first | rfl | contradiction | (rename_i k; exact k h) |
    (rename_i l r; exact ⟨l h.1,r h.2⟩)

theorem ground_high {i} (X : SetAt (i+1)) (ρ) :
    Term.ground (add X ρ) = push empty (Term.ground ρ) := by
  funext n
  cases n
  · simp [Term.ground,add,push,slot]
  · rfl

theorem lower_eval {t} (h : localOnly t) (ρ : Assignment) :
    Term.eval ρ 0 t = (lower t).den (Term.ground ρ) := by
  induction t generalizing ρ <;> simp only [localOnly,Bool.and_eq_true] at h
  case iUnion => contradiction
  case neg ih => rw [Term.eval,lower,ih h]; rfl
  case join l r | meet l r | prod l r | arr l r =>
    rw [Term.eval,lower,l h.1,r h.2]
    first | rfl | exact base_product _ _
  case all j b ih =>
    funext x; apply propext
    cases j with
    | zero =>
      simp only [Term.eval,lower,ih h,Term.ground_add]
      rfl
    | succ i =>
      simp only [Term.eval,lower,ih h,ground_high,T.den_inst]
      exact ⟨fun p => p empty,fun p _ => p⟩
  all_goals rfl

theorem base {a : T} (p : Boundary.plain a) : localOnly (Term.base a) := by
  induction a <;> simp only [Boundary.plain,Boundary.fragment,Bool.and_eq_true] at p <;>
    simp only [Term.base,localOnly,Bool.and_eq_true]
  case iUnion => cases p.1.1
  all_goals first | rfl | (rename_i k; exact k p) | (rename_i l r; exact ⟨l p.1,r p.2⟩)

theorem exact_ranked (P : Ty Nat) :
    (∃ t : Term, t.valid [] 0 ∧ localOnly t ∧
      ∀ n, Term.eval zero 0 t (T.encode n) ↔ P n) ↔ EventuallyConstant P := by
  constructor
  · rintro ⟨t,_,p,h⟩
    simp only [lower_eval p] at h
    obtain ⟨k,c⟩ := finite_or_cofinite (lower_plain p)
    exact ⟨k,fun n a => (h n).symm.trans ((c n a).trans (h k))⟩
  · intro e
    obtain ⟨t,s,p,h⟩ := (exact_base P).mpr e
    exact ⟨Term.base t,Term.base_valid s,base p,fun n => by rw [Term.base_eval]; exact h n⟩

end Ranked
namespace Limit
open Omega

def localOnly (t : Term) := Ranked.localOnly (Ceiling.raw t)

theorem at_base {t} (h : localOnly t) (ρ : Omega.Env) :
    slice 0 (Term.eval ρ t) = Hierarchy.Term.eval (split ρ) 0 (Ceiling.raw t) := by
  induction t generalizing ρ <;> simp only [localOnly,Ceiling.raw,Ranked.localOnly,
    Bool.and_eq_true] at h
  case iUnion => contradiction
  case var => rfl
  case bot => rfl
  case lit x =>
    change slice 0 (one (embed 0 x)) = one x
    rw [← spread_one,slice_spread]
  case box a ih =>
    funext x; apply propext
    constructor
    · rintro ⟨i,u⟩
      have m := congrArg height u
      rw [height_embed,height] at m; contradiction
    · exact fun p => False.elim p
  case neg ih => rw [Ceiling.raw,Hierarchy.Term.eval,← ih h]; rfl
  case join l r | meet l r | prod l r | arr l r =>
    rw [Ceiling.raw,Hierarchy.Term.eval,← l h.1,← r h.2]
    first | rfl | exact slice_product _ _ _ | exact slice_spread _
  case all b ih =>
    funext x; apply propext
    rw [Ceiling.raw,Hierarchy.Term.eval]
    constructor
    · intro u A
      rw [← split_push,← ih h]
      exact u (spread A)
    · intro u A
      change slice 0 (Term.eval (push A ρ) b) x
      rw [ih h]
      have g : Hierarchy.Term.ground (split (push A ρ)) =
          Hierarchy.Term.ground (Hierarchy.add (slice 0 A) (split ρ)) := by
        rw [Hierarchy.Term.ground_add]
        funext i; cases i <;> rfl
      have k := u (slice 0 A)
      rw [Ranked.lower_eval h,g,← Ranked.lower_eval h]
      exact k

def base (t) := Ceiling.eraseRank (Hierarchy.Term.base t)

theorem raw_base (t : T) : Ceiling.raw (base t) = Hierarchy.Term.base t := by
  unfold base
  induction t <;> simp [Ceiling.raw,Ceiling.eraseRank,Hierarchy.Term.base, *]

theorem valid_base {t n} (s : T.scopedAt n t) : (base t).valid n := by
  unfold base
  induction t generalizing n <;> simp only [T.scopedAt,Bool.and_eq_true] at s <;>
    simp only [Hierarchy.Term.base,Ceiling.eraseRank,Term.valid,Bool.and_eq_true]
  all_goals first | rfl | assumption | (rename_i k; exact k s) |
    (rename_i l r; exact ⟨l s.1,r s.2⟩)

theorem exact_limit (P : Ty Nat) :
    (∃ t : Term, t.valid 0 ∧ localOnly t ∧
      ∀ n, Term.eval emptyEnv t (num n) ↔ P n) ↔ EventuallyConstant P := by
  constructor
  · rintro ⟨t,_,p,h⟩
    change ∀ n, slice 0 (Term.eval emptyEnv t) (T.encode n) ↔ P n at h
    rw [at_base p,Ranked.lower_eval p] at h
    obtain ⟨k,c⟩ := finite_or_cofinite (Ranked.lower_plain p)
    exact ⟨k,fun n a => (h n).symm.trans ((c n a).trans (h k))⟩
  · intro e
    obtain ⟨t,s,p,h⟩ := (exact_base P).mpr e
    have q : localOnly (base t) := by rw [localOnly,raw_base]; exact Ranked.base p
    refine ⟨base t,valid_base s,q,fun n => ?_⟩
    change slice 0 (Term.eval emptyEnv (base t)) (T.encode n) ↔ _
    rw [at_base q,raw_base,Hierarchy.Term.base_eval]
    exact h n

end Limit
end ProofSTT.Foundation.LocalNumbers
