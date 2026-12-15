import ProofSTT.Foundation.Universe.Sorts.Proof.Power

/-! A cumulative bottom sort and arbitrary finite universe indices,
using the existing header mechanism for size assumptions. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Omega.Term (valid_up valid_inst)

variable {n m k i j : Nat} {Γ Δ Θ Λ : Omega.Check.Context} {a b c d x y t f g p q r : Term}
open Sorts (sort hasSort)

theorem noFree {a : Term} (s : a.valid 0) : a.up = a := by
  have h := Omega.Term.bind_rename a Nat.succ Term.var
  rw [Omega.Term.bind_id,Omega.Term.bind_closed s] at h
  exact h

theorem closed_valid_of (s : a.valid n) : (closedTy a).valid n := by
  have t := Omega.Term.weaken region_valid (Nat.zero_le n)
  simp [closedTy,subsets,products,powers,unions,everyIn,names,everyType,ex,imp,notP,
    diff,truth,Omega.Term.fiber,collect,refineBy,top,valid,s,t]

@[simp] theorem inner_up (i) : (inner i).up = inner i := noFree (inner_valid _)
@[simp] theorem sort_up (i) : (sort i).up = sort i := noFree (Sorts.sort_valid 0 _)

namespace Sequent

def closed (h : Scoped n Γ) : (i : Nat) → Fact n Γ (closedTy (inner i))
  | 0 => one (.naming (.least .bot)) (reflect (absurd h (a := names) rfl))
      (h.goal rfl (closed_valid_of (Scope.valid_inner 0 _))) (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact]; rfl)
  | i+1 => one (.naming (.grow (inner i))) (closed h i)
      (h.goal rfl (closed_valid_of (Scope.valid_inner (i+1) _))) (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact]; rfl)

def powerCodes (h : Scoped n Γ) (s : a.valid n) : Sequent n Γ (powerTy a) names := by
  apply existsL
  apply unionL
  let l := h.lift.extend (a := .meet truth (inc (.var 0) a.up)) (by simp [truth,valid,s])
  have k : (Term.var 1).valid (n+2) := by simp [valid]
  exact existsR (b := .box (.var 0)) (by simp [valid]) k (refl l k)

def sortCodes (h : Scoped n Γ) : (i : Nat) → Sequent n Γ (sort i) names
  | 0 => powerCodes h rfl
  | i+1 => (closed h i).fst.read

def nameOf (u : Fact n Γ (typed x (sort i))) : Fact n Γ (hasSort (readSet x) i) := by
  cases i with
  | zero =>
    let e := encode (u.weaken (sortCodes u.ctx 0))
    exact squashIntro (term u.fst (u.sub.both e.snd.read))
  | succ i => exact classify (closed u.ctx i) u

def namedPower (h : Fact n Γ (closedTy d)) (u : Fact n Γ (named d a)) :
    Fact n Γ (named d (powerTy a)) :=
  two (.formation d (.power a)) h u (h.ctx.goal rfl (by simp [u.domain,u.body]))
    (by simp [Rule.step,Check.Formation.step,Check.claim,Check.Formation.result,Check.Formation.goals,Check.fact])

def propLevel (h : Scoped n Γ) (i : Nat) : Fact n Γ (hasSort (sort 0) (i+1)) :=
  namedPower (closed h i) (namedLit (closed h i) (Scope.valid_inner _ _) .nil)

def propLower (h : Scoped n Γ) (i : Nat) : Sequent n Γ (sort 0) (inner i) := by
  apply value
  let v := fresh h (Sorts.sort_valid n 0)
  rw [sort_up] at v
  let e := encode (v.weaken (sortCodes v.ctx 0))
  let p := subset (closed v.ctx i) (namedLit (closed v.ctx i) (Scope.valid_inner _ _) .nil)
    (ofProp v.nameOf)
  rw [inner_up]
  exact e.snd.read.trans p.asCode.sub

def next (h : Scoped n Γ) (i : Nat) : Sequent n Γ (inner i) (inner (i+1)) := by
  let b := Term.join (inner i) (.box (inner i))
  have p := Scope.valid_inner i n
  have u : Fact n Γ (inc b (inner (i+1))) :=
    close (.naming (.contains b)) (h.goal rfl (by simp [b,valid]))
      (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need]; rfl)
  exact ((refl h p).inl (c := .box (inner i)) p).trans u.read

def higher (h : Scoped n Γ) (i : Nat) : (k : Nat) → Sequent n Γ (inner i) (inner (i+k))
  | 0 => refl h (Scope.valid_inner _ _)
  | k+1 => (higher h i k).trans (next h _)

def cumulate (h : Scoped n Γ) (e : i ≤ j) : Sequent n Γ (sort i) (sort j) := by
  cases i with
  | zero =>
    cases j with
    | zero => exact refl h (Sorts.sort_valid _ _)
    | succ j => exact propLower h j
  | succ i =>
    cases j with
    | zero => contradiction
    | succ j =>
      have q := Nat.add_sub_of_le (Nat.le_of_succ_le_succ e)
      exact q ▸ (higher h i (j-i) : Sequent n Γ (inner i) (inner (i+(j-i))))

def raise (p : Fact n Γ (hasSort a i)) (e : i ≤ j) : Fact n Γ (hasSort a j) :=
  if t : i = j then t ▸ p else mono (cumulate p.ctx e) p

def nameLevel (u : Fact n Γ (small (inner i))) : Fact n Γ (hasSort (inner i) (i+2)) :=
  one (.naming (.next (inner i))) u (u.ctx.goal rfl (by simp))
    (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact]; rfl)

end Sequent
end ProofSTT.Foundation.Universe
