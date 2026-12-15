import ProofSTT.Foundation.Universe.Truth.Equations

/-! Any solution agrees on genuine code, including open terms
on a finite stack. Ill-formed codes need no specified behavior. -/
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

variable {h : Step U V} (w : Correct h R)
include w

theorem Correct.slot (st : Stack h s) (i : Nat) :
    get R s (unary 2 (T.encode i)) = domain U ⋒ lookup s i := by
  induction st generalizing i with
  | start =>
    rw [lookup_start,w.init]; exact (mask (A := Ty.empty) (fun _ m => m.elim)).symm
  | @more e A q st ih =>
    rw [lookup_cons]
    cases i with
    | zero => rw [push,mask q]; exact (w.vars e (stack_in h st) A q).1
    | succ i => exact ((w.vars e (stack_in h st) A q).2 _).trans (ih i)

theorem Correct.agrees (t : Term) (st : Stack h s) :
    get R s (Limit.code t) = within (domain U) (lookup s) t := by
  induction t generalizing s with
  | bot => exact (w.ops s (stack_in h st)).1
  | lit v => exact ((w.ops s (stack_in h st)).2.1 v).1
  | var i => exact w.slot st i
  | neg a ih => exact ((w.ops s (stack_in h st)).2.1 (Limit.code a)).2.1.trans (by rw [ih st]; rfl)
  | box a ih => exact ((w.ops s (stack_in h st)).2.1 (Limit.code a)).2.2.trans (by rw [ih st]; rfl)
  | join a b l r =>
    exact ((w.ops s (stack_in h st)).2.2 (Limit.code a) (Limit.code b)).1.trans
      (by rw [l st,r st]; rfl)
  | meet a b l r =>
    exact ((w.ops s (stack_in h st)).2.2 (Limit.code a) (Limit.code b)).2.1.trans
      (by rw [l st,r st]; rfl)
  | prod a b l r =>
    exact ((w.ops s (stack_in h st)).2.2 (Limit.code a) (Limit.code b)).2.2.1.trans
      (by rw [l st,r st]; rfl)
  | arr a b l r =>
    exact ((w.ops s (stack_in h st)).2.2 (Limit.code a) (Limit.code b)).2.2.2.trans
      (by rw [l st,r st]; rfl)
  | all b ih =>
    refine ((w.bind s (stack_in h st)).1 (Limit.code b)).trans ?_
    funext x; apply propext
    rw [within,allRows]
    apply forall_congr'; intro X; apply forall_congr'; intro q
    rw [ih (.more q st),lookup_cons]
  | iUnion a b l r =>
    refine ((w.bind s (stack_in h st)).2 (Limit.code a) (Limit.code b)).trans ?_
    funext x; apply propext
    rw [within,someRows]
    constructor
    · rintro ⟨y,p,m,t⟩
      rw [l st] at m
      rw [r (.more _ st),lookup_cons] at t
      exact ⟨y,m,t⟩
    · rintro ⟨y,m,t⟩
      exact ⟨y,bound h.src.toClosed _ _ y m,by rwa [l st],by rwa [r (.more _ st),lookup_cons]⟩

end ProofSTT.Foundation.Universe.Truth
