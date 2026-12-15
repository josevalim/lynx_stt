import ProofSTT.Algebra.Upper.Grammar

/-! A least-rule characterization of terminating evaluation. We prove both
directions before turning the rules themselves into arithmetic formulas. -/
namespace ProofSTT.Algebra.Upper
open Cmd

def lookAt (S : Ty Nat) (σ : Env) (i : Nat) (x : Val) :=
  S (pack 0 (pack (env σ) (pack i (value x))))
def evalAt (S : Ty Nat) (σ : Env) (e : Expr) (x : Val) :=
  S (pack 1 (pack (env σ) (pack (expr e) (value x))))
def callAt (S : Ty Nat) (f a x : Val) :=
  S (pack 2 (pack (value f) (pack (value a) (value x))))
def runsAt (S : Ty Nat) : Cmd → Val → Prop
  | .eval σ e, x => evalAt S σ e x
  | .call f a, x => callAt S f a x

structure EvalLaws (S : Ty Nat) : Prop where
  here (σ x) : lookAt S (x::σ) 0 x
  there (σ x i y) : lookAt S σ i y → lookAt S (x::σ) (i+1) y
  var (σ i x) : lookAt S σ i x → evalAt S σ (.var i) x
  atom (σ a) : evalAt S σ (.atom a) (.atom a)
  nil (σ) : evalAt S σ .nil .nil
  cons (σ a b x y) : evalAt S σ a x → evalAt S σ b y → evalAt S σ (.cons a b) (.cons x y)
  lam (σ b) : evalAt S σ (.lam b) (.closure b σ)
  app (σ e a f x y) : evalAt S σ e f → evalAt S σ a x → callAt S f x y → evalAt S σ (.app e a) y
  yes (σ t a b y) : evalAt S σ t .nil → evalAt S σ a y → evalAt S σ (.ifNil t a b) y
  no (σ t a b x y) : x ≠ Val.nil → evalAt S σ t x → evalAt S σ b y → evalAt S σ (.ifNil t a b) y
  recList (σ e b x) : evalAt S σ e x → evalAt S σ (.recList e b) (.recList x b σ)
  closure (σ b x y) : evalAt S (x::σ) b y → callAt S (.closure b σ) x y
  base (σ z b) : callAt S (.recList z b σ) .nil z
  step (σ z b h t r y) : callAt S (.recList z b σ) t r →
    evalAt S (r::h::t::σ) b y → callAt S (.recList z b σ) (.cons h t) y

namespace EvalLaws
variable {S : Ty Nat} (l : EvalLaws S)
include l

theorem lookup {σ : Env} {i : Nat} {v : Val} (k : σ[i]? = some v) : lookAt S σ i v := by
  induction σ generalizing i with
  | nil => contradiction
  | cons x σ ih =>
    cases i with
    | zero =>
      have e : x = v := Option.some.inj k
      subst v
      exact l.here _ _
    | succ i => exact l.there _ _ _ _ (ih k)

theorem contains {c : Cmd} {v : Val} (h : c.Runs v) : runsAt S c v := by
  obtain ⟨n,k⟩ := h
  induction n generalizing c v with
  | zero => contradiction
  | succ n ih =>
    cases c with
    | eval σ e =>
      cases e with
      | var i => exact l.var σ i v (l.lookup k)
      | atom a =>
        simp only [run,layer,Option.some.injEq] at k
        subst v
        exact l.atom σ a
      | nil =>
        simp only [run,layer,Option.some.injEq] at k
        subst v
        exact l.nil σ
      | lam b =>
        simp only [run,layer,Option.some.injEq] at k
        subst v
        exact l.lam σ b
      | cons a b =>
        simp only [run,layer,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at k
        obtain ⟨x,h,y,g,rfl⟩ := k
        exact l.cons σ a b x y (ih h) (ih g)
      | app a b =>
        simp only [run,layer,bind,Option.bind_eq_some_iff] at k
        obtain ⟨f,h,x,g,r⟩ := k
        exact l.app σ a b f x v (ih h) (ih g) (ih r)
      | ifNil t a b =>
        simp only [run,layer,bind,Option.bind_eq_some_iff] at k
        obtain ⟨x,h,r⟩ := k
        by_cases e : x = .nil
        · subst x
          exact l.yes σ t a b v (ih h) (ih r)
        · have u : isNil x = false := by cases x <;> first | rfl | contradiction
          simp only [u,Bool.false_eq_true,ite_false] at r
          exact l.no σ t a b x v e (ih h) (ih r)
      | recList z b =>
        simp only [run,layer,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at k
        obtain ⟨x,h,rfl⟩ := k
        exact l.recList σ z b x (ih h)
    | call f a =>
      cases f with
      | closure b σ => exact l.closure σ b a v (ih (c := .eval (a::σ) b) k)
      | recList z b σ =>
        cases a with
        | nil =>
          have e : z = v := Option.some.inj k
          subst v
          exact l.base σ z b
        | cons h t =>
          simp only [run,layer,bind,Option.bind_eq_some_iff] at k
          obtain ⟨r,g,m⟩ := k
          exact l.step σ z b h t r v (ih g) (ih m)
        | _ => contradiction
      | _ => contradiction
end EvalLaws

def executions : Ty Nat := fun n =>
  (∃ σ : Env, ∃ i x, n = pack 0 (pack (env σ) (pack i (value x))) ∧ σ[i]? = some x) ∨
  (∃ σ e x, n = pack 1 (pack (env σ) (pack (expr e) (value x))) ∧ (Cmd.eval σ e).Runs x) ∨
  (∃ f a x, n = pack 2 (pack (value f) (pack (value a) (value x))) ∧ (Cmd.call f a).Runs x)

theorem exec_look (σ : Env) (i : Nat) (x : Val) : lookAt executions σ i x ↔ σ[i]? = some x := by
  simp [lookAt,executions]
  exact ⟨by rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩; exact h,fun h => ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩⟩

theorem exec_eval (σ : Env) (e : Expr) (x : Val) :
    evalAt executions σ e x ↔ (Cmd.eval σ e).Runs x := by
  simp [evalAt,executions]
  exact ⟨by rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩; exact h,fun h => ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩⟩

theorem exec_call (f a x : Val) : callAt executions f a x ↔ (Cmd.call f a).Runs x := by
  simp [callAt,executions]
  exact ⟨by rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩; exact h,fun h => ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩⟩

theorem executions_closed : EvalLaws executions := by
  constructor <;> simp only [exec_look,exec_eval,exec_call]
  · exact fun _ _ => rfl
  · exact fun _ _ _ _ k => k
  · exact fun _ _ _ k => ⟨1,k⟩
  · exact fun _ _ => ⟨1,rfl⟩
  · exact fun _ => ⟨1,rfl⟩
  · rintro σ a b x y ⟨n,h⟩ ⟨m,k⟩
    exact ⟨max n m + 1,by simp [run,layer,mono (Nat.le_max_left _ m) h,mono (Nat.le_max_right n _) k]⟩
  · exact fun _ _ => ⟨1,rfl⟩
  · rintro σ e a f x y ⟨n,h⟩ ⟨m,k⟩ ⟨l,r⟩
    let N := n+m+l
    exact ⟨N+1,by simp [run,layer,mono (show n ≤ N by omega) h,mono (show m ≤ N by omega) k,
      mono (show l ≤ N by omega) r]⟩
  · rintro σ t a b y ⟨n,h⟩ ⟨m,k⟩
    exact ⟨max n m + 1,by simp [run,layer,isNil,mono (Nat.le_max_left _ m) h,mono (Nat.le_max_right n _) k]⟩
  · rintro σ t a b x y ne ⟨n,h⟩ ⟨m,k⟩
    have e : isNil x = false := by cases x <;> first | rfl | contradiction
    exact ⟨max n m + 1,by simp [run,layer,e,mono (Nat.le_max_left _ m) h,mono (Nat.le_max_right n _) k]⟩
  · rintro σ e b x ⟨n,h⟩
    exact ⟨n+1,by simp [run,layer,h]⟩
  · rintro σ b x y ⟨n,h⟩
    exact ⟨n+1,h⟩
  · exact fun _ _ _ => ⟨1,rfl⟩
  · rintro σ z b h t r y ⟨n,a⟩ ⟨m,b⟩
    exact ⟨max n m + 1,by simp [run,layer,mono (Nat.le_max_left _ m) a,mono (Nat.le_max_right n _) b]⟩

end ProofSTT.Algebra.Upper
