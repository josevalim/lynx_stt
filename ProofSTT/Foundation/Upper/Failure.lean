import ProofSTT.Algebra.Upper.Evaluation
import ProofSTT.Foundation.Execution

/-!
Arithmetizing failure separately from success. Both are least relations.
In a strict sequence, reaching a later failure requires a *successful*
evaluation of each earlier computation. No negative termination test
occurs among the rules.
-/
namespace ProofSTT.Foundation.Upper
open Algebra.Upper Execution

def missAt (S : Ty Nat) (σ : Env) (i : Nat) := S (pack 0 (pack (env σ) i))
def errorAt (S : Ty Nat) (σ : Env) (e : Expr) := S (pack 1 (pack (env σ) (expr e)))
def failAt (S : Ty Nat) (f x : Val) := S (pack 2 (pack (value f) (value x)))

def badAt (S : Ty Nat) : Cmd → Prop
  | .eval σ e => errorAt S σ e
  | .call f x => failAt S f x

structure FaultLaws (R S : Ty Nat) : Prop where
  missing (i) : missAt S [] i
  skip (σ x i) : missAt S σ i → missAt S (x::σ) (i+1)
  var (σ i) : missAt S σ i → errorAt S σ (.var i)
  consL (σ a b) : errorAt S σ a → errorAt S σ (.cons a b)
  consR (σ a b x) : evalAt R σ a x → errorAt S σ b → errorAt S σ (.cons a b)
  appL (σ a b) : errorAt S σ a → errorAt S σ (.app a b)
  appR (σ a b f) : evalAt R σ a f → errorAt S σ b → errorAt S σ (.app a b)
  invoke (σ a b f x) : evalAt R σ a f → evalAt R σ b x → failAt S f x → errorAt S σ (.app a b)
  test (σ t a b) : errorAt S σ t → errorAt S σ (.ifNil t a b)
  yes (σ t a b) : evalAt R σ t .nil → errorAt S σ a → errorAt S σ (.ifNil t a b)
  no (σ t a b x) : x ≠ Val.nil → evalAt R σ t x → errorAt S σ b → errorAt S σ (.ifNil t a b)
  make (σ z b) : errorAt S σ z → errorAt S σ (.recList z b)
  closure (σ b x) : errorAt S (x::σ) b → failAt S (.closure b σ) x
  tail (σ z b h t) : failAt S (.recList z b σ) t → failAt S (.recList z b σ) (.cons h t)
  step (σ z b h t r) : callAt R (.recList z b σ) t r →
    errorAt S (r::h::t::σ) b → failAt S (.recList z b σ) (.cons h t)
  atomFn (a x) : failAt S (.atom a) x
  nilFn (x) : failAt S .nil x
  pairFn (a b x) : failAt S (.cons a b) x
  atomArg (σ z b a) : failAt S (.recList z b σ) (.atom a)
  closureArg (σ z b e τ) : failAt S (.recList z b σ) (.closure e τ)
  recArg (σ z b w e τ) : failAt S (.recList z b σ) (.recList w e τ)

theorem next_error (a : Attempt) (k : Val → Attempt) :
    next a k = some .error ↔ a = some .error ∨ ∃ v, a = some (.ok v) ∧ k v = some .error := by
  cases a with
  | none => simp [next]
  | some r => cases r <;> simp [next]

namespace FaultLaws
variable {R S : Ty Nat} (l : FaultLaws R S)
include l

theorem absent {σ : Env} {i : Nat} (h : σ[i]? = none) : missAt S σ i := by
  induction σ generalizing i with
  | nil => exact l.missing _
  | cons x σ ih =>
    cases i with
    | zero => contradiction
    | succ i => exact l.skip _ _ _ (ih h)

theorem contains (r : EvalLaws R) {c : Cmd} (p : Fails c) : badAt S c := by
  have ok {n c v} (h : run n c = some (.ok v)) : runsAt R c v :=
    r.contains ((success ..).mp ⟨_,h⟩)
  obtain ⟨n,k⟩ := p
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    cases c with
    | eval σ e =>
      cases e <;> simp only [run,layer,next_error] at k
      case atom => cases k
      case nil => cases k
      case lam => cases k
      case var i =>
        apply l.var
        apply l.absent
        cases e : σ[i]? <;> rw [e] at k <;> first | rfl | cases k
      case cons a b =>
        rcases k with h | ⟨x,h,q|⟨y,_,u⟩⟩
        · exact l.consL _ _ _ (ih h)
        · exact l.consR _ _ _ _ (ok h) (ih q)
        · cases u
      case app a b =>
        rcases k with h | ⟨f,h,q|⟨x,q,u⟩⟩
        · exact l.appL _ _ _ (ih h)
        · exact l.appR _ _ _ _ (ok h) (ih q)
        · exact l.invoke _ _ _ _ _ (ok h) (ok q) (ih u)
      case ifNil t a b =>
        rcases k with h|⟨x,h,u⟩
        · exact l.test _ _ _ _ (ih h)
        by_cases v : x = .nil
        · subst x
          exact l.yes _ _ _ _ (ok h) (ih (c := .eval σ a) u)
        · have e : Cmd.isNil x = false := by cases x <;> first | rfl | contradiction
          simp only [e,Bool.false_eq_true,ite_false] at u
          exact l.no _ _ _ _ _ v (ok h) (ih u)
      case recList =>
        rcases k with h | ⟨_,_,u⟩
        · exact l.make _ _ _ (ih h)
        · cases u
    | call f x =>
      cases f with
      | atom => exact l.atomFn _ _
      | nil => exact l.nilFn _
      | cons => exact l.pairFn _ _ _
      | closure b σ => exact l.closure _ _ _ (ih (c := .eval (x::σ) b) k)
      | recList z b σ =>
        cases x with
        | atom => exact l.atomArg _ _ _ _
        | nil => cases k
        | closure => exact l.closureArg _ _ _ _ _
        | recList => exact l.recArg _ _ _ _ _ _
        | cons =>
          rw [run,layer,next_error] at k
          rcases k with h|⟨v,h,u⟩
          · exact l.tail _ _ _ _ _ (ih h)
          · exact l.step _ _ _ _ _ _ (ok h) (ih u)
end FaultLaws

def faults : Ty Nat := fun n =>
  (∃ σ : Env, ∃ i, n = pack 0 (pack (env σ) i) ∧ σ[i]? = none) ∨
  (∃ σ e, n = pack 1 (pack (env σ) (expr e)) ∧ Fails (.eval σ e)) ∨
  (∃ f x, n = pack 2 (pack (value f) (value x)) ∧ Fails (.call f x))

theorem miss_iff (σ : Env) (i : Nat) : missAt faults σ i ↔ σ[i]? = none := by
  simp [missAt,faults]; grind

theorem error_iff (σ : Env) (e : Expr) : errorAt faults σ e ↔ Fails (.eval σ e) := by
  simp [errorAt,faults]
  exact ⟨by rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h,fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩⟩

theorem fail_iff (f x : Val) : failAt faults f x ↔ Fails (.call f x) := by
  simp [failAt,faults]
  exact ⟨by rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h,fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩⟩

theorem faults_closed : FaultLaws executions faults := by
  have single {c v} (h : Cmd.Runs c v) := (success ..).mpr h
  constructor <;> simp only [miss_iff,error_iff,fail_iff,exec_eval,exec_call]
  · simp
  · exact fun _ _ _ h => h
  · exact fun σ i h => ⟨1,by simp [run,layer,Execution.read,h]⟩
  · rintro σ a b ⟨n,h⟩; exact ⟨n+1,by simp [run,layer,h,next]⟩
  · rintro σ a b x p ⟨m,k⟩
    obtain ⟨n,h⟩ := single p
    exact ⟨max n m + 1,by simp [run,layer,next,mono (Nat.le_max_left _ m) _ _ h,
      mono (Nat.le_max_right n _) _ _ k]⟩
  · rintro σ a b ⟨n,h⟩; exact ⟨n+1,by simp [run,layer,h,next]⟩
  · rintro σ a b f p ⟨m,k⟩
    obtain ⟨n,h⟩ := single p
    exact ⟨max n m + 1,by simp [run,layer,next,mono (Nat.le_max_left _ m) _ _ h,
      mono (Nat.le_max_right n _) _ _ k]⟩
  · rintro σ a b f x p q ⟨l,u⟩
    obtain ⟨n,h⟩ := single p
    obtain ⟨m,k⟩ := single q
    let N := n+m+l
    exact ⟨N+1,by simp [run,layer,next,mono (show n ≤ N by omega) _ _ h,
      mono (show m ≤ N by omega) _ _ k,mono (show l ≤ N by omega) _ _ u]⟩
  · rintro σ t a b ⟨n,h⟩; exact ⟨n+1,by simp [run,layer,h,next]⟩
  · rintro σ t a b p ⟨m,k⟩
    obtain ⟨n,h⟩ := single p
    exact ⟨max n m + 1,by simp [run,layer,next,Cmd.isNil,mono (Nat.le_max_left _ m) _ _ h,
      mono (Nat.le_max_right n _) _ _ k]⟩
  · rintro σ t a b x ne p ⟨m,k⟩
    have e : Cmd.isNil x = false := by cases x <;> first | rfl | contradiction
    obtain ⟨n,h⟩ := single p
    exact ⟨max n m + 1,by simp [run,layer,next,e,mono (Nat.le_max_left _ m) _ _ h,
      mono (Nat.le_max_right n _) _ _ k]⟩
  · rintro σ z b ⟨n,h⟩; exact ⟨n+1,by simp [run,layer,h,next]⟩
  · rintro σ b x ⟨n,h⟩; exact ⟨n+1,h⟩
  · rintro σ z b h t ⟨n,k⟩; exact ⟨n+1,by simp [run,layer,k,next]⟩
  · rintro σ z b h t r p ⟨m,k⟩
    obtain ⟨n,u⟩ := single p
    exact ⟨max n m + 1,by simp [run,layer,next,mono (Nat.le_max_left _ m) _ _ u,
      mono (Nat.le_max_right n _) _ _ k]⟩
  · exact fun _ _ => ⟨1,rfl⟩
  · exact fun _ => ⟨1,rfl⟩
  · exact fun _ _ _ => ⟨1,rfl⟩
  · exact fun _ _ _ _ => ⟨1,rfl⟩
  · exact fun _ _ _ _ _ => ⟨1,rfl⟩
  · exact fun _ _ _ _ _ _ => ⟨1,rfl⟩

end ProofSTT.Foundation.Upper
