import ProofSTT.Foundation.Trace
import ProofSTT.Foundation.Regression

/-!
Two closure literals with different unused captures can have
indistinguishable termination and error behavior in *all* machine
contexts. A finite graph can distinguish them as inputs. Type literals
still observe the exact returned value, including unused captures.
-/
namespace ProofSTT.Foundation.Contextual
open Ty Execution

mutual
  def forget : Val → Val
    | .atom a => .atom a
    | .nil => .nil
    | .cons x y => .cons (forget x) (forget y)
    | .closure e σ => .closure e (if e = .var 0 then [] else env σ)
    | .recList x e σ => .recList (forget x) e (env σ)
  def env : Env → Env
    | [] => []
    | x::xs => forget x :: env xs
end

def result : Result → Result
  | .error => .error
  | .ok x => .ok (forget x)

def cmd : Cmd → Cmd
  | .eval σ e => .eval (env σ) e
  | .call f x => .call (forget f) (forget x)

private theorem lookup (σ : Env) (i : Nat) :
    read (env σ)[i]? = (read σ[i]?).map result := by
  induction σ generalizing i with
  | nil => cases i <;> rfl
  | cons _ _ ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem next_map {a b : Attempt} {f g : Val → Attempt}
    (h : a.map result = b.map result)
    (k : ∀ x y, forget x = forget y → (f x).map result = (g y).map result) :
    (next a f).map result = (next b g).map result := by
  cases a <;> cases b <;> try contradiction
  · rfl
  rename_i a b
  cases a <;> cases b <;> simp [result] at h
  · exact k _ _ h
  · rfl

theorem respects (n : Nat) (c d : Cmd) (h : cmd c = cmd d) :
    (run n c).map result = (run n d).map result := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    have eval {σ τ : Env} (e : Expr) (k : env σ = env τ) :=
      ih (.eval σ e) (.eval τ e) (by simp [cmd,k])
    have call {f g x y : Val} (k : forget f = forget g) (m : forget x = forget y) :=
      ih (.call f x) (.call g y) (by simp [cmd,k,m])
    cases c <;> cases d <;> simp only [cmd,Cmd.eval.injEq,Cmd.call.injEq] at h <;> try contradiction
    case eval.eval σ e τ r =>
      obtain ⟨eq,rfl⟩ := h
      cases e <;> simp only [run,layer] <;> try rfl
      case var => rw [← lookup,← lookup,eq]
      case cons =>
        apply next_map (eval _ eq)
        intro _ _ u
        apply next_map (eval _ eq)
        intro _ _ v
        simp [result,forget,u,v]
      case lam => simp [result,forget,eq]
      case app =>
        apply next_map (eval _ eq)
        intro _ _ u
        apply next_map (eval _ eq)
        exact fun _ _ => call u
      case ifNil =>
        apply next_map (eval _ eq)
        intro x y u
        have q : Cmd.isNil x = Cmd.isNil y := by
          cases x <;> cases y <;> simp [forget] at u <;> rfl
        rw [q]; exact eval _ eq
      case recList =>
        apply next_map (eval _ eq)
        intro _ _ u; simp [result,forget,eq,u]
    case call.call f x g y =>
      obtain ⟨k,m⟩ := h
      cases f <;> cases g <;> simp [forget] at k <;> try contradiction
      case closure.closure b σ e τ =>
        obtain ⟨rfl,k⟩ := k
        by_cases q : b = .var 0
        · subst b; cases n <;> simp [run,layer,Execution.read,result,m]
        · simp only [q,↓reduceIte] at k
          exact eval b (σ := x::σ) (τ := y::τ) (by simp [env,m,k])
      case recList.recList z b σ w e τ =>
        obtain ⟨u,rfl,v⟩ := k
        cases x <;> cases y <;> simp [forget] at m <;> try contradiction
        all_goals try simp [run,layer,result,u]
        obtain ⟨r,t⟩ := m
        apply next_map (call (by simp [forget,u,v]) t)
        intro _ _ i
        exact eval b (by simp [env,i,r,t,v])
      all_goals cases x <;> cases y <;> rfl


theorem matching {c d : Cmd} {r : Result} (e : cmd c = cmd d) (k : Ends c r) :
    ∃ s, Ends d s ∧ result r = result s := by
  obtain ⟨n,h⟩ := k
  have t := respects n c d e
  rw [h] at t
  cases u : run n d with
  | none => rw [u] at t; contradiction
  | some s =>
    rw [u] at t
    exact ⟨s,⟨n,u⟩,Option.some.inj t⟩

theorem error {c d : Cmd} (e : cmd c = cmd d) : Fails c → Fails d := by
  intro k
  obtain ⟨s,u,h⟩ := matching e k
  cases s <;> first | exact u | contradiction

theorem divergence {c d : Cmd} (e : cmd c = cmd d) : Diverges c → Diverges d := by
  intro h n
  have k := respects n c d e
  rw [h] at k
  cases u : run n d with
  | none => rfl
  | some s => rw [u] at k; contradiction

theorem success {c d : Cmd} {x : Val} (e : cmd c = cmd d) (k : c.Runs x) :
    ∃ y, d.Runs y ∧ forget x = forget y := by
  obtain ⟨s,u,h⟩ := matching e ((Execution.success ..).mpr k)
  cases s with
  | error => contradiction
  | ok y => exact ⟨y,(Execution.success ..).mp u,Result.ok.inj h⟩

def hull (A : VTy) : VTy := fun x => ∃ y, A y ∧ forget x = forget y

/-- All inputs observationally equivalent to a tested input may be
added for free when the codomain is closed under forgetting captures. -/
theorem extend {A B C D : VTy} (dom : C ⊑ hull A) (cod : hull B ⊑ D) :
    ordinary A B ⊑ ordinary C D := by
  intro f h
  refine ⟨h.1,fun x k => ?_⟩
  obtain ⟨y,m,e⟩ := dom x k
  have q : cmd (.call f x) = cmd (.call f y) := by simp [cmd,e]
  refine ⟨fun p => (h.2 y m).1 (error q p),fun u r => ?_⟩
  obtain ⟨w,z,eq⟩ := success q r
  exact cod _ ⟨_,(h.2 y m).2 w z,eq⟩

theorem preservation {B : VTy} (closed : hull B ⊑ B) (A : VTy) :
    ordinary (hull A) B = ordinary A B := by
  apply Ty.ext
  · exact ordinary.mono (fun x k => ⟨x,k,rfl⟩) (Ty.refl _)
  · exact extend (Ty.refl _) closed

open Regression

/-- A discrepancy with a single ordinary arrow on each side.
Both domains are inhabited. A graph with one concrete input and one
output is sufficient, without the static universal input marker. -/
theorem input_gap :
    ordinary (one ident) empty ⊑ ordinary (one captured) empty ∧
    ¬Graph.arrow (one ident) empty ⊑ Graph.arrow (one captured) empty := by
  constructor
  · apply extend
    · rintro _ rfl; exact ⟨ident,rfl,rfl⟩
    · rintro _ ⟨_,h,_⟩; exact h.elim
  · intro sub
    let g : Graph Val := [(some captured,some .nil)]
    have h : Graph.arrow (one ident) empty g := by
      intro i o m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      intro k; change captured = ident at k; contradiction
    exact sub _ h _ _ (.head _) rfl

/-- With an intensional singleton result type the identity function
itself distinguishes the inputs. -/
theorem result_gap :
    ¬ordinary (one ident) (one ident) ⊑ ordinary (one captured) (one ident) := by
  intro sub
  have h : ordinary (one ident) (one ident) ident :=
    (ordinary.allows ..).mpr ⟨trivial,.inr ⟨_,identity _,rfl⟩⟩
  have e : captured = ident := ((sub _ h).2 captured rfl).2 _ (identity _)
  contradiction

end ProofSTT.Foundation.Contextual
