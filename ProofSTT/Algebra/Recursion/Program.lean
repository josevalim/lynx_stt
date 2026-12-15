import ProofSTT.Algebra.Programs
import ProofSTT.Algebra.PatternLaws

/-!
First-order recursive definitions with an explicit call relation.
A recursive argument may be a path to a strict subvalue or an arbitrary
transformation by a total program. The latter requires termination evidence.
Only the chosen branch of a test contributes calls.
-/
namespace ProofSTT.Algebra.Recursion
open T Ty

inductive Test where
  | any
  | nil
  | atom (s : String)
  | pair (l r : Test)
  | or (a b : Test)
  | neg (a : Test)
  deriving Repr, DecidableEq

namespace Test
def accepts : Test → Val → Bool
  | .any, _ => true
  | .nil, v => Cmd.isNil v
  | .atom s, .atom t => t == s
  | .atom _, _ => false
  | .pair a b, .cons x y => a.accepts x && b.accepts y
  | .pair _ _, _ => false
  | .or a b, x => a.accepts x || b.accepts x
  | .neg a, x => !a.accepts x

def type : Test → T
  | .any => top
  | .nil => .nil
  | .atom a => .atom a
  | .pair a b => .prod a.type b.type
  | .or a b => .join a.type b.type
  | .neg a => .neg a.type

theorem closed (t : Test) : t.type.scopedAt 0 := by
  induction t <;> simp [type,top,scopedAt, *]

theorem correct (t : Test) (ρ : Model) (x : Val) : t.type.den ρ x ↔ t.accepts x := by
  induction t generalizing x with
  | any => simp [type,accepts,Ty.any]
  | nil | atom => cases x <;> simp [type,den,eval,one,accepts,Cmd.isNil]
  | pair a b l r =>
    cases x with
    | cons h t =>
      change a.type.den ρ h ∧ b.type.den ρ t ↔ _
      simp [l,r,accepts]
    | _ => simp [type,den,eval,Algebra.pair,accepts]
  | or a b l r => simp [type,l,r,accepts]
  | neg a i => simp [type,i,accepts]

end Test

inductive Side where
  | left
  | right
  deriving Repr, DecidableEq

abbrev Path := List Side

namespace Path

def get : Path → Val → Option Val
  | [], x => some x
  | .left::ds, .cons x _ => get ds x
  | .right::ds, .cons _ y => get ds y
  | _::_, _ => none

def project : Path → T → T
  | [], t => t
  | .left::ds, t => project ds t.first
  | .right::ds, t => project ds t.second

def pre : Path → T → T
  | [], t => t
  | .left::ds, t => .join (.neg (.prod top top)) (.prod (pre ds t) top)
  | .right::ds, t => .join (.neg (.prod top top)) (.prod top (pre ds t))

theorem project_iff (ρ : Model) (ds : Path) (t : T) (v : Val) :
    (project ds t).den ρ v ↔ ∃ x, t.den ρ x ∧ get ds x = some v := by
  induction ds generalizing t with
  | nil => simp [project,get]
  | cons d ds ih =>
    cases d with
    | left =>
      rw [project,ih]
      simp only [den_first]
      constructor
      · rintro ⟨x,⟨y,h⟩,k⟩; exact ⟨.cons x y,h,k⟩
      · rintro ⟨x,h,k⟩; cases x <;> try contradiction
        exact ⟨_,⟨_,h⟩,k⟩
    | right =>
      rw [project,ih]
      simp only [den_second]
      constructor
      · rintro ⟨x,⟨y,h⟩,k⟩; exact ⟨.cons y x,h,k⟩
      · rintro ⟨x,h,k⟩; cases x <;> try contradiction
        exact ⟨_,⟨_,h⟩,k⟩

theorem pre_iff (ρ : Model) (ds : Path) (t : T) (v : Val) :
    (pre ds t).den ρ v ↔ ∀ y, get ds v = some y → t.den ρ y := by
  induction ds generalizing v with
  | nil => simp [pre,get]
  | cons d ds i =>
    cases v with
    | cons x y =>
      cases d with
      | left =>
        change (¬(top.den ρ x ∧ top.den ρ y) ∨ (pre ds t).den ρ x ∧ top.den ρ y) ↔ _
        simp [get,i,Ty.any]
      | right =>
        change (¬(top.den ρ x ∧ top.den ρ y) ∨ top.den ρ x ∧ (pre ds t).den ρ y) ↔ _
        simp [get,i,Ty.any]
    | _ => cases d <;> simp [get,pre,den,eval,Algebra.pair,Ty.neg]

end Path

inductive Plan where
  | pure (p : Program)
  | pair (a b : Plan)
  | map (p : Program) (a : Plan)
  | branch (test : Test) (yes no : Plan)
  | down (path : Path)
  | jump (p : Program)
  deriving Repr, DecidableEq

namespace Plan

def structural : Plan → Bool
  | .pure _ => true
  | .pair a b | .branch _ a b => a.structural && b.structural
  | .map _ a => a.structural
  | .down ds => !ds.isEmpty
  | .jump _ => false

def calls : Plan → Val → List Val
  | .pure _, _ => []
  | .pair a b, x => a.calls x ++ b.calls x
  | .map _ a, x => a.calls x
  | .branch t a b, x => if t.accepts x then a.calls x else b.calls x
  | .down ds, x => (Path.get ds x).toList
  | .jump p, x => [p.run x]

def eval (oracle : Val → Option Val) (x : Val) : Plan → Option Val
  | .pure p => some (p.run x)
  | .pair a b => do return .cons (← a.eval oracle x) (← b.eval oracle x)
  | .map p a => do return p.run (← a.eval oracle x)
  | .branch t a b => if t.accepts x then a.eval oracle x else b.eval oracle x
  | .down ds => match Path.get ds x with
    | none => some .nil
    | some y => oracle y
  | .jump p => oracle (p.run x)

def run (p : Plan) : Nat → Val → Option Val
  | 0, _ => none
  | n+1, x => p.eval (p.run n) x

def Runs (p : Plan) (x y : Val) := ∃ n, p.run n x = some y
def Terminates (p : Plan) (x : Val) := ∃ y, p.Runs x y
def callsOn (p : Plan) (y x : Val) := y ∈ p.calls x

variable {f g : Val → Option Val} {x y z : Val} {a : Plan}

theorem eval_some (p : Plan) :
    (∃ z, p.eval f x = some z) ↔ ∀ y ∈ p.calls x, ∃ v, f y = some v := by
  induction p with
  | pure p => simp [eval,calls]
  | map p a i =>
    simp [eval,calls,Option.bind_eq_some_iff,← i]
    exact ⟨fun ⟨_,v,k,_⟩ => ⟨v,k⟩,fun ⟨v,k⟩ => ⟨_,v,k,rfl⟩⟩
  | pair a b i j =>
    simp [eval,calls,Option.bind_eq_some_iff,or_imp,forall_and,← i,← j]
    exact ⟨fun ⟨_,v,k,w,e,_⟩ => ⟨⟨v,k⟩,w,e⟩,fun ⟨⟨v,k⟩,w,e⟩ => ⟨_,v,k,w,e,rfl⟩⟩
  | branch t a b i j =>
    simp only [eval,calls]
    split <;> assumption
  | jump p => simp [eval,calls]
  | down ds =>
    simp only [eval,calls]
    cases Path.get ds x <;> simp

theorem eval_mono (p : Plan)
    (h : ∀ u v, f u = some v → g u = some v)
    (k : p.eval f x = some y) : p.eval g x = some y := by
  induction p generalizing y with
  | pure => exact k
  | map _ _ i =>
    simp [eval,Option.bind_eq_some_iff] at k ⊢
    obtain ⟨u,e,rfl⟩ := k; exact ⟨_,i e,rfl⟩
  | pair _ _ i j =>
    simp [eval,Option.bind_eq_some_iff] at k ⊢
    obtain ⟨u,e,v,l,rfl⟩ := k; exact ⟨_,i e,_,j l,rfl⟩
  | branch t _ _ i j =>
    simp only [eval] at k ⊢
    split at k <;> simp_all
  | down ds =>
    simp only [eval] at k ⊢
    cases eq : Path.get ds x <;> rw [eq] at k <;> first | exact k | exact h _ _ k
  | jump => exact h _ _ k

theorem run_mono {n m : Nat} (h : n ≤ m) (k : a.run n x = some y) :
    a.run m x = some y := by
  induction n generalizing m x y with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact a.eval_mono (fun _ _ => ih (Nat.le_of_succ_le_succ h)) k

theorem deterministic (p : a.Runs x y) (q : a.Runs x z) : y = z := by
  obtain ⟨m,e⟩ := p
  obtain ⟨n,k⟩ := q
  exact Option.some.inj ((run_mono (Nat.le_max_left m n) e).symm.trans
    (run_mono (Nat.le_max_right m n) k))

theorem run_all (a : Plan) (xs : List Val)
    (h : ∀ y ∈ xs, a.Terminates y) : ∃ n, ∀ y ∈ xs, ∃ v, a.run n y = some v := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons u us ih =>
    obtain ⟨v,n,e⟩ := h u (.head _)
    obtain ⟨m,k⟩ := ih (fun y hy => h y (.tail _ hy))
    refine ⟨max n m,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨_,run_mono (Nat.le_max_left n m) e⟩
    · obtain ⟨t,l⟩ := k w hw
      exact ⟨_,run_mono (Nat.le_max_right n m) l⟩

theorem terminates_iff (a : Plan) (x : Val) : a.Terminates x ↔ Acc a.callsOn x := by
  constructor
  · rintro ⟨v,n,h⟩
    induction n generalizing x v with
    | zero => contradiction
    | succ n ih =>
      constructor
      intro y m
      obtain ⟨w,e⟩ := (eval_some a).mp ⟨v,h⟩ y m
      exact ih _ _ e
  · intro h
    induction h with
    | intro x _ ih =>
      obtain ⟨n,k⟩ := a.run_all _ ih
      obtain ⟨y,e⟩ := (eval_some a).mpr k
      exact ⟨y,n+1,e⟩

end Plan
end ProofSTT.Algebra.Recursion
