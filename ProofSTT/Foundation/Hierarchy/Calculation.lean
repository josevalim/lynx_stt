import ProofSTT.Foundation.Arithmetic
import ProofSTT.Foundation.Hierarchy.Goals

/-!
Symbolic equations for the existing algebraic compiler of structural
programs. A proof supplies the intermediate patterns. One step rewrites
one outer redex per path. Every free argument needs singleton evidence.
The expanded goals use only the ordinary type grammar.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty
open Algebra (Program Pattern)

inductive Calculation where
  | singleton (program : Program) (arg : Term)
  | reduce (lhs rhs : Pattern) (via : List Pattern) (args : List Term)
  deriving Repr

namespace Calculation

def applyProgram (p : Program) (x : Term) := fiber 0 (base (Upper.erase p.compile)) x

def expand (args : List Term) : Pattern → Term
  | .nil => truth
  | .atom a => .lit (.atom a)
  | .var n => args[n]?.getD truth
  | .pair a b => .prod (expand args a) (expand args b)
  | .run p a => applyProgram p (expand args a)

def next : Pattern → Pattern
  | .pair a b => .pair (next a) (next b)
  | .run p a =>
    let t := Pattern.head p a
    if t = .run p a then .run p (next a) else t
  | x => x

def chain (x y : Pattern) : List Pattern → Bool
  | [] => decide (next x = y)
  | t::ts => decide (next x = t) && chain t y ts

def inRange (x y : Pattern) (args : List Term) :=
  (x.indices ++ y.indices).all fun n => decide (n < args.length)

def premises (Γ : Scope) (Δ : Context) (args : List Term) : List Goal :=
  args.map fun a => ⟨Γ,Δ,0,truth,single 0 a⟩

def step (r : Calculation) (g : Goal) : Option (List Goal) :=
  let ⟨Γ,Δ,i,a,b⟩ := g
  if i = 0 ∧ a = truth then
    match r with
    | .singleton p x =>
      if b = single 0 (applyProgram p x) then some [⟨Γ,Δ,0,truth,single 0 x⟩]
      else none
    | .reduce l t via args =>
      if inRange l t args && chain l t via then
        if b = eqv 0 (expand args l) (expand args t) then some (premises Γ Δ args)
        else none
      else none
  else none

theorem next_value (ν : Nat → Val) (e : Pattern) : (next e).value ν = e.value ν := by
  induction e with
  | pair a b l r => rw [next,Pattern.value,Pattern.value,l,r]
  | run p a ih =>
    simp only [next]; split
    · rw [Pattern.value,Pattern.value,ih]
    · exact Pattern.head_value ..
  | _ => rfl

theorem chain_value (ν : Nat → Val) {x y : Pattern} {via : List Pattern} (h : chain x y via) :
    x.value ν = y.value ν := by
  induction via generalizing x with
  | nil =>
    simp only [chain,decide_eq_true_eq] at h
    rw [← h,next_value]
  | cons t ts ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [← ih h.2,← h.1,next_value]

variable {Γ : Scope} {Δ : Context} {ρ : Assignment}

theorem applied (p : Program) {x : Term} {v : Val} (h : eval ρ 0 x = one v) :
    eval ρ 0 (applyProgram p x) = one (p.run v) := by
  funext z; apply propext
  rw [applyProgram,eval_fiber _ _ _ _ _ h,base_eval,T.den,
    Upper.erase_independent _ _ p.independent,Algebra.Program.correct]
  rfl

theorem expanded (args : List Term) (ν : Nat → Val) (e : Pattern)
    (h : ∀ i, eval ρ 0 (args[i]?.getD truth) = one (ν i)) :
    eval ρ 0 (expand args e) = one (e.value ν) := by
  induction e with
  | var i => exact h i
  | nil | atom => rfl
  | pair a b l r => rw [expand,eval_prod,l,r,product_one (i := 0)]; rfl
  | run p a u => exact applied p u

theorem inputs {args : List Term} (d : Satisfies ρ Δ) (h : Ready (premises Γ Δ args)) :
    ∃ ν : Nat → Val, ∀ i, eval ρ 0 (args[i]?.getD truth) = one (ν i) := by
  apply Classical.axiomOfChoice (β := fun _ : Nat => Val) (r := fun i v => eval ρ 0 (args[i]?.getD truth) = one v)
  intro i
  cases e : args[i]? with
  | none => exact ⟨.nil,rfl⟩
  | some x =>
    have u := h _ (List.mem_map_of_mem (f := fun a => Goal.mk Γ Δ 0 truth (single 0 a))
      (List.mem_of_getElem? e))
    exact (holds_single ..).mp (Goal.fact u d)

theorem sound (r : Calculation) (g : Goal) (h : Solved (r.step g)) : g.Valid := by
  obtain ⟨Γ,Δ,i,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Δ at e
  change eval ρ i a ⊑ eval ρ i b
  simp only [step] at h
  split at h <;> try contradiction
  obtain ⟨rfl,rfl⟩ := ‹i = 0 ∧ a = truth›
  rw [eval_truth,one_le]
  change holds ρ b
  cases r <;> simp only at h
  case singleton p x =>
    split at h <;> try contradiction
    subst b
    obtain ⟨v,u⟩ := (holds_single ..).mp (Goal.fact ((solved_one ..).mp h) e)
    exact (holds_single ..).mpr ⟨_,applied p u⟩
  case reduce l t via args =>
    split at h <;> try contradiction
    rename_i k
    split at h <;> try contradiction
    subst b
    obtain ⟨ν,u⟩ := inputs (Γ := Γ) (args := args) e h
    rw [holds_eqv,expanded _ ν _ u,expanded _ ν _ u,chain_value ν (Bool.and_eq_true_iff.mp k).2]

end Calculation
end ProofSTT.Foundation.Hierarchy
