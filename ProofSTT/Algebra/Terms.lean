import ProofSTT.Algebra.Derived

/-!
Open terms are compiled to their sets of results. An error or divergence has
no result. Type checking must prove existence as well as a postcondition.
Closures capture exactly their environment, including values without literals.
-/
namespace ProofSTT.Algebra
open Ty

namespace T

/-- Application of two result sets. The singleton restrictions prevent a
diverging operand from making an empty-domain contract vacuously true. -/
def call (f x : T) : T :=
  someVal f (someVal x.up (applyTo (.var 1) (.var 0)))

theorem den_call (ρ : Model) (a b : T) (v : Val) :
    (call a b).den ρ v ↔
      ∃ f x, a.den ρ f ∧ b.den ρ x ∧ (Cmd.call f x).Runs v := by
  simp only [call,den_someVal,den_up]
  constructor
  · rintro ⟨f,hf,x,hx,h⟩
    exact ⟨f,x,hf,hx,(den_applyTo _ _ _ _ (f := f) (x := x) rfl rfl).mp h⟩
  · rintro ⟨f,x,hf,hx,h⟩
    exact ⟨f,hf,x,hx,(den_applyTo _ _ _ _ (f := f) (x := x) rfl rfl).mpr h⟩

/-- Relational projections. They apply to arbitrary subsets of pairs. -/
def first (p : T) : T :=
  collect (someVal top (inc (.prod (.var 1) (.var 0)) p.up.up))
def second (p : T) : T :=
  collect (someVal top (inc (.prod (.var 0) (.var 1)) p.up.up))

theorem den_first (ρ : Model) (p : T) (v : Val) :
    (first p).den ρ v ↔ ∃ y, p.den ρ (.cons v y) := by
  simp only [first,den_collect,den_someVal,den_top,any,true_and,den_inc,den_up]
  change (∃ y, pair (one v) (one y) ⊑ p.den ρ) ↔ _
  simp only [pair_one,one_sub]

theorem den_second (ρ : Model) (p : T) (v : Val) :
    (second p).den ρ v ↔ ∃ x, p.den ρ (.cons x v) := by
  simp only [second,den_collect,den_someVal,den_top,any,true_and,den_inc,den_up]
  change (∃ x, pair (one x) (one v) ⊑ p.den ρ) ↔ _
  simp only [pair_one,one_sub]

def close : List T → Expr → T
  | [], e => lam e
  | x :: xs, e => applyTo (close xs (.lam e)) x

/-- A list of terms naming the exact values captured by a program. -/
inductive Names (ρ : Model) : List T → Env → Prop where
  | nil : Names ρ [] []
  | cons {t : T} {x : Val} {ts : List T} {σ : Env} :
      t.den ρ = one x → Names ρ ts σ → Names ρ (t :: ts) (x :: σ)

theorem Names.lift {ρ : Model} {ts : List T} {σ : Env} (h : Names ρ ts σ) (X : SetV) :
    Names (push X ρ) (ts.map up) σ := by
  induction h with
  | nil => exact .nil
  | cons hx _ i => exact .cons ((den_up ..).trans hx) i

theorem Names.extend {ρ : Model} {ts : List T} {σ : Env} (h : Names ρ ts σ) (x : Val) :
    Names (push (one x) ρ) (.var 0 :: ts.map up) (x :: σ) :=
  .cons rfl (h.lift _)

theorem den_close {ρ : Model} {ts : List T} {σ : Env} (h : Names ρ ts σ) (b : Expr) :
    (close ts b).den ρ = one (.closure b σ) := by
  induction h generalizing b with
  | nil => rfl
  | @cons t x ts σ hx _ i =>
    funext v
    apply propext
    rw [close,den_applyTo ρ _ _ _ (i _) hx]
    have r : (Cmd.call (.closure (.lam b) σ) x).Runs (.closure b (x::σ)) := ⟨2,rfl⟩
    exact ⟨fun s => Cmd.deterministic s r,fun e => (show v = _ from e).symm ▸ r⟩

theorem call_closure (e : Expr) (σ : Env) (x v : Val) :
    (Cmd.call (.closure e σ) x).Runs v ↔ (Cmd.eval (x::σ) e).Runs v := by
  constructor
  · rintro ⟨_|n,h⟩
    · contradiction
    · exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,h⟩

/-- Every machine expression in a nonempty context, including structural
recursors, is expressible directly. No closure evaluation oracle is added. -/
theorem den_body {ρ : Model} {ts : List T} {σ : Env} {t : T} {x : Val}
    (h : Names ρ ts σ) (hx : t.den ρ = one x) (e : Expr) (v : Val) :
    (applyTo (close ts e) t).den ρ v ↔ (Cmd.eval (x::σ) e).Runs v := by
  rw [den_applyTo ρ _ _ _ (den_close h e) hx,call_closure]

end T

namespace Source

/-- The two projections are mathematical eliminators. Function bodies use
the runtime Expr grammar, including conditionals and structural recursion. -/
inductive Term where
  | var (i : Nat)
  | nil
  | atom (a : String)
  | pair (first second : Term)
  | fst (p : Term)
  | snd (p : Term)
  | lam (body : Expr)
  | app (f x : Term)
  deriving Repr, DecidableEq

namespace Term
def results (σ : Env) : Term → SetV
  | .var i => fun v => σ[i]? = some v
  | .nil => one .nil
  | .atom a => one (.atom a)
  | .pair a b => Algebra.pair (results σ a) (results σ b)
  | .fst p => fun v => ∃ y, results σ p (.cons v y)
  | .snd p => fun v => ∃ x, results σ p (.cons x v)
  | .lam b => one (.closure b σ)
  | .app f x => fun v => ∃ g a, results σ f g ∧ results σ x a ∧ (Cmd.call g a).Runs v

def compile (ts : List T) : Term → T
  | .var i => ts[i]?.getD .bot
  | .nil => .nil
  | .atom a => .atom a
  | .pair a b => .prod (compile ts a) (compile ts b)
  | .fst p => (compile ts p).first
  | .snd p => (compile ts p).second
  | .lam b => T.close ts b
  | .app f x => T.call (compile ts f) (compile ts x)

theorem correct {ρ : Model} {σ : Env} {ts : List T} (n : T.Names ρ ts σ) (t : Term) :
    (t.compile ts).den ρ = t.results σ := by
  induction t with
  | var i =>
    induction n generalizing i with
    | nil => funext v; simp [results,compile,T.den_bot,empty]
    | cons h _ ih =>
      cases i with
      | zero => funext v; simp [compile,results,h,one,eq_comm]
      | succ i => exact ih i
  | nil | atom => rfl
  | pair a b ha hb =>
    change Algebra.pair ((a.compile ts).den ρ) ((b.compile ts).den ρ) = _
    rw [ha,hb]
    rfl
  | fst p i => funext v; simp only [compile,T.den_first,i,results]
  | snd p i => funext v; simp only [compile,T.den_second,i,results]
  | lam b => exact T.den_close n b
  | app f x i j => funext v; simp only [compile,T.den_call,i,j,results]

theorem deterministic (t : Term) (σ : Env) {v w : Val} :
    t.results σ v → t.results σ w → v = w := by
  induction t generalizing v w with
  | var => exact fun p q => Option.some.inj (p.symm.trans q)
  | nil | atom | lam => exact fun p q => Eq.trans p (Eq.symm q)
  | pair _ _ i j =>
    intro h k
    cases v <;> try contradiction
    cases w <;> try contradiction
    rw [i h.1 k.1,j h.2 k.2]
  | fst _ i =>
    rintro ⟨y,h⟩ ⟨z,k⟩
    exact (Val.cons.inj (i h k)).1
  | snd _ i =>
    rintro ⟨x,h⟩ ⟨z,k⟩
    exact (Val.cons.inj (i h k)).2
  | app _ _ i j =>
    rintro ⟨f,x,h,k,r⟩ ⟨g,y,u,w,s⟩
    cases i h u
    cases j k w
    exact Cmd.deterministic r s

end Term
end Source
end ProofSTT.Algebra
