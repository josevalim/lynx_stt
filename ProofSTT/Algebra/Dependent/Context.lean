import ProofSTT.Algebra.Dependent.Binding

/-!
A mixed telescope. Both kinds of binder extend the type environment.
Only a value binder extends the list of arguments passed to a program.
An entry remembers the singleton naming that value and its declared type.
-/
namespace ProofSTT.Algebra.Dependent
open T

inductive Scope where
  | root
  | value (parent : Scope) (domain : T)
  | type (parent : Scope)
  deriving Repr

namespace Scope

def lift (p : T × T) := (p.1.up,p.2.up)
def entries : Scope → List (T × T)
  | .root => []
  | .value s a => (.var 0,a.up) :: s.entries.map lift
  | .type s => s.entries.map lift

def env (s : Scope) := s.entries.map Prod.fst
def ctx (s : Scope) : Context := s.entries.map fun (v,a) => (top,typed v a)
def name (s : Scope) (t : Term) := t.out s.env

variable (s : Scope)

theorem env_type : s.type.env = s.env.map T.up := by
  simp only [env,entries,List.map_map]; rfl

theorem env_value (a : T) : (s.value a).env = .var 0 :: s.env.map T.up :=
  congrArg (List.cons _) s.env_type

theorem ctx_type : s.type.ctx = liftCtx s.ctx := by
  simp only [ctx,entries,liftCtx,List.map_map]
  apply congrArg (fun f => s.entries.map f)
  funext p
  simp [lift,Function.comp,up_typed]
  rfl

theorem ctx_value (a : T) : (s.value a).ctx = (top,bounded a)::liftCtx s.ctx :=
  congrArg (List.cons _) s.ctx_type

theorem name_type (t : Term) : s.type.name t = (s.name t).up := by
  rw [name,env_type,← Term.out_up]
  rfl

theorem name_inst (t : Term) (a x : T) :
    ((s.value a).name t).inst x = t.out (x :: s.env) := by
  rw [name,env_value,Term.out_inst]

def variableAt {i : Nat} {v a : T} (h : s.entries[i]? = some (v,a)) :
    D s.ctx top (typed v a) :=
  D.hyp i (by simp [ctx,h])

theorem lookup {i : Nat} {v a : T} (h : s.entries[i]? = some (v,a)) :
    s.name (.var i) = v := by
  simp [name,Term.out,env,h]

private def gather {Γ : Context} (ts : List T)
    (h : ∀ (i : Nat) v, ts[i]? = some v → D Γ top (single v)) : D Γ top (named ts) :=
  match ts with
  | [] => D.refl _
  | x :: xs => D.both (h 0 x rfl) (gather xs (fun i v e => h (i+1) v e))

def names : D s.ctx top (named s.env) := by
  apply gather
  intro i v h
  simp only [env,List.getElem?_map] at h
  cases e : s.entries[i]? with
  | none => simp [e] at h
  | some p =>
    obtain ⟨x,a⟩ := p
    simp [e] at h
    subst v
    exact (s.variableAt e).projectL

/-- Close every assumption as a binder, including type parameters that
do not appear in the executable program's environment. -/
def close : Scope → T → T
  | .root, p => p
  | .type s, p => s.close (.all p)
  | .value s a, p => s.close (every a p)

def discharge : (s : Scope) → {p : T} → D s.ctx top p → D [] top (s.close p)
  | .root, _, d => d
  | .type s, p, d => discharge s (D.allR (b := p) (by rwa [ctx_type] at d))
  | .value s a, p, d => discharge s
      (D.allR (b := imp (bounded a) p) (D.introH rfl (by rwa [ctx_value] at d)))

def depth : Scope → Nat
  | .root => 0
  | .type s | .value s _ => s.depth + 1

def wellFormed : Scope → Bool
  | .root => true
  | .type s => s.wellFormed
  | .value s a => s.wellFormed && a.scopedAt s.depth

theorem scope_close {p : T} (h : s.wellFormed) (k : p.scopedAt s.depth) :
    (s.close p).scopedAt 0 := by
  induction s generalizing p with
  | root => exact k
  | type s i => exact i h (p := .all p) k
  | value s a i =>
    simp only [wellFormed,Bool.and_eq_true] at h
    exact i h.1 (scoped_every h.2 k)

end Scope
end ProofSTT.Algebra.Dependent
