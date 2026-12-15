import ProofSTT.Foundation.Programs

/-!
Partial correctness for recursive programs. Recursive assumptions can
only discharge an actual call to the very same closure, on an input
proved in the domain. They never enter the inclusion context. The
soundness proof decreases the evaluation budget at a function entry.
-/
namespace ProofSTT.Foundation
open Ty Execution

inductive Safety where
  | proven (body : Plan)
  | cons (head tail : Safety)
  | app (fn arg : Safety) (result : T)
  | again (fn arg : Safety)
  | ifNil (test yes no : Safety)
  | ascribe (body : Safety) (target : T)
  deriving Repr

namespace Safety

def erase : Safety → Expr
  | .proven p => p.erase
  | .cons x y => .cons x.erase y.erase
  | .app f x _ | .again f x => .app f.erase x.erase
  | .ifNil t y n => .ifNil t.erase y.erase n.erase
  | .ascribe b _ => b.erase

def infer (self : Val) (input output : T) (Γ : Context) (ts : List T) :
    Safety → T × List Goal
  | .proven p => p.infer Γ ts
  | .cons x y =>
    let (a,p) := infer self input output Γ ts x
    let (b,q) := infer self input output Γ ts y
    (.prod a b,p ++ q)
  | .app f x b =>
    let (c,p) := infer self input output Γ ts f
    let (a,q) := infer self input output Γ ts x
    (b,⟨Γ,c,.arr a b⟩ :: (p ++ q))
  | .again f x =>
    let (c,p) := infer self input output Γ ts f
    let (a,q) := infer self input output Γ ts x
    (output,⟨Γ,c,.lit self⟩ :: ⟨Γ,a,input⟩ :: (p ++ q))
  | .ifNil t y n =>
    let (a,p) := infer self input output Γ ts t
    let (b,q) := infer self input output ((a,.nil)::Γ) ts y
    let (c,r) := infer self input output ((a,.neg .nil)::Γ) ts n
    (.join b c,⟨Γ,.truth,a.single⟩ :: (p ++ q ++ r))
  | .ascribe body t =>
    let (a,p) := infer self input output Γ ts body
    (t,⟨Γ,a,t⟩ :: p)

def goals (p : Safety) (Γ : Context) (a b : T) (σ : Env) :=
  let Δ := extend Γ a
  let (t,gs) := p.infer (.closure p.erase σ) a.up b.up Δ (.var 0 :: σ.map T.lit)
  (⟨Δ,t,b.up⟩ : Goal) :: gs

def Safe (a : Attempt) (A : VTy) : Prop :=
  match a with
  | none => True
  | some .error => False
  | some (.ok x) => A x

private theorem next_safe {t A B} {f : Val → Attempt}
    (h : Safe t A) (k : ∀ x, A x → Safe (f x) B) : Safe (next t f) B := by
  cases t with
  | none => trivial
  | some r =>
    cases r with
    | error => exact h
    | ok x => exact k x h

private theorem weaken {t A B} (h : Safe t A) (s : A ⊑ B) : Safe t B := by
  cases t with
  | none => trivial
  | some r =>
    cases r with
    | error => exact h
    | ok x => exact s x h

private theorem less {c n m A} (h : Safe (run n c) A) (l : m ≤ n) : Safe (run m c) A := by
  cases e : run m c with
  | none => trivial
  | some r => rwa [mono l _ _ e] at h

theorem characterization (A B : VTy) (f : Val) :
    ordinary A B f ↔ callable f ∧ ∀ n x, A x → Safe (run n (.call f x)) B := by
  constructor
  · intro h
    refine ⟨h.1,fun n x m => ?_⟩
    cases e : run n (.call f x) with
    | none => trivial
    | some r =>
      cases r with
      | error => exact (h.2 x m).1 ⟨n,e⟩
      | ok y => exact (h.2 x m).2 y ((Execution.success ..).mp ⟨n,e⟩)
  · rintro ⟨u,h⟩
    refine ⟨u,fun x m => ⟨?_,?_⟩⟩
    · rintro ⟨n,k⟩
      have t := h n x m; rw [k] at t; exact t
    · intro y r
      obtain ⟨n,k⟩ := (Execution.success ..).mpr r
      have t := h n x m; rw [k] at t; exact t

variable {self : Val} {a b : T} {ρ : Model} {ts : List T} {σ : Env}

open Plan (Ready ready_append ready_cons Environment) in
theorem sound (p : Safety) {Γ : Context} {n : Nat}
    (goals : Ready (p.infer self a b Γ ts).2)
    (c : Satisfies ordinary ρ Γ) (env : Environment ρ ts σ)
    (recalls : ∀ x, a.den ρ x → Safe (run n (.call self x)) (b.den ρ)) :
    Safe (run n (.eval σ p.erase)) ((p.infer self a b Γ ts).1.den ρ) := by
  induction p generalizing Γ n <;> simp only [infer,erase,ready_cons,ready_append] at goals ⊢
  case proven p =>
    obtain ⟨v,k,m⟩ := p.sound goals c env
    obtain ⟨j,u⟩ := (Execution.success ..).mpr k
    apply less (n := max n j) _ (Nat.le_max_left ..)
    rw [mono (Nat.le_max_right ..) _ _ u]; exact m
  case ascribe _ _ ih => exact weaken (ih goals.2 c recalls) (goals.1 _ c)
  all_goals
    cases n
    · trivial
    simp only [run,layer]
  case cons.succ _ _ i j n =>
    have rec' := fun x h => less (recalls x h) (Nat.le_succ n)
    exact next_safe (i goals.1 c rec') fun _ m =>
      next_safe (j goals.2 c rec') fun _ k => And.intro m k
  case app.succ _ _ _ i j n =>
    have rec' := fun x h => less (recalls x h) (Nat.le_succ n)
    apply next_safe (i goals.2.1 c rec')
    intro v m
    apply next_safe (j goals.2.2 c rec')
    exact ((characterization ..).mp (goals.1 _ c v m)).2 _
  case again.succ _ _ i j n =>
    have rec' := fun x h => less (recalls x h) (Nat.le_succ n)
    apply next_safe (i goals.2.2.1 c rec')
    intro v m
    apply next_safe (j goals.2.2.2 c rec')
    intro x h
    have e : v = self := goals.1 _ c v m
    subst v; exact rec' _ (goals.2.1 _ c x h)
  case ifNil.succ t y z i j l n =>
    have rec' := fun x h => less (recalls x h) (Nat.le_succ n)
    apply next_safe (i goals.2.1.1 c rec')
    intro v k
    obtain ⟨u,h⟩ := (T.holds_single ..).mp (Goal.fact goals.1 c)
    have e : v = u := (iff_of_eq (congrFun h _)).mp k
    subst u
    by_cases q : v = .nil
    · subst v
      exact weaken (j goals.2.1.2 (c.cons (by rw [h]; exact Ty.refl _)) rec') (fun _ m => .inl m)
    · have e : Cmd.isNil v = false := by cases v <;> first | rfl | contradiction
      simp only [e,Bool.false_eq_true,↓reduceIte]
      apply weaken (l goals.2.2 (c.cons ?_) rec') (fun _ m => .inr m)
      rw [h]; exact (T.one_sub ..).mpr q

theorem closure (p : Safety) {Γ : Context}
    (gs : Plan.Ready (p.goals Γ a b σ)) (c : Satisfies ordinary ρ Γ) :
    ordinary (a.den ρ) (b.den ρ) (.closure p.erase σ) := by
  rw [characterization]
  simp only [goals,Plan.ready_cons] at gs
  refine ⟨trivial,?_⟩
  intro n
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    intro x m
    have atX := c.extend (a := a) m
    have rec' : ∀ y, a.up.den (push (one x) ρ) y →
        Safe (run n (.call (.closure p.erase σ) y)) (b.up.den (push (one x) ρ)) := by
      simp only [T.den,T.eval_up]; exact ih
    have k := p.sound gs.2 atX (.cons rfl (.literals _ _)) rec'
    have h := weaken k (gs.1 _ atX)
    simp only [T.eval_up] at h
    exact h

end Safety
end ProofSTT.Foundation
