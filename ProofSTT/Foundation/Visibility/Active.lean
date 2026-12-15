import ProofSTT.Foundation.Visibility.Radius
import ProofSTT.Foundation.Behavior.Consequences

/-! Any callable with even one finished call at a non-nil input can
inspect every point at depth two. In this machine, an improper pair
is an upper bound for every non-nil value in the contextual order. -/
namespace ProofSTT.Foundation.Boundary.Visibility
open Ty Execution T
open Point (idFn atId)

variable {a b : T} {A B S : VTy} {ρ σ : Model} {v x y z f : Val} {n k : Nat}

def awake : VTy := fun f => callable f ∧ ∃ x, x ≠ .nil ∧ ¬Diverges (.call f x)

theorem upper (h : x ≠ .nil) (z) : Behavior.Below x (.cons z (.atom "")) := by
  apply Behavior.fold
  refine ⟨by cases x <;> first | rfl | contradiction,?_,?_⟩
  · rintro a b k t
    cases k
    rcases Behavior.cases_proper t with e|⟨_,_,e,_⟩ <;> contradiction
  · intro _ r _
    exact ⟨.error,⟨1,rfl⟩,by cases r <;> trivial⟩

theorem sees_all (h : awake f) (z : Val) : ball 2 f z := by
  obtain ⟨c,x,m,k⟩ := h
  have t := (Behavior.test_order.mp (upper m z)) f
  exact step (.arg c (fun d => k (t d))) z (step (.left _ _) _ (center _ _))

theorem productive (r : (Cmd.call f x).Runs y) (m : x ≠ .nil) : awake f :=
  ⟨ordinary.success_callable r,x,m,fun t => Behavior.never t ((Execution.success ..).mpr r)⟩

theorem expressive : Expressive awake := translates (n := 2) (fun _ m => sees_all m _)

theorem awake_iff (ρ : Model) (f : Val) :
    (input (.neg .nil)).den ρ f ↔ awake f := input_iff ..

def restrict (a : T) : T := .meet (input (.neg .nil)) (query 2 a)

theorem restrict_eq (ρ : Model) (a : T) :
    (restrict a).den ρ = awake ⋒ a.den ρ := by
  funext f; apply propext
  change (input (.neg .nil)).den ρ f ∧ (query 2 a).den ρ f ↔ _
  rw [awake_iff,query_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sees_all h.1 _,h.2⟩⟩

theorem plain_restrict (a : T) : plain (restrict a) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,plain_query 2 a⟩

theorem scoped_restrict (k : a.scopedAt n) : (restrict a).scopedAt n :=
  Bool.and_eq_true_iff.mpr ⟨rfl,scoped_query 2 k⟩

def wait := Val.closure (.app (.var 1) (.app (.var 0) .nil)) [forever]

theorem wait_atom : Fails (.call wait (.atom "")) := ⟨4,rfl⟩

theorem wait_id : Diverges (.call wait idFn) := by
  intro n
  match n with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | n+5 => exact forever_diverges _ (n+3)

theorem wait_no_result (x y) : ¬ (Cmd.call wait x).Runs y := by
  intro r
  obtain ⟨n,k⟩ := (Execution.success ..).mpr r
  have t := mono (Nat.le_add_right n 4) _ _ k
  change Execution.next (run (n+1) (.call x .nil))
    (fun z => run (n+2) (.call forever z)) = some (.ok y) at t
  cases h : run (n+1) (.call x .nil) with
  | none => rw [h] at t; contradiction
  | some r =>
    rw [h] at t
    cases r with
    | error => cases t
    | ok z => exact Behavior.never (forever_diverges z) (r := .ok y) ⟨_,t⟩

theorem optimal (n) : (∃ t, Probe awake t ∧ radius t ≤ n) ↔ 2 ≤ n := by
  rw [bounded]
  constructor
  · intro h
    have m : awake wait := ⟨trivial,_,by decide,fun p => Behavior.never p wait_atom⟩
    by_cases e : 2 ≤ n
    · exact e
    have t := ball_mono (show n ≤ 1 by omega) _ (h _ m idFn)
    rcases t with p|⟨x,q,r⟩
    · cases p
    cases r
    cases q with
    | arg _ k => exact (k wait_id).elim
    | result _ k => exact (wait_no_result _ _ k).elim
  · exact fun h _ m x => ball_mono h _ (sees_all m x)

end ProofSTT.Foundation.Boundary.Visibility
