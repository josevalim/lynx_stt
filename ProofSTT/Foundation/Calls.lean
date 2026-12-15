import ProofSTT.Foundation.Safety
import ProofSTT.Foundation.Cycles
import ProofSTT.Foundation.Behavior.Correspondence
import ProofSTT.Foundation.Visibility.Compiler.Direct

/-! Operational rules for ordinary arrows, finite outcomes, forced
cycles, and annotated programs. No timeout is an accepted outcome. -/
namespace ProofSTT.Foundation
open Ty

def T.typed (x a : T) := T.meet (T.single x) (T.inc x a)

theorem T.typed_iff (op : Arrow) (ρ : Model) (x a : T) :
    holds op ρ (typed x a) ↔ ∃ v, eval op ρ x = one v ∧ eval op ρ a v := by
  change holds op ρ (andP _ _) ↔ _
  rw [holds_and,holds_single,holds_inc]
  exact ⟨fun ⟨⟨v,e⟩,s⟩ => ⟨v,e,(one_sub ..).mp (e ▸ s)⟩,
    fun ⟨v,e,m⟩ => ⟨⟨v,e⟩,by rw [e,one_sub]; exact m⟩⟩

inductive Call where
  | arr
  | kind
  | partition
  | overlap
  | each
  | distribute
  | result (fn arg output : T)
  | identity
  | context
  | expose
  | restore
  | observe (fuel : Nat) (fn arg : Val) (outcome : Result)
  | cycle (fuel start period : Nat) (fn arg : Val)
  | safety (body : Safety)
  | program (input : T) (body : Plan)
  deriving Repr

namespace Call

def claim (f x : Val) : Result → T
  | .ok y => T.returns (.lit f) (.lit x) (.lit y)
  | .error => T.failsAt (.lit f) (.lit x)

theorem claim_iff (ρ : Model) (f x : Val) (r : Result) :
    T.holds ordinary ρ (claim f x r) ↔ Execution.Ends (.call f x) r := by
  cases r with
  | ok y =>
    exact (T.returns_iff _ (T.eval_lit ..) (T.eval_lit ..) (T.eval_lit ..)).trans
      (Execution.success ..).symm
  | error => exact T.fails_iff _ (T.eval_lit ..) (T.eval_lit ..)

def step (r : Call) (g : Goal) : Option (List Goal) :=
  let ⟨Γ,a,b⟩ := g
  match r with
  | .kind => match a,b with
    | .arr _ _,.arr .bot .bot => some []
    | _,_ => none
  | .arr => match a,b with
    | .arr x y,.arr u v => some [⟨Γ,u,x⟩,⟨Γ,y,v⟩]
    | _,_ => none
  | .partition => match b with
    | .arr (.join x y) z => some [⟨Γ,a,.arr x z⟩,⟨Γ,a,.arr y z⟩]
    | _ => none
  | .overlap => match a with
    | .meet (.arr x y) (.arr u v) => some [⟨Γ,.arr (.meet x u) (.meet y v),b⟩]
    | _ => none
  | .each => match b with
    | .arr x y => some [⟨Γ,a,.funs⟩,⟨extend Γ x,a.up,.arr (.var 0) y.up⟩]
    | _ => none
  | .distribute => match a with
    | .arr x (.join y z) =>
      some [⟨Γ,.truth,x.single⟩,⟨Γ,.join (.arr x y) (.arr x z),b⟩]
    | _ => none
  | .result f x y =>
    if a = T.truth ∧ b = T.typed (f.image x) y then
      some [⟨Γ,.truth,f.single⟩,⟨Γ,.truth,x.single⟩,⟨Γ,f,.total x y⟩]
    else none
  | .expose =>
    if b = Boundary.Visibility.Compiler.compile a then
      some [⟨Γ,a,Boundary.Visibility.input (.neg .nil)⟩] else none
  | .restore => if a = Boundary.Visibility.Compiler.compile b then some [] else none
  | .context => match a,b with
    | .arr y .bot,.arr x .bot => some [⟨Γ,.truth,x.single⟩,⟨Γ,.truth,y.single⟩,
        ⟨Γ,.prod x y,Behavior.simulation⟩]
    | .prod x y,t => if t = Behavior.simulation then
        some [⟨Γ,.truth,x.single⟩,⟨Γ,.truth,y.single⟩,⟨Γ,.arr y .bot,.arr x .bot⟩] else none
    | _,_ => none
  | .identity => match a,b with
    | .lit (.closure (.var 0) _),.arr x y => some [⟨Γ,x,y⟩]
    | _,_ => none
  | .observe n f x r =>
    if a = T.truth ∧ b = claim f x r ∧ Execution.run n (.call f x) = some r then some [] else none
  | .cycle n start period f x =>
    if a = T.truth ∧ b = T.divergesAt (.lit f) (.lit x) ∧
        Execution.checkCycle n start period (.call f x) then some [] else none
  | .safety p => match a,b with
    | .lit (.closure body σ),.arr x y =>
      if body = p.erase then some (p.goals Γ x y σ) else none
    | _,_ => none
  | .program x p => match a with
    | .lit (.closure body σ) =>
      if body = p.erase then
        let (y,gs) := p.infer (extend Γ x) (.var 0 :: σ.map T.lit)
        some (⟨Γ,.pi x y,b⟩ :: gs)
      else none
    | _ => none

theorem sound (r : Call) (g : Goal) (h : Solved ordinary (r.step g)) : g.Valid ordinary := by
  obtain ⟨Γ,a,b⟩ := g
  intro ρ e
  change Satisfies ordinary ρ Γ at e
  change a.den ρ ⊑ b.den ρ
  cases r <;> simp only [step] at h
  case kind =>
    split at h <;> try contradiction
    exact fun f m => ⟨m.1,fun _ e => False.elim e⟩
  case arr =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact ordinary.mono (p _ e) (q _ e)
  case partition =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    intro f m
    exact ⟨(p _ e f m).1,fun x k => Or.elim k ((p _ e f m).2 x) ((q _ e f m).2 x)⟩
  case overlap =>
    split at h <;> try contradiction
    intro f m
    apply (solved_one ..).mp h _ e f
    exact ⟨m.1.1,fun x k => ⟨(m.1.2 x k.1).1,fun y r =>
      ⟨(m.1.2 x k.1).2 y r,(m.2.2 x k.2).2 y r⟩⟩⟩
  case each =>
    split at h <;> try contradiction
    rename_i x y
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    intro f m
    refine ⟨(p _ e f m).1,fun v k => ?_⟩
    have d : ordinary (one v) (y.up.den (push (one v) ρ)) f :=
      q _ (e.extend k) f (by simpa only [T.eval_up] using m)
    rw [T.den,T.eval_up] at d
    exact (ordinary.one_iff ..).mp d |>.2
  case distribute =>
    split at h <;> try contradiction
    rename_i x y z
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨v,l⟩ := (T.holds_single ..).mp (Goal.fact p e)
    intro f m
    apply q _ e f
    change ordinary (T.eval ordinary ρ x) _ f at m
    change ordinary (T.eval ordinary ρ x) _ f ∨ ordinary (T.eval ordinary ρ x) _ f
    rw [l,ordinary.allows] at m
    rw [l,ordinary.allows,ordinary.allows]
    rcases m with ⟨k,d|⟨u,r,w|w⟩⟩
    · exact .inl ⟨k,.inl d⟩
    · exact .inl ⟨k,.inr ⟨u,r,w⟩⟩
    · exact .inr ⟨k,.inr ⟨u,r,w⟩⟩
  case result f x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    obtain ⟨p,q,d⟩ := (solved_three ..).mp h
    obtain ⟨F,u⟩ := (T.holds_single ..).mp (Goal.fact p e)
    obtain ⟨X,v⟩ := (T.holds_single ..).mp (Goal.fact q e)
    have m : (T.pi x y.up).den ρ F := by
      rw [T.pi_constant]
      exact d _ e F (by rw [u]; rfl)
    obtain ⟨w,r,s⟩ := T.application ρ x y.up u v m (by rw [T.den,v]; rfl)
    rw [T.inst_up] at s
    exact (T.one_sub ..).mpr ((T.typed_iff ..).mpr ⟨w,r,s⟩)
  case expose =>
    split at h <;> try contradiction
    rename_i k
    rw [k]
    exact fun v m => (Boundary.Visibility.Compiler.compile_iff ..).mpr
      ⟨(Boundary.Visibility.awake_iff ..).mp ((solved_one ..).mp h _ e _ m),m⟩
  case restore =>
    split at h <;> try contradiction
    rename_i k
    rw [k]
    exact fun _ m => ((Boundary.Visibility.Compiler.compile_iff ..).mp m).2
  case context =>
    split at h <;> try contradiction
    · rename_i y x
      obtain ⟨p,q,m⟩ := (solved_three ..).mp h
      obtain ⟨a,u⟩ := (T.holds_single ..).mp (Goal.fact p e)
      obtain ⟨b,v⟩ := (T.holds_single ..).mp (Goal.fact q e)
      exact (T.holds_inc ..).mp ((Behavior.coinductive_iff u v).mpr
        ((T.holds_inc ..).mpr (m ρ e)))
    · split at h <;> try contradiction
      rename_i k
      obtain ⟨p,q,m⟩ := (solved_three ..).mp h
      obtain ⟨a,u⟩ := (T.holds_single ..).mp (Goal.fact p e)
      obtain ⟨b,v⟩ := (T.holds_single ..).mp (Goal.fact q e)
      rw [k]
      exact (T.holds_inc ..).mp ((Behavior.coinductive_iff u v).mp
        ((T.holds_inc ..).mpr (m ρ e)))
  case identity =>
    split at h <;> try contradiction
    rename_i σ x y
    rintro _ rfl
    refine ⟨trivial,fun v m => ?_⟩
    have r : (Cmd.call (.closure (.var 0) σ) v).Runs v := ⟨2,rfl⟩
    exact ⟨Execution.success_no_error r,fun w k => Cmd.deterministic r k ▸
      (solved_one ..).mp h _ e v m⟩
  case observe n f x r =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,z⟩ := ‹a = _ ∧ b = _ ∧ _›
    exact (T.one_sub ..).mpr ((claim_iff ..).mpr ⟨n,z⟩)
  case cycle =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,z⟩ := ‹a = _ ∧ b = _ ∧ _›
    exact (T.one_sub ..).mpr
      ((T.diverges_iff _ (T.eval_lit ..) (T.eval_lit ..)).mpr (Execution.cycle_sound z))
  case safety p =>
    split at h <;> try contradiction
    rename_i body σ x y
    split at h <;> try contradiction
    subst body
    rintro _ rfl
    exact p.closure h e
  case program x p =>
    split at h <;> try contradiction
    rename_i body σ
    split at h <;> try contradiction
    subst body
    rw [Solved,← Plan.Ready,Plan.ready_cons] at h
    rintro _ rfl
    apply h.1 _ e
    apply T.lambda_intro
    intro v m
    exact p.sound h.2 (e.extend m) (.cons rfl (.literals _ _))

end Call
end ProofSTT.Foundation
