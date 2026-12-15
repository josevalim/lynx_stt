import ProofSTT.Algebra.Recursion.Termination

/-! A recursive definition is compiled to a type of input/output pairs.
The least solution contains exactly the results produced in finite time,
even for programs that do not terminate on all inputs. -/
namespace ProofSTT.Algebra.Recursion
open T Ty

namespace Plan

def row : Plan → T
  | .pure p => fiber p.compile (.var 0)
  | .pair a b => .prod a.row b.row
  | .map p a => someVal a.row (fiber p.compile (.var 0))
  | .branch t a b => Program.choose (inc (.var 0) t.type) a.row b.row
  | .down ds =>
    let targets := Path.project ds (.var 0)
    .join (someVal targets (fiber (.var 2) (.var 0))) (.meet (inc targets .bot) .nil)
  | .jump p => fiber (.var 1) (fiber p.compile (.var 0))

def body (p : Plan) := Program.tabulate p.row
def graph (p : Plan) := p.body.mu

def step (R : SetV) (x : Val) : Plan → Val → Prop
  | .pure p, y => y = p.run x
  | .pair a b, .cons y z => a.step R x y ∧ b.step R x z
  | .pair _ _, _ => False
  | .map p a, y => ∃ z, a.step R x z ∧ y = p.run z
  | .branch t a b, y => if t.accepts x then a.step R x y else b.step R x y
  | .down ds, y => match Path.get ds x with
    | none => y = .nil
    | some z => R (.cons z y)
  | .jump p, y => R (.cons (p.run x) y)

theorem row_iff (p : Plan) (ρ : Model) (R : SetV) (x y : Val) :
    p.row.den (push (one x) (push R ρ)) y ↔ p.step R x y := by
  induction p generalizing y with
  | pure p =>
    rw [row,Program.apply_eq (v := x) p rfl]
    rfl
  | pair a b i j =>
    rw [row]
    cases y with
    | cons h t => exact and_congr (i h) (j t)
    | _ => exact Iff.rfl
  | map f a i =>
    rw [row,step,den_someVal]
    apply exists_congr
    intro z
    rw [i,Program.apply_eq (v := z) f rfl]; rfl
  | branch t a b i j =>
    rw [row,Program.choose_iff,den_inc,step,i,j]
    change (one x ⊑ t.type.den _ ∧ _ ∨ ¬ one x ⊑ t.type.den _ ∧ _) ↔ _
    rw [one_sub,t.correct]; split <;> simp_all
  | down ds =>
    have proj (v : Val) :
        (Path.project ds (.var 0)).den (push (one x) (push R ρ)) v ↔ Path.get ds x = some v := by
      simp [Path.project_iff,push,one]
    have call (z : Val) :
        (fiber (.var 2) (.var 0)).den (push (one z) (push (one x) (push R ρ))) y ↔ R (.cons z y) :=
      den_fiber _ _ _ _ (x := z) rfl
    simp only [row,step,den_join,den_someVal,proj,call,den_meet,den_inc,den_bot,Ty.sub,empty]
    cases Path.get ds x <;> simp <;> rfl
  | jump f =>
    rw [row,den_fiber _ _ _ _ (Program.apply_eq (v := x) f rfl)]
    rfl

theorem layer (p : Plan) (ρ : Model) (R : SetV) (v : Val) :
    p.body.den (push R ρ) v ↔ ∃ x y, v = .cons x y ∧ p.step R x y := by
  simp only [body,Program.den_tabulate,row_iff]

variable {f : Val → Option Val} {R : SetV} {x y : Val}

theorem step_of_eval (p : Plan) (h : ∀ x y, f x = some y → R (.cons x y))
    (e : p.eval f x = some y) : p.step R x y := by
  induction p generalizing y with
  | pure p => exact (Option.some.inj e).symm
  | pair _ _ i j =>
    simp [eval,Option.bind_eq_some_iff] at e
    obtain ⟨v,u,w,k,rfl⟩ := e
    exact ⟨i u,j k⟩
  | map _ _ i =>
    simp [eval,Option.bind_eq_some_iff] at e
    obtain ⟨v,u,rfl⟩ := e
    exact ⟨_,i u,rfl⟩
  | branch t _ _ i j =>
    simp only [eval] at e
    rw [step]
    split <;> simp_all
  | down ds =>
    rw [eval] at e
    rw [step]
    cases eq : Path.get ds x <;> rw [eq] at e
    · exact (Option.some.inj e).symm
    · exact h _ _ e
  | jump p => exact h _ _ e

theorem eval_of_step (p a : Plan) (h : ∀ x y, R (.cons x y) → a.Runs x y)
    (e : p.step R x y) : ∃ n, p.eval (a.run n) x = some y := by
  induction p generalizing y with
  | pure p => exact ⟨0,congrArg some (Eq.symm e)⟩
  | pair p q i j =>
    cases y <;> try contradiction
    obtain ⟨n,k⟩ := i e.1
    obtain ⟨m,l⟩ := j e.2
    have u := p.eval_mono (g := a.run (max n m)) (fun _ _ => run_mono (Nat.le_max_left n m)) k
    have v := q.eval_mono (g := a.run (max n m)) (fun _ _ => run_mono (Nat.le_max_right n m)) l
    exact ⟨max n m,by simp [eval,u,v]⟩
  | map _ _ i =>
    obtain ⟨z,k,rfl⟩ := e
    obtain ⟨n,l⟩ := i k
    exact ⟨n,by simp [eval,l]⟩
  | branch t _ _ i j =>
    rw [step] at e
    simp only [eval]
    split at e
    · simpa only [ite_eq_left (by assumption : t.accepts x = true)] using i e
    · simpa only [ite_eq_right (by assumption : ¬ t.accepts x = true)] using j e
  | down ds =>
    rw [step] at e
    simp only [eval]
    cases eq : Path.get ds x <;> rw [eq] at e
    · exact ⟨0,congrArg some (Eq.symm e)⟩
    · exact h _ _ e
  | jump f => exact h _ _ e

def outputs (p : Plan) : SetV
  | .cons x y => p.Runs x y
  | _ => False

theorem correct (p : Plan) (ρ : Model) : p.graph.den ρ = p.outputs := by
  apply Ty.ext
  · intro v m
    apply (den_mu ..).mp m p.outputs
    intro z k
    obtain ⟨x,y,rfl,e⟩ := (layer ..).mp k
    obtain ⟨n,u⟩ := eval_of_step p p (fun _ _ => id) e
    exact ⟨n+1,u⟩
  · intro v h
    cases v <;> try contradiction
    rename_i x y
    obtain ⟨n,e⟩ := h
    rw [graph,den_mu]
    intro R c
    induction n generalizing x y with
    | zero => contradiction
    | succ n ih =>
      exact c _ ((layer ..).mpr ⟨x,y,rfl,p.step_of_eval (f := p.run n) ih e⟩)

theorem computes (p : Plan) (ρ : Model) (x y : Val) :
    p.graph.den ρ (.cons x y) ↔ p.Runs x y := by rw [correct]; rfl

theorem unique (p : Plan) (ρ : Model) (x : Val) :
    p.domain.den ρ x ↔ ∃ y, p.Runs x y ∧ ∀ z, p.graph.den ρ (.cons x z) ↔ z = y := by
  rw [domain_iff]
  constructor
  · rintro ⟨y,h⟩
    refine ⟨y,h,fun z => ?_⟩
    rw [computes]
    exact ⟨fun e => deterministic e h, by rintro rfl; exact h⟩
  · exact fun ⟨_,h,_⟩ => ⟨_,h⟩

end Plan
end ProofSTT.Algebra.Recursion
