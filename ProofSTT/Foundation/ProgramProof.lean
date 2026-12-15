import ProofSTT.Foundation.DependentProof

/-! Composition of an arbitrary list of certified subgoals emitted by
the annotation checker. -/
namespace ProofSTT.Foundation

inductive Steps : List Goal → Type where
  | nil : Steps []
  | cons {Γ a b gs} (first : D Γ a b) (more : Steps gs) : Steps (⟨Γ,a,b⟩::gs)

def Steps.code {gs : List Goal} : Steps gs → List Rule
  | .nil => []
  | .cons x xs => x.code ++ xs.code

theorem Steps.replay {gs : List Goal} (s : Steps gs) (tail : List Rule) (rest : List Goal) :
    Foundation.replay (s.code ++ tail) (gs ++ rest) = Foundation.replay tail rest := by
  induction s with
  | nil => rfl
  | cons u _ i =>
    rw [code,List.append_assoc,List.cons_append,u.proves,i]

def D.safety {Γ : Context} {a b : T} (p : Safety) (σ : Env)
    (gs : Steps (p.goals Γ a b σ)) : D Γ (.lam p.erase σ) (.arr a b) :=
  ⟨.call (.safety p) :: gs.code,by
    intro rs rest
    simp only [List.cons_append,replay,Rule.step,Call.step,T.lam,↓reduceIte]
    exact gs.replay rs rest⟩

def D.program {Γ : Context} {b : T} (a : T) (p : Plan) (σ : Env)
    (u : D Γ (.pi a (p.infer (extend Γ a) (.var 0 :: σ.map T.lit)).1) b)
    (goals : Steps (p.infer (extend Γ a) (.var 0 :: σ.map T.lit)).2) :
    D Γ (.lam p.erase σ) b :=
  ⟨.call (.program a p) :: u.code ++ goals.code,by
    intro rs gs
    simp only [List.cons_append,List.append_assoc,replay,Rule.step,Call.step,T.lam,
      ↓reduceIte,List.cons_append]
    rw [u.proves,goals.replay]⟩

namespace D
variable {Γ : Context} {a b : T}

def idPi (a : T) (σ : Env := []) : D Γ (.lam (.var 0) σ) (.pi a (.var 0)) :=
  program a (.var 0) σ (refl _) .nil

def idTotal (d : D Γ a b) (σ : Env := []) : D Γ (.lam (.var 0) σ) (.total a b) :=
  ((idPi a σ).trans (piMono (refl _) (bound _ _))).trans
    ((piTotal a a).trans (total (refl _) d))

end D
end ProofSTT.Foundation
