import ProofSTT.Foundation.FixedProof

/-! Introduction, elimination and conversion scripts for product families
and callable sections. The empty-domain cases keep the callable test. -/
namespace ProofSTT.Foundation.D
open T

variable {Γ : Context} {a b c d f x y : T}

def total (u : D Γ c a) (v : D Γ b d) : D Γ (.total a b) (.total c d) :=
  (u.arr v).left.both (neg (unionMono u (refl _))).right

def returns (fuel : Nat) (f x y : Val)
    (h : Execution.run fuel (.call f x) = some (.ok y) := by decide) :
    D Γ truth (.returns (.lit f) (.lit x) (.lit y)) :=
  close (.call (.observe fuel f x (.ok y))) (by simp [Rule.step,Call.step,Call.claim,h])

def fails (fuel : Nat) (f x : Val)
    (h : Execution.run fuel (.call f x) = some .error := by decide) :
    D Γ truth (.failsAt (.lit f) (.lit x)) :=
  close (.call (.observe fuel f x .error)) (by simp [Rule.step,Call.step,Call.claim,h])

def cycle (fuel start period : Nat) (f x : Val)
    (h : Execution.checkCycle fuel start period (.call f x) := by decide) :
    D Γ truth (.divergesAt (.lit f) (.lit x)) :=
  close (.call (.cycle fuel start period f x)) (by simp [Rule.step,Call.step,h])

def identity (σ : Env) (u : D Γ a b) : D Γ (.lam (.var 0) σ) (.arr a b) :=
  one (.call .identity) u rfl

def each (u : D Γ f funs) (v : D (extend Γ a) f.up (.arr (.var 0) b.up)) :
    D Γ f (.arr a b) := two (.call .each) u v rfl

def distribute (s : D Γ truth (single x)) (b c : T) :
    D Γ (.arr x (.join b c)) (.join (.arr x b) (.arr x c)) :=
  two (.call .distribute) s (refl _) rfl

def sigmaIntro (b : T) (s : D Γ truth (single x)) (m : D Γ x a)
    (v : D Γ y (b.inst x)) : D Γ (.prod x y) (.sigma a b) :=
  unionR (.prod (.var 0) b) s m ((refl _).prod v)

def sigmaElim (u : D (extend Γ a) (.prod (.var 0) b) c.up) : D Γ (.sigma a b) c :=
  unionL u

def sigmaMono (u : D Γ a c) (v : D (extend Γ a) b d) : D Γ (.sigma a b) (.sigma c d) :=
  unionMono u ((refl _).prod v)

def piIntro (u : D Γ f funs) (v : D (extend Γ a) f.up (.total (.var 0) b)) :
    D Γ f (.pi a b) := u.both (interR v)

def piElim (u : D Γ f (.pi a b)) (s : D Γ truth (single x)) (m : D Γ x a) :
    D Γ f (.total x (b.inst x)) :=
  u.projectR.trans (interL (.total (.var 0) b) s m (refl _))

def piMono (u : D Γ a c) (v : D (extend Γ a) d b) :
    D Γ (.pi c d) (.pi a b) := by
  apply trans (b := .pi a d)
  · apply cut u
    apply piIntro (left (refl _))
    let g : D (extend ((a,c)::Γ) a) (.pi c.up d.under)
        (.total (.var 0) (d.under.inst (.var 0))) :=
      piElim (refl _) (fresh _ _) ((bound _ _).trans (hyp 2))
    rw [T.here] at g
    exact g
  · apply piIntro (left (refl _))
    let g : D (extend Γ a) (.pi a.up d.under) (.total (.var 0) (d.under.inst (.var 0))) :=
      piElim (refl _) (fresh _ _) (bound _ _)
    rw [T.here] at g
    exact g.trans (total (refl _) v)

def piTotal (a b : T) : D Γ (.pi a b.up) (.total a b) := by
  let k : D (extend Γ a) (.pi a.up b.up.under) (.total (.var 0) (b.up.under.inst (.var 0))) :=
    piElim (refl _) (fresh _ _) (bound _ _)
  rw [T.here] at k
  apply both (each (left (refl _)) k.projectL)
  apply disjoint
  apply unionL
  exact (unionR (.arr (.var 0) .bot) (fresh _ _) (refl _) (refl _)).trans k.projectR.disjoint

def totalPi (a b : T) : D Γ (.total a b) (.pi a b.up) :=
  piIntro (left (close (.call .kind) rfl)) (total (bound _ _) (refl _))

def result (sf : D Γ truth (single f)) (sx : D Γ truth (single x))
    (h : D Γ f (.total x b)) : D Γ truth (.typed (f.image x) b) :=
  three (.call (.result f x b)) sf sx h (by simp [Rule.step,Call.step])

def application (u : D Γ truth (.typed f (.pi a b))) (v : D Γ truth (.typed x a)) :
    D Γ truth (.typed (f.image x) (b.inst x)) :=
  result u.projectL v.projectL (piElim (read u.projectR) v.projectL (read v.projectR))

end ProofSTT.Foundation.D
