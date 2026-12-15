import ProofSTT.Algebra.Dependent.Terms

/-!
A forward simulation in every compatible interpretation of the machine.
The proof of a singleton result therefore certifies termination, even for
a lambda that captures arbitrary arguments supplied by the caller.
-/
namespace ProofSTT.Algebra.Dependent
open Ty T

abbrev Runner := Nat → Cmd → Option Val
def Produces (run : Runner) (σ : Env) (e : Expr) (x : Val) :=
  ∃ n, run n (.eval σ e) = some x

variable {run : Runner} {R : Behavior} (M : Realizes R run)
  {σ : Env} {x y f z : Val} {a b : Expr} {ts : List T} {ρ : Model}

include M

theorem cons_step (p : Produces run σ a x) (q : Produces run σ b y) :
    Produces run σ (.cons a b) (.cons x y) := by
  obtain ⟨n,h⟩ := p
  obtain ⟨m,k⟩ := q
  exact ⟨max n m + 1,M.layer (by
    simp [Cmd.layer,M.mono (Nat.le_max_left n m) h,M.mono (Nat.le_max_right n m) k])⟩

theorem app_step (p : Produces run σ a f) (q : Produces run σ b x) (r : R.returns f x y) :
    Produces run σ (.app a b) y := by
  obtain ⟨n,h⟩ := p
  obtain ⟨m,k⟩ := q
  obtain ⟨l,w⟩ := M.calls.mp r
  let d := max (max n m) l
  exact ⟨d + 1,M.layer (by
    simp [Cmd.layer,M.mono (show n ≤ d by omega) h,M.mono (show m ≤ d by omega) k,
      M.mono (show l ≤ d by omega) w])⟩

theorem projector (n : Nat) :
    Produces run σ (.recList .nil (.var n)) (.recList .nil (.var n) σ) := by
  have v : run 1 (.eval σ .nil) = some .nil := M.layer rfl
  exact ⟨2,M.layer (by simp [Cmd.layer,v])⟩

theorem first_step (h : Produces run σ a (pack x y)) : Produces run σ (project true a) x :=
  app_step M (projector M 1) h (R.includes ⟨4,rfl⟩)

theorem second_step (h : Produces run σ a (pack x y)) : Produces run σ (project false a) y :=
  app_step M (projector M 1)
    (app_step M (projector M 2) h (y := .cons y .nil) (R.includes ⟨4,rfl⟩)) (R.includes ⟨3,rfl⟩)

theorem execute (h : Names R ρ ts σ) {t : Term} (p : (t.out ts).interp R ρ x) :
    Produces run σ t.erase x := by
  induction t generalizing x with
  | var i => exact ⟨1,M.layer ((h.get i x).mp p)⟩
  | nil | atom => cases p; exact ⟨1,M.layer rfl⟩
  | pair a b i j =>
    obtain ⟨u,v,rfl,k,l⟩ := (tuple_iff ..).mp p
    exact cons_step M (i k) (cons_step M (j l) ⟨1,M.layer rfl⟩)
  | fst a i =>
    obtain ⟨v,m⟩ := (fst_iff ..).mp p
    exact first_step M (i m)
  | snd a i =>
    obtain ⟨v,m⟩ := (snd_iff ..).mp p
    exact second_step M (i m)
  | lam b =>
    rw [Term.out,h.close] at p
    cases p; exact ⟨1,M.layer rfl⟩
  | app a b i j =>
    obtain ⟨f,v,k,l,r⟩ := (interp_call ..).mp p
    exact app_step M (i k) (j l) r

omit M in
theorem runs {t : Term} (h : Names runtime ρ ts σ) (p : (t.out ts).den ρ x) :
    (Cmd.eval σ t.erase).Runs x :=
  execute (⟨(fun u => Cmd.mono u),id,Iff.rfl⟩ : Realizes runtime Cmd.run) h p

end ProofSTT.Algebra.Dependent
