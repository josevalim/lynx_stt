import ProofSTT.Algebra.Dependent.Soundness

/-! Programs, dependent specifications and proof terms. Every example
below has a portable certificate, including the open judgments. -/
namespace ProofSTT.Algebra.Dependent.Examples
open T

/-- For every A, send x : A to (x, refl) : Σ y : A, y = x. -/
def witness : Typing .root (.lam (.pair (.var 0) .nil))
    (.all (pi (.var 0) (sum (.var 1) (ident (.var 0) (.var 1))))) :=
  .generalize (.lam (.pair (.var 0 rfl) (.refl (.var 0))))

theorem witness_runs (x : Val) :
    (Cmd.call (.closure (.cons (.var 0) (.cons .nil .nil)) []) x).Runs (pack x .nil) := by
  let ρ : Model := fun _ => Ty.empty
  have h := (witness.terminates (.root ρ)).result (v := .closure _ []) ⟨1,rfl⟩
  have p := (den_pi ..).mp (h Ty.any) x trivial
  obtain ⟨v,r,u⟩ := p
  obtain ⟨y,z,rfl,_,e⟩ := (sum_iff ..).mp u
  obtain ⟨rfl,k⟩ := (ident_iff ..).mp e
  have eq : Ty.one y = Ty.one x := k
  have m : Ty.one x y := by rw [← eq]; rfl
  cases m
  exact r

theorem up_sum (a b : T) : (sum a b).up = sum a.up b.under := by
  have shift : a.up.rename (liftRen Nat.succ) = a.up.up := by
    rw [up,rename_comp,rename_comp]
    rfl
  change (sum a b).rename Nat.succ = _
  simp only [sum,sigma,someVal,ex,bounded,single,inc,rename,shift]
  rfl

theorem up_pi (a b : T) : (pi a b).up = pi a.up b.under := by
  rw [pi,up,rename_every]; rfl

/-- The second projection at an arbitrary type family. -/
def projection (a b : T) : Typing .root (.lam (.snd (.var 0)))
    (pi (sum a b) (b.under.inst (Dependent.fst (.var 0)))) := by
  apply Typing.lam
  exact Typing.snd (a := a.up) (b := b.under) (.var 0 (v := .var 0) (by
    simp [Scope.entries,up_sum]))

/-- An arbitrary relation parameter represents the family. -/
def family := T.fiber (.var 1) (.var 0)
def projectFamily := projection T.top family

/-- Higher-order dependent application. Both A and the family may be open.
The inner lambda captures the supplied function, not its type. -/
def apply (a b : T) : Typing .root (.lam (.lam (.app (.var 1) (.var 0))))
    (pi (pi a b) (pi a.up b.under)) := by
  apply Typing.lam
  apply Typing.lam
  let s := (Scope.root.value (pi a b)).value a.up
  have f : Typing s (.var 1) (pi a.up.up b.under.under) :=
    .var 1 (v := .var 1) (by
      change some (T.var 1,(pi a b).up.up) = _
      rw [up_pi,up_pi])
  have x : Typing s (.var 0) a.up.up := .var 0 rfl
  have t := Typing.app f x
  change Typing s _ (b.under.under.inst (.var 0)) at t
  rwa [T.here] at t

def applyFamily := apply T.top family

/-- The output of a beta step refers to a captured variable. -/
def captured := Scope.root.value T.top
def beta : Typing captured .nil
    (ident (captured.name (.app (.lam (.var 1)) (.atom "argument"))) (.var 0)) :=
  .beta (a := .atom "argument") (b := T.top) (.var 1 rfl) (.atom "argument")

/-- A motive that uses both the right endpoint and the equality term.
The two free set parameters become outer universal quantifiers. -/
def equality := Scope.root.value (ident (.var 0) (.var 1))
def motive := ident (.prod (.var 1) (.var 0)) (.prod (.var 3) .nil)

def based : Typing equality .nil
    (ident (.prod (.var 2) (.var 0)) (.prod (.var 1) .nil)) :=
  .J (p := .var 0) (a := .var 1) (b := .var 2) motive (.var 0 rfl)
    (.refl (.prod (.var 1) .nil))

def pairSpace := sum T.top (.var 0)
def rebuilt : Term := .lam (.lam (.pair (.var 1) (.var 0)))
def rebuild : Typing (Scope.root.value pairSpace) rebuilt
    (pi T.top (pi (.var 0) (packed (.var 0)))) := by
  apply Typing.lam
  apply Typing.lam
  exact Typing.precise (a := sum T.top (.var 0)) (.pair (.var 1 rfl) (.var 0 rfl))

/-- Dependent elimination with motive p ↦ {p}. The result is a
computational reconstruction of the input, with singleton postcondition. -/
def eliminate : Typing .root
    (.lam (.app (.app rebuilt (.fst (.var 0))) (.snd (.var 0))))
    (pi pairSpace (.var 0)) :=
  .lam (.elim (a := T.top) (b := .var 0) (.var 0) (.var 0 rfl) rebuild)

def projBeta : Typing .root .nil
    (ident (Scope.root.name (.snd (.pair .nil (.atom "payload")))) (.atom "payload")) :=
  .sndBeta .nil (.atom "payload")

end ProofSTT.Algebra.Dependent.Examples
