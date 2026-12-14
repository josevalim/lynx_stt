import ProofSTT.Typing

/-! Worked programs. No evaluation budget occurs in their specifications. -/
namespace ProofSTT.Programs
open Ty Cmd Typing

def identity : Expr := .lam (.var 0)
def identityTyping (A : VTy) : Typing [] identity (dep A one) :=
  .lam fun _ _ => .var rfl

def tag : Expr := .lam (.ifNil (.var 0) (.atom "empty") (.atom "other"))

def tagTyping : Typing [] tag
    (((one .nil) ⇛ one (.atom "empty")) ⋒ ((∼ₜ one .nil) ⇛ one (.atom "other"))) :=
  .inter
    (.lam fun x h =>
      .ifNil (.var (v := x) (i := 0) rfl) (fun _ _ => .atom "empty")
        (fun _ a => False.elim (a.2 (Eq.trans a.1 h))))
    (.lam fun x h =>
      .ifNil (.var (v := x) (i := 0) rfl)
        (fun _ a => False.elim (h (Eq.trans (Eq.symm a.1) a.2))) (fun _ _ => .atom "other"))

/-- The outer lambda captures f. Step variables are result, head, tail, f. -/
def map : Expr := .lam (.recList .nil (.cons (.app (.var 3) (.var 1)) (.var 0)))

/-- The output is the pointwise lifting of an arbitrary dependent postcondition.
No restriction to homogeneous lists or to a finite set of input values. -/
def mapped (B : Val → VTy) : Val → VTy
  | .nil => one .nil
  | .cons x xs => cell (B x) (fun _ => mapped B xs)
  | _ => Ty.empty

def mapTyping (A : VTy) (B : Val → VTy) :
    Typing [] map (dep A B ⇛ dep (lists A) (mapped B)) := by
  refine .lam fun f hf => .recList .nil ?_
  intro x xs r hx _ hr
  have fn : Typing [r,x,xs,f] (.var 3) (dep A B) :=
    (Typing.var (v := f) rfl).weaken (fun y e => (show y = f from e).symm ▸ hf)
  have tail : Typing [r,x,xs,f] (.var 0) (mapped B xs) :=
    (Typing.var (v := r) rfl).weaken (fun y e => (show y = r from e).symm ▸ hr)
  exact .cons (fn.specialize (.var rfl) hx) tail

theorem mapped_length {A C : VTy} {B : Val → VTy} (h : ∀ x, A x → B x ⊑ C)
    (n : Nat) (xs : Val) (input : lists.vec A n xs) :
    mapped B xs ⊑ lists.vec C n := by
  induction n generalizing xs with
  | zero =>
    have e : xs = .nil := input
    rw [e]
    exact Ty.refl _
  | succ n ih =>
    cases xs <;> try contradiction
    intro ys m
    cases ys <;> try contradiction
    exact ⟨h _ input.1 _ m.1, ih _ input.2 _ m.2⟩

theorem mapped_id (A : VTy) : lists A ⊑ fun xs => mapped one xs ⊑ one xs := by
  refine lists.induction (Ty.refl _) ?_
  intro x xs _ _ ih y m
  cases y <;> try contradiction
  exact congr (congrArg Val.cons m.1) (ih _ m.2)

/-- A program equality on all well-typed inputs, including lists of functions. -/
def mapIdTyping (A : VTy) :
    Typing [] (.app map identity) (dep (lists A) one) :=
  ((mapTyping A one).applyFn (identityTyping A)).weaken
    (dep_sub (Ty.refl _) (mapped_id A))

theorem mapId (A : VTy) :
    ∃ f, (eval [] (.app map identity)).Runs f ∧
      ∀ xs, lists A xs → (call f xs).Runs xs := by
  obtain ⟨f,r,_,h⟩ := (mapIdTyping A).sound
  refine ⟨f,r,fun xs a => ?_⟩
  obtain ⟨y,k,e⟩ := h xs a
  exact (show y = xs from e) ▸ k

def delta : Expr := .lam (.app (.var 0) (.var 0))
def omegaTerm := Expr.app delta delta

theorem omega_no_result (n : Nat) : run n (eval [] omegaTerm) = none := by
  let f := Val.closure (.app (.var 0) (.var 0)) []
  have loop (m : Nat) : run m (call f f) = none := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 | 1 | 2 => rfl
      | k+3 => exact ih (k+1) (by omega)
  match n with
  | 0 | 1 => rfl
  | k+2 => exact loop (k+1)

theorem omega_untypable (A : VTy) : ¬ Nonempty (Typing [] omegaTerm A) := by
  rintro ⟨d⟩
  obtain ⟨v,⟨n,h⟩,_⟩ := d.sound
  rw [omega_no_result] at h
  contradiction

end ProofSTT.Programs
