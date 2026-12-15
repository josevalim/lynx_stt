import ProofSTT.Certificates

namespace ProofSTT.Portable
open Ty

/-- Proof annotations are separate from the program being checked. -/
inductive Deriv where
  | var | atom | nil
  | cons (h t : Deriv)
  | lam (body : Deriv)
  | depLam (body : Deriv)
  | inst (domain body arg : Code) (fn value : Deriv) (subtype : Sub)
  | app (domain : Code) (fn arg : Deriv)
  | recList (base step : Deriv)
  | ifHeadNil (yes no : Deriv)
  | poly (body : Deriv)
  | inter (l r : Deriv)
  | sub (src : Code) (p : Deriv) (s : Sub)
  deriving Repr

namespace Deriv

def check : Deriv → List Code → Expr → Code → Bool
  | .var, Γ, .var i, a => decide (Γ[i]? = some a)
  | .atom, _, .atom a, .atom b => decide (a = b)
  | .nil, _, .nil, .nil => true
  | .cons h t, Γ, .cons x y, .cell a b => check h Γ x a && check t Γ y b
  | .lam p, Γ, .lam e, .arr a b => check p (a :: Γ) e b
  | .depLam p, Γ, .lam e, .pi a b =>
    check p (.meet (.param 0) a.up :: Γ.map Code.up) e b
  | .inst a b c p q s, Γ, .app f x, result =>
    c.singleton && check p Γ f (.pi a b) && check q Γ x c &&
      s.check c a && decide (result = b.inst c)
  | .app a p q, Γ, .app f x, b => check p Γ f (.arr a b) && check q Γ x a
  | .recList p q, Γ, .recList z s, .arr (.list a) b =>
    check p Γ z b && check q (b :: a :: .list a :: Γ) s b
  | .ifHeadNil p q, a :: Γ, .ifNil (.var 0) y n, b =>
    check p (.meet a .nil :: Γ) y b && check q (.meet a (.neg .nil) :: Γ) n b
  | .poly p, Γ, e, .all b => check p (Γ.map Code.up) e b
  | .inter p q, Γ, e, .meet a b => check p Γ e a && check q Γ e b
  | .sub a p s, Γ, e, b => check p Γ e a && s.check a b
  | _, _, _, _ => false

def Fits (M : Model) (Γ : List Code) (ρ : Env) :=
  ∀ (i : Nat) (a : Code), Γ[i]? = some a → ∃ v, ρ[i]? = some v ∧ a.den M v

variable {M : Model} {Γ : List Code} {ρ : Env} {e : Expr} {a : Code}
theorem Fits.push {x} (h : Fits M Γ ρ) (hx : a.den M x) : Fits M (a :: Γ) (x :: ρ) := by
  intro i b eq
  cases i with
  | zero =>
    simp at eq
    subst b
    exact ⟨_,rfl,hx⟩
  | succ i => exact h i b eq

theorem Fits.shift (h : Fits M Γ ρ) (A : VTy) :
    Fits (extend A M) (Γ.map Code.up) ρ := by
  intro i b eq
  rw [List.getElem?_map,Option.map_eq_some_iff] at eq
  obtain ⟨a,r,rfl⟩ := eq
  rw [Code.den_up]
  exact h i a r

/-- Reconstruction into the full semantic judgment. The checker's Boolean
computation needs no choice. Reconstruction of binder families uses choice. -/
theorem reconstruct {p : Deriv} (ok : p.check Γ e a = true) (fit : Fits M Γ ρ) :
    Nonempty (Typing ρ e (a.den M)) := by
  induction p generalizing M Γ ρ e a with
  | var =>
    cases e <;> try contradiction
    simp [check] at ok
    obtain ⟨v,r,h⟩ := fit _ _ ok
    exact ⟨(Typing.var r).weaken (fun y eq => (show y = v from eq).symm ▸ h)⟩
  | atom =>
    cases e <;> try contradiction
    cases a <;> simp [check] at ok
    cases ok
    exact ⟨.atom _⟩
  | nil =>
    cases e <;> try contradiction
    cases a <;> try contradiction
    exact ⟨.nil⟩
  | cons _ _ i j =>
    cases e <;> try contradiction
    cases a <;> simp [check] at ok
    exact ⟨.cons (Classical.choice (i ok.1 fit)) (Classical.choice (j ok.2 fit))⟩
  | lam _ i =>
    cases e <;> try contradiction
    cases a <;> try contradiction
    rename_i dom cod
    exact ⟨.lam fun x h => Classical.choice (i ok (fit.push (a := dom) h))⟩
  | depLam _ i =>
    cases e <;> try contradiction
    cases a <;> try contradiction
    rename_i dom cod
    refine ⟨.lam fun x h => Classical.choice (i ok ?_)⟩
    refine (fit.shift (one x)).push ?_
    simp only [Code.den,Code.den_up]
    exact ⟨rfl,h⟩
  | inst dom body arg _ _ _ i j =>
    cases e <;> simp [check] at ok
    obtain ⟨⟨⟨⟨sg,f⟩,x⟩,sub⟩,rfl⟩ := ok
    obtain ⟨v,hv⟩ := Code.singleton_sound M sg
    have d := j x fit
    have h := Sub.sound (M := M) sub
    rw [hv] at d h
    rw [Code.den_inst,hv]
    exact ⟨Typing.specialize (P := fun y => body.den (extend (one y) M))
      (Classical.choice (i f fit)) (Classical.choice d) (h v rfl)⟩
  | app dom _ _ i j =>
    cases e <;> simp [check] at ok
    exact ⟨Typing.applyFn (Classical.choice (i ok.1 fit)) (Classical.choice (j ok.2 fit))⟩
  | recList _ _ i j =>
    cases e <;> try contradiction
    cases a <;> try contradiction
    rename_i dom cod
    cases dom <;> simp [check] at ok
    rename_i elem
    exact ⟨.recList (Classical.choice (i ok.1 fit)) fun x xs r hx ht hr =>
      Classical.choice (j ok.2 (((fit.push (a := .list elem) ht).push (a := elem) hx).push
        (a := cod) hr))⟩
  | ifHeadNil _ _ i j =>
    cases Γ <;> try contradiction
    cases e <;> try contradiction
    rename_i dom Γ t y n
    cases t <;> try contradiction
    rename_i k
    cases k <;> simp [check] at ok
    cases ρ with
    | nil =>
      obtain ⟨_,r,_⟩ := fit 0 dom rfl
      contradiction
    | cons x ρ =>
      have tail : Fits M Γ ρ := fun k b h => fit (k+1) b h
      obtain ⟨v,r,h⟩ := fit 0 dom rfl
      simp at r
      subst v
      refine ⟨.ifNil (Typing.var (i := 0) (v := x) rfl) ?_ ?_⟩
      · rintro u ⟨eq,isNil⟩
        change u = x at eq
        subst eq
        exact Classical.choice (i ok.1 (tail.push (a := .meet dom .nil) ⟨h,isNil⟩))
      · rintro u ⟨eq,nn⟩
        change u = x at eq
        subst eq
        exact Classical.choice (j ok.2 (tail.push (a := .meet dom (.neg .nil)) ⟨h,nn⟩))
  | poly _ i =>
    cases a <;> try contradiction
    rename_i b
    exact ⟨.poly (fun A => b.den (extend A M))
      fun A => Classical.choice (i ok (fit.shift A))⟩
  | inter _ _ i j =>
    cases a <;> simp [check] at ok
    exact ⟨.inter (Classical.choice (i ok.1 fit)) (Classical.choice (j ok.2 fit))⟩
  | sub _ _ _ i =>
    simp [check] at ok
    exact ⟨.sub (Classical.choice (i ok.1 fit)) (Sub.toProof M ok.2)⟩

theorem sound {p : Deriv} (ok : p.check [] e a = true) (M : Model) :
    (Cmd.eval [] e).Has (a.den M) := by
  have fit : Fits M [] [] := by simp [Fits]
  exact (Classical.choice (reconstruct ok fit)).sound
end Deriv
end ProofSTT.Portable
