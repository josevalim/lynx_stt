import ProofSTT.Foundation.Compile
import ProofSTT.Foundation.Visibility.Compiler.Exact

/-! Eliminating indexed unions from a totality test requires a proof of
the domain case. Each such proof yields an ordinary derivation of type
equality, so the resulting term may be used in either direction. -/
namespace ProofSTT.Foundation
open T Boundary.Visibility

def Boundary.Visibility.Compiler.Case.subject : Compiler.Case → T → T × T
  | .empty, a => (a, .bot)
  | .nil, a => (truth,eqv a .nil)
  | .wide, a => (truth,squash (diff a .nil))

namespace D
variable {Γ : Context} {a b x : T}

def expose (p : D Γ a (input (.neg .nil))) : D Γ a (Compiler.compile a) :=
  one (.call .expose) p (by simp [Rule.step,Call.step])

def restore (t : T) : D Γ (Compiler.compile t) t :=
  close (.call .restore) (by simp [Rule.step,Call.step])

def activeArrow (s : D Γ truth (single x)) (h : D Γ x (diff a .nil)) :
    D Γ (.total a b) (input (.neg .nil)) := by
  have q : D Γ (.arr (.neg .nil) .bot) (.iUnion a (.arr (.var 0) .bot)) :=
    unionR _ s h.projectL (arr h.projectR (refl _))
  exact (left (kind a b)).both (right (neg q))

def wideArrow (h : D Γ truth (squash (diff a .nil))) :
    D Γ (.total a b) (input (.neg .nil)) := by
  apply cut h
  apply split (diff a .nil) .bot
  · exact empty (literal .nil)
      ((hyp 1 (a := truth) (b := squash (diff a .nil))).trans (squashEmpty (hyp 0)))
  · exact activeArrow (a := a.up) (b := b.up) (fresh _ _) (bound _ _).projectL

def totalEmpty (h : D Γ a .bot) : D Γ funs (.total a b) :=
  (arr h (absurd _)).both (disjoint ((unionEmpty _ h).trans (absurd _)))

def totalNil (b : T) : D Γ (.total .nil b) (atNil b) :=
  (left (refl _)).both (right (neg (unionR _ (literal .nil) (refl _) (refl _))))

def ofAtNil (b : T) : D Γ (atNil b) (.total .nil b) :=
  (left (refl _)).both (right (neg (unionL
    (arr (unique (literal .nil) (fresh _ _) (bound _ _)) (refl _)))))

def totalCase (d : Compiler.Case) (a : T)
    (p : D Γ (d.subject a).1 (d.subject a).2) :
    D Γ truth (eqv (totality a) (d.run a)) := by
  cases d with
  | empty => exact reflectEq (left (kind _ _)) (totalEmpty p)
  | nil =>
    change D Γ truth (eqv a .nil) at p
    exact reflectEq ((total p.projectR.read (refl _)).trans (totalNil _))
      ((ofAtNil _).trans (total p.readEq (refl _)))
  | wide => exact reflectEq (expose (wideArrow p)) (restore _)

end D
end ProofSTT.Foundation
