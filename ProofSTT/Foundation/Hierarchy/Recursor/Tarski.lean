import ProofSTT.Foundation.Hierarchy.Recursor.Specification
import ProofSTT.Foundation.Hierarchy.Tarski.Compiler

/-!
The dependent recursor as a derived rule of the language of codes.
The user supplies a base term and a step under two declarations.
No constructor of E, Has, Term or Rule is needed.
-/
namespace ProofSTT.Foundation.Hierarchy.Tarski
open Term

namespace E
def nat := core Higher.numbers
def succ (n : E) := prod unit n
def after (b : E) := (b.rename (T.liftRen Nat.succ)).inst (succ (.var 0))
def recur (j : Nat) (z s : E) := core (Recursor.function j z.compile s.compile)
def applyStep (s x y : E) := s.bind (push y (push x E.var))

@[simp] theorem compile_nat : nat.compile = Higher.numbers := compile_core _
@[simp] theorem compile_succ (n : E) : n.succ.compile = Higher.Peano.successor n.compile := rfl
@[simp] theorem compile_after (b : E) : b.after.compile = Recursor.after b.compile := by
  rw [after,compile_inst,compile_rename]; rfl
@[simp] theorem compile_recur (j z s) :
    (recur j z s).compile = Recursor.function j z.compile s.compile := compile_core _
@[simp] theorem compile_step (s x y : E) :
    (applyStep s x y).compile = Recursor.applyStep s.compile x.compile y.compile := by
  rw [applyStep,compile_bind,Recursor.apply_eq]
  congr 1
  funext n; rcases n with _|_|n <;> rfl

end E

namespace Has
open Recursor

abbrev Step (Γ : Telescope) (j : Nat) (b s : E) :=
  Has ((Γ.snoc 0 .nat).snoc j b) j s b.after.up

variable {Γ : Telescope} {j : Nat} {s z x b : E}

def atZero (w : Γ.Ok) : Has Γ 0 .unit .nat := by
  apply ofEvidence
  unfold Evidence; rw [E.compile_nat]
  exact Higher.Peano.zero w

def successor (d : Has Γ 0 x .nat) : Has Γ 0 x.succ .nat := by
  apply ofEvidence
  have v := d.compile
  unfold Evidence at v ⊢
  rw [E.compile_nat] at v ⊢
  exact Higher.Peano.succ v

def natStep (d : Step Γ j b s) : Recursor.Step Γ.scope Γ.facts j b.compile s.compile := by
  have v := d.compile
  simp only [Evidence,Telescope.facts,Telescope.scope,E.compile_nat,E.compile_up,E.compile_after] at v
  exact v

def baseAt (u : Has Γ j z (b.inst .unit)) :
    Proof Γ.scope Γ.facts (typed j z.compile (b.compile.inst truth)) := by
  have v := u.compile
  unfold Evidence at v
  rw [E.compile_inst] at v
  exact v

def natRec (u : Has Γ j z (b.inst .unit)) (d : Step Γ j b s) :
    Has Γ (rank j+1) (.recur j z s) (.pi 0 j .nat b) := by
  apply ofEvidence
  unfold Evidence
  rw [E.compile_recur,E.compile,E.compile_nat]
  exact build (baseAt u) (natStep d)

def natZero (u : Has Γ j z (b.inst .unit)) (d : Step Γ j b s) :
    Proves Γ (.eq j (.app 0 j (.recur j z s) .unit) z) := by
  apply ofStatement
  rw [E.compile,E.compile,E.compile_recur]
  exact betaZero u.compile.ctx u.compile.point (natStep d).point

def natSucc (u : Has Γ j z (b.inst .unit)) (d : Step Γ j b s) (n : Has Γ 0 x .nat) :
    Proves Γ (.eq j (.app 0 j (.recur j z s) x.succ)
      (.applyStep s x (.app 0 j (.recur j z s) x))) := by
  apply ofStatement
  have k := n.compile
  unfold Evidence at k
  rw [E.compile_nat] at k
  rw [E.compile,E.compile,E.compile_step,E.compile,E.compile_recur,E.compile_succ]
  exact betaSucc (baseAt u) (natStep d) k

end Has
end ProofSTT.Foundation.Hierarchy.Tarski
