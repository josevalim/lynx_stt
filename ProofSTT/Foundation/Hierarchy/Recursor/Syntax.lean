import ProofSTT.Foundation.Hierarchy.Recursor.Rows

/-!
The base and step expressions are finite syntax. The step has two
local variables, its previous result at index 0 and its natural
number at index 1. There is no recursive variable in either argument.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano

def liftTwo (s : Term) := s.rename (T.liftRen (T.liftRen Nat.succ))
def specializeAt (s x : Term) := s.bind (liftSub (push x Term.var))
def applyStep (s x y : Term) := (specializeAt s x).inst y

def nextRows (j : Nat) (g x s : Term) :=
  Term.iUnion j (out j g x) (emit j (successor x.up) s)
def advance (j : Nat) (g s : Term) :=
  Term.iUnion 0 numbers (nextRows j g.up (.var 0) s)
def stage (j : Nat) (g z s : Term) := Term.join (emit j truth z) (advance j g s)
def layer (j : Nat) (z s : Term) := stage j (.var 0) z.up (liftTwo s)
def graph (j : Nat) (z s : Term) := mu (rank j) (layer j z s)
def compute (j : Nat) (z s x : Term) := out j (graph j z s) x
def function (j : Nat) (z s : Term) :=
  Mixed.lam (left j) (right j) numbers (compute j z.up (liftTwo s) (.var 0))

variable {Γ : Scope} {i j k : Nat} {s z x y g : Term}

theorem valid_liftTwo (h : s.valid (j::i::Γ) k) (l) :
    (liftTwo s).valid (j::i::l::Γ) k := by
  apply valid_rename h
  rintro (_|_|n) _ e <;> exact e

theorem valid_specialize (h : s.valid (j::i::Γ) k) (v : x.valid Γ i) :
    (specializeAt s x).valid (j::Γ) k := by
  apply valid_bind h
  rintro (_|n) _ e
  · simp [valid,liftSub,push,← e]
  · cases n with
    | zero =>
      simp at e
      subst_vars
      exact valid_up v _
    | succ n => exact (by simp [liftSub,push,up,rename,valid] at *; assumption)

theorem valid_apply (h : s.valid (j::i::Γ) k) (v : x.valid Γ i) (w : y.valid Γ j) :
    (applyStep s x y).valid Γ k := valid_inst (valid_specialize h v) w

theorem valid_next (v : g.valid Γ (rank j)) (t : x.valid Γ 0) (h : s.valid (j::Γ) j) :
    (nextRows j g x s).valid Γ (rank j) :=
  valid_union (valid_out v t) (valid_emit (valid_prod (a := truth) rfl (valid_up t _)) h)

theorem valid_advance (v : g.valid Γ (rank j)) (h : s.valid (j::0::Γ) j) :
    (advance j g s).valid Γ (rank j) :=
  valid_union (numbersValid Γ) (valid_next (valid_up v 0) (valid_here ..) h)

theorem valid_stage (v : g.valid Γ (rank j)) (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    (stage j g z s).valid Γ (rank j) :=
  valid_join (valid_emit (x := truth) rfl u) (valid_advance v h)

theorem valid_layer (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    (layer j z s).valid (rank j::Γ) (rank j) :=
  valid_stage (valid_here ..) (valid_up u _) (valid_liftTwo h _)

theorem valid_graph (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    (graph j z s).valid Γ (rank j) := valid_mu (valid_layer u h)

theorem valid_compute (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) (v : x.valid Γ 0) :
    (compute j z s x).valid Γ j := valid_out (valid_graph u h) v

theorem valid_function (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    (function j z s).valid Γ (rank j+1) :=
  Mixed.valid_lam _ _ (numbersValid Γ)
    (valid_compute (valid_up u _) (valid_liftTwo h _) (valid_here ..))

end ProofSTT.Foundation.Hierarchy.Recursor
