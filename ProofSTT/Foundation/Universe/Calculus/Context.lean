import ProofSTT.Foundation.Universe.Calculus.Binding

/-! Resolve variables and size premises in the target sequent. Each
source variable contributes a singleton proof and a membership fact.
Every size premise comes from a checked header slot. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Sequent

variable {Γ Δ : List E} {a b c d t x y f g p q r : E}
  {i j k n h : Nat} {s : Judgment}

abbrev Form (h : Nat) (Γ : List E) (x : E) (i : Nat) :=
  Fact Γ.length (context h Γ) (typed x.term (Sorts.sort i))
abbrev Has (h : Nat) (Γ : List E) (x a : E) :=
  Fact Γ.length (context h Γ) (typed x.term a.el)
abbrev Equal (h : Nat) (Γ : List E) (x y : E) :=
  Fact Γ.length (context h Γ) (eqv x.term y.term)

theorem Good.nil (h) : Good h [] := Scoped.header h 0
theorem Good.push (v : Good h Γ) (s : a.el.valid Γ.length) : Good h (a::Γ) :=
  Scoped.extend v s

inductive Lookup : List E → Nat → E → Prop
  | here {a : E} {Γ : List E} : Lookup (a::Γ) 0 a.shift
  | there {Γ : List E} {n : Nat} {a b : E} : Lookup Γ n a → Lookup (b::Γ) (n+1) a.shift

theorem lifted {i : Nat} {c d : Term} (v : (context h Γ)[i]? = some (c,d)) (a : E) :
    (context h (a::Γ))[i+2]? = some (c.up,d.up) := by
  simp [context,Omega.Check.extend,Omega.Check.liftCtx,List.getElem?_map,v]

theorem Lookup.slots (v : Lookup Γ n a) (h) :
    (context h Γ)[2*n]? = some (truth,single (.var n)) ∧
    (context h Γ)[2*n+1]? = some (.var n,a.el) := by
  induction v with
  | here => rw [E.el_shift]; exact ⟨rfl,rfl⟩
  | @there _ i a b _ ih =>
    rw [E.el_shift,Nat.mul_succ]
    exact ⟨lifted ih.1 b,lifted ih.2 b⟩

def variableProof (v : Good h Γ) (e : Lookup Γ n a) : Has h Γ (.var n) a :=
  term (hyp v _ (e.slots h).1) (hyp v _ (e.slots h).2)

theorem sizeSlot (k : i < h) (Γ : List E) :
    (context h Γ)[2*Γ.length+i]? = some (truth,small (inner i)) := by
  induction Γ with
  | nil => simp [context,declarations,levels,k]
  | cons a Γ ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_right_comm]
    have b := lifted ih a
    change _ = some (truth,small (inner i))
    have c : (small (inner i)).up = small (inner i) := by
      change small (inner i).up = _
      rw [inner_up]
    rw [c] at b; exact b

def size (v : Good h Γ) (k : i ≤ h) :
    Fact Γ.length (context h Γ) (small (Sorts.sort i)) := by
  cases i with
  | zero => exact (propLevel v 0).smallOf
  | succ i => exact hyp v _ (sizeSlot k Γ)

def universeProof (v : Good h Γ) (k : i ≤ h) : Form h Γ (.sort i) (i+1) := by
  cases i with
  | zero => exact (propLevel v 0).asCode
  | succ i => exact (nameLevel (size v k)).asCode

theorem validEl (p : Form h Γ a i) : a.el.valid Γ.length := by simp [E.el,p.sub.src]

theorem extended (p : Form h Γ a i) : Good h (a::Γ) :=
  Good.push p.ctx (validEl p)

def asType (p : Form h Γ a i) (k : i ≤ h) : Has h Γ a (.sort i) :=
  p.weaken (Sequent.decode (size p.ctx k)).snd.read

def fromType (p : Has h Γ a (.sort i)) (k : i ≤ h) : Form h Γ a i :=
  p.weaken (Sequent.decode (size p.ctx k)).fst.read

def lift (p : Form h Γ a i) (k : i ≤ j) : Form h Γ a j :=
  p.weaken (cumulate p.ctx k)

end ProofSTT.Foundation.Universe.Calculus
