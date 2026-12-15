import ProofSTT.Algebra.Static.Locality
import ProofSTT.Algebra.Derived

/-!
Repeated variables in tree patterns can enforce equality at distant
positions. For each variable, require that all of its occurrences agree on
every subset of the domain. This needs only Boolean operations, products
and universal quantification. It works with either interpretation of arrows.
-/
namespace ProofSTT.Algebra.Rewriting
open Ty

structure Data (α : Type) where
  nil : α
  atom : String → α
  pair : α → α → α
  inj {a b c d} : pair a b = pair c d → a = c ∧ b = d

def finite : Data Static.Value := ⟨.nil,.atom,.pair,Static.Value.pair.inj⟩
def runtimeData : Data Val := ⟨.nil,.atom,.cons,Val.cons.inj⟩

/-- Only the nearest binder is needed when comparing occurrences. -/
inductive Test where
  | nil | atom (s : String) | var | bot
  | pair (a b : Test) | meet (a b : Test) | join (a b : Test)
  | neg (a : Test) | all (a : Test)

variable {α : Type}

namespace Test

def top := neg bot

def holds (D : Data α) (X : Ty α) : Test → Ty α
  | .nil => one D.nil
  | .atom s => one (D.atom s)
  | .var => X
  | .bot => empty
  | .pair a b => fun x => ∃ y z, x = D.pair y z ∧ a.holds D X y ∧ b.holds D X z
  | .meet a b => a.holds D X ⋒ b.holds D X
  | .join a b => a.holds D X ⋓ b.holds D X
  | .neg a => ∼ₜ (a.holds D X)
  | .all a => fun x => ∀ S, a.holds D S x

def static : Test → Static.Form
  | .nil => .nil
  | .atom a => .atom a
  | .bot => .bot
  | .var => .var 0
  | .pair a b => .prod a.static b.static
  | .meet a b => .meet a.static b.static
  | .join a b => .join a.static b.static
  | .neg a => .neg a.static
  | .all a => .all a.static

def type : Test → T
  | .nil => .nil
  | .atom a => .atom a
  | .bot => .bot
  | .var => .var 0
  | .pair a b => .prod a.type b.type
  | .meet a b => .meet a.type b.type
  | .join a b => .join a.type b.type
  | .neg a => .neg a.type
  | .all a => .all a.type

theorem static_iff (p : Test) (ρ : Static.Assignment) (x : Static.Value) :
    p.static.den ρ x ↔ p.holds finite (ρ 0) x := by
  induction p generalizing ρ x with
  | atom | nil | bot | var => rfl
  | pair a b i j =>
    cases x <;> simp [static,Static.Form.den,Static.Form.eval,Static.product,holds,
      finite,and_assoc]
    exact and_congr (i ρ _) (j ρ _)
  | meet _ _ i j => exact and_congr (i ..) (j ..)
  | join _ _ i j => exact or_congr (i ..) (j ..)
  | neg _ i => exact not_congr (i ..)
  | all _ i => exact forall_congr' (fun S => i (push S ρ) x)

theorem type_iff (p : Test) (ρ : Model) (x : Val) :
    p.type.den ρ x ↔ p.holds runtimeData (ρ 0) x := by
  induction p generalizing ρ x with
  | atom | nil | bot | var => rfl
  | pair a b i j =>
    cases x <;> simp [type,T.den,T.eval,Algebra.pair,holds,runtimeData,and_assoc]
    exact and_congr (i ρ _) (j ρ _)
  | meet _ _ i j => exact and_congr (i ..) (j ..)
  | join _ _ i j => exact or_congr (i ..) (j ..)
  | neg _ i => exact not_congr (i ..)
  | all _ i => exact forall_congr' (fun S => i (push S ρ) x)

theorem pair_iff {D : Data α} {S : Ty α} (a b : Test) (x y : α) :
    (pair a b).holds D S (D.pair x y) ↔ a.holds D S x ∧ b.holds D S y := by
  constructor
  · rintro ⟨u,v,e,p,q⟩
    obtain ⟨rfl,rfl⟩ := D.inj e
    exact ⟨p,q⟩
  · exact fun ⟨p,q⟩ => ⟨_,_,rfl,p,q⟩

end Test

inductive Tree where
  | var (i : Nat)
  | nil
  | atom (s : String)
  | pair (a b : Tree)
  deriving Repr, DecidableEq

namespace Tree
variable (D : Data α)

def eval (θ : Nat → α) : Tree → α
  | .var i => θ i
  | .nil => D.nil
  | .atom s => D.atom s
  | .pair a b => D.pair (a.eval θ) (b.eval θ)

def arity : Tree → Nat
  | .var i => i+1
  | .pair a b => max a.arity b.arity
  | _ => 0

def shape (V : Nat → Test) : Tree → Test
  | .var i => V i
  | .nil => .nil
  | .atom s => .atom s
  | .pair a b => .pair (a.shape V) (b.shape V)

def fits (V : Nat → Ty α) : Tree → Ty α
  | .var i => V i
  | .nil => one D.nil
  | .atom a => one (D.atom a)
  | .pair a b => fun x => ∃ y z, x = D.pair y z ∧ a.fits V y ∧ b.fits V z

theorem shape_iff (p : Tree) (V : Nat → Test) (S : Ty α) (x : α) :
    (p.shape V).holds D S x ↔ p.fits D (fun i => (V i).holds D S) x := by
  induction p generalizing x <;> simp [shape,fits,Test.holds, *]

theorem fits_one (θ : Nat → α) (p : Tree) (x : α) :
    p.fits D (fun i => one (θ i)) x ↔ x = p.eval D θ := by
  induction p generalizing x <;> simp [fits,eval,one, *]

theorem fits_eval (θ : Nat → α) (V : Nat → Ty α) (p : Tree) (h : ∀ i, V i (θ i)) :
    p.fits D V (p.eval D θ) := by
  induction p with
  | var i => exact h i
  | nil | atom => rfl
  | pair a b i j => exact ⟨_,_,rfl,i,j⟩

/-- Collect all values observed at each variable of the pattern. -/
theorem occurrences (p : Tree) (x : α) (h : p.fits D (fun _ => any) x) :
    ∃ E : Nat → Ty α, (∀ i, p.arity ≤ i → E i ⊑ empty) ∧
      ∀ V, p.fits D V x ↔ ∀ i, E i ⊑ V i := by
  induction p generalizing x with
  | nil | atom =>
    exact ⟨fun _ => empty,fun _ _ => Ty.refl _,fun _ =>
      ⟨fun _ _ _ => False.elim,fun _ => h⟩⟩
  | var i =>
    refine ⟨fun j v => i = j ∧ v = x,?_,?_⟩
    · rintro j k _ ⟨rfl,_⟩
      simp [arity] at k; omega
    · intro V
      exact ⟨by rintro m _ _ ⟨rfl,rfl⟩; exact m,fun k => k _ _ ⟨rfl,rfl⟩⟩
  | pair a b i j =>
    obtain ⟨y,z,rfl,u,v⟩ := h
    obtain ⟨P,p,e⟩ := i y u
    obtain ⟨Q,q,f⟩ := j z v
    refine ⟨fun i => P i ⋓ Q i,?_,?_⟩
    · intro l k w t
      simp only [arity,Nat.max_le] at k
      exact t.elim (p l k.1 w) (q l k.2 w)
    · intro V
      constructor
      · rintro ⟨r,s,h,m,n⟩ l w t
        obtain ⟨rfl,rfl⟩ := D.inj h
        exact t.elim ((e V).mp m l w) ((f V).mp n l w)
      · intro t
        exact ⟨_,_,rfl,(e V).mpr (fun l w m => t l w (.inl m)),
          (f V).mpr (fun l w m => t l w (.inr m))⟩

def shade (i : Nat) (c : Test) := fun j => if i = j then c else Test.top

def compare (p : Tree) (i : Nat) := Test.all (.join (p.shape (shade i .var))
  (p.shape (shade i (.neg .var))))

def check (p : Tree) : Nat → Test
  | 0 => p.shape (fun _ => .top)
  | n+1 => .meet (p.check n) (p.compare n)

def compile (p : Tree) := p.check p.arity

theorem check_iff (p : Tree) (S : Ty α) (x : α) (n) :
    (p.check n).holds D S x ↔ p.fits D (fun _ => any) x ∧
      ∀ i < n, (p.compare i).holds D S x := by
  induction n with
  | zero =>
    rw [check,shape_iff]
    have e : (fun _ : Nat => Test.top.holds D S) = (fun _ => any) := by
      funext i y
      simp [Test.top,Test.holds,Ty.neg,empty,any]
    simp [e]
  | succ n ih =>
    change (p.check n).holds D S x ∧ (p.compare n).holds D S x ↔ _
    rw [ih]
    simp [Nat.forall_lt_succ_right,and_assoc]

theorem compare_eval (p : Tree) (S : Ty α) (θ : Nat → α) (i : Nat) :
    (p.compare i).holds D S (p.eval D θ) := by
  intro X
  by_cases k : X (θ i)
  · left
    apply (shape_iff ..).mpr
    apply fits_eval
    intro j
    by_cases h : i = j
    · subst j; simpa [shade,Test.holds] using k
    · simp [shade,h,Test.top,Test.holds,Ty.neg,empty]
  · right
    apply (shape_iff ..).mpr
    apply fits_eval
    intro j
    by_cases h : i = j
    · subst j; simpa [shade,Test.holds,Ty.neg] using k
    · simp [shade,h,Test.top,Test.holds,Ty.neg,empty]

theorem compile_iff (p : Tree) (S : Ty α) (x : α) :
    p.compile.holds D S x ↔ ∃ θ, x = p.eval D θ := by
  rw [compile,check_iff]
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨E,e,u⟩ := p.occurrences D x h
    have unique (i) (v w) (a : E i v) (b : E i w) : w = v := by
      by_cases z : i < p.arity
      · rcases k i z (one v) with f|f
        · have q := (u _).mp ((shape_iff ..).mp f) i _ b
          simpa [shade,Test.holds,one] using q
        · have q := (u _).mp ((shape_iff ..).mp f) i _ a
          simp [shade,Test.holds,one,Ty.neg] at q
      · exact (e i (Nat.le_of_not_lt z) _ a).elim
    have pick (i : Nat) : ∃ v, E i ⊑ one v := by
      by_cases w : ∃ v, E i v
      · obtain ⟨v,m⟩ := w
        exact ⟨v,fun y n => unique i v y m n⟩
      · exact ⟨D.nil,fun x k => (w ⟨x,k⟩).elim⟩
    exact ⟨fun i => Classical.choose (pick i),
      (fits_one ..).mp ((u _).mpr (fun i => Classical.choose_spec (pick i)))⟩
  · rintro ⟨θ,rfl⟩
    exact ⟨fits_eval _ _ _ _ (fun _ => trivial),fun i _ => compare_eval D p S θ i⟩

end Tree
end ProofSTT.Algebra.Rewriting
