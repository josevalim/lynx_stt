import ProofSTT.Algebra.Data
import ProofSTT.Algebra.Vector

/-!
A reduction from truth in the full standard model of second-order arithmetic
to semantic subtyping. Numbers and sets of numbers have distinct de Bruijn
indices in the source language. A target binder always ranges over types.
-/
namespace ProofSTT.Algebra.Arithmetic
open Ty

abbrev Numbers := Nat → Nat
abbrev Sets := Nat → Ty Nat
abbrev Subst := Nat → T

inductive Num where
  | var (i : Nat)
  | zero
  | succ (x : Num)
  | add (x y : Num)
  | mul (x y : Num)
  deriving DecidableEq, Repr

inductive Formula where
  | falsum
  | eq (x y : Num)
  | mem (x : Num) (i : Nat)
  | imp (p q : Formula)
  | allNum (p : Formula)
  | allSet (p : Formula)
  deriving DecidableEq, Repr

def Num.value (ν : Numbers) : Num → Nat
  | .var i => ν i
  | .zero => 0
  | .succ x => (value ν x).succ
  | .add x y => value ν x + value ν y
  | .mul x y => value ν x * value ν y

def Formula.holds (ν : Numbers) (σ : Sets) : Formula → Prop
  | .falsum => False
  | .eq x y => x.value ν = y.value ν
  | .mem x i => σ i (x.value ν)
  | .imp p q => holds ν σ p → holds ν σ q
  | .allNum p => ∀ n : Nat, holds (push n ν) σ p
  | .allSet p => ∀ A : Ty Nat, holds ν (push A σ) p

def Num.compile (e : Subst) : Num → T
  | .var i => e i
  | .zero => .nil
  | .succ x => T.succ (compile e x)
  | .add x y => Program.add.compile.fiber (.prod (compile e x) (compile e y))
  | .mul x y => Program.mul.compile.fiber (.prod (compile e x) (compile e y))

def lift (e : Subst) : Subst := fun i => (e i).up
def extend (e : Subst) : Subst := push (.var 0) (lift e)

def Formula.compile (e s : Subst) : Formula → T
  | .falsum => .bot
  | .eq x y => T.eqv (x.compile e) (y.compile e)
  | .mem x i => T.inc (x.compile e) (s i)
  | .imp p q => T.imp (compile e s p) (compile e s q)
  | .allNum p => T.every T.nat (compile (extend e) (lift s) p)
  | .allSet p => .all (compile (lift e) (extend s) p)

def NumbersMatch (ρ : Model) (ν : Numbers) (e : Subst) :=
  ∀ i, (e i).den ρ = one (T.encode (ν i))
def SetsMatch (ρ : Model) (σ : Sets) (s : Subst) :=
  ∀ i n, (s i).den ρ (T.encode n) ↔ σ i n

variable {ρ : Model} {ν : Numbers} {σ : Sets} {e s : Subst}

theorem Num.correct (x : Num) (h : NumbersMatch ρ ν e) :
    (x.compile e).den ρ = one (T.encode (x.value ν)) := by
  induction x with
  | var i => exact h i
  | zero => rfl
  | succ x i =>
    change pair (one .nil) ((x.compile e).den ρ) = _
    rw [i,T.pair_one]
    rfl
  | add x y i j | mul x y i j =>
    have args : (T.prod (x.compile e) (y.compile e)).den ρ =
        one (.cons (T.encode (x.value ν)) (T.encode (y.value ν))) := by
      change pair ((x.compile e).den ρ) ((y.compile e).den ρ) = _
      rw [i,j,T.pair_one]
    rw [compile,Program.apply_eq _ args]
    first | rw [Program.run_add,value] | rw [Program.run_mul,value]

theorem NumbersMatch.lifted (h : NumbersMatch ρ ν e) (A : SetV) :
    NumbersMatch (push A ρ) ν (lift e) := fun i => (T.den_up ..).trans (h i)

theorem SetsMatch.lifted (h : SetsMatch ρ σ s) (A : SetV) :
    SetsMatch (push A ρ) σ (lift s) := by
  intro i n
  exact (iff_of_eq (congrFun (T.den_up _ _ _) _)).trans (h i n)

theorem NumbersMatch.bound (h : NumbersMatch ρ ν e) (n : Nat) :
    NumbersMatch (push (one (T.encode n)) ρ) (push n ν) (extend e) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h.lifted _ i

theorem SetsMatch.bound (h : SetsMatch ρ σ s) (A : SetV) (B : Ty Nat)
    (w : ∀ n, A (T.encode n) ↔ B n) : SetsMatch (push A ρ) (push B σ) (extend s) := by
  intro i
  cases i with
  | zero => exact w
  | succ i => exact h.lifted _ i

/-- The extension is a semantic witness for the target quantifier. There
is no syntax constructor that imports a set of naturals. -/
def image (A : Ty Nat) : SetV := fun v => ∃ n, v = T.encode n ∧ A n

theorem image_iff (A : Ty Nat) (n : Nat) : image A (T.encode n) ↔ A n := by
  constructor
  · rintro ⟨m,e,k⟩
    exact (Vector.injective e).symm ▸ k
  · exact fun k => ⟨n,rfl,k⟩

theorem Formula.correct (p : Formula) (v : Val) (h : NumbersMatch ρ ν e)
    (k : SetsMatch ρ σ s) : (p.compile e s).den ρ v ↔ p.holds ν σ := by
  induction p generalizing ν σ ρ e s with
  | falsum => rfl
  | eq x y =>
    rw [compile,T.den_eqv,x.correct h,y.correct h,holds]
    exact ⟨fun eq => Vector.injective (show one (T.encode (y.value ν)) (T.encode (x.value ν))
      by rw [← eq]; rfl),fun eq => eq ▸ rfl⟩
  | mem x i =>
    rw [compile,T.den_inc,x.correct h,T.one_sub]
    exact k i _
  | imp p q i j => rw [compile,T.den_imp,i h k,j h k,holds]
  | allNum p i =>
    rw [compile,T.den_every,holds]
    constructor
    · intro u n
      exact (i (h.bound n) (k.lifted _)).mp (u _ ((T.nat_den ..).mpr ⟨n,rfl⟩))
    · intro u x hx
      obtain ⟨n,rfl⟩ := (T.nat_den ..).mp hx
      exact (i (h.bound n) (k.lifted _)).mpr (u n)
  | allSet p i =>
    rw [compile,T.den_all,holds]
    constructor
    · intro u A
      exact (i (h.lifted _) (k.bound (image A) A (image_iff A))).mp (u _)
    · intro u A
      exact (i (h.lifted _) (k.bound A (fun n => A (T.encode n)) (fun _ => Iff.rfl))).mpr (u _)

def translate (p : Formula) := p.compile (fun _ => .nil) (fun _ => .bot)

theorem reduction (p : Formula) (ρ : Model) :
    T.top.den ρ ⊑ (translate p).den ρ ↔ p.holds (fun _ => 0) (fun _ => empty) := by
  have tr (v : Val) : (translate p).den ρ v ↔ p.holds (fun _ => 0) (fun _ => empty) :=
    p.correct _ (fun _ => rfl) (fun _ _ => Iff.rfl)
  exact ⟨fun s => (tr .nil).mp (s _ (fun k => k)),fun h v _ => (tr v).mpr h⟩

theorem guarded_reduction (p : Formula) (ρ : Model) :
    Guarded.G Guarded.observer ρ ⊑ Guarded.G (Guarded.checkAt T.top (translate p)) ρ ↔
      p.holds (fun _ => 0) (fun _ => empty) :=
  (Guarded.translate_iff ..).trans (reduction ..)

def induction : Formula :=
  .allSet (.imp (.mem .zero 0)
    (.imp (.allNum (.imp (.mem (.var 0) 0) (.mem (.succ (.var 0)) 0)))
          (.allNum (.mem (.var 0) 0))))

/-- The arithmetic induction axiom is derivable. This script uses no
arithmetic rule and no rule for induction. -/
def inductionProof : List Rule :=
  let x := T.var 0
  let p := T.var 1
  let q := T.var 2
  let under := T.var 3
  let step := T.every T.nat (T.imp (T.inc x under) (T.inc (T.succ x) under))
  let known := T.meet T.nat q
  [.allR,.intro,.intro,.allR,.intro,.reflect x p,.trans T.nat,.read,.bool 32] ++
    Script.induction T.natBody p
      [.casesOf,.read,.hyp 2,.bindSnd,.read,.trans step,.hyp 2,.allL x,
       .casesOf,.exclude,.both,.bool 32,
       .reflect x T.nat,.trans known,.read,.bool 32,.left,.refl,
       .casesOf,.exclude,.reflect x q,.trans known,.read,.bool 32,.right,.refl,
       .refl]

def inductionCert : Certificate := ⟨T.top,translate induction,inductionProof⟩

set_option maxRecDepth 8192 in
theorem induction_checked : inductionCert.check = true := by decide +kernel

theorem standard_induction : ∀ A : Ty Nat, A 0 → (∀ n, A n → A (n+1)) → ∀ n, A n :=
  (reduction induction (fun _ => empty)).mp (Certificate.sound induction_checked _)

end ProofSTT.Algebra.Arithmetic
