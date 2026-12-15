import ProofSTT.Deduction

namespace ProofSTT.Math
universe u v

/-- Two constructor shapes. The recursive argument has exactly one position
in the second constructor and none in the first. -/
def Spine {A : Type u} : Option A → Type u
  | none => PEmpty
  | some _ => PUnit

namespace Vector
variable {A : Type u}
def signature (A : Type u) : Schema Nat (@Spine A) where
  label n s := match n, s with
    | 0, none | _+1, some _ => True
    | _, _ => False
  child n _ _ := n.pred

abbrev Vec (A : Type u) (n : Nat) := ((signature A).fiber n).El

def nil : Vec A 0 := (signature A).make 0 none trivial (fun i => PEmpty.elim i)
def cons {n : Nat} (x : A) (xs : Vec A n) : Vec A (n+1) :=
  (signature A).make (n+1) (some x) trivial (fun _ => xs)

/-- A generated eliminator for the two index patterns. -/
def rec (C : Nat → Type v) (z : C 0)
    (step : ∀ n, A → Vec A n → C n → C (n+1)) (n : Nat) (xs : Vec A n) : C n :=
  (signature A).elim (fun i _ => C i) (fun i s h f ih => by
    cases i <;> cases s
    · exact z
    · exact False.elim h
    · exact False.elim h
    · rename_i k x; exact step k x (f PUnit.unit) (ih PUnit.unit)) n xs

def headType (A : Type u) : Nat → Type u
  | 0 => PUnit
  | _+1 => A

def head {n : Nat} (xs : Vec A (n+1)) : A :=
  rec (headType A) PUnit.unit (fun _ x _ _ => x) (n+1) xs

def headBeta : Judgment.{u,0} [] (∀ (A : Type u) (n : Nat) (x : A) (xs : Vec A n),
    head (cons x xs) = x) :=
  .big fun _ => .target fun _ => .gen fun _ => .gen fun _ => .refl _

def length (n : Nat) (xs : Vec A n) : Nat :=
  rec (fun _ => Nat) 0 (fun _ _ _ l => l+1) n xs

/-- Induction on the declared family, proving an index invariant. -/
def lengthIndex (A : Type u) : Judgment.{u,0} [] (∀ n (xs : Vec A n), length n xs = n) := by
  refine .dataInd (signature A) (fun n xs => length n xs = n) ?_
  intro n s a f
  cases n <;> cases s
  · exact .reflTarget _
  · exact False.elim a
  · exact False.elim a
  · exact .congrTarget Nat.succ (.inst .here PUnit.unit)

end Vector

namespace Relation
variable {A : Type u}
def signature (R : A → A → Prop) (x : A) : Schema A (@Spine A) where
  label z
    | none => x = z
    | some y => R y z
  child _
    | none => PEmpty.elim
    | some y => fun _ => y

def Reach (R : A → A → Prop) (x y : A) := (signature R x).Holds y

def refl (R : A → A → Prop) (x : A) : D.{u} [] (Reach R x x) :=
  .make (signature R x) x none (.refl x) (fun i => PEmpty.elim i)

def step {Γ} {R : A → A → Prop} {x y z : A}
    (path : D.{u} Γ (Reach R x y)) (edge : D.{u} Γ (R y z)) : D.{u} Γ (Reach R x z) :=
  .make (signature R x) z (some y) edge (fun _ => path)

def invariant : D.{u} [] (∀ (A : Type u) (R : A → A → Prop) (P : A → Prop) (x : A),
    (∀ a b, P a → R a b → P b) → ∀ y, Reach R x y → P x → P y) := by
  refine .big fun A => .gen fun R => .gen fun P => .gen fun x => .intro
    (.induction (signature R x) (fun y => P x → P y) ?_)
  intro z s
  cases s with
  | none => exact .intro (.subst P (.hyp (by simp [signature])) .here)
  | some y =>
    refine .intro (.mp (p := R y z) (.mp (p := P y) ?_ ?_) (.hyp (by simp [signature])))
    · exact .inst (.inst (.hyp (p := ∀ a b, P a → R a b → P b) (by simp)) y) z
    · exact .mp (p := P x) (.inst (P := fun _ : PUnit.{u+1} => P x → P y) .second PUnit.unit) .here

end Relation
end ProofSTT.Math
