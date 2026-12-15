import ProofSTT.Algebra.Kernel

/-!
Reusable proof generators and closed examples. They emit plain inclusion
instructions. In particular there is no induction instruction in the kernel.
-/
namespace ProofSTT.Algebra
open T

namespace Script

/-- Success with any continuation. This is stronger than acceptance at the
end of a proof and lets us compose proof programs. -/
def Proves (rs : List Rule) (Γ : Context) (a b : T) : Prop :=
  ∀ tail gs, replay (rs ++ tail) (⟨Γ,a,b⟩ :: gs) = replay tail gs

theorem Proves.valid {rs : List Rule} {Γ : Context} {a b : T}
    (h : Proves rs Γ a b) : Goal.Valid ⟨Γ,a,b⟩ := by
  have ok := h [] []
  rw [List.append_nil] at ok
  exact replay_sound ok _ (List.mem_singleton_self _)

theorem refl (Γ : Context) (a : T) : Proves [.refl] Γ a a := by
  intro tail gs
  simp [replay,Rule.step]

def least (body invariant : T) (step : List Rule) : List Rule :=
  [.allL invariant,.casesOf,.exclude,.reflect (body.inst invariant) invariant] ++
    step ++ [.refl]

theorem least_proves {Γ : Context} {b I : T} {step : List Rule}
    (h : Proves step Γ (b.inst I) I) : Proves (least b I step) Γ b.mu I := by
  intro tail gs
  simp only [least,List.append_assoc,List.cons_append,List.nil_append]
  change replay (.reflect (b.inst I) I :: (step ++ .refl :: tail))
    (⟨Γ,top,inc (b.inst I) I⟩ :: ⟨Γ,I,I⟩ :: gs) = _
  rw [replay]
  have k : Rule.step (.reflect (b.inst I) I) ⟨Γ,top,inc (b.inst I) I⟩ =
      some [⟨Γ,b.inst I,I⟩] := by simp [Rule.step]
  rw [k]
  change replay (step ++ .refl :: tail) (⟨Γ,b.inst I,I⟩ :: ⟨Γ,I,I⟩ :: gs) = _
  rw [h]
  exact refl Γ I tail gs

/-- Induction with the recursive type itself retained in the hypothesis. -/
def induction (b I : T) (step : List Rule) : List Rule :=
  let j := T.meet b.mu I
  [.trans j] ++ least b j ([.both,.fold b] ++
    [.mono b j b.mu,.left,.refl] ++ step) ++ [.right,.refl]

theorem induction_proves {Γ : Context} {b I : T} {step : List Rule} (p : b.positive)
    (h : Proves step Γ (b.inst (.meet b.mu I)) I) :
    Proves (induction b I step) Γ b.mu I := by
  let j := T.meet b.mu I
  let rs : List Rule := [.both,.fold b,.mono b j b.mu,.left,.refl] ++ step
  have closed : Proves rs Γ (b.inst j) j := by
    intro tail gs
    have m : Rule.step (.mono b j b.mu) ⟨Γ,b.inst j,b.inst b.mu⟩ =
        some [⟨Γ,j,b.mu⟩] := by simp [Rule.step,p]
    have f : Rule.step (.fold b) ⟨Γ,b.inst j,b.mu⟩ =
        some [⟨Γ,b.inst j,b.inst b.mu⟩] := by simp [Rule.step,p]
    simp only [rs,List.cons_append,List.nil_append]
    change replay (.fold b :: .mono b j b.mu :: .left :: .refl :: (step ++ tail))
      (⟨Γ,b.inst j,b.mu⟩ :: ⟨Γ,b.inst j,I⟩ :: gs) = _
    rw [replay,f]
    change replay (.mono b j b.mu :: .left :: .refl :: (step ++ tail))
      (⟨Γ,b.inst j,b.inst b.mu⟩ :: ⟨Γ,b.inst j,I⟩ :: gs) = _
    rw [replay,m]
    change replay ([.refl] ++ (step ++ tail)) (⟨Γ,b.mu,b.mu⟩ :: ⟨Γ,b.inst j,I⟩ :: gs) = _
    rw [refl, h]
  intro tail gs
  unfold induction
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  change replay (least b j rs ++ .right :: .refl :: tail)
    (⟨Γ,b.mu,j⟩ :: ⟨Γ,j,I⟩ :: gs) = _
  rw [least_proves closed]
  exact refl Γ I tail gs

/-- Every inhabitant of a singleton argument of a dependent product is in
the corresponding arrow. The hypothesis is the bound on that singleton. -/
def specialize (x : T) (bound : List Rule) : List Rule :=
  [.allL x,.casesOf,.exclude] ++ bound ++ [.refl]

theorem specialize_proves {Γ : Context} {a b x : T} {bound : List Rule}
    (h : Proves bound Γ top ((bounded a).inst x)) :
    Proves (specialize x bound) Γ (pi a b) (.arr x (b.inst x)) := by
  intro tail gs
  simp only [specialize,List.append_assoc,List.cons_append,List.nil_append]
  let r := T.arr x (b.inst x)
  change replay (bound ++ .refl :: tail)
    (⟨Γ,top,(bounded a).inst x⟩ :: ⟨Γ,r,r⟩ :: gs) = _
  rw [h]
  exact refl Γ r tail gs

end Script

namespace Examples

def compose : Certificate :=
  let p := T.var 2
  let q := T.var 1
  let r := T.var 0
  ⟨top,everyProp (everyProp (everyProp
    (imp (imp p q) (imp (imp q r) (imp p r))))),
    [.allR,.into,.left,.allR,.into,.left,.allR,.into,.left,.bool 40]⟩

def substitution : Certificate :=
  let x := T.var 1
  let y := T.var 0
  let f := T.var 2
  let t := fiber (.var 3) (.var 0)
  ⟨top,.all (.all (.all (imp (eqv x y) (eqv (fiber f x) (fiber f y))))),
   [.allR,.allR,.allR,.intro,.both,
    .reflect (fiber f x) (fiber f y),.replace t x y,.read,.bool 32,.read,.bool 32,
    .reflect (fiber f y) (fiber f x),.replace t y x,.read,.bool 32,.read,.bool 32]⟩

def poly : Certificate :=
  ⟨.lam (.var 0),.all (.arr (.var 0) (.var 0)),[.allR,.identity,.refl]⟩

def self : Certificate :=
  ⟨.lam (.var 0),pi top (.var 0),[.allR,.into,.left,.identity,.refl]⟩

/-- For every R and x, under the singleton guard, specialize the dependent
contract Π y : Top, R[y] to the ordinary arrow {x} → R[x]. -/
def specialize : Certificate :=
  let x := T.var 0
  let family := fiber (.var 2) (.var 0)
  let f := pi top family
  let post := T.arr x (fiber (.var 1) x)
  ⟨top, .all (.all (imp (bounded top) (inc f post))),
    [.allR,.allR,.intro,.reflect f post] ++ Script.specialize x [.hyp 0]⟩

def pack : Certificate :=
  let x := T.var 0
  let family := fiber (.var 2) (.var 0)
  let p := T.prod x (fiber (.var 1) x)
  let s := sigma top family
  ⟨top, .all (.all (imp (bounded top) (inc p s))),
    [.allR,.allR,.intro,.reflect p s,.exR x,.both,
      .trans top,.bool 4,.hyp 0,.refl]⟩

def lists : Certificate :=
  let body := listBody (.var 0)
  let goal := listOf top
  ⟨top,.all (inc body.mu goal),
    [.allR,.reflect body.mu goal] ++ Script.least body goal
      [.fold (listBody top),.casesOf,.inl,.refl,.inr,.prod,.bool 5,.refl]⟩

def evenBody : T := .join .nil (succ (succ (.var 0)))
def even : T := evenBody.mu
def odd : T := succ even

/-- Every natural number is even or odd, with both classes defined by data. -/
def parity : Certificate :=
  let i := T.join even odd
  ⟨nat,i,Script.least natBody i
    [.casesOf,.inl,.fold evenBody,.inl,.refl,
     .distribute,.inr,.refl,.inl,.fold evenBody,.inr,.refl]⟩

/-- The universally quantified induction principle itself, specialized only
to the natural number signature. P is a type variable. -/
def induction : Certificate :=
  let p := T.var 0
  let step := inc (natBody.inst p) p
  ⟨top,.all (imp step (inc nat p)),[.allR,.intro,.reflect nat p] ++
    Script.least natBody p [.read,.hyp 0]⟩

def beta : Certificate :=
  let f := T.lam (.app (.app (.lam (.lam (.var 1))) (.var 0)) .nil)
  ⟨f,.arr (.atom "kept") (.atom "kept"),[.compute 10]⟩

def apply : Certificate :=
  let f := T.lam (.cons (.var 0) (.var 0))
  let a := T.atom "item"
  let y := T.prod a a
  ⟨y,applyTo f a,[.exR y,.both,.both,.literal y,.reflect y top,.bool 5,
      .both,.reflect f (.arr a y),.compute 5,.refl]⟩

def convert : Certificate :=
  ⟨.all (.meet (.var 0) top),.all (.neg (.neg (.var 0))),[.conv]⟩

def names : List (String × Certificate) := [
  ("compose",compose),("transport",substitution),("poly",poly),("self",self),
  ("specialize",specialize),("pack",pack),("lists",lists),("parity",parity),
  ("induction",induction),("beta",beta),("apply",apply),("convert",convert)]

end Examples
end ProofSTT.Algebra
