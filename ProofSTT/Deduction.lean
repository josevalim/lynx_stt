import ProofSTT.Declarations
import ProofSTT.Polymorphism

/-! A mixed-sort natural deduction judgment. The indices are shallow formulas
and the derivations are inductive data. A proposition by itself grants no
derivation. There is deliberately no constructor accepting an arbitrary Lean
proof of the goal. The source and target of a family can live in different universes. -/
namespace ProofSTT.Math
open Ty

universe u v

inductive Judgment : List Prop → Prop → Type (max (u+2) (v+2)) where
  | hyp : p ∈ Γ → Judgment Γ p
  | weakenContext : Judgment Γ p → Judgment (q :: Γ) p
  | cut : Judgment Γ p → Judgment (p :: Γ) q → Judgment Γ q
  | intro : Judgment (p :: Γ) q → Judgment Γ (p → q)
  | mp : Judgment Γ (p → q) → Judgment Γ p → Judgment Γ q
  | pair : Judgment Γ p → Judgment Γ q → Judgment Γ (p ∧ q)
  | left : Judgment Γ (p ∧ q) → Judgment Γ p
  | right : Judgment Γ (p ∧ q) → Judgment Γ q
  | inl : Judgment Γ p → Judgment Γ (p ∨ q)
  | inr : Judgment Γ q → Judgment Γ (p ∨ q)
  | split : Judgment Γ (p ∨ q) → Judgment (p :: Γ) r → Judgment (q :: Γ) r → Judgment Γ r
  | absurd : Judgment Γ False → Judgment Γ p
  | trivial : Judgment Γ True
  | em (p : Prop) : Judgment Γ (p ∨ ¬p)
  | iff : Judgment Γ (p → q) → Judgment Γ (q → p) → Judgment Γ (p ↔ q)
  | forward : Judgment Γ (p ↔ q) → Judgment Γ (p → q)
  | backward : Judgment Γ (p ↔ q) → Judgment Γ (q → p)
  | gen {A : Type u} {P : A → Prop} : (∀ x, Judgment Γ (P x)) → Judgment Γ (∀ x, P x)
  | inst {A : Type u} {P : A → Prop} : Judgment Γ (∀ x, P x) → (a : A) → Judgment Γ (P a)
  | big {A : Type (u+1)} {P : A → Prop} : (∀ x, Judgment Γ (P x)) → Judgment Γ (∀ x, P x)
  | useBig {A : Type (u+1)} {P : A → Prop} : Judgment Γ (∀ x, P x) → (a : A) → Judgment Γ (P a)
  -- Mixed levels for families, dependent sections and constructor variables.
  | family {A : Type u} {P : (A → Type v) → Prop} :
      (∀ B, Judgment Γ (P B)) → Judgment Γ (∀ B, P B)
  | sectionFn {A : Type u} {B : A → Type v} {P : ((x : A) → B x) → Prop} :
      (∀ f, Judgment Γ (P f)) → Judgment Γ (∀ f, P f)
  | constructorFn {P : (Type u → Type v) → Prop} :
      (∀ F, Judgment Γ (P F)) → Judgment Γ (∀ F, P F)
  | target {A : Type v} {P : A → Prop} :
      (∀ x, Judgment Γ (P x)) → Judgment Γ (∀ x, P x)
  | operations {A : Type (u+1)} {B : A → Type (max (u+1) v)} {P : ((x : A) → B x) → Prop} :
      (∀ f, Judgment Γ (P f)) → Judgment Γ (∀ f, P f)
  | atFamily {A : Type u} {P : (A → Type v) → Prop} :
      Judgment Γ (∀ B, P B) → (B : A → Type v) → Judgment Γ (P B)
  | atSection {A : Type u} {B : A → Type v} {P : ((x : A) → B x) → Prop} :
      Judgment Γ (∀ f, P f) → (f : ∀ x, B x) → Judgment Γ (P f)
  | atConstructor {P : (Type u → Type v) → Prop} :
      Judgment Γ (∀ F, P F) → (F : Type u → Type v) → Judgment Γ (P F)
  | atTarget {A : Type v} {P : A → Prop} :
      Judgment Γ (∀ x, P x) → (x : A) → Judgment Γ (P x)
  | atOperation {A : Type (u+1)} {B : A → Type (max (u+1) v)} {P : ((x : A) → B x) → Prop} :
      Judgment Γ (∀ f, P f) → (f : ∀ x, B x) → Judgment Γ (P f)
  | witness {A : Type u} {P : A → Prop} (x : A) : Judgment Γ (P x) → Judgment Γ (∃ x, P x)
  | unpack {A : Type u} {P : A → Prop} :
      Judgment Γ (∃ x, P x) → (∀ x, Judgment (P x :: Γ) q) → Judgment Γ q
  | hide {A : Type (u+1)} {P : A → Prop} (x : A) : Judgment Γ (P x) → Judgment Γ (∃ x, P x)
  | openBig {A : Type (u+1)} {P : A → Prop} :
      Judgment Γ (∃ x, P x) → (∀ x, Judgment (P x :: Γ) q) → Judgment Γ q
  | refl {A : Type u} (x : A) : Judgment Γ (x = x)
  | subst {A : Type u} {x y : A} (P : A → Prop) : Judgment Γ (x = y) → Judgment Γ (P x) → Judgment Γ (P y)
  | substTarget {A : Type v} {x y : A} (P : A → Prop) :
      Judgment Γ (x = y) → Judgment Γ (P x) → Judgment Γ (P y)
  | eqInd {A : Type u} {x : A} (P : (y : A) → x = y → Prop) :
      Judgment Γ (P x rfl) → Judgment Γ (∀ y h, P y h)
  | funExt {A : Type u} {B : A → Type u} {f g : (x : A) → B x} :
      Judgment Γ (∀ x, f x = g x) → Judgment Γ (f = g)
  | extFamily {A : Type u} {B : A → Type v} {f g : (x : A) → B x} :
      Judgment Γ (∀ x, f x = g x) → Judgment Γ (f = g)
  | extTarget {A B : Type v} {f g : A → B} :
      Judgment Γ (∀ x, f x = g x) → Judgment Γ (f = g)
  | predExt {A : Type u} {P Q : A → Prop} :
      Judgment Γ (∀ x, P x = Q x) → Judgment Γ (P = Q)
  | reflTarget {A : Type v} (x : A) : Judgment Γ (x = x)
  | propExt : Judgment Γ (p ↔ q) → Judgment Γ (p = q)
  | trueNeFalse : Judgment Γ (true ≠ false)
  | nilCons {A : Type u} {x : A} {xs : List A} : Judgment Γ ([] ≠ x :: xs)
  | listInd {A : Type u} (P : List A → Prop) :
      Judgment Γ (P []) → (∀ x xs, Judgment (P xs :: Γ) (P (x :: xs))) → Judgment Γ (∀ xs, P xs)
  | make {I S : Type u} {Pos : S → Type u} (R : Schema I Pos) (i : I) (s : S) :
      Judgment Γ (R.label i s) → (∀ p, Judgment Γ (R.Holds (R.child i s p))) → Judgment Γ (R.Holds i)
  | induction {I S : Type u} {Pos : S → Type u} (R : Schema I Pos) (C : I → Prop) :
      (∀ i s, Judgment ((∀ p, C (R.child i s p)) :: (∀ p, R.Holds (R.child i s p)) ::
        R.label i s :: Γ) (C i)) → Judgment Γ (∀ i, R.Holds i → C i)
  | dataInd {I : Type v} {S : Type u} {Pos : S → Type u} (R : Schema I Pos)
      (C : (i : I) → (R.fiber i).El → Prop) :
      (∀ i s a f, Judgment ((∀ p, C (R.child i s p) (f p)) :: Γ) (C i (R.make i s a f))) →
      Judgment Γ (∀ i t, C i t)
  | ltSucc (a : Nat) : Judgment Γ (a < a+1)
  | ltTrans {a b c : Nat} :
      Judgment Γ (a < b) → Judgment Γ (b < c) → Judgment Γ (a < c)
  | modLt (a k : Nat) : Judgment Γ (a % (k+1) < k+1)
  | unfoldFix {A : Type u} {B : A → Type u} {r : A → A → Prop}
      (wf : WellFounded r) (body : ∀ x, (∀ y, r y x → B y) → B x) (x : A) :
      Judgment Γ (wf.fix body x = body x (fun y _ => wf.fix body y))
  | wfInd {A : Type u} {r : A → A → Prop} (wf : WellFounded r) (C : A → Prop) :
      (∀ x, Judgment ((∀ y, r y x → C y) :: Γ) (C x)) → Judgment Γ (∀ x, C x)
  | quotient {A : Type u} (R : A → A → Prop) (x y : A) :
      Judgment Γ (R x y) → Judgment Γ (Quot.mk R x = Quot.mk R y)
  | quotInd {A : Type u} {R : A → A → Prop} (P : Quot R → Prop) :
      (∀ x, Judgment Γ (P (Quot.mk R x))) → Judgment Γ (∀ q, P q)
  | unique {c : Cmd} {x y : Val} :
      Judgment Γ (c.Runs x) → Judgment Γ (c.Runs y) → Judgment Γ (x = y)
  | inclusion {a b : Portable.Code} (p : Portable.Sub) (M : Portable.Model)
      (ok : p.check a b = true) : Judgment Γ (a.den M ⊑ b.den M)
  | program {e : Expr} {a : Portable.Code} (p : Portable.Deriv) (M : Portable.Model)
      (ok : p.check [] e a = true) : Judgment Γ ((Cmd.eval [] e).Has (a.den M))

/-- The common same-level case. -/
abbrev D := Judgment.{u,u}

def Valid (Γ : List Prop) := ∀ p ∈ Γ, p
theorem Valid.push {Γ : List Prop} {p} (v : Valid Γ) (h : p) : Valid (p :: Γ) := by
  intro q m
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact v q m

namespace Judgment
variable {Γ : List Prop} {p q : Prop}
def here : Judgment.{u,v} (p :: Γ) p := .hyp List.mem_cons_self
def second : Judgment.{u,v} (q :: p :: Γ) p := .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
def third {r} : Judgment.{u,v} (r :: q :: p :: Γ) p :=
  .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem sound (d : Judgment Γ p) (v : Valid Γ) : p := by
  induction d with
  | hyp h => exact v _ h
  | weakenContext _ i => exact i (fun _ m => v _ (List.mem_cons_of_mem _ m))
  | cut _ _ i j => exact j (v.push (i v))
  | intro _ i => exact fun a => i (v.push a)
  | mp _ _ i j => exact i v (j v)
  | pair _ _ i j => exact ⟨i v,j v⟩
  | left _ i => exact (i v).1
  | right _ i => exact (i v).2
  | inl _ i => exact .inl (i v)
  | inr _ i => exact .inr (i v)
  | split _ _ _ i j k => exact (i v).elim (fun a => j (v.push a)) (fun b => k (v.push b))
  | absurd _ i => exact False.elim (i v)
  | trivial => trivial
  | em a => exact Classical.em a
  | iff _ _ i j => exact ⟨i v,j v⟩
  | forward _ i => exact (i v).mp
  | backward _ i => exact (i v).mpr
  | gen _ i | big _ i | family _ i | sectionFn _ i | target _ i | operations _ i | constructorFn _ i => exact fun x => i x v
  | inst _ x i | useBig _ x i | atFamily _ x i | atSection _ x i
  | atConstructor _ x i | atTarget _ x i | atOperation _ x i => exact i v x
  | witness x _ i | hide x _ i => exact ⟨x,i v⟩
  | unpack _ _ i j | openBig _ _ i j =>
    obtain ⟨x,h⟩ := i v
    exact j x (v.push h)
  | refl | reflTarget => rfl
  | subst P _ _ i j | substTarget P _ _ i j => exact Eq.ndrec (motive := P) (j v) (i v)
  | eqInd P _ i => intro y e; cases e; exact i v
  | funExt _ i | extFamily _ i | extTarget _ i | predExt _ i => exact funext (i v)
  | propExt _ i => exact propext (i v)
  | trueNeFalse | nilCons => simp
  | listInd P _ _ z s =>
    intro xs
    induction xs with
    | nil => exact z v
    | cons x xs ih => exact s x xs (v.push ih)
  | make R i s _ _ a k => exact R.introduce i s (a v) (fun p => k p v)
  | induction R C _ step =>
    exact R.induct (C := C) (fun i s a h k => step i s (((v.push a).push h).push k))
  | dataInd R C _ step => exact R.casesInd C (fun i s a f h => step i s a f (v.push h))
  | ltSucc a => exact Nat.lt_succ_self a
  | ltTrans _ _ i j => exact Nat.lt_trans (i v) (j v)
  | modLt a k => exact Nat.mod_lt a (Nat.succ_pos k)
  | unfoldFix wf body x => exact wf.fix_eq body x
  | wfInd wf C _ step => exact fun x => wf.induction x (fun y h => step y (v.push h))
  | quotient _ _ _ _ i => exact Quot.sound (i v)
  | quotInd _ _ i => exact fun q => Quot.ind (fun x => i x v) q
  | unique _ _ i j => exact Cmd.deterministic (i v) (j v)
  | inclusion _ _ ok => exact Portable.Sub.sound ok
  | program _ M ok => exact Portable.Deriv.sound ok M

theorem check (d : Judgment [] p) : p := d.sound (by simp [Valid])
theorem consistent : ¬ Nonempty (Judgment.{u,v} [] False) := fun ⟨d⟩ => d.check

variable {A : Type u} {x y z : A}
def symm (e : D.{u} Γ (x = y)) : D.{u} Γ (y = x) := .subst (· = x) e (.refl x)
def trans (d : D.{u} Γ (x = y)) (e : D.{u} Γ (y = z)) : D.{u} Γ (x = z) :=
  .subst (x = ·) e d
def congr (f : A → B) (e : D.{u} Γ (x = y)) : D.{u} Γ (f x = f y) :=
  .subst (fun a => f x = f a) e (.refl _)
def congrTarget {A B : Type v} {x y : A} (f : A → B) (e : Judgment.{u,v} Γ (x = y)) :
    Judgment.{u,v} Γ (f x = f y) :=
  .substTarget (fun a => f x = f a) e (.reflTarget _)
end Judgment
end ProofSTT.Math
