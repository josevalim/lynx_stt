import ProofSTT.Foundation.Omega.Pure.Labels
import ProofSTT.Foundation.Omega.Reduction.Syntax
import ProofSTT.Algebra.Upper

/-!
Runtime trees, abstract labels and mixed trees get disjoint codes.
A mixed node has a nonzero head, so cannot be a unary numeral.
-/
namespace ProofSTT.Foundation.Omega.Pure
open Ty Reduction
open Algebra.Upper (value value_eq)

def tag (x y : Obj) := Obj.pair (num 1) (.pair x y)
def serial (v : Val) := num (value v)

theorem low {z} (h : height z = 0) : z = runtime (erase z) := by
  induction z with
  | base v e => cases v <;> first | rfl | contradiction
  | box => contradiction
  | pair a b p q =>
    rw [height] at h
    exact congr (congrArg Obj.pair (p (by omega))) (q (by omega))

noncomputable def code : Obj → Obj
  | .base v _ => serial v
  | .box i X => anonymous ⟨i,X⟩
  | .pair x y =>
    if max (height x) (height y) = 0 then serial (.cons (erase x) (erase y))
    else tag (code x) (code y)

@[simp] theorem code_runtime (v : Val) : code (runtime v) = serial v := by
  cases v with
  | cons a b => simp [runtime,code]
  | _ => rfl

theorem code_low {z} (h : height z = 0) : code z = serial (erase z) := by
  exact (congrArg code (low h)).trans (code_runtime _)

theorem code_pair {x y} (h : height (.pair x y) ≠ 0) :
    code (.pair x y) = tag (code x) (code y) := ite_eq_right h

theorem not_num {x} (h : height x ≠ 0) (n) : code x ≠ num n := by
  intro k
  cases x with
  | base => exact h rfl
  | box i X =>
    have u : unused (code (.box i X)) := label_frame.into _
    rw [k] at u
    cases n
    · exact u.2 rfl
    · exact u.1
  | pair x y =>
    rw [code_pair h] at k
    cases n
    · contradiction
    · exact absurd (num_eq.mp (show num 1 = num 0 from (Obj.pair.inj k).1)) (by decide)

theorem at_serial {x v} : code x = serial v ↔ x = runtime v := by
  constructor
  · intro h
    have d : height x = 0 := Classical.byContradiction fun k => not_num k _ h
    rw [code_low d,serial,serial,num_eq,value_eq] at h
    exact (low d).trans (congrArg runtime h)
  · rintro rfl; exact code_runtime _

theorem code_inj : Function.Injective code := by
  intro x y
  induction x generalizing y with
  | base v h =>
    intro e
    exact (low (z := .base v h) rfl).trans (at_serial.mp e.symm).symm
  | box i X =>
    intro e
    have leaf : Atom (code y) := e ▸ (show Atom (code (.box i X)) from (label_frame.into _).1)
    have h : height y ≠ 0 := fun k =>
      not_num (x := .box i X) (by simp [height]) _ (e.trans (code_low k))
    cases y with
    | base => exact False.elim (h rfl)
    | pair => rw [code_pair h] at leaf; contradiction
    | box j Y =>
      have q : (⟨i,X⟩ : Boxes) = ⟨j,Y⟩ := label_frame.inj e
      cases q; rfl
  | pair a b l r =>
    intro e
    by_cases m : height (.pair a b) = 0
    · exact (low m).trans (at_serial.mp (e.symm.trans (code_low m))).symm
    have h : height y ≠ 0 := fun k => not_num m _ (e.trans (code_low k))
    rw [code_pair m] at e
    cases y with
    | base => exact False.elim (h rfl)
    | box i X =>
      have p : Atom (code (.box i X)) := (label_frame.into _).1
      rw [← e] at p; contradiction
    | pair x y =>
      rw [code_pair h] at e
      obtain ⟨p,q⟩ := Obj.pair.inj (Obj.pair.inj e).2
      exact congr (congrArg Obj.pair (l p)) (r q)

def represented := image code any

theorem code_frame : Frame code represented :=
  ⟨code_inj,fun x => ⟨x,trivial,rfl⟩,fun _ ⟨x,_,e⟩ => ⟨x,e⟩⟩

end ProofSTT.Foundation.Omega.Pure
