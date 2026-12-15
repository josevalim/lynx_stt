import ProofSTT.Foundation.Universe.Pure.Labels

/-!
Numerals represent the complete runtime trees. A mixed pair uses a
non-numeral tag. Abstract values map to the remaining non-pair leaves.
-/
namespace ProofSTT.Foundation.Universe.Pure
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Omega.Pure (Small data ClosedAt)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)

def low (x : Obj.{u}) := ∃ v, x = runtime v

theorem node_low : low (node x y) ↔ low x ∧ low y := by
  constructor
  · rintro ⟨v,h⟩
    cases v <;> first | exact (node_atom h).elim | skip
    obtain ⟨rfl,rfl⟩ := node_eq.mp h
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro ⟨⟨v,rfl⟩,⟨w,rfl⟩⟩; exact ⟨.cons v w,rfl⟩

noncomputable def tag (x y : Obj.{u}) := node (num 1) (node x y)

open Classical in
noncomputable def combine (x t : Obj.{u}) :=
  if p : low x then serial (Classical.choose p) else t

theorem combine_rt (v : Val) (t : Obj.{u}) : combine (runtime v) t = serial v := by
  have p : low (runtime.{u} v) := ⟨_,rfl⟩
  rw [combine,dite_eq_left p,(runtime_inj (Classical.choose_spec p)).symm]

noncomputable def raw (c : Hereditary U) : Shape.{u} → Obj.{u}
  | .leaf v _ => serial v
  | .family I f => anonymous c (name (.family I f))
  | .pair a b => combine (name (.pair a b)) (tag (raw c a) (raw c b))

include c

theorem congruent (a z : Shape.{u}) (m : Shape.same a z) : raw c a = raw c z := by
  have e := name_eq.mpr m
  induction a generalizing z with
  | leaf v h =>
    cases z with
    | leaf w k => exact congrArg serial (show v = w from m)
    | _ => contradiction
  | family =>
    cases z with
    | family => exact congrArg (anonymous c) e
    | _ => contradiction
  | pair a b l r =>
    cases z with
      | pair x y =>
        rw [raw,raw,e,l _ m.1 (name_eq.mpr m.1),r _ m.2 (name_eq.mpr m.2)]
      | _ => contradiction

noncomputable def enc (c : Hereditary U) (x) := raw c (rep x)

theorem enc_name (s) : enc c (name s) = raw c s := congruent c _ _ (rep_name _)

theorem enc_code (h : codes x) : enc c x = anonymous c x := by
  obtain ⟨_,I,f,_,rfl⟩ := h; exact enc_name c _

theorem enc_node (x y) : enc c (node x y) = combine (node x y) (tag (enc c x) (enc c y)) :=
  enc_name c _

theorem enc_runtime (v : Val) : enc c (runtime v) = serial v := by
  cases v with
  | cons a b => rw [runtime,enc_node]; exact combine_rt (.cons a b) _
  | _ => exact enc_name c _

theorem enc_high (h : ¬ low (node x y)) :
    enc c (node x y) = tag (enc c x) (enc c y) := by
  rw [enc_node,combine,dite_eq_right h]

theorem not_num (h : ¬ low x) (i) : enc c x ≠ num i := by
  intro e
  induction x using structural with
  | l v p => exact h ⟨v,atom_runtime v p⟩
  | p a b =>
    rw [enc_high c h,tag] at e
    cases i with
    | zero => exact node_atom e
    | succ i =>
      have t : num.{u} 1 = num 0 := (node_eq.mp e).1
      exact Nat.one_ne_zero (num_eq.mp t)
  | g I f =>
    have p : codes (group f) := ⟨_,isGroup _⟩
    rw [enc_code c p] at e
    have k := letter_free c p; rw [e] at k
    cases i with
    | zero => exact k.2 rfl
    | succ i => exact k.1 (at_node.mpr ⟨trivial,trivial⟩)

theorem at_serial {v} : enc c x = serial v ↔ x = runtime v := by
  constructor
  · intro h
    obtain ⟨w,rfl⟩ := (show low x from Classical.byContradiction fun k => not_num c k _ h)
    rw [enc_runtime,serial,serial,num_eq,Algebra.Upper.value_eq] at h; rw [h]
  · rintro rfl; exact enc_runtime c _

theorem enc_domain (h : domain U x) : domain U (enc c x) := by
  induction x using structural with
  | l v p => rw [atom_runtime,enc_runtime]; exact at_num c _
  | p a b l r =>
    by_cases t : low (node a b)
    · obtain ⟨_,e⟩ := t; rw [e,enc_runtime]; exact at_num c _
    rw [enc_high c t]
    exact paired c.toClosed (at_num c _) (paired c.toClosed
      (l (c.unpack h).1) (r (c.unpack h).2))
  | g I f =>
    have p : codes (group f) := ⟨_,isGroup _⟩
    rw [enc_code c p,letter_in c p]; exact c.recognize h p

end ProofSTT.Foundation.Universe.Pure
