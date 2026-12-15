import ProofSTT.Foundation.Omega.Reduction.Permutation
import ProofSTT.Foundation.Omega.Ladder

/-!
The anonymous presentation, as a finite formula. No occurrence of
the box constructor is needed, including to specify the base domain.
-/
namespace ProofSTT.Foundation.Omega.Reduction
open Term Ty

def base := collect (notP (inc (.arr .bot .bot) (.arr (.var 0) .bot)))
def numerals := Term.mu (.join truth (.prod truth (.var 0)))
def pairs := Term.prod top top
def atoms := Term.neg pairs
def step (j : Term) := Term.prod truth j
def layer (l j : Term) := fiber l j
def cover (l : Term) := inc atoms (.iUnion numerals (layer l.up (.var 0)))
def separate (l : Term) :=
  let a := layer l.up.up (.var 1)
  let b := layer l.up.up (.var 0)
  every numerals (every numerals
    (imp (notP (eqv (.var 1) (.var 0))) (inc a (.neg b))))
def pairing (l : Term) :=
  let a := layer l.up (.var 0)
  every numerals (eqv (.meet a pairs) (.prod a a))
def leaves (l j : Term) := Term.meet atoms (layer l (step j))
def bounded (l e : Term) := every numerals (every (leaves l.up (.var 0))
  (inc (fiber e.up.up (.var 0)) (layer l.up.up (.var 1))))
def label (l e j x : Term) :=
  refineBy (leaves l j) (eqv (fiber e.up (.var 0)) x.up)
def full (l e : Term) :=
  every numerals (forSets (layer l.up (.var 0))
    (single (label l.up.up e.up.up (.var 1) (.var 0))))
def structureOf (l e : Term) :=
  Term.meet (eqv (layer l truth) base)
    (.meet (cover l) (.meet (separate l) (.meet (pairing l)
      (.meet (bounded l e) (full l e)))))

def rebox (l e a : Term) :=
  Term.iUnion numerals (label l.up e.up (.var 0) (.meet (layer l.up (.var 0)) a.up))

def row (S : Subset) (x y : Obj) := S (.pair x y)
def levels (S : Subset) (i : Nat) := row S (num i)
def namesTable : Subset
  | .pair x y => contents x y
  | _ => False

theorem standard_levels : levels spec = carrier := by
  funext i z; apply propext
  constructor
  · rintro ⟨j,x,k⟩
    obtain ⟨m,e⟩ := Obj.pair.inj k
    obtain rfl := num_eq.mp m; exact ⟨x,e⟩
  · rintro ⟨x,rfl⟩; exact ⟨_,x,rfl⟩

theorem standard_rows : row namesTable = contents := rfl

theorem eval_base (ρ : Env) : eval ρ base = carrier 0 := by
  funext z; apply propext
  rw [base,eval_collect,holds_not,holds_inc,eval_arr,eval_arr,eval_bot,eval_var,push]
  change ¬spread (i := 0) (ordinary empty empty) ⊑
    spread (i := 0) (ordinary (slice 0 (one z)) empty) ↔ _
  constructor
  · intro k
    apply Classical.byContradiction; intro d
    have e : slice 0 (one z) = empty := by
      funext x; exact propext ⟨fun m => d ⟨x,Eq.symm m⟩,fun h => False.elim h⟩
    rw [e] at k; exact k (Ty.refl _)
  · rintro ⟨x,rfl⟩ k
    let f := Val.closure .nil []
    have m : ordinary empty empty f := by rw [ordinary.empty_domain]; trivial
    have p : slice 0 (spread (i := 0) (ordinary (slice 0 (one (embed 0 x))) empty)) f :=
      k _ ⟨_,m,rfl⟩
    rw [slice_spread] at p
    exact (p.2 x rfl).2 .nil ⟨2,rfl⟩

theorem eval_numerals (ρ : Env) (v) : eval ρ numerals v ↔ ∃ i, v = num i := by
  rw [numerals,eval_mu]
  constructor
  · intro k
    apply k (fun x => ∃ i, x = num i)
    intro z h
    rcases h with e|m
    · exact ⟨0,e⟩
    · cases z <;> try contradiction
      obtain ⟨rfl,i,rfl⟩ := m; exact ⟨i+1,rfl⟩
  · rintro ⟨i,rfl⟩ X k
    induction i with
    | zero => exact k _ (.inl rfl)
    | succ i ih => exact k _ (.inr ⟨rfl,ih⟩)

theorem eval_atoms (ρ) : eval ρ atoms = Atom := by
  funext x
  cases x <;> simp [atoms,pairs,eval_neg,eval_prod,product,Atom,Ty.neg,Ty.any]

theorem holds_nums (ρ b) : holds ρ (every numerals b) ↔
    ∀ i, holds (push (one (num i)) ρ) b := by simp [holds_every,eval_numerals]

theorem eval_row {ρ x u} (k : eval ρ x = one u) (l) :
    eval ρ (fiber l x) = row (eval ρ l) u := funext fun _ => propext (eval_fiber _ _ _ k)

theorem eval_layer {ρ j i} (k : eval ρ j = one (num i)) (l) :
    eval ρ (layer l j) = levels (eval ρ l) i := eval_row k _

theorem eval_leaves {ρ j i} (k : eval ρ j = one (num i)) (l) :
    eval ρ (leaves l j) = Atom ⋒ levels (eval ρ l) (i+1) := by
  have u : eval ρ (step j) = one (num (i+1)) := by
    rw [step,eval_prod,k,eval_truth,product_one]; rfl
  rw [leaves,eval_meet,eval_atoms,eval_layer u]

theorem eval_label {ρ j i} (k : eval ρ j = one (num i)) (l e x) :
    eval ρ (label l e j x) = names (levels (eval ρ l)) (row (eval ρ e)) i (eval ρ x) := by
  funext z; apply propext
  rw [label,eval_refine,eval_leaves k,holds_eqv,eval_row (u := z) rfl,eval_up,eval_up]
  exact and_assoc

theorem eval_rebox (ρ l e a) :
    eval ρ (rebox l e a) = boxFor (levels (eval ρ l)) (row (eval ρ e)) (eval ρ a) := by
  funext z; apply propext
  rw [rebox,eval_union]
  have at_i (i : Nat) :
      eval (push (one (num i)) ρ)
        (label l.up e.up (.var 0) (.meet (layer l.up (.var 0)) a.up)) =
      names (levels (eval ρ l)) (row (eval ρ e)) i (levels (eval ρ l) i ⋒ eval ρ a) := by
    rw [eval_label (i := i) rfl,eval_meet,eval_layer (i := i) rfl,eval_up,eval_up,eval_up]
  constructor
  · rintro ⟨x,h,t⟩
    obtain ⟨i,rfl⟩ := (eval_numerals ..).mp h
    rw [at_i] at t; exact ⟨_,t⟩
  · rintro ⟨i,h⟩; exact ⟨_,(eval_numerals ..).mpr ⟨i,rfl⟩,by rwa [at_i]⟩

end ProofSTT.Foundation.Omega.Reduction
