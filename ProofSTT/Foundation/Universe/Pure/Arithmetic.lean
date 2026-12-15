import ProofSTT.Foundation.Universe.Relative.Eliminate

/-!
The numeric machine encoding at Ω uses two fixed points on triples.
Both graphs are already contained in the runtime portion of every
stratum. This validates the very same syntax locally.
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
open Omega.Pure (op sumOf times)

noncomputable def triple (i j k : Nat) := node (node (num.{u} i) (num j)) (num k)
noncomputable abbrev bindNum (n : Nat) (ρ : Env.{u}) := push (one (num n)) ρ

include c

theorem at_num (n) : domain U (num n) := all_runtime c.toClosed _
theorem at_triple (i j k) : domain U (triple i j k) :=
  paired c.toClosed (paired c.toClosed (at_num c _) (at_num c _)) (at_num c _)

theorem numeral_var (n) (ρ : Env.{u}) :
    within (domain U) (bindNum n ρ) (.var 0) = one (num n) := mask ((one_le ..).mpr (at_num c n))

omit c in
theorem unary {j} (h : within (domain U) ρ a = one (num j)) :
    within (domain U) ρ (.prod truth a) = one (num (j+1)) := by
  rw [within,h]; exact product_one _ _

omit c in
theorem num_exists (p : Obj.{u} → Prop) :
    (∃ x, numerals x ∧ p x) ↔ ∃ i, p (num i) := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,h⟩; exact ⟨_,num_in i,h⟩

theorem layer_at (ρ : Env.{u}) (t : A ⊑ domain U) (z : Obj.{u}) (start : Nat → Nat)
    (step : Nat → Nat → Nat → Nat)
    (zero : ∀ ρ i, within (domain U) (bindNum i ρ) a = one (num (start i)))
    (next : ∀ ρ i j k, within (domain U) (bindNum k (bindNum j (bindNum i ρ))) b =
      one (num (step i j k))) :
    within (domain U) (push A ρ) (Omega.Pure.layer a b) z ↔
      (∃ i, z = triple i 0 (start i)) ∨
      ∃ i j k, A (triple i j k) ∧ z = triple i (j+1) (step i j k) := by
  have nums (σ : Env.{u}) :
      within (domain U) σ Omega.Reduction.numerals = numerals := local_numbers c
  simp only [Omega.Pure.layer,within,truth,nums,Ty.join,Ty.meet,and_assoc,num_exists]
  apply or_congr
  · apply exists_congr; intro i
    have e := zero (push A ρ) i
    unfold bindNum at e
    rw [e,push,mask ((one_le ..).mpr (at_num c i)),product_one,product_one]; rfl
  · apply exists_congr; intro i
    apply exists_congr; intro j
    apply exists_congr; intro k
    let σ := bindNum j (bindNum i (push A ρ))
    have e : within (domain U) σ (.prod (.var 1) (.var 0)) = one (node (num i) (num j)) := by
      simp only [σ,bindNum,within,push,mask ((one_le ..).mpr (at_num c i)),
        mask ((one_le ..).mpr (at_num c j)),product_one]
    have q := local_fiber (a := .var 2) c e
    simp only [σ,bindNum,within,push,mask t] at q
    have r := next (push A ρ) i j k
    unfold bindNum at r
    rw [q,r]
    simp only [push,mask ((one_le ..).mpr (at_num c i)),mask ((one_le ..).mpr (at_num c j)),
      product_one]
    rfl

theorem graph (ρ : Env.{u}) (z : Obj.{u}) (f : Nat → Nat → Nat)
    (step : Nat → Nat → Nat → Nat)
    (eq : ∀ i j, step i j (f i j) = f i (j+1))
    (zero : ∀ ρ i, within (domain U) (bindNum i ρ) a = one (num (f i 0)))
    (next : ∀ ρ i j k, within (domain U) (bindNum k (bindNum j (bindNum i ρ))) b =
      one (num (step i j k))) :
    within (domain U) ρ (op a b) z ↔ ∃ i j, z = triple i j (f i j) := by
  rw [op,local_mu c]
  constructor
  · intro h
    let X : Subset.{u} := fun z => ∃ i j, z = triple i j (f i j)
    have t : X ⊑ domain U := by rintro _ ⟨i,j,rfl⟩; apply at_triple c
    apply h X t
    intro x m
    rcases (layer_at c ρ t x _ step zero next).mp m with ⟨i,rfl⟩|⟨i,j,k,⟨l,m,e⟩,rfl⟩
    · exact ⟨i,0,rfl⟩
    · simp [triple] at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      exact ⟨i,j+1,by rw [eq]⟩
  · rintro ⟨i,j,rfl⟩ X t h
    induction j with
    | zero => exact h _ ((layer_at c ρ t _ _ step zero next).mpr (.inl ⟨i,rfl⟩))
    | succ j ih => exact h _ ((layer_at c ρ t _ _ step zero next).mpr (.inr ⟨i,j,_,ih,by rw [eq]⟩))

theorem compute {i j} (r : Term) (f : Nat → Nat → Nat)
    (k : ∀ z, within (domain U) ρ r z ↔ ∃ i j, z = triple i j (f i j))
    (l : within (domain U) ρ a = one (num i)) (m : within (domain U) ρ b = one (num j)) :
    within (domain U) ρ (Term.fiber r (.prod a b)) = one (num (f i j)) := by
  have u : within (domain U) ρ (.prod a b) = one (node (num i) (num j)) := by
    rw [within,l,m,product_one]
  rw [local_fiber c u]
  funext z; simp [fiber,k,triple,one,and_assoc]

theorem plus {i j} (l : within (domain U) ρ a = one (num i))
    (m : within (domain U) ρ b = one (num j)) :
    within (domain U) ρ (sumOf a b) = one (num (i+j)) := by
  apply compute c _ Nat.add _ l m
  intro z
  exact graph c ρ z Nat.add (fun _ _ k => k+1) (fun _ _ => rfl)
    (fun _ _ => numeral_var c _ _) (fun _ _ _ _ => unary (numeral_var c _ _))

theorem multiply {i j} (l : within (domain U) ρ a = one (num i))
    (m : within (domain U) ρ b = one (num j)) :
    within (domain U) ρ (Term.fiber times (.prod a b)) = one (num (i*j)) := by
  apply compute c _ Nat.mul _ l m
  intro z
  exact graph c ρ z Nat.mul (fun i _ k => k+i) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ i _ _ => plus c (numeral_var c _ _) (mask ((one_le ..).mpr (at_num c i))))

end ProofSTT.Foundation.Universe.Pure
