import STT.Domain

/-!
# Unfolding recursive types

Syntactic facts about type substitution used by the completeness proof for recursive data types:
closed types are unaffected by renaming and substitution, guarded recursion keeps the Boolean
height of a type when it is unfolded, and unfolding a closed `μ` in an environment of closed types
is the same as extending the environment (`open1_tup`).
-/

namespace STT
namespace Ty

/-- All type variables are below `n`. -/
def tfree : Nat → Ty → Bool
  | n, .tvar X => decide (X < n)
  | n, .prod A B | n, .arr A B | n, .or A B | n, .big A B => A.tfree n && B.tfree n
  | n, .not A => A.tfree n
  | n, .mu A => A.tfree (n + 1)
  | _, _ => true

/-- The type variable `X` does not occur. -/
def nocc : Nat → Ty → Bool
  | X, .tvar Y => Y != X
  | X, .prod A B | X, .arr A B | X, .or A B | X, .big A B => A.nocc X && B.nocc X
  | X, .not A => A.nocc X
  | X, .mu A => A.nocc (X + 1)
  | _, _ => true

/-- `X` occurs only under a product (or an arrow): recursion through `X` is guarded. -/
def grd : Nat → Ty → Bool
  | X, .tvar Y => Y != X
  | X, .or A B => A.grd X && B.grd X
  | X, .not A => A.grd X
  | X, .mu A => A.grd (X + 1)
  | _, _ => true

/-- Recursive data types: data formers, positive guarded recursion. -/
def rdt : Ty → Bool
  | .atom _ | .atoms | .num _ | .ints | .empty | .univ _ | .tvar _ => true
  | .prod A B | .or A B => A.rdt && B.rdt
  | .not A => A.rdt
  | .mu A => A.rdt && A.pol true 0 && A.grd 0
  | .arr .empty (.not .empty) => true
  | _ => false

/-- Boolean height, counting the unfolding of `μ`. -/
def bh : Ty → Nat
  | .or A B => max A.bh B.bh + 1
  | .not A => A.bh + 1
  | .mu A => A.bh + 1
  | _ => 1

/-- `n` nested liftings of a substitution. -/
def tupN : Nat → (Nat → Ty) → Nat → Ty
  | 0, σ => σ
  | k + 1, σ => tup (tupN k σ)

end Ty

open Ty

/-! ## Closed types -/

theorem trename_tfree : ∀ (A : Ty) (n : Nat) (r : Nat → Nat), A.tfree n = true →
    (∀ i < n, r i = i) → A.trename r = A := by
  intro A
  induction A with
  | tvar X =>
    intro n r h hrr
    simp only [tfree, decide_eq_true_eq] at h
    simp [trename, hrr X h]
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb | big A B iha ihb =>
    intro n r h hrr
    simp only [tfree, Bool.and_eq_true] at h
    simp [trename, iha n r h.1 hrr, ihb n r h.2 hrr]
  | not A ih => intro n r h hrr; simp only [tfree] at h; simp [trename, ih n r h hrr]
  | mu A ih =>
    intro n r h hrr
    simp only [tfree] at h
    simp only [trename, Ty.mu.injEq]
    exact ih (n + 1) _ h fun i hi => by
      cases i with
      | zero => rfl
      | succ i => simp [up, hrr i (by omega)]
  | _ => intros; rfl

theorem tsub_tfree : ∀ (A : Ty) (n : Nat) (σ : Nat → Ty), A.tfree n = true →
    (∀ i < n, σ i = .tvar i) → A.tsub σ = A := by
  intro A
  induction A with
  | tvar X =>
    intro n σ h hσ
    simp only [tfree, decide_eq_true_eq] at h
    simp [tsub, hσ X h]
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb =>
    intro n σ h hσ
    simp only [tfree, Bool.and_eq_true] at h
    simp [tsub, iha n σ h.1 hσ, ihb n σ h.2 hσ]
  | big A B iha ihb =>
    intro n σ h hσ
    simp only [tfree, Bool.and_eq_true] at h
    simp only [tsub, iha n σ h.1 hσ, Ty.big.injEq, true_and]
    exact ihb n _ h.2 fun i hi => by rw [hσ i hi]; rfl
  | not A ih => intro n σ h hσ; simp only [tfree] at h; simp [tsub, ih n σ h hσ]
  | mu A ih =>
    intro n σ h hσ
    simp only [tfree] at h
    simp only [tsub, Ty.mu.injEq]
    exact ih (n + 1) _ h fun i hi => by
      cases i with
      | zero => rfl
      | succ i => simp only [tup, hσ i (by omega)]; rfl
  | _ => intros; rfl

theorem tfree_mono : ∀ (A : Ty) {n m : Nat}, A.tfree n = true → n ≤ m → A.tfree m = true := by
  intro A
  induction A with
  | tvar X => intro n m h hle; simp only [tfree, decide_eq_true_eq] at h ⊢; omega
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb | big A B iha ihb =>
    intro n m h hle
    simp only [tfree, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1 hle, ihb h.2 hle⟩
  | not A ih => intro n m h hle; exact ih h hle
  | mu A ih => intro n m h hle; exact ih h (by omega)
  | _ => intros; rfl

/-- A type whose variables are below `n` has no occurrence of `X ≥ n`. -/
theorem nocc_of_tfree : ∀ (A : Ty) {n X : Nat}, A.tfree n = true → n ≤ X →
    A.nocc X = true ∧ A.grd X = true ∧ ∀ p, A.pol p X = true := by
  intro A
  induction A with
  | tvar Y =>
    intro n X h hle
    simp only [tfree, decide_eq_true_eq] at h
    have : Y ≠ X := by omega
    simp [nocc, grd, pol, this]
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb | big A B iha ihb =>
    intro n X h hle
    simp only [tfree, Bool.and_eq_true] at h
    obtain ⟨a₁, a₂, a₃⟩ := iha h.1 hle
    obtain ⟨b₁, b₂, b₃⟩ := ihb h.2 hle
    simp [nocc, grd, pol, a₁, a₂, a₃, b₁, b₂, b₃]
  | not A ih =>
    intro n X h hle
    obtain ⟨a₁, a₂, a₃⟩ := ih h hle
    simp [nocc, grd, pol, a₁, a₂, a₃]
  | mu A ih =>
    intro n X h hle
    obtain ⟨a₁, a₂, a₃⟩ := ih (n := n + 1) (X := X + 1) h (by omega)
    simp [nocc, grd, pol, a₁, a₂, a₃]
  | _ => intros; simp [nocc, grd, pol]

theorem tfree_closed {A : Ty} (h : A.tfree 0 = true) (n : Nat) : A.tfree n = true :=
  tfree_mono A h (Nat.zero_le _)

/-! ## Lifting a substitution -/

theorem tupN_lt : ∀ (k : Nat) (σ : Nat → Ty) (X : Nat), X < k → tupN k σ X = .tvar X
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, σ, 0, _ => rfl
  | k + 1, σ, X + 1, h => by
    simp only [tupN, tup]
    rw [tupN_lt k σ X (by omega)]
    rfl

theorem tupN_closed : ∀ (k : Nat) (σ : Nat → Ty) (j : Nat), (σ j).tfree 0 = true →
    tupN k σ (k + j) = σ j
  | 0, σ, j, _ => by simp [tupN]
  | k + 1, σ, j, h => by
    simp only [tupN]
    rw [show k + 1 + j = (k + j) + 1 by omega]
    simp only [tup]
    rw [tupN_closed k σ j h]
    exact trename_tfree _ 0 _ h (fun _ h => absurd h (Nat.not_lt_zero _))

/-- The substitution of `open1`. -/
def openS (P : Ty) : Nat → Ty
  | 0 => P
  | X + 1 => .tvar X

theorem rdt_arr {A B : Ty} (h : (Ty.arr A B).rdt = true) : A = .empty ∧ B = .not .empty := by
  cases A <;> try simp [rdt] at h
  cases B <;> try simp [rdt] at h
  rename_i C; cases C <;> simp_all [rdt]

theorem open1_eq (A P : Ty) : A.open1 P = A.tsub (openS P) := by
  unfold open1; congr 1

/-- **Unfolding commutes with closed substitution.** With `σ` and `P` closed, substituting under
the binder and then unfolding with `P` is substituting `P` for the bound variable directly. -/
theorem tsub_tupN : ∀ (A : Ty), A.rdt = true → ∀ (k : Nat) (σ : Nat → Ty) (P : Ty),
    (∀ j, (σ j).tfree 0 = true) → P.tfree 0 = true →
    (A.tsub (tupN (k + 1) σ)).tsub (tupN k (openS P)) = A.tsub (tupN k (cons P σ)) := by
  intro A
  induction A with
  | tvar X =>
    intro _ k σ P hσ hP
    simp only [tsub]
    rcases Nat.lt_or_ge X k with h | h
    · rw [tupN_lt (k + 1) σ X (by omega), tsub, tupN_lt k _ X h, tupN_lt k _ X h]
    · obtain ⟨j, rfl⟩ : ∃ j, X = k + j := ⟨X - k, by omega⟩
      cases j with
      | zero =>
        have e1 : tupN (k + 1) σ (k + 0) = .tvar k := tupN_lt (k + 1) σ k (by omega)
        rw [e1]
        show tupN k (openS P) (k + 0) = tupN k (cons P σ) (k + 0)
        rw [tupN_closed k (openS P) 0 hP, tupN_closed k (cons P σ) 0 hP]
        rfl
      | succ j =>
        rw [show k + (j + 1) = (k + 1) + j by omega, tupN_closed (k + 1) σ j (hσ j)]
        rw [tsub_tfree _ 0 _ (hσ j) (fun _ h => absurd h (Nat.not_lt_zero _))]
        rw [show k + 1 + j = k + (j + 1) by omega, tupN_closed k (cons P σ) (j + 1) (hσ j)]
        rfl
  | prod A B iha ihb | or A B iha ihb =>
    intro h k σ P hσ hP
    simp only [rdt, Bool.and_eq_true] at h
    simp [tsub, iha h.1 k σ P hσ hP, ihb h.2 k σ P hσ hP]
  | arr A B =>
    intro h k σ P hσ hP
    obtain ⟨rfl, rfl⟩ := rdt_arr h
    rfl
  | not A ih =>
    intro h k σ P hσ hP
    simp only [rdt] at h
    simp [tsub, ih h k σ P hσ hP]
  | mu A ih =>
    intro h k σ P hσ hP
    simp only [rdt, Bool.and_eq_true] at h
    simp only [tsub, Ty.mu.injEq]
    exact ih h.1.1 (k + 1) σ P hσ hP
  | big => intro h; simp [rdt] at h
  | sing => intro h; simp [rdt] at h
  | el => intro h; simp [rdt] at h
  | val => intro h; simp [rdt] at h
  | _ => intros; rfl

/-- Unfolding a closed `μ`: `(A.tsub (tup σ)).open1 P = A.tsub (P ⊳ σ)`. -/
theorem open1_tup {A : Ty} (h : A.rdt = true) {σ : Nat → Ty} {P : Ty}
    (hσ : ∀ j, (σ j).tfree 0 = true) (hP : P.tfree 0 = true) :
    (A.tsub (tup σ)).open1 P = A.tsub (cons P σ) := by
  have := tsub_tupN A h 0 σ P hσ hP
  simp only [tupN] at this
  rw [open1_eq]
  exact this

/-! ## Heights and well-formedness under substitution -/

theorem bh_trename : ∀ (A : Ty) (r : Nat → Nat), (A.trename r).bh = A.bh := by
  intro A
  induction A with
  | or A B iha ihb => intro r; simp [trename, bh, iha, ihb]
  | not A ih => intro r; simp [trename, bh, ih]
  | mu A ih => intro r; simp [trename, bh, ih]
  | _ => intros; rfl

/-- Substitution keeps the height when it only replaces guarded variables by non-tvars. -/
theorem bh_tsub : ∀ (A : Ty) (σ : Nat → Ty), (∀ Y, A.grd Y = false → (σ Y).bh = 1) →
    (A.tsub σ).bh = A.bh := by
  intro A
  induction A with
  | tvar X => intro σ h; exact h X (by simp [grd])
  | or A B iha ihb =>
    intro σ h
    simp only [tsub, bh]
    rw [iha σ fun Y hY => h Y (by simp [grd, hY]), ihb σ fun Y hY => h Y (by simp [grd, hY])]
  | not A ih =>
    intro σ h
    simp only [tsub, bh]
    rw [ih σ fun Y hY => h Y (by simp [grd, hY])]
  | mu A ih =>
    intro σ h
    simp only [tsub, bh]
    rw [ih (tup σ) fun Y hY => by
      cases Y with
      | zero => rfl
      | succ Y => simp only [tup]; rw [bh_trename]; exact h Y (by simp [grd, hY])]
  | _ => intros; rfl

/-- Substituting closed types for the variables above `k` keeps polarity at `k`. -/
theorem pol_tupN : ∀ (A : Ty), A.rdt = true → ∀ (k : Nat) (p : Bool) (σ : Nat → Ty),
    (∀ j, (σ j).tfree 0 = true) → A.pol p k = true → (A.tsub (tupN (k + 1) σ)).pol p k = true := by
  intro A
  induction A with
  | tvar X =>
    intro _ k p σ hσ h
    simp only [tsub]
    rcases Nat.lt_or_ge X (k + 1) with hX | hX
    · rw [tupN_lt _ σ X hX]; exact h
    · obtain ⟨j, rfl⟩ : ∃ j, X = k + 1 + j := ⟨X - (k + 1), by omega⟩
      rw [tupN_closed _ σ j (hσ j)]
      exact ((nocc_of_tfree _ (hσ j) (Nat.zero_le k)).2.2 p)
  | prod A B iha ihb | or A B iha ihb =>
    intro h k p σ hσ hp
    simp only [rdt, Bool.and_eq_true] at h
    simp only [pol, Bool.and_eq_true] at hp
    simp [tsub, pol, iha h.1 k p σ hσ hp.1, ihb h.2 k p σ hσ hp.2]
  | arr A B =>
    intro h k p σ hσ hp
    obtain ⟨rfl, rfl⟩ := rdt_arr h
    rfl
  | not A ih =>
    intro h k p σ hσ hp
    simp only [rdt] at h
    simp only [pol] at hp
    simp [tsub, pol, ih h k (!p) σ hσ hp]
  | mu A ih =>
    intro h k p σ hσ hp
    simp only [rdt, Bool.and_eq_true] at h
    simp only [pol] at hp
    simp only [tsub, pol]
    exact ih h.1.1 (k + 1) p σ hσ hp
  | big => intro h; simp [rdt] at h
  | sing => intro h; simp [rdt] at h
  | el => intro h; simp [rdt] at h
  | val => intro h; simp [rdt] at h
  | _ => intros; simp_all [tsub, pol]

/-- Substituting closed types for the variables above `k` leaves only variables below `k`. -/
theorem tfree_tupN : ∀ (A : Ty), A.rdt = true → ∀ (k : Nat) (σ : Nat → Ty),
    (∀ j, (σ j).tfree 0 = true) → (A.tsub (tupN k σ)).tfree k = true := by
  intro A
  induction A with
  | tvar X =>
    intro _ k σ hσ
    simp only [tsub]
    rcases Nat.lt_or_ge X k with hX | hX
    · rw [tupN_lt _ σ X hX]; simp [tfree, hX]
    · obtain ⟨j, rfl⟩ : ∃ j, X = k + j := ⟨X - k, by omega⟩
      rw [tupN_closed _ σ j (hσ j)]
      exact tfree_closed (hσ j) k
  | prod A B iha ihb | or A B iha ihb =>
    intro h k σ hσ
    simp only [rdt, Bool.and_eq_true] at h
    simp [tsub, tfree, iha h.1 k σ hσ, ihb h.2 k σ hσ]
  | arr A B =>
    intro h k σ hσ
    obtain ⟨rfl, rfl⟩ := rdt_arr h
    rfl
  | not A ih => intro h k σ hσ; simp only [rdt] at h; simp [tsub, tfree, ih h k σ hσ]
  | mu A ih =>
    intro h k σ hσ
    simp only [rdt, Bool.and_eq_true] at h
    simp only [tsub, tfree]
    exact ih h.1.1 (k + 1) σ hσ
  | big => intro h; simp [rdt] at h
  | sing => intro h; simp [rdt] at h
  | el => intro h; simp [rdt] at h
  | val => intro h; simp [rdt] at h
  | _ => intros; rfl

end STT
