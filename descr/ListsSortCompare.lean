module

public import Erlang.program
public import Levels

@[expose] public section

namespace Elixir.STTDescrProofsTest.USort
open Lynx

/-! Abstract layer for `lists:usort/1` and `lists:ukeysort/2`: lists are compared by the
first element of each key (`lk`), and the merge states of OTP's merge sorts are described by
which sources remain and how they relate to the accumulated output. -/

theorem c_swap {a b : Term} : Term.compare (Term.fuel b a) b a = (Term.compare (Term.fuel a b) a b).swap :=
  Lynx.Term.compare_swap b a

theorem c_eq_symm {a b : Term} (h : Term.compare (Term.fuel a b) a b = .eq) : Term.compare (Term.fuel b a) b a = .eq :=
  Lynx.Term.compare_eq_symm h

theorem c_gt_of_lt {a b : Term} (h : Term.compare (Term.fuel a b) a b = .lt) : Term.compare (Term.fuel b a) b a = .gt :=
  Lynx.Term.compare_gt_of_lt h

theorem c_lt_of_gt {a b : Term} (h : Term.compare (Term.fuel a b) a b = .gt) : Term.compare (Term.fuel b a) b a = .lt :=
  Lynx.Term.compare_lt_of_gt h

theorem c_lt_trans {a b c : Term} (h₁ : Term.compare (Term.fuel a b) a b = .lt) (h₂ : Term.compare (Term.fuel b c) b c = .lt) :
    Term.compare (Term.fuel a c) a c = .lt := Lynx.Term.compare_lt_trans h₁ h₂

theorem c_eq_trans {a b c : Term} (h₁ : Term.compare (Term.fuel a b) a b = .eq) (h₂ : Term.compare (Term.fuel b c) b c = .eq) :
    Term.compare (Term.fuel a c) a c = .eq := Lynx.Term.compare_eq_trans h₁ h₂

theorem c_lt_eq {a b c : Term} (h₁ : Term.compare (Term.fuel a b) a b = .lt) (h₂ : Term.compare (Term.fuel b c) b c = .eq) :
    Term.compare (Term.fuel a c) a c = .lt := Lynx.Term.compare_lt_of_lt_of_eq h₁ h₂

theorem c_eq_lt {a b c : Term} (h₁ : Term.compare (Term.fuel a b) a b = .eq) (h₂ : Term.compare (Term.fuel b c) b c = .lt) :
    Term.compare (Term.fuel a c) a c = .lt := Lynx.Term.compare_lt_of_eq_of_lt h₁ h₂

theorem c_lt_le {a b c : Term} (h₁ : Term.compare (Term.fuel a b) a b = .lt) (h₂ : (Term.compare (Term.fuel b c) b c).isLE) :
    Term.compare (Term.fuel a c) a c = .lt := Lynx.Term.compare_lt_of_lt_of_isLE h₁ h₂

theorem c_le_lt {a b c : Term} (h₁ : (Term.compare (Term.fuel a b) a b).isLE) (h₂ : Term.compare (Term.fuel b c) b c = .lt) :
    Term.compare (Term.fuel a c) a c = .lt := Lynx.Term.compare_lt_of_isLE_of_lt h₁ h₂

theorem c_le_iff {a b : Term} : (Term.compare (Term.fuel a b) a b).isLE ↔ Term.compare (Term.fuel a b) a b ≠ .gt := by
  cases Term.compare (Term.fuel a b) a b <;> simp

theorem c_eq_ne_lt {a b : Term} (h : Term.compare (Term.fuel a b) a b = .eq) : Term.compare (Term.fuel a b) a b ≠ .lt := by
  simp [h]

section
variable (κ : Term → Term)

/-- The first element of `l` whose key compares equal to `s`. -/
def lk (s : Term) : List Term → Option Term
  | [] => none
  | x :: xs => if Term.compare (Term.fuel (κ x) s) (κ x) s = .eq then some x else lk s xs

/-- Two lists agree on the first element of every key. -/
def Eqv (A B : List Term) : Prop := ∀ s, lk κ s A = lk κ s B

/-- Strictly ascending keys. -/
def SA (l : List Term) : Prop := l.Pairwise (fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) = .lt)

/-- Strictly descending keys. -/
def SD (l : List Term) : Prop := l.Pairwise (fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) = .gt)

variable {κ}

@[simp] theorem lk_nil (s : Term) : lk κ s [] = none := rfl

theorem lk_cons (s x : Term) (xs : List Term) :
    lk κ s (x :: xs) = if Term.compare (Term.fuel (κ x) s) (κ x) s = .eq then some x else lk κ s xs := rfl

theorem lk_append (s : Term) (A B : List Term) : lk κ s (A ++ B) = (lk κ s A).or (lk κ s B) := by
  induction A with
  | nil => rfl
  | cons x xs ih => by_cases h : Term.compare (Term.fuel (κ x) s) (κ x) s = .eq <;> simp [lk_cons, h, ih]

theorem lk_none {s : Term} {A : List Term} (h : ∀ x ∈ A, Term.compare (Term.fuel (κ x) s) (κ x) s ≠ .eq) :
    lk κ s A = none := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [lk_cons, h.1, ih h.2]

theorem lk_some {s y : Term} {A : List Term} (hy : y ∈ A) (h : Term.compare (Term.fuel (κ y) s) (κ y) s = .eq) :
    ∃ z, lk κ s A = some z := by
  induction A with
  | nil => simp at hy
  | cons x xs ih =>
    by_cases hx : Term.compare (Term.fuel (κ x) s) (κ x) s = .eq
    · exact ⟨x, by simp [lk_cons, hx]⟩
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact absurd h hx
      · simpa [lk_cons, hx] using ih hy

theorem Eqv.refl (A : List Term) : Eqv κ A A := fun _ => rfl
theorem Eqv.symm {A B : List Term} (h : Eqv κ A B) : Eqv κ B A := fun s => (h s).symm
theorem Eqv.trans {A B C : List Term} (h₁ : Eqv κ A B) (h₂ : Eqv κ B C) : Eqv κ A C :=
  fun s => (h₁ s).trans (h₂ s)
theorem Eqv.append {A A' B B' : List Term} (h₁ : Eqv κ A A') (h₂ : Eqv κ B B') :
    Eqv κ (A ++ B) (A' ++ B') := fun s => by simp [lk_append, h₁ s, h₂ s]
theorem Eqv.cons (x : Term) {A B : List Term} (h : Eqv κ A B) : Eqv κ (x :: A) (x :: B) :=
  Eqv.append (A := [x]) (A' := [x]) (Eqv.refl _) h

/-- An element can move to the front past elements of other keys. -/
theorem eqv_move {x : Term} {A B : List Term} (h : ∀ y ∈ A, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) ≠ .eq) :
    Eqv κ (A ++ x :: B) (x :: (A ++ B)) := by
  intro s
  by_cases hx : Term.compare (Term.fuel (κ x) s) (κ x) s = .eq
  · have : lk κ s A = none := lk_none fun y hy hys => h y hy (c_eq_trans hys (c_eq_symm hx))
    simp [lk_append, lk_cons, hx, this]
  · simp [lk_append, lk_cons, hx]

/-- An element shadowed by an earlier one of the same key can be dropped. -/
theorem eqv_drop {x y : Term} {A B : List Term} (hy : y ∈ A) (h : Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .eq) :
    Eqv κ (A ++ x :: B) (A ++ B) := by
  intro s
  by_cases hx : Term.compare (Term.fuel (κ x) s) (κ x) s = .eq
  · obtain ⟨z, hz⟩ := lk_some hy (c_eq_trans h hx)
    simp [lk_append, hz]
  · simp [lk_append, lk_cons, hx]

theorem eqv_comm {A B : List Term} (h : ∀ x ∈ A, ∀ y ∈ B, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) ≠ .eq) :
    Eqv κ (A ++ B) (B ++ A) := by
  induction B generalizing A with
  | nil => simpa using Eqv.refl A
  | cons y ys ih =>
    have hy : ∀ x ∈ A, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) ≠ .eq := fun x hx => h x hx y (by simp)
    refine (eqv_move hy).trans (Eqv.cons y (ih fun x hx z hz => h x hx z (by simp [hz]))) |>.trans ?_
    simpa using Eqv.refl (y :: (ys ++ A))

theorem eqv_reverse {A : List Term} (h : A.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) :
    Eqv κ A.reverse A := by
  induction A with
  | nil => exact Eqv.refl _
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    simp only [List.reverse_cons]
    refine (Eqv.append (ih h.2) (Eqv.refl [x])).trans ?_
    have := eqv_comm (κ := κ) (A := xs) (B := [x])
      (fun y hy z hz => by simp at hz; subst hz; intro e; exact h.1 y hy (c_eq_symm e))
    simpa using this

theorem SA.ne {l : List Term} (h : SA κ l) : l.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq :=
  h.imp fun e => by simp [e]

theorem SD.ne {l : List Term} (h : SD κ l) : l.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq :=
  h.imp fun e => by simp [e]

@[simp] theorem SA_nil : SA κ [] := List.Pairwise.nil
@[simp] theorem SD_nil : SD κ [] := List.Pairwise.nil

theorem SA_cons {x : Term} {l : List Term} :
    SA κ (x :: l) ↔ (∀ y ∈ l, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt) ∧ SA κ l := List.pairwise_cons

theorem SD_cons {x : Term} {l : List Term} :
    SD κ (x :: l) ↔ (∀ y ∈ l, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .gt) ∧ SD κ l := List.pairwise_cons

theorem SA_reverse {l : List Term} : SA κ l.reverse ↔ SD κ l := by
  simp only [SA, SD, List.pairwise_reverse]
  exact ⟨fun h => h.imp c_gt_of_lt, fun h => h.imp c_lt_of_gt⟩

theorem SD_reverse {l : List Term} : SD κ l.reverse ↔ SA κ l := by
  simp only [SA, SD, List.pairwise_reverse]
  exact ⟨fun h => h.imp c_lt_of_gt, fun h => h.imp c_gt_of_lt⟩

/-- Every element of a strictly ascending list after a lower bound of its head. -/
theorem SA.lt_all {x b : Term} {l : List Term} (s : SA κ (b :: l))
    (h : Term.compare (Term.fuel (κ x) (κ b)) (κ x) (κ b) = .lt) : ∀ y ∈ b :: l, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact h
  · exact c_lt_trans h ((SA_cons.1 s).1 y hy)

theorem SA.le_all {x b : Term} {l : List Term} (s : SA κ (b :: l))
    (h : (Term.compare (Term.fuel (κ x) (κ b)) (κ x) (κ b)).isLE) : ∀ y ∈ b :: l, (Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)).isLE := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact h
  · have := c_le_lt h ((SA_cons.1 s).1 y hy); simp [this]

theorem SD.gt_all {x b : Term} {l : List Term} (s : SD κ (b :: l))
    (h : Term.compare (Term.fuel (κ x) (κ b)) (κ x) (κ b) = .gt) : ∀ y ∈ b :: l, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .gt := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact h
  · exact c_gt_of_lt (c_lt_trans (c_lt_of_gt ((SD_cons.1 s).1 y hy)) (c_lt_of_gt h))

theorem SD.ge_all {x b : Term} {l : List Term} (s : SD κ (b :: l))
    (h : Term.compare (Term.fuel (κ x) (κ b)) (κ x) (κ b) ≠ .lt) : ∀ y ∈ b :: l, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) ≠ .lt := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact h
  · exact fun e => h (c_lt_trans e (c_lt_of_gt ((SD_cons.1 s).1 y hy)))

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

section
variable (κ : Term → Term) (Kd : Term → Prop)

/-! Ascending sources merged into a descending accumulator (`ukeymerge*`, `umerge*`). -/

/-- Every key of the accumulator is below `x`. -/
def Above (M : List Term) (x : Term) : Prop := ∀ m ∈ M, Term.compare (Term.fuel (κ m) (κ x)) (κ m) (κ x) = .lt

/-- `x` is above the accumulator or a duplicate of its head. -/
def Up (M : List Term) (x : Term) : Prop :=
  Above κ M x ∨ ∃ m M', M = m :: M' ∧ Term.compare (Term.fuel (κ x) (κ m)) (κ x) (κ m) = .eq

/-- The tracked head key of the accumulator; when it is empty no source key matches it. -/
def HdOK (M : List Term) (h : Term) (S : List Term) : Prop :=
  match M with
  | [] => ∀ x ∈ S, Term.compare (Term.fuel (κ x) h) (κ x) h ≠ .eq
  | m :: _ => Term.compare (Term.fuel h (κ m)) h (κ m) = .eq

structure Pre (M A B C : List Term) : Prop where
  sm : SD κ M
  sa : SA κ A
  sb : SA κ B
  sc : SA κ C
  ka : ∀ x ∈ A, Kd x
  kb : ∀ x ∈ B, Kd x
  kc : ∀ x ∈ C, Kd x
  ua : ∀ x ∈ A, Above κ M x
  ub : ∀ x ∈ B, Up κ M x
  uc : ∀ x ∈ C, Up κ M x

/-- A descending result with the contents of the state, earlier sources first. -/
def Res (M A B C R : List Term) : Prop := SD κ R ∧ Eqv κ R (M ++ A ++ B ++ C)

variable {κ Kd}

theorem above_lt {M : List Term} {x y : Term} (hx : Above κ M x)
    (h : Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt) : Above κ M y :=
  fun m hm => c_lt_trans (hx m hm) h

theorem above_cons {M : List Term} {x y : Term} (hx : Above κ M x)
    (h : Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt) : Above κ (x :: M) y := by
  intro m hm
  simp only [List.mem_cons] at hm
  rcases hm with rfl | hm
  · exact h
  · exact above_lt hx h m hm

theorem up_cons {M : List Term} {x y : Term} (hx : Above κ M x)
    (h : (Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)).isLE) : Up κ (x :: M) y := by
  cases e : Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)
  · exact Or.inl (above_cons hx e)
  · exact Or.inr ⟨x, M, rfl, c_eq_symm e⟩
  · simp [e] at h

theorem up_of_above {M : List Term} {x : Term} (h : Above κ M x) : Up κ M x := Or.inl h

/-- A tracked head decides whether a source element duplicates the accumulator head. -/
theorem up_split {M S : List Term} {h x : Term} (hd : HdOK κ M h S) (hx : x ∈ S)
    (u : Up κ M x) :
    (Term.compare (Term.fuel (κ x) h) (κ x) h = .eq → ∃ m M', M = m :: M' ∧ Term.compare (Term.fuel (κ x) (κ m)) (κ x) (κ m) = .eq) ∧
    (Term.compare (Term.fuel (κ x) h) (κ x) h ≠ .eq → Above κ M x) := by
  cases M with
  | nil => exact ⟨fun e => absurd e (hd x hx), fun _ m hm => by simp at hm⟩
  | cons m M' =>
    simp only [HdOK] at hd
    refine ⟨fun e => ⟨m, M', rfl, c_eq_trans e hd⟩, fun ne => ?_⟩
    rcases u with u | ⟨m', M'', e, u⟩
    · exact u
    · cases e; exact absurd (c_eq_trans u (c_eq_symm hd)) ne

theorem hd_self {M S : List Term} {x : Term} : HdOK κ (x :: M) (κ x) S := by
  simp [HdOK]

theorem eqv_mid {M A : List Term} {x : Term} (hm : Above κ M x)
    (ha : ∀ y ∈ A, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt) (B' : List Term) :
    Eqv κ (x :: M ++ A ++ B') (M ++ A ++ x :: B') := by
  have := eqv_move (κ := κ) (x := x) (A := M ++ A) (B := B') (by
    intro y hy e
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · exact absurd (hm y hy) (by simp [e])
    · have := ha y hy; rw [c_swap, e] at this; simp at this)
  simpa using this.symm

theorem pushA {M A B C : List Term} {x : Term} (p : Pre κ Kd M (x :: A) B C)
    (hb : ∀ y ∈ B.head?, (Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)).isLE)
    (hc : ∀ y ∈ C.head?, (Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)).isLE) :
    Pre κ Kd (x :: M) A B C ∧ ∀ R, Res κ (x :: M) A B C R → Res κ M (x :: A) B C R := by
  have hx : Above κ M x := p.ua x (by simp)
  have sa := SA_cons.1 p.sa
  have le_all : ∀ {S : List Term}, SA κ S → (∀ y ∈ S.head?, (Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)).isLE) →
      ∀ y ∈ S, (Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)).isLE := by
    intro S s h y hy
    cases S with
    | nil => simp at hy
    | cons b S => exact SA.le_all s (h b (by simp)) y hy
  refine ⟨⟨SD_cons.2 ⟨fun m hm => c_gt_of_lt (hx m hm), p.sm⟩, sa.2, p.sb, p.sc,
    fun y hy => p.ka y (by simp [hy]), p.kb, p.kc,
    fun y hy => above_cons hx (sa.1 y hy),
    fun y hy => up_cons hx (le_all p.sb hb y hy),
    fun y hy => up_cons hx (le_all p.sc hc y hy)⟩, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  simpa using eqv_mid (A := []) hx (fun _ h => by simp at h) (A ++ B ++ C)

theorem pushB {M A B C : List Term} {x : Term} (p : Pre κ Kd M A (x :: B) C) (hx : Above κ M x)
    (ha : ∀ y ∈ A.head?, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt)
    (hc : ∀ y ∈ C.head?, (Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)).isLE) :
    Pre κ Kd (x :: M) A B C ∧ ∀ R, Res κ (x :: M) A B C R → Res κ M A (x :: B) C R := by
  have sb := SA_cons.1 p.sb
  have lt_a : ∀ y ∈ A, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt := by
    intro y hy
    cases A with
    | nil => simp at hy
    | cons b A => exact SA.lt_all p.sa (ha b (by simp)) y hy
  have le_c : ∀ y ∈ C, (Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y)).isLE := by
    intro y hy
    cases C with
    | nil => simp at hy
    | cons b C => exact SA.le_all p.sc (hc b (by simp)) y hy
  refine ⟨⟨SD_cons.2 ⟨fun m hm => c_gt_of_lt (hx m hm), p.sm⟩, p.sa, sb.2, p.sc,
    p.ka, fun y hy => p.kb y (by simp [hy]), p.kc,
    fun y hy => above_cons hx (lt_a y hy),
    fun y hy => up_of_above (above_cons hx (sb.1 y hy)),
    fun y hy => up_cons hx (le_c y hy)⟩, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  simpa using eqv_mid hx lt_a (B ++ C)

theorem pushC {M A B C : List Term} {x : Term} (p : Pre κ Kd M A B (x :: C)) (hx : Above κ M x)
    (ha : ∀ y ∈ A.head?, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt)
    (hb : ∀ y ∈ B.head?, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt) :
    Pre κ Kd (x :: M) A B C ∧ ∀ R, Res κ (x :: M) A B C R → Res κ M A B (x :: C) R := by
  have sc := SA_cons.1 p.sc
  have lt_all : ∀ {S : List Term}, SA κ S → (∀ y ∈ S.head?, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt) →
      ∀ y ∈ S, Term.compare (Term.fuel (κ x) (κ y)) (κ x) (κ y) = .lt := by
    intro S s h y hy
    cases S with
    | nil => simp at hy
    | cons b S => exact SA.lt_all s (h b (by simp)) y hy
  refine ⟨⟨SD_cons.2 ⟨fun m hm => c_gt_of_lt (hx m hm), p.sm⟩, p.sa, p.sb, sc.2,
    p.ka, p.kb, fun y hy => p.kc y (by simp [hy]),
    fun y hy => above_cons hx (lt_all p.sa ha y hy),
    fun y hy => up_of_above (above_cons hx (lt_all p.sb hb y hy)),
    fun y hy => up_of_above (above_cons hx (sc.1 y hy))⟩, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  have := eqv_mid (A := A ++ B) hx (fun y hy => by
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · exact lt_all p.sa ha y hy
    · exact lt_all p.sb hb y hy) C
  simpa using this

theorem dropB {M A B C : List Term} {x : Term} (p : Pre κ Kd M A (x :: B) C)
    (hd : ∃ m M', M = m :: M' ∧ Term.compare (Term.fuel (κ x) (κ m)) (κ x) (κ m) = .eq) :
    Pre κ Kd M A B C ∧ (∀ y ∈ B, Above κ M y) ∧
      ∀ R, Res κ M A B C R → Res κ M A (x :: B) C R := by
  have sb := SA_cons.1 p.sb
  obtain ⟨m, M', rfl, e⟩ := hd
  have ab : ∀ y ∈ B, Above κ (m :: M') y := by
    intro y hy m' hm'
    have hmx : (Term.compare (Term.fuel (κ m') (κ x)) (κ m') (κ x)).isLE := by
      simp only [List.mem_cons] at hm'
      rcases hm' with rfl | hm'
      · simp [c_eq_symm e]
      · have := (SD_cons.1 p.sm).1 m' hm'
        have := c_lt_eq (c_lt_of_gt this) (c_eq_symm e); simp [this]
    exact c_le_lt hmx (sb.1 y hy)
  refine ⟨⟨p.sm, p.sa, sb.2, p.sc, p.ka, fun y hy => p.kb y (by simp [hy]), p.kc, p.ua,
    fun y hy => up_of_above (ab y hy), p.uc⟩, ab, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  have := eqv_drop (κ := κ) (A := m :: M' ++ A) (B := B ++ C) (x := x) (y := m) (by simp)
    (c_eq_symm e)
  simpa using this.symm

theorem dropC {M A B C : List Term} {x : Term} (p : Pre κ Kd M A B (x :: C))
    (hd : ∃ m M', M = m :: M' ∧ Term.compare (Term.fuel (κ x) (κ m)) (κ x) (κ m) = .eq) :
    Pre κ Kd M A B C ∧ (∀ y ∈ C, Above κ M y) ∧
      ∀ R, Res κ M A B C R → Res κ M A B (x :: C) R := by
  have sc := SA_cons.1 p.sc
  obtain ⟨m, M', rfl, e⟩ := hd
  have ac : ∀ y ∈ C, Above κ (m :: M') y := by
    intro y hy m' hm'
    have hmx : (Term.compare (Term.fuel (κ m') (κ x)) (κ m') (κ x)).isLE := by
      simp only [List.mem_cons] at hm'
      rcases hm' with rfl | hm'
      · simp [c_eq_symm e]
      · have := (SD_cons.1 p.sm).1 m' hm'
        have := c_lt_eq (c_lt_of_gt this) (c_eq_symm e); simp [this]
    exact c_le_lt hmx (sc.1 y hy)
  refine ⟨⟨p.sm, p.sa, p.sb, sc.2, p.ka, p.kb, fun y hy => p.kc y (by simp [hy]), p.ua, p.ub,
    fun y hy => up_of_above (ac y hy)⟩, ac, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  have := eqv_drop (κ := κ) (A := m :: M' ++ A ++ B) (B := C) (x := x) (y := m) (by simp)
    (c_eq_symm e)
  simpa using this.symm

theorem res_congr {M A B C M' A' B' C' R : List Term}
    (h : M ++ A ++ B ++ C = M' ++ A' ++ B' ++ C') (r : Res κ M A B C R) : Res κ M' A' B' C' R :=
  ⟨r.1, h ▸ r.2⟩

/-- Reversing the last source onto the accumulator. -/
theorem finish {M T : List Term} (sm : SD κ M) (st : SA κ T) (ht : ∀ y ∈ T, Above κ M y) :
    SD κ (T.reverse ++ M) ∧ Eqv κ (T.reverse ++ M) (M ++ T) := by
  refine ⟨?_, ?_⟩
  · simp only [SD, List.pairwise_append]
    refine ⟨SD_reverse.2 st, sm, fun a ha m hm => c_gt_of_lt (ht a (by simpa using ha) m hm)⟩
  · refine (Eqv.append (eqv_reverse st.ne) (Eqv.refl M)).trans (eqv_comm ?_)
    intro a ha m hm e
    have := ht a ha m hm; rw [c_swap, e] at this; simp at this

/-! Descending sources merged into an ascending accumulator (`rukeymerge*`, `rumerge*`). -/

variable (κ Kd)

def Below (M : List Term) (x : Term) : Prop := ∀ m ∈ M, Term.compare (Term.fuel (κ x) (κ m)) (κ x) (κ m) = .lt

structure PreD (M A B C : List Term) : Prop where
  sm : SA κ M
  sa : SD κ A
  sb : SD κ B
  sc : SD κ C
  ka : ∀ x ∈ A, Kd x
  kb : ∀ x ∈ B, Kd x
  kc : ∀ x ∈ C, Kd x
  ua : ∀ x ∈ A, Below κ M x
  ub : ∀ x ∈ B, Below κ M x
  uc : ∀ x ∈ C, Below κ M x

def ResD (M A B C R : List Term) : Prop := SA κ R ∧ Eqv κ R (M ++ A ++ B ++ C)

variable {κ Kd}

theorem resD_congr {M A B C M' A' B' C' R : List Term}
    (h : M ++ A ++ B ++ C = M' ++ A' ++ B' ++ C') (r : ResD κ M A B C R) : ResD κ M' A' B' C' R :=
  ⟨r.1, h ▸ r.2⟩

theorem below_cons {M : List Term} {x y : Term} (hx : Below κ M x)
    (h : Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt) : Below κ (x :: M) y := by
  intro m hm
  simp only [List.mem_cons] at hm
  rcases hm with rfl | hm
  · exact h
  · exact c_lt_trans h (hx m hm)

theorem gt_all {S : List Term} {x : Term} (s : SD κ S)
    (h : ∀ y ∈ S.head?, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt) : ∀ y ∈ S, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt := by
  intro y hy
  cases S with
  | nil => simp at hy
  | cons b S =>
    have := SD.gt_all s (x := x) (c_gt_of_lt (h b (by simp))) y hy
    exact c_lt_of_gt this

theorem eqv_midD {M A : List Term} {x : Term} (hm : Below κ M x)
    (ha : ∀ y ∈ A, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt) (B' : List Term) :
    Eqv κ (x :: M ++ A ++ B') (M ++ A ++ x :: B') := by
  have := eqv_move (κ := κ) (x := x) (A := M ++ A) (B := B') (by
    intro y hy e
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · have := hm y hy; rw [c_swap, e] at this; simp at this
    · exact absurd (ha y hy) (by simp [e]))
  simpa using this.symm

theorem pushDA {M A B C : List Term} {x : Term} (p : PreD κ Kd M (x :: A) B C)
    (hb : ∀ y ∈ B.head?, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt)
    (hc : ∀ y ∈ C.head?, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt) :
    PreD κ Kd (x :: M) A B C ∧ ∀ R, ResD κ (x :: M) A B C R → ResD κ M (x :: A) B C R := by
  have hx := p.ua x (by simp)
  have sa := SD_cons.1 p.sa
  refine ⟨⟨SA_cons.2 ⟨fun m hm => hx m hm, p.sm⟩, sa.2, p.sb, p.sc,
    fun y hy => p.ka y (by simp [hy]), p.kb, p.kc,
    fun y hy => below_cons hx (c_lt_of_gt (sa.1 y hy)),
    fun y hy => below_cons hx (gt_all p.sb hb y hy),
    fun y hy => below_cons hx (gt_all p.sc hc y hy)⟩, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  simpa using eqv_midD (A := []) hx (fun _ h => by simp at h) (A ++ B ++ C)

theorem pushDB {M A B C : List Term} {x : Term} (p : PreD κ Kd M A (x :: B) C)
    (ha : ∀ y ∈ A.head?, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt)
    (hc : ∀ y ∈ C.head?, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt) :
    PreD κ Kd (x :: M) A B C ∧ ∀ R, ResD κ (x :: M) A B C R → ResD κ M A (x :: B) C R := by
  have hx := p.ub x (by simp)
  have sb := SD_cons.1 p.sb
  have la := gt_all p.sa ha
  refine ⟨⟨SA_cons.2 ⟨fun m hm => hx m hm, p.sm⟩, p.sa, sb.2, p.sc,
    p.ka, fun y hy => p.kb y (by simp [hy]), p.kc,
    fun y hy => below_cons hx (la y hy),
    fun y hy => below_cons hx (c_lt_of_gt (sb.1 y hy)),
    fun y hy => below_cons hx (gt_all p.sc hc y hy)⟩, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  simpa using eqv_midD hx la (B ++ C)

theorem pushDC {M A B C : List Term} {x : Term} (p : PreD κ Kd M A B (x :: C))
    (ha : ∀ y ∈ A.head?, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt)
    (hb : ∀ y ∈ B.head?, Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt) :
    PreD κ Kd (x :: M) A B C ∧ ∀ R, ResD κ (x :: M) A B C R → ResD κ M A B (x :: C) R := by
  have hx := p.uc x (by simp)
  have sc := SD_cons.1 p.sc
  have la := gt_all p.sa ha
  have lb := gt_all p.sb hb
  refine ⟨⟨SA_cons.2 ⟨fun m hm => hx m hm, p.sm⟩, p.sa, p.sb, sc.2,
    p.ka, p.kb, fun y hy => p.kc y (by simp [hy]),
    fun y hy => below_cons hx (la y hy),
    fun y hy => below_cons hx (lb y hy),
    fun y hy => below_cons hx (c_lt_of_gt (sc.1 y hy))⟩, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  have := eqv_midD (A := A ++ B) hx (fun y hy => by
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · exact la y hy
    · exact lb y hy) C
  simpa using this

/-- A source head equal to the head of an earlier source is shadowed. -/
theorem dropDB {M A B C : List Term} {x a : Term} (p : PreD κ Kd M A (x :: B) C)
    (ha : a ∈ A) (e : Term.compare (Term.fuel (κ a) (κ x)) (κ a) (κ x) = .eq) :
    PreD κ Kd M A B C ∧ ∀ R, ResD κ M A B C R → ResD κ M A (x :: B) C R := by
  refine ⟨⟨p.sm, p.sa, (SD_cons.1 p.sb).2, p.sc, p.ka, fun y hy => p.kb y (by simp [hy]), p.kc,
    p.ua, fun y hy => p.ub y (by simp [hy]), p.uc⟩, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  have := eqv_drop (κ := κ) (A := M ++ A) (B := B ++ C) (x := x) (y := a) (by simp [ha]) e
  simpa using this.symm

theorem dropDC {M A B C : List Term} {x a : Term} (p : PreD κ Kd M A B (x :: C))
    (ha : a ∈ A ++ B) (e : Term.compare (Term.fuel (κ a) (κ x)) (κ a) (κ x) = .eq) :
    PreD κ Kd M A B C ∧ ∀ R, ResD κ M A B C R → ResD κ M A B (x :: C) R := by
  refine ⟨⟨p.sm, p.sa, p.sb, (SD_cons.1 p.sc).2, p.ka, p.kb, fun y hy => p.kc y (by simp [hy]),
    p.ua, p.ub, fun y hy => p.uc y (by simp [hy])⟩, ?_⟩
  rintro R ⟨sr, er⟩
  refine ⟨sr, er.trans ?_⟩
  have := eqv_drop (κ := κ) (A := M ++ A ++ B) (B := C) (x := x) (y := a)
    (by simp only [List.mem_append] at ha ⊢; rcases ha with ha | ha <;> simp [ha]) e
  simpa using this.symm

theorem finishD {M T : List Term} (sm : SA κ M) (st : SD κ T) (ht : ∀ y ∈ T, Below κ M y) :
    SA κ (T.reverse ++ M) ∧ Eqv κ (T.reverse ++ M) (M ++ T) := by
  refine ⟨?_, ?_⟩
  · simp only [SA, List.pairwise_append]
    refine ⟨SA_reverse.2 st, sm, fun a ha m hm => ht a (by simpa using ha) m hm⟩
  · refine (Eqv.append (eqv_reverse st.ne) (Eqv.refl M)).trans (eqv_comm ?_)
    intro a ha m hm e
    exact absurd (ht a ha m hm) (by simp [e])

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

theorem g_if {α : Type} (p : Prop) [Decidable p] (body next : Unit → Except Exception α) :
    Lynx.Except.guard (.ok (if p then Term.atom "true" else Term.atom "false")) body next =
      if p then body () else next () := by
  by_cases h : p <;> simp [h]

theorem eq_ok (a b : Term) : Erlang.erlang.«==/2» a b =
    .ok (if Term.compare (Term.fuel a b) a b = .eq then Term.atom "true" else Term.atom "false") := by
  simp [Erlang.erlang.«==/2»]

theorem le_ok (a b : Term) : Erlang.erlang.«=</2» a b =
    .ok (if (Term.compare (Term.fuel a b) a b).isLE = true then Term.atom "true" else Term.atom "false") := by
  simp [Erlang.erlang.«=</2»]

theorem lt_ok (a b : Term) : Erlang.erlang.«</2» a b =
    .ok (if (Term.compare (Term.fuel a b) a b).isLT = true then Term.atom "true" else Term.atom "false") := by
  simp [Erlang.erlang.«</2»]

theorem gt_ok (a b : Term) : Erlang.erlang.«>/2» a b =
    .ok (if (Term.compare (Term.fuel a b) a b).isGT = true then Term.atom "true" else Term.atom "false") := by
  simp [Erlang.erlang.«>/2»]

/-- Keyed elements of `ukeysort/2`: `element/2` yields the key, which never equals a cons. -/
def KdK (I : Term) (κ : Term → Term) (x : Term) : Prop :=
  Erlang.erlang.«element/2» I x = .ok (κ x) ∧ ∀ a b, Term.compare (Term.fuel (κ x) (.cons a b)) (κ x) (.cons a b) ≠ .eq

theorem rev2 (l : List Term) : ∀ acc : List Term,
    Erlang.lists.«reverse/2» (Term.list l) (Term.list acc) = .ok (Term.list (l.reverse ++ acc)) := by
  induction l with
  | nil => intro acc; simp [Erlang.lists.«reverse/2»]
  | cons x xs ih => intro acc; simpa [Term.list, Erlang.lists.«reverse/2»] using ih (x :: acc)

theorem not_le_lt {a b : Term} (h : ¬(Term.compare (Term.fuel a b) a b).isLE = true) : Term.compare (Term.fuel b a) b a = .lt := by
  cases e : Term.compare (Term.fuel a b) a b
  · simp [e] at h
  · simp [e] at h
  · exact c_lt_of_gt e

section
variable {κ : Term → Term} {Kd : Term → Prop}

/-- The accumulator plus one ascending source, reversed onto it. -/
theorem res_fin {M T : List Term} (sm : SD κ M) (st : SA κ T) (ht : ∀ y ∈ T, Above κ M y) :
    Res κ M T [] [] (T.reverse ++ M) := by
  obtain ⟨s, e⟩ := finish sm st ht; exact ⟨s, by simpa using e⟩

theorem resD_fin {M T : List Term} (sm : SA κ M) (st : SD κ T) (ht : ∀ y ∈ T, Below κ M y) :
    ResD κ M T [] [] (T.reverse ++ M) := by
  obtain ⟨s, e⟩ := finishD sm st ht; exact ⟨s, by simpa using e⟩

end

section
variable {I : Term} {κ : Term → Term}

theorem ukm2 (n : Nat) :
    (∀ T1 T2 M H2 HdM, List.length T1 + List.length T2 + 1 ≤ n → Pre κ (KdK I κ) M T1 (H2 :: T2) [] →
      HdOK κ M HdM (H2 :: T2) →
      ∃ R, Erlang.lists.«ukeymerge2_1/7» I (Term.list T1) (κ H2) HdM (Term.list T2) (Term.list M) H2 =
        .ok (Term.list R) ∧ Res κ M T1 (H2 :: T2) [] R) ∧
    (∀ T1 H1 T2 M, List.length T1 + 1 + List.length T2 ≤ n → Pre κ (KdK I κ) M (H1 :: T1) T2 [] →
      (∀ y ∈ T2, Above κ M y) →
      ∃ R, Erlang.lists.«ukeymerge2_2/6» I (Term.list T1) (κ H1) H1 (Term.list T2) (Term.list M) =
        .ok (Term.list R) ∧ Res κ M (H1 :: T1) T2 [] R) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ h => by omega, fun _ _ _ _ h => by omega⟩
  | succ n ih =>
  constructor
  · intro T1 T2 M H2 HdM len p hd
    have u2 := up_split hd (by simp) (p.ub H2 (by simp))
    cases T1 with
    | nil =>
      rw [Erlang.lists.«ukeymerge2_1/7».eq_def]
      simp only [eq_ok, g_if]
      by_cases c2 : Term.compare (Term.fuel (κ H2) HdM) (κ H2) HdM = .eq
      · obtain ⟨p', ab, tr⟩ := dropB p (u2.1 c2)
        refine ⟨_, by simp only [c2, ite_true, rev2], tr _ (res_congr (by simp) (res_fin p'.sm p'.sb ab))⟩
      · obtain ⟨p', tr⟩ := pushB p (u2.2 c2) (by simp) (by simp)
        refine ⟨_, by simpa [c2] using rev2 T2 (H2 :: M), tr _ (res_congr (by simp)
          (res_fin p'.sm p'.sb fun y hy => above_cons (u2.2 c2) ((SA_cons.1 p.sb).1 y hy)))⟩
    | cons H1 T1 =>
      have k1 := (p.ka H1 (by simp)).1
      rw [Erlang.lists.«ukeymerge2_1/7».eq_def]
      simp only [k1, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c1 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c1, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushA p (by simpa using c1) (by simp)
        obtain ⟨R, run, res⟩ := ih.1 T1 T2 (H1 :: M) H2 (κ H1) (by simp at len; omega) p' hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      · simp only [c1]
        have c1' := not_le_lt c1
        by_cases c2 : Term.compare (Term.fuel (κ H2) HdM) (κ H2) HdM = .eq
        · simp only [c2, ↓reduceIte]
          obtain ⟨p', ab, tr⟩ := dropB p (u2.1 c2)
          obtain ⟨R, run, res⟩ := ih.2 T1 H1 T2 M (by simp at len; omega) p' ab
          exact ⟨R, run, tr R res⟩
        · simp only [c2, ↓reduceIte]
          obtain ⟨p', tr⟩ := pushB p (u2.2 c2) (by simpa using c1') (by simp)
          obtain ⟨R, run, res⟩ := ih.2 T1 H1 T2 (H2 :: M) (by simp at len; omega) p'
            (fun y hy => above_cons (u2.2 c2) ((SA_cons.1 p.sb).1 y hy))
          exact ⟨R, by simpa using run, tr R res⟩
  · intro T1 H1 T2 M len p ab
    cases T2 with
    | nil =>
      rw [Erlang.lists.«ukeymerge2_2/6».eq_def]
      obtain ⟨p', tr⟩ := pushA p (by simp) (by simp)
      refine ⟨_, by simpa using rev2 T1 (H1 :: M), tr _ (res_fin p'.sm p'.sa p'.ua)⟩
    | cons H2 T2 =>
      have k2 := (p.kb H2 (by simp)).1
      rw [Erlang.lists.«ukeymerge2_2/6».eq_def]
      simp only [k2, Lynx.Except.ok_bind, le_ok, g_if]
      by_cases c1 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c1, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushA p (by simpa using c1) (by simp)
        obtain ⟨R, run, res⟩ := ih.1 T1 T2 (H1 :: M) H2 (κ H1) (by simp at len; omega) p' hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      · simp only [c1]
        have hx := ab H2 (by simp)
        obtain ⟨p', tr⟩ := pushB p hx (by simpa using not_le_lt c1) (by simp)
        obtain ⟨R, run, res⟩ := ih.2 T1 H1 T2 (H2 :: M) (by simp at len; omega) p'
          (fun y hy => above_cons hx ((SA_cons.1 p.sb).1 y hy))
        exact ⟨R, by simpa using run, tr R res⟩

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

section
variable {κ : Term → Term} {Kd : Term → Prop}

theorem hd_sub {M S S' : List Term} {h : Term} (hd : HdOK κ M h S) (sub : ∀ x ∈ S', x ∈ S) :
    HdOK κ M h S' := by
  cases M with
  | nil => exact fun x hx => hd x (sub x hx)
  | cons m M => exact hd

theorem pre_BC {M B C : List Term} (p : Pre κ Kd M [] B C) (ab : ∀ y ∈ B, Above κ M y) :
    Pre κ Kd M B C [] :=
  ⟨p.sm, p.sb, p.sc, SA_nil, p.kb, p.kc, fun _ h => by simp at h, ab, p.uc, fun _ h => by simp at h⟩

theorem pre_AC {M A C : List Term} (p : Pre κ Kd M A [] C) : Pre κ Kd M A C [] :=
  ⟨p.sm, p.sa, p.sc, SA_nil, p.ka, p.kc, fun _ h => by simp at h, p.ua, p.uc, fun _ h => by simp at h⟩

theorem above_all {M B : List Term} {x : Term} (s : SA κ (x :: B)) (hx : Above κ M x) :
    ∀ y ∈ x :: B, Above κ M y := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact above_lt hx ((SA_cons.1 s).1 y hy)

theorem above_tail {M B : List Term} {x : Term} (s : SA κ (x :: B)) (hx : Above κ M x) :
    ∀ y ∈ B, Above κ (x :: M) y :=
  fun y hy => above_cons hx ((SA_cons.1 s).1 y hy)

end

section
variable {I : Term} {κ : Term → Term}

theorem ukm3 (n : Nat) :
    (∀ T1 T2 T3 M H2 H3 HdM D, List.length T1 + List.length T2 + List.length T3 + 2 ≤ n →
      (Pre κ (KdK I κ)) M T1 (H2 :: T2) (H3 :: T3) → HdOK κ M HdM (H2 :: T2 ++ H3 :: T3) →
      ∃ R, Erlang.lists.«ukeymerge3_1/11» I (Term.list T1) D HdM (κ H2) H2 (Term.list T2) (Term.list M)
        (κ H3) H3 (Term.list T3) = .ok (Term.list R) ∧ Res κ M T1 (H2 :: T2) (H3 :: T3) R) ∧
    (∀ H1 T1 T2 H3 T3 M HdM D, List.length T1 + List.length T2 + List.length T3 + 2 ≤ n →
      (Pre κ (KdK I κ)) M (H1 :: T1) T2 (H3 :: T3) → (∀ y ∈ T2, Above κ M y) → HdOK κ M HdM (H3 :: T3) →
      ∃ R, Erlang.lists.«ukeymerge3_2/11» I (κ H1) (Term.list T1) H1 (Term.list T2) HdM D (Term.list M)
        (κ H3) H3 (Term.list T3) = .ok (Term.list R) ∧ Res κ M (H1 :: T1) T2 (H3 :: T3) R) ∧
    (∀ H1 T1 H2 T2 T3 M, List.length T1 + List.length T2 + List.length T3 + 2 ≤ n →
      (Pre κ (KdK I κ)) M (H1 :: T1) (H2 :: T2) T3 → (∀ y ∈ H2 :: T2, Above κ M y) → (∀ y ∈ T3, Above κ M y) →
      (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE →
      ∃ R, Erlang.lists.«ukeymerge3_12_3/9» I (κ H1) (Term.list T1) H1 (κ H2) H2 (Term.list T2)
        (Term.list M) (Term.list T3) = .ok (Term.list R) ∧ Res κ M (H1 :: T1) (H2 :: T2) T3 R) ∧
    (∀ H1 T1 H2 T2 T3 M, List.length T1 + List.length T2 + List.length T3 + 2 ≤ n →
      (Pre κ (KdK I κ)) M (H1 :: T1) (H2 :: T2) T3 → (∀ y ∈ H2 :: T2, Above κ M y) → (∀ y ∈ T3, Above κ M y) →
      Term.compare (Term.fuel (κ H2) (κ H1)) (κ H2) (κ H1) = .lt →
      ∃ R, Erlang.lists.«ukeymerge3_21_3/9» I (κ H1) (Term.list T1) H1 (κ H2) H2 (Term.list T2)
        (Term.list M) (Term.list T3) = .ok (Term.list R) ∧ Res κ M (H1 :: T1) (H2 :: T2) T3 R) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2, ih12, ih21⟩ := ih
  have m2 := ukm2 (I := I) (κ := κ) n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ukeymerge3_1
    intro T1 T2 T3 M H2 H3 HdM D len p hd
    have u2 := up_split hd (by simp) (p.ub H2 (by simp))
    have u3 := up_split hd (by simp) (p.uc H3 (by simp))
    rw [Erlang.lists.«ukeymerge3_1/11».eq_def]
    cases T1 with
    | nil =>
      simp only [le_ok, eq_ok, g_if]
      by_cases c2 : Term.compare (Term.fuel (κ H2) HdM) (κ H2) HdM = .eq
      · simp only [c2, ↓reduceIte]
        obtain ⟨p', ab, tr⟩ := dropB p (u2.1 c2)
        obtain ⟨R, run, res⟩ := m2.1 T2 T3 M H3 HdM (by simp at len; omega) (pre_BC p' ab)
          (hd_sub hd fun a ha => List.mem_append_right _ ha)
        exact ⟨R, run, tr R (res_congr (by simp) res)⟩
      simp only [c2, ↓reduceIte]
      have a2 := u2.2 c2
      by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushB p a2 (by simp) (by simpa using c23)
        obtain ⟨R, run, res⟩ := m2.1 T2 T3 (H2 :: M) H3 (κ H2) (by simp at len; omega)
          (pre_BC p' (above_tail p.sb a2)) hd_self
        exact ⟨R, by simpa using run, tr R (res_congr (by simp) res)⟩
      simp only [c23]
      have c32 := not_le_lt c23
      by_cases c3 : Term.compare (Term.fuel (κ H3) HdM) (κ H3) HdM = .eq
      · simp only [c3, ↓reduceIte]
        obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
        obtain ⟨R, run, res⟩ := m2.2 T2 H2 T3 M (by simp at len; omega)
          (pre_BC p' (above_all p.sb a2)) ac
        exact ⟨R, run, tr R (res_congr (by simp) res)⟩
      simp only [c3, ↓reduceIte]
      have a3 := u3.2 c3
      obtain ⟨p', tr⟩ := pushC p a3 (by simp) (by simpa using c32)
      obtain ⟨R, run, res⟩ := m2.2 T2 H2 T3 (H3 :: M) (by simp at len; omega)
        (pre_BC p' (above_all p.sb (above_cons a3 c32))) (above_tail p.sc a3)
      exact ⟨R, by simpa using run, tr R (res_congr (by simp) res)⟩
    | cons H1 T1 =>
      have k1 := (p.ka H1 (by simp)).1
      have a1 := p.ua H1 (by simp)
      simp only [k1, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
        · simp only [c13, ↓reduceIte]
          obtain ⟨p', tr⟩ := pushA p (by simpa using c12) (by simpa using c13)
          obtain ⟨R, run, res⟩ := ih1 T1 T2 T3 (H1 :: M) H2 H3 (κ H1) D (by simp at len; omega) p' hd_self
          exact ⟨R, by simpa using run, tr R res⟩
        simp only [c13]
        have c31 := not_le_lt c13
        have b2 : ∀ y ∈ H2 :: T2, Above κ M y := above_all p.sb (by
          cases e : Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)
          · exact above_lt a1 e
          · exact fun m hm => c_lt_eq (a1 m hm) e
          · simp [e] at c12)
        by_cases c3 : Term.compare (Term.fuel (κ H3) HdM) (κ H3) HdM = .eq
        · simp only [c3, ↓reduceIte]
          obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
          obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 M (by simp at len; omega) p' b2 ac c12
          exact ⟨R, run, tr R res⟩
        simp only [c3, ↓reduceIte]
        have a3 := u3.2 c3
        obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c31) (by simpa using c_lt_le c31 c12)
        obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
          (above_all p.sb (above_cons a3 (c_lt_le c31 c12))) (above_tail p.sc a3) c12
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c12]
      have c21 := not_le_lt c12
      by_cases c2 : Term.compare (Term.fuel (κ H2) HdM) (κ H2) HdM = .eq
      · simp only [c2, ↓reduceIte]
        obtain ⟨p', ab, tr⟩ := dropB p (u2.1 c2)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 T2 H3 T3 M HdM (Term.list T2) (by simp at len; omega) p' ab
          (hd_sub hd fun a ha => List.mem_append_right _ ha)
        exact ⟨R, run, tr R res⟩
      simp only [c2, ↓reduceIte]
      have a2 := u2.2 c2
      by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushB p a2 (by simpa using c21) (by simpa using c23)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 T2 H3 T3 (H2 :: M) (κ H2) (Term.list T2)
          (by simp at len; omega) p' (above_tail p.sb a2) hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c23]
      have c32 := not_le_lt c23
      by_cases c3 : Term.compare (Term.fuel (κ H3) HdM) (κ H3) HdM = .eq
      · simp only [c3, ↓reduceIte]
        obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 M (by simp at len; omega) p'
          (above_all p.sb a2) ac c21
        exact ⟨R, run, tr R res⟩
      simp only [c3, ↓reduceIte]
      have a3 := u3.2 c3
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c_lt_trans c32 c21) (by simpa using c32)
      obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
        (above_all p.sb (above_cons a3 c32)) (above_tail p.sc a3) c21
      exact ⟨R, by simpa using run, tr R res⟩
  · -- ukeymerge3_2
    intro H1 T1 T2 H3 T3 M HdM D len p ab hd
    have u3 := up_split hd (by simp) (p.uc H3 (by simp))
    have a1 := p.ua H1 (by simp)
    rw [Erlang.lists.«ukeymerge3_2/11».eq_def]
    cases T2 with
    | nil =>
      simp only [le_ok, eq_ok, g_if]
      by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushA p (by simp) (by simpa using c13)
        obtain ⟨R, run, res⟩ := m2.1 T1 T3 (H1 :: M) H3 (κ H1) (by simp at len; omega) (pre_AC p') hd_self
        exact ⟨R, by simpa using run, tr R (res_congr (by simp) res)⟩
      simp only [c13]
      have c31 := not_le_lt c13
      by_cases c3 : Term.compare (Term.fuel (κ H3) HdM) (κ H3) HdM = .eq
      · simp only [c3, ↓reduceIte]
        obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
        obtain ⟨R, run, res⟩ := m2.2 T1 H1 T3 M (by simp at len; omega) (pre_AC p') ac
        exact ⟨R, run, tr R (res_congr (by simp) res)⟩
      simp only [c3, ↓reduceIte]
      have a3 := u3.2 c3
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c31) (by simp)
      obtain ⟨R, run, res⟩ := m2.2 T1 H1 T3 (H3 :: M) (by simp at len; omega) (pre_AC p')
        (above_tail p.sc a3)
      exact ⟨R, by simpa using run, tr R (res_congr (by simp) res)⟩
    | cons H2 T2 =>
      have k2 := (p.kb H2 (by simp)).1
      have a2 := ab H2 (by simp)
      simp only [k2, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
        · simp only [c13, ↓reduceIte]
          obtain ⟨p', tr⟩ := pushA p (by simpa using c12) (by simpa using c13)
          obtain ⟨R, run, res⟩ := ih1 T1 T2 T3 (H1 :: M) H2 H3 (κ H1) (Term.list T1)
            (by simp at len; omega) p' hd_self
          exact ⟨R, by simpa using run, tr R res⟩
        simp only [c13]
        have c31 := not_le_lt c13
        by_cases c3 : Term.compare (Term.fuel (κ H3) HdM) (κ H3) HdM = .eq
        · simp only [c3, ↓reduceIte]
          obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
          obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 M (by simp at len; omega) p' ab ac c12
          exact ⟨R, run, tr R res⟩
        simp only [c3, ↓reduceIte]
        have a3 := u3.2 c3
        obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c31) (by simpa using c_lt_le c31 c12)
        obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
          (above_all p.sb (above_cons a3 (c_lt_le c31 c12))) (above_tail p.sc a3) c12
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c12]
      have c21 := not_le_lt c12
      by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushB p a2 (by simpa using c21) (by simpa using c23)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 T2 H3 T3 (H2 :: M) (κ H2) D (by simp at len; omega) p'
          (above_tail p.sb a2) hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c23]
      have c32 := not_le_lt c23
      by_cases c3 : Term.compare (Term.fuel (κ H3) HdM) (κ H3) HdM = .eq
      · simp only [c3, ↓reduceIte]
        obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 M (by simp at len; omega) p' ab ac c21
        exact ⟨R, run, tr R res⟩
      simp only [c3, ↓reduceIte]
      have a3 := u3.2 c3
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c_lt_trans c32 c21) (by simpa using c32)
      obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
        (above_all p.sb (above_cons a3 c32)) (above_tail p.sc a3) c21
      exact ⟨R, by simpa using run, tr R res⟩
  · -- ukeymerge3_12_3
    intro H1 T1 H2 T2 T3 M len p ab ac c12
    rw [Erlang.lists.«ukeymerge3_12_3/9».eq_def]
    cases T3 with
    | nil =>
      simp only []
      obtain ⟨p', tr⟩ := pushA p (by simpa using c12) (by simp)
      obtain ⟨R, run, res⟩ := m2.1 T1 T2 (H1 :: M) H2 (κ H1) (by simp at len; omega) p' hd_self
      exact ⟨R, by simpa using run, tr R res⟩
    | cons H3 T3 =>
      have k3 := (p.kc H3 (by simp)).1
      simp only [k3, Lynx.Except.ok_bind, le_ok, g_if]
      by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushA p (by simpa using c12) (by simpa using c13)
        obtain ⟨R, run, res⟩ := ih1 T1 T2 T3 (H1 :: M) H2 H3 (κ H1) (Term.list T1)
          (by simp at len; omega) p' hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c13]
      have c31 := not_le_lt c13
      have a3 := ac H3 (by simp)
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c31) (by simpa using c_lt_le c31 c12)
      obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
        (above_all p.sb (above_cons a3 (c_lt_le c31 c12))) (above_tail p.sc a3) c12
      exact ⟨R, by simpa using run, tr R res⟩
  · -- ukeymerge3_21_3
    intro H1 T1 H2 T2 T3 M len p ab ac c21
    have a2 := ab H2 (by simp)
    rw [Erlang.lists.«ukeymerge3_21_3/9».eq_def]
    cases T3 with
    | nil =>
      simp only []
      obtain ⟨p', tr⟩ := pushB p a2 (by simpa using c21) (by simp)
      obtain ⟨R, run, res⟩ := m2.2 T1 H1 T2 (H2 :: M) (by simp at len; omega) p'
        (above_tail p.sb a2)
      exact ⟨R, by simpa using run, tr R res⟩
    | cons H3 T3 =>
      have k3 := (p.kc H3 (by simp)).1
      simp only [k3, Lynx.Except.ok_bind, le_ok, g_if]
      by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushB p a2 (by simpa using c21) (by simpa using c23)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 T2 H3 T3 (H2 :: M) (κ H2) (Term.list T2)
          (by simp at len; omega) p' (above_tail p.sb a2) hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c23]
      have c32 := not_le_lt c23
      have a3 := ac H3 (by simp)
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c_lt_trans c32 c21) (by simpa using c32)
      obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
        (above_all p.sb (above_cons a3 c32)) (above_tail p.sc a3) c21
      exact ⟨R, by simpa using run, tr R res⟩

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

theorem le_ne_lt {a b : Term} (h : (Term.compare (Term.fuel a b) a b).isLE = true) (ne : ¬Term.compare (Term.fuel a b) a b = .eq) :
    Term.compare (Term.fuel a b) a b = .lt := by
  cases e : Term.compare (Term.fuel a b) a b <;> simp_all

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx
section
variable {κ : Term → Term} {Kd : Term → Prop}

theorem preD_BC {M B C : List Term} (p : PreD κ Kd M [] B C) : PreD κ Kd M B C [] :=
  ⟨p.sm, p.sb, p.sc, SD_nil, p.kb, p.kc, fun _ h => by simp at h, p.ub, p.uc, fun _ h => by simp at h⟩

theorem preD_AC {M A C : List Term} (p : PreD κ Kd M A [] C) : PreD κ Kd M A C [] :=
  ⟨p.sm, p.sa, p.sc, SD_nil, p.ka, p.kc, fun _ h => by simp at h, p.ua, p.uc, fun _ h => by simp at h⟩

/-- The head of a descending source is above the rest of it. -/
theorem sd_head {x y : Term} {B : List Term} (s : SD κ (x :: y :: B)) :
    Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt := c_lt_of_gt ((SD_cons.1 s).1 y (by simp))

end
end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx
section
variable {I : Term} {κ : Term → Term}

theorem rkm2 (n : Nat) :
    (∀ T1 H2 T2 M, 2 * (List.length T1 + List.length T2 + 1) + 1 ≤ n → (PreD κ (KdK I κ)) M T1 (H2 :: T2) [] →
      ∃ R, Erlang.lists.«rukeymerge2_1/6» I (Term.list T1) (κ H2) (Term.list T2) (Term.list M) H2 =
        .ok (Term.list R) ∧ ResD κ M T1 (H2 :: T2) [] R) ∧
    (∀ H1 T1 H2M T2 M, 2 * (List.length T1 + List.length T2 + 2) ≤ n → (PreD κ (KdK I κ)) M (H1 :: T1) (H2M :: T2) [] →
      (Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M)).isLE = true →
      ∃ R, Erlang.lists.«rukeymerge2_2/8» I (Term.list T1) (κ H1) (Term.list T2) (Term.list M)
        (κ H2M) H2M H1 = .ok (Term.list R) ∧ ResD κ M (H1 :: T1) (H2M :: T2) [] R) := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro T1 H2 T2 M len p
    rw [Erlang.lists.«rukeymerge2_1/6».eq_def]
    cases T1 with
    | nil =>
      obtain ⟨p', tr⟩ := pushDB p (by simp) (by simp)
      exact ⟨_, by simpa using rev2 T2 (H2 :: M), tr _ (resD_congr (by simp) (resD_fin p'.sm p'.sb p'.ub))⟩
    | cons H1 T1 =>
      have k1 := (p.ka H1 (by simp)).1
      simp only [k1, Lynx.Except.ok_bind, le_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        exact ih2 H1 T1 H2 T2 M (by simp at len; omega) p c12
      simp only [c12]
      obtain ⟨p', tr⟩ := pushDA p (by simpa using not_le_lt c12) (by simp)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p'
      exact ⟨R, by simpa using run, tr R res⟩
  · intro H1 T1 H2M T2 M len p c1
    rw [Erlang.lists.«rukeymerge2_2/8».eq_def]
    cases T2 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simp)
        exact ⟨_, by simpa using rev2 T1 (H1 :: M), tr1 _ (tr2 _ (resD_fin p2.sm p2.sa p2.ua))⟩
      simp only [e, ↓reduceIte]
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using le_ne_lt c1 e) (by simp)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simp)
      exact ⟨_, by simpa using rev2 T1 (H1 :: H2M :: M),
        tr1 _ (tr2 _ (resD_fin p2.sm p2.sa p2.ua))⟩
    | cons H2 T2 =>
      have k2 := (p.kb H2 (by simp)).1
      have s2 := sd_head p.sb
      simp only [k2, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := pushDB p (by simpa using c_le_lt c12 s2) (by simp)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 (H2M :: M) (by simp at len; omega) p1 c12
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c12]
      have c21 := not_le_lt c12
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using le_ne_lt c1 e) (by simp)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: H2M :: M) (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩

theorem rkm3 (n : Nat) :
    (∀ T1 H2 T2 H3 T3 M D1 D2, 2 * (List.length T1 + List.length T2 + List.length T3 + 2) + 1 ≤ n →
      (PreD κ (KdK I κ)) M T1 (H2 :: T2) (H3 :: T3) →
      ∃ R, Erlang.lists.«rukeymerge3_1/11» I (Term.list T1) D1 D2 (κ H2) H2 (Term.list T2) (Term.list M)
        (κ H3) H3 (Term.list T3) = .ok (Term.list R) ∧ ResD κ M T1 (H2 :: T2) (H3 :: T3) R) ∧
    (∀ H1 T1 H2M T2 H3 T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD κ (KdK I κ)) M (H1 :: T1) (H2M :: T2) (H3 :: T3) → (Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M)).isLE = true →
      Term.compare (Term.fuel (κ H3) (κ H2M)) (κ H3) (κ H2M) = .lt →
      ∃ R, Erlang.lists.«rukeymerge3_2/11» I (κ H1) H1 (Term.list T1) (Term.list T2) H2M (κ H2M)
        (Term.list M) (κ H3) H3 (Term.list T3) = .ok (Term.list R) ∧
        ResD κ M (H1 :: T1) (H2M :: T2) (H3 :: T3) R) ∧
    (∀ H1 T1 H2 T2 H3M T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD κ (KdK I κ)) M (H1 :: T1) (H2 :: T2) (H3M :: T3) → (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true →
      (Term.compare (Term.fuel (κ H2) (κ H3M)) (κ H2) (κ H3M)).isLE = true →
      ∃ R, Erlang.lists.«rukeymerge3_12_3/11» I (κ H1) H1 (Term.list T1) (κ H2) H2 (Term.list T2)
        (Term.list M) (κ H3M) H3M (Term.list T3) = .ok (Term.list R) ∧
        ResD κ M (H1 :: T1) (H2 :: T2) (H3M :: T3) R) ∧
    (∀ H1 T1 H2 T2 H3M T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD κ (KdK I κ)) M (H1 :: T1) (H2 :: T2) (H3M :: T3) → Term.compare (Term.fuel (κ H2) (κ H1)) (κ H2) (κ H1) = .lt →
      (Term.compare (Term.fuel (κ H1) (κ H3M)) (κ H1) (κ H3M)).isLE = true →
      ∃ R, Erlang.lists.«rukeymerge3_21_3/11» I (κ H1) H1 (Term.list T1) (κ H2) H2 (Term.list T2)
        (Term.list M) (κ H3M) H3M (Term.list T3) = .ok (Term.list R) ∧
        ResD κ M (H1 :: T1) (H2 :: T2) (H3M :: T3) R) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2, ih12, ih21⟩ := ih
  have m2 := rkm2 (I := I) (κ := κ) n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- rukeymerge3_1
    intro T1 H2 T2 H3 T3 M D1 D2 len p
    rw [Erlang.lists.«rukeymerge3_1/11».eq_def]
    cases T1 with
    | nil =>
      simp only [le_ok, g_if]
      by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨R, run, res⟩ := m2.2 H2 T2 H3 T3 M (by simp at len; omega) (preD_BC p) c23
        exact ⟨R, run, resD_congr (by simp) res⟩
      simp only [c23]
      obtain ⟨p1, tr1⟩ := pushDB p (by simp) (by simpa using not_le_lt c23)
      obtain ⟨R, run, res⟩ := m2.1 T2 H3 T3 (H2 :: M) (by simp at len; omega) (preD_BC p1)
      exact ⟨R, by simpa using run, tr1 R (resD_congr (by simp) res)⟩
    | cons H1 T1 =>
      have k1 := (p.ka H1 (by simp)).1
      simp only [k1, Lynx.Except.ok_bind, le_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
        · simp only [c23, ↓reduceIte]
          exact ih12 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p c12 c23
        simp only [c23]
        exact ih2 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p c12 (not_le_lt c23)
      simp only [c12]
      by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13, ↓reduceIte]
        exact ih21 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p (not_le_lt c12) c13
      simp only [c13]
      obtain ⟨p1, tr1⟩ := pushDA p (by simpa using not_le_lt c12) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) D1 D2 (by simp at len; omega) p1
      exact ⟨R, by simpa using run, tr1 R res⟩
  · -- rukeymerge3_2
    intro H1 T1 H2M T2 H3 T3 M len p c1 c3
    rw [Erlang.lists.«rukeymerge3_2/11».eq_def]
    cases T2 with
    | nil =>
      simp only [le_ok, eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simpa using c_lt_eq c3 (c_eq_symm e))
        obtain ⟨R, run, res⟩ := m2.1 T1 H3 T3 (H1 :: M) (by simp at len; omega) (preD_AC p2)
        exact ⟨R, by simpa using run, tr1 R (tr2 R (resD_congr (by simp) res))⟩
      simp only [e, ↓reduceIte]
      have l12 := le_ne_lt c1 e
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using l12) (by simpa using c3)
      by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨R, run, res⟩ := m2.2 H1 T1 H3 T3 (H2M :: M) (by simp at len; omega) (preD_AC p1) c13
        exact ⟨R, by simpa using run, tr1 R (resD_congr (by simp) res)⟩
      simp only [c13]
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := m2.1 T1 H3 T3 (H1 :: H2M :: M) (by simp at len; omega) (preD_AC p2)
      exact ⟨R, by simpa using run, tr1 R (tr2 R (resD_congr (by simp) res))⟩
    | cons H2 T2 =>
      have k2 := (p.kb H2 (by simp)).1
      have s2 := sd_head p.sb
      simp only [k2, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := pushDB p (by simpa using c_le_lt c12 s2) (by simpa using c3)
        by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
        · simp only [c23, ↓reduceIte]
          obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c12 c23
          exact ⟨R, by simpa using run, tr1 R res⟩
        simp only [c23]
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c12
          (not_le_lt c23)
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c12]
      have c21 := not_le_lt c12
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c_lt_eq c3 (c_eq_symm e))
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) H1 (Term.list T1) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l12 := le_ne_lt c1 e
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using l12) (by simpa using c3)
      by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c21 c13
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c13]
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: H2M :: M) H1 (Term.list T1)
        (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
  · -- rukeymerge3_12_3
    intro H1 T1 H2 T2 H3M T3 M len p c12 c23
    rw [Erlang.lists.«rukeymerge3_12_3/11».eq_def]
    cases T3 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel (κ H2) (κ H3M)) (κ H2) (κ H3M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H2) (by simp) e
        obtain ⟨R, run, res⟩ := m2.2 H1 T1 H2 T2 M (by simp at len; omega) p1 c12
        exact ⟨R, run, tr1 R res⟩
      simp only [e, ↓reduceIte]
      have l23 := le_ne_lt c23 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
      obtain ⟨R, run, res⟩ := m2.2 H1 T1 H2 T2 (H3M :: M) (by simp at len; omega) p1 c12
      exact ⟨R, by simpa using run, tr1 R res⟩
    | cons H3 T3 =>
      have k3 := (p.kc H3 (by simp)).1
      have s3 := sd_head p.sc
      simp only [k3, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c23' : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
      · simp only [c23', ↓reduceIte]
        have l23 := c_le_lt c23' s3
        obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
        obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c12 c23'
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c23']
      have c32 := not_le_lt c23'
      by_cases e : Term.compare (Term.fuel (κ H2) (κ H3M)) (κ H2) (κ H3M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H2) (by simp) e
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p1 c12 c32
        exact ⟨R, run, tr1 R res⟩
      simp only [e, ↓reduceIte]
      have l23 := le_ne_lt c23 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
      obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c12 c32
      exact ⟨R, by simpa using run, tr1 R res⟩
  · -- rukeymerge3_21_3
    intro H1 T1 H2 T2 H3M T3 M len p c21 c13
    rw [Erlang.lists.«rukeymerge3_21_3/11».eq_def]
    cases T3 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H3M)) (κ H1) (κ H3M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
        obtain ⟨R, run, res⟩ := m2.1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l13 := le_ne_lt c13 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
      obtain ⟨R, run, res⟩ := m2.1 T1 H2 T2 (H1 :: H3M :: M) (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
    | cons H3 T3 =>
      have k3 := (p.kc H3 (by simp)).1
      have s3 := sd_head p.sc
      simp only [k3, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c13' : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13', ↓reduceIte]
        have l13 := c_le_lt c13' s3
        obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c21 c13'
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c13']
      have c31 := not_le_lt c13'
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H3M)) (κ H1) (κ H3M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c31)
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) H1 (Term.list T1) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l13 := le_ne_lt c13 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c31)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: H3M :: M) H1 (Term.list T1)
        (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩

end
end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx
section
variable {κ : Term → Term}

theorem eqv_ne_nil {R S : List Term} (e : Eqv κ R S) (h : S ≠ []) : R ≠ [] := by
  obtain ⟨x, S', rfl⟩ := List.exists_cons_of_ne_nil h
  intro hr
  have := e (κ x)
  simp [hr, lk_cons] at this

theorem lk_mem {s z : Term} {A : List Term} (h : lk κ s A = some z) : z ∈ A := by
  induction A with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : Term.compare (Term.fuel (κ y) s) (κ y) s = .eq
    · simp [lk_cons, e] at h; simp [h]
    · simp [lk_cons, e] at h; simp [ih h]

theorem lk_self {x : Term} {A : List Term}
    (h : A.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) (hx : x ∈ A) :
    lk κ (κ x) A = some x := by
  induction A with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at hx
    by_cases e : x = y
    · subst e; simp [lk_cons]
    · have hx' : x ∈ ys := hx.resolve_left e
      simp [lk_cons, h.1 x hx', ih h.2 hx']

theorem mem_of_eqv {R S : List Term} {x : Term}
    (h : R.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) (e : Eqv κ R S) (hx : x ∈ R) :
    x ∈ S := lk_mem ((e (κ x)).symm.trans (lk_self h hx))

theorem eqv_acc {R M X : List Term} (P Q : List Term) (er : Eqv κ R (P ++ M ++ Q)) (em : Eqv κ M X) :
    Eqv κ R (P ++ X ++ Q) := er.trans (((Eqv.refl P).append em).append (Eqv.refl Q))

/-- Members of a merge of keyed sources are keyed. -/
theorem kd_of_eqv {Kd : Term → Prop} {M S : List Term}
    (h : M.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) (e : Eqv κ M S)
    (k : ∀ x ∈ S, Kd x) : ∀ x ∈ M, Kd x := fun x hx => k x (mem_of_eqv h e hx)

/-- Nonempty runs of keyed elements, ascending or descending. -/
def RunsA (Kd : Term → Prop) (Rs : List (List Term)) : Prop :=
  ∀ r ∈ Rs, r ≠ [] ∧ SA κ r ∧ ∀ x ∈ r, Kd x

def RunsD (Kd : Term → Prop) (Rs : List (List Term)) : Prop :=
  ∀ r ∈ Rs, r ≠ [] ∧ SD κ r ∧ ∀ x ∈ r, Kd x

end
end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx
section
variable {I : Term} {κ : Term → Term}

theorem ukm_mergel (n : Nat) :
    (∀ Rs Acc, 4 * (List.length Rs + List.length Acc) + 2 * min (List.length Acc) 1 ≤ n →
      1 ≤ List.length Rs + List.length Acc → RunsA (κ := κ) (KdK I κ) Rs → RunsD (κ := κ) (KdK I κ) Acc →
      ∃ R, Erlang.lists.«ukeymergel/3» I (Term.list (Rs.map Term.list)) (Term.list (Acc.map Term.list)) =
        .ok (Term.list R) ∧ SA κ R ∧ Eqv κ R (Acc.reverse.flatten ++ Rs.flatten)) ∧
    (∀ Rs Acc, 4 * (List.length Rs + List.length Acc) + 2 * min (List.length Acc) 1 + 1 ≤ n →
      1 ≤ List.length Rs + List.length Acc → RunsD (κ := κ) (KdK I κ) Rs → RunsA (κ := κ) (KdK I κ) Acc →
      ∃ R, Erlang.lists.«rukeymergel/3» I (Term.list (Rs.map Term.list)) (Term.list (Acc.map Term.list)) =
        .ok (Term.list R) ∧ SA κ R ∧ Eqv κ R (Rs.reverse.flatten ++ Acc.flatten)) := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro Rs Acc len one ra rd
    rw [Erlang.lists.«ukeymergel/3».eq_def]
    match Rs with
    | [] =>
      simp only [List.map_nil]
      obtain ⟨R, run, sr, er⟩ := ih2 Acc [] (by simp at len one ⊢; omega) (by simpa using one) rd
        (by simp [RunsA])
      exact ⟨R, run, sr, by simpa using er⟩
    | [L] =>
      cases Acc with
      | nil =>
        obtain ⟨_, sl, _⟩ := ra L (by simp)
        exact ⟨L, by simp, sl, by simpa using Eqv.refl L⟩
      | cons A Acc =>
        obtain ⟨nl, sl, kl⟩ := ra L (by simp)
        have rv := rev2 L []
        simp only [List.append_nil] at rv
        simp only [List.map_cons, List.map_nil, ← Term.list_nil, rv,
          Lynx.Except.ok_bind]
        obtain ⟨R, run, sr, er⟩ := ih2 (L.reverse :: A :: Acc) [] (by simp at len ⊢; omega) (by simp)
          (by
            intro r hr
            simp only [List.mem_cons] at hr
            rcases hr with rfl | hr
            · exact ⟨by simpa using nl, SD_reverse.2 sl, fun x hx => kl x (by simpa using hx)⟩
            · exact rd r (by simp [hr]))
          (by simp [RunsA])
        refine ⟨R, by simpa using run, sr, er.trans ?_⟩
        simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.append_assoc]
        exact Eqv.append (Eqv.refl _) (Eqv.append (Eqv.refl _) (eqv_reverse sl.ne))
    | [r1, r2] =>
      obtain ⟨n1, s1, k1⟩ := ra r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := ra r2 (by simp)
      obtain ⟨H1, T1, rfl⟩ := List.exists_cons_of_ne_nil n1
      obtain ⟨H2, T2, rfl⟩ := List.exists_cons_of_ne_nil n2
      have e1 := (k1 H1 (by simp)).1
      obtain ⟨M, run, sm, em⟩ := (ukm2 (I := I) (κ := κ) (T1.length + 1 + (H2 :: T2).length)).2 T1 H1 (H2 :: T2) []
        (by omega) ⟨SD_nil, s1, s2, SA_nil, k1, k2, by simp, fun _ _ _ h => by simp at h,
          fun _ _ => Or.inl fun _ h => by simp at h, by simp⟩ (fun _ _ _ h => by simp at h)
      simp only [List.map_cons, List.map_nil, e1, run,
        Lynx.Except.ok_bind]
      obtain ⟨R, run', sr, er⟩ := ih1 [] (M :: Acc) (by simp at len ⊢; omega) (by simp)
        (by simp [RunsA]) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨eqv_ne_nil em (by simp), sm, kd_of_eqv sm.ne em (by
              intro x hx; simp only [List.nil_append, List.append_nil, List.mem_append] at hx
              rcases hx with hx | hx; exact k1 x hx; exact k2 x hx)⟩
          · exact rd r hr)
      refine ⟨R, by simpa using run', sr, ?_⟩
      have := eqv_acc Acc.reverse.flatten [] (by simpa using er) em
      simpa using this
    | r1 :: r2 :: r3 :: L =>
      obtain ⟨_, s1, k1⟩ := ra r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := ra r2 (by simp)
      obtain ⟨n3, s3, k3⟩ := ra r3 (by simp)
      obtain ⟨H2, T2, rfl⟩ := List.exists_cons_of_ne_nil n2
      obtain ⟨H3, T3, rfl⟩ := List.exists_cons_of_ne_nil n3
      have e2 := (k2 H2 (by simp)).1
      have e3 := (k3 H3 (by simp)).1
      obtain ⟨M, run, sm, em⟩ := (ukm3 (I := I) (κ := κ) (r1.length + T2.length + T3.length + 2)).1
        r1 T2 T3 [] H2 H3 (.cons H2 H3) (Term.list (Acc.map Term.list)) (by omega)
        ⟨SD_nil, s1, s2, s3, k1, k2, k3, fun _ _ _ h => by simp at h,
          fun _ _ => Or.inl fun _ h => by simp at h, fun _ _ => Or.inl fun _ h => by simp at h⟩
        (fun x hx => by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
          rcases hx with h | h | h | h
          · subst h; exact (k2 x (by simp)).2 _ _
          · exact (k2 x (by simp [h])).2 _ _
          · subst h; exact (k3 x (by simp)).2 _ _
          · exact (k3 x (by simp [h])).2 _ _)
      simp only [List.map_cons, e2, e3, run, Lynx.Except.ok_bind]
      obtain ⟨R, run', sr, er⟩ := ih1 L (M :: Acc) (by simp at len ⊢; omega) (by simp only [List.length_cons]; omega)
        (fun r hr => ra r (by simp [hr])) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨eqv_ne_nil em (by simp), sm, kd_of_eqv sm.ne em (by
              intro x hx; simp only [List.nil_append, List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact k1 x hx
              · exact k2 x hx
              · exact k3 x hx)⟩
          · exact rd r hr)
      refine ⟨R, by simpa using run', sr, ?_⟩
      have := eqv_acc Acc.reverse.flatten L.flatten (by simpa using er) em
      simpa using this
  · intro Rs Acc len one rd ra
    rw [Erlang.lists.«rukeymergel/3».eq_def]
    match Rs with
    | [] =>
      simp only [List.map_nil]
      obtain ⟨R, run, sr, er⟩ := ih1 Acc [] (by simp at len one ⊢; omega) (by simpa using one) ra
        (by simp [RunsD])
      exact ⟨R, run, sr, by simpa using er⟩
    | [L] =>
      obtain ⟨nl, sl, kl⟩ := rd L (by simp)
      have rv := rev2 L []
      simp only [List.append_nil] at rv
      simp only [List.map_cons, List.map_nil, ← Term.list_nil, rv,
        Lynx.Except.ok_bind]
      obtain ⟨R, run, sr, er⟩ := ih1 (L.reverse :: Acc) [] (by simp at len ⊢; omega) (by simp)
        (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨by simpa using nl, SA_reverse.2 sl, fun x hx => kl x (by simpa using hx)⟩
          · exact ra r hr)
        (by simp [RunsD])
      refine ⟨R, by simpa using run, sr, er.trans ?_⟩
      simp only [List.reverse_nil, List.flatten_nil, List.nil_append, List.flatten_cons,
        List.reverse_cons, List.append_nil]
      exact Eqv.append (eqv_reverse sl.ne) (Eqv.refl _)
    | [r2, r1] =>
      obtain ⟨n1, s1, k1⟩ := rd r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := rd r2 (by simp)
      obtain ⟨H2, T2, rfl⟩ := List.exists_cons_of_ne_nil n2
      obtain ⟨H1, T1, rfl⟩ := List.exists_cons_of_ne_nil n1
      have e2 := (k2 H2 (by simp)).1
      obtain ⟨M, run, sm, em⟩ := (rkm2 (I := I) (κ := κ) (2 * ((H1 :: T1).length + T2.length + 1) + 1)).1
        (H1 :: T1) H2 T2 [] (by omega) ⟨SA_nil, s1, s2, SD_nil, k1, k2, by simp, fun _ _ _ h => by simp at h,
          fun _ _ _ h => by simp at h, by simp⟩
      simp only [List.map_cons, List.map_nil, e2, run,
        Lynx.Except.ok_bind]
      obtain ⟨R, run', sr, er⟩ := ih2 [] (M :: Acc) (by simp at len ⊢; omega) (by simp)
        (by simp [RunsD]) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨eqv_ne_nil em (by simp), sm, kd_of_eqv sm.ne em (by
              intro x hx; simp only [List.nil_append, List.append_nil, List.mem_append] at hx
              rcases hx with hx | hx; exact k1 x hx; exact k2 x hx)⟩
          · exact ra r hr)
      refine ⟨R, by simpa using run', sr, ?_⟩
      have := eqv_acc [] Acc.flatten (by simpa using er) em
      simpa using this
    | r3 :: r2 :: r1 :: L =>
      obtain ⟨_, s1, k1⟩ := rd r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := rd r2 (by simp)
      obtain ⟨n3, s3, k3⟩ := rd r3 (by simp)
      obtain ⟨H2, T2, rfl⟩ := List.exists_cons_of_ne_nil n2
      obtain ⟨H3, T3, rfl⟩ := List.exists_cons_of_ne_nil n3
      have e2 := (k2 H2 (by simp)).1
      have e3 := (k3 H3 (by simp)).1
      obtain ⟨M, run, sm, em⟩ := (rkm3 (I := I) (κ := κ)
        (2 * (r1.length + T2.length + T3.length + 2) + 1)).1
        r1 H2 T2 H3 T3 [] (Term.list (Acc.map Term.list)) .nil (by omega)
        ⟨SA_nil, s1, s2, s3, k1, k2, k3, fun _ _ _ h => by simp at h,
          fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      simp only [List.map_cons, e2, e3, run, Lynx.Except.ok_bind]
      obtain ⟨R, run', sr, er⟩ := ih2 L (M :: Acc) (by simp at len ⊢; omega) (by simp only [List.length_cons]; omega)
        (fun r hr => rd r (by simp [hr])) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨eqv_ne_nil em (by simp), sm, kd_of_eqv sm.ne em (by
              intro x hx; simp only [List.nil_append, List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact k1 x hx
              · exact k2 x hx
              · exact k3 x hx)⟩
          · exact ra r hr)
      refine ⟨R, by simpa using run', sr, ?_⟩
      have := eqv_acc L.reverse.flatten Acc.flatten (by simpa using er) em
      simpa using this

end
end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx
section
variable {κ : Term → Term}

/-- An element moved into the middle of a run, past keys it does not share. -/
theorem ins_mid {P A B L : List Term} {z : Term}
    (h : ∀ y ∈ A ++ B, Term.compare (Term.fuel (κ y) (κ z)) (κ y) (κ z) ≠ .eq) :
    Eqv κ (P ++ (A ++ z :: B) ++ L) (P ++ (A ++ B) ++ z :: L) := by
  have e1 := eqv_move (κ := κ) (A := A) (B := B ++ L) (x := z) (fun y hy => h y (by simp [hy]))
  have e2 := eqv_move (κ := κ) (A := A ++ B) (B := L) (x := z) h
  simp only [List.append_assoc] at e1 e2 ⊢
  exact (Eqv.refl P).append (e1.trans e2.symm)

theorem drop_at {P L : List Term} {y z : Term} (hy : y ∈ P) (e : Term.compare (Term.fuel (κ y) (κ z)) (κ y) (κ z) = .eq) :
    Eqv κ (P ++ L) (P ++ z :: L) := (eqv_drop hy e).symm

theorem not_islt {a b : Term} (h : ¬Term.compare (Term.fuel a b) a b = .lt) : ¬(Term.compare (Term.fuel a b) a b).isLT = true := by
  cases e : Term.compare (Term.fuel a b) a b <;> simp_all

theorem lt_swap_of {a b : Term} (e : ¬Term.compare (Term.fuel a b) a b = .eq) (l : ¬Term.compare (Term.fuel a b) a b = .lt) :
    Term.compare (Term.fuel b a) b a = .lt := by
  cases e' : Term.compare (Term.fuel a b) a b
  · exact absurd e' l
  · exact absurd e' e
  · exact c_lt_of_gt e'

end
end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx
section
variable {I : Term} {κ : Term → Term}

theorem uks1_end (X Y : Term) (R : List Term) (Rs : List (List Term)) (sc : SD κ (Y :: X :: R))
    (kc : ∀ x ∈ Y :: X :: R, (KdK I κ) x) (rs : RunsD (κ := κ) (KdK I κ) Rs) :
    ∃ Res, Erlang.lists.«ukeysplit_1/8» I X (κ X) Y (κ Y) (Term.list []) (Term.list R)
      (Term.list (Rs.map Term.list)) = .ok (Term.list Res) ∧ SA κ Res ∧
      Eqv κ Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ []) := by
  rw [Erlang.lists.«ukeysplit_1/8».eq_def]
  obtain ⟨Res, run, sr, er⟩ := (ukm_mergel (I := I) (κ := κ) (4 * (Rs.length + 2) + 1)).2
    ((Y :: X :: R) :: Rs) [] (by simp; omega) (by simp) (by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨by simp, sc, kc⟩
      · exact rs r hr) (by simp [RunsA])
  exact ⟨Res, by simpa using run, sr, by simpa using er⟩

theorem uks11_end (X Y S : Term) (R : List Term) (Rs : List (List Term)) (sc : SD κ (Y :: X :: R))
    (kc : ∀ x ∈ Y :: X :: R, (KdK I κ) x) (ks : (KdK I κ) S) (rs : RunsD (κ := κ) (KdK I κ) Rs) :
    ∃ Res, Erlang.lists.«ukeysplit_1_1/10» I X (κ X) Y (κ Y) (Term.list []) (Term.list R)
      (Term.list (Rs.map Term.list)) S (κ S) = .ok (Term.list Res) ∧ SA κ Res ∧
      Eqv κ Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ [S]) := by
  rw [Erlang.lists.«ukeysplit_1_1/10».eq_def]
  obtain ⟨Res, run, sr, er⟩ := (ukm_mergel (I := I) (κ := κ) (4 * (Rs.length + 3) + 1)).2
    ([S] :: (Y :: X :: R) :: Rs) [] (by simp; omega) (by simp) (by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact ⟨by simp, by simp [SD], by simpa using ks⟩
      · exact ⟨by simp, sc, kc⟩
      · exact rs r hr) (by simp [RunsA])
  exact ⟨Res, by simpa using run, sr, by simpa using er⟩

theorem uks1 (n : Nat) :
    (∀ X Y L R Rs, List.length L ≤ n → SD κ (Y :: X :: R) → (∀ x ∈ Y :: X :: R, (KdK I κ) x) →
      RunsD (κ := κ) (KdK I κ) Rs → (∀ x ∈ L, (KdK I κ) x) →
      ∃ Res, Erlang.lists.«ukeysplit_1/8» I X (κ X) Y (κ Y) (Term.list L) (Term.list R)
        (Term.list (Rs.map Term.list)) = .ok (Term.list Res) ∧ SA κ Res ∧
        Eqv κ Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ L)) ∧
    (∀ X Y L R Rs S, List.length L ≤ n → SD κ (Y :: X :: R) → (∀ x ∈ Y :: X :: R, (KdK I κ) x) →
      Term.compare (Term.fuel (κ S) (κ X)) (κ S) (κ X) = .lt → (KdK I κ) S → RunsD (κ := κ) (KdK I κ) Rs → (∀ x ∈ L, (KdK I κ) x) →
      ∃ Res, Erlang.lists.«ukeysplit_1_1/10» I X (κ X) Y (κ Y) (Term.list L) (Term.list R)
        (Term.list (Rs.map Term.list)) S (κ S) = .ok (Term.list Res) ∧ SA κ Res ∧
        Eqv κ Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ S :: L)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro X Y L R Rs len sc kc rs _
      cases L with
      | cons => simp at len
      | nil => exact uks1_end X Y R Rs sc kc rs
    · intro X Y L R Rs S len sc kc _ ks rs _
      cases L with
      | cons => simp at len
      | nil => exact uks11_end X Y S R Rs sc kc ks rs
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro X Y L R Rs len sc kc rs kl
    cases L with
    | nil => exact uks1_end X Y R Rs sc kc rs
    | cons Z L =>
    have kz := kl Z (by simp)
    have kl' : ∀ x ∈ L, (KdK I κ) x := fun x hx => kl x (by simp [hx])
    have len' : L.length ≤ n := by simp at len; omega
    have sc' := SD_cons.1 sc
    have yx : Term.compare (Term.fuel (κ X) (κ Y)) (κ X) (κ Y) = .lt := c_lt_of_gt (sc'.1 X (by simp))
    rw [Erlang.lists.«ukeysplit_1/8».eq_def]
    simp only [kz.1, Lynx.Except.ok_bind, eq_ok, lt_ok, g_if]
    by_cases e1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
    · simp only [e1, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L R Rs len' sc kc rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R) (L := L) (y := Y) (z := Z)
        (by simp) e1
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e1, ↓reduceIte]
    have zy : Term.compare (Term.fuel (κ Z) (κ Y)) (κ Z) (κ Y) ≠ .eq := fun e => e1 (c_eq_symm e)
    by_cases l1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .lt
    · simp only [l1, Ordering.isLT_lt, ↓reduceIte]
      have gz := SD.gt_all sc (c_gt_of_lt l1)
      obtain ⟨Res, run, sr, er⟩ := ih1 Y Z L (X :: R) Rs len' (SD_cons.2 ⟨gz, sc⟩)
        (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kc x (by simpa using hx))
        rs kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten) (A := []) (B := Y :: X :: R) (L := L) (z := Z)
        (fun y hy => by have := gz y (by simpa using hy); rw [c_swap, this]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l1' := not_islt l1
    simp only [l1', Bool.false_eq_true, ↓reduceIte]
    have gzy := lt_swap_of e1 l1
    by_cases e2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .eq
    · simp only [e2, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L R Rs len' sc kc rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R) (L := L) (y := X) (z := Z)
        (by simp) e2
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e2, ↓reduceIte]
    have sx := SD_cons.1 sc'.2
    by_cases l2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .lt
    · simp only [l2, Ordering.isLT_lt, ↓reduceIte]
      have gzx := SD.gt_all sc'.2 (c_gt_of_lt l2)
      obtain ⟨Res, run, sr, er⟩ := ih1 Z Y L (X :: R) Rs len'
        (SD_cons.2 ⟨fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact c_gt_of_lt gzy
            · exact sc'.1 w (by simpa using hw), SD_cons.2 ⟨gzx, sc'.2⟩⟩)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact kc x (by simp)
          · exact kz
          · exact kc x (by simp [hx]))
        rs kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten) (A := [Y]) (B := X :: R) (L := L) (z := Z)
        (fun y hy => by
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
          rcases hy with rfl | hy
          · intro e; exact zy (c_eq_symm e)
          · have := gzx y (by simpa using hy); rw [c_swap, this]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l2' := not_islt l2
    simp only [l2', Bool.false_eq_true, ↓reduceIte]
    have gzx := lt_swap_of e2 l2
    cases R with
    | nil =>
      simp only [Term.compare_self, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L [Z] Rs len'
        (by simp [SD]; exact ⟨⟨sc'.1 X (by simp), c_gt_of_lt (c_lt_trans gzx yx)⟩, c_gt_of_lt gzx⟩)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact kc x (by simp)
          · exact kc x (by simp)
          · exact kz)
        rs kl'
      exact ⟨Res, by simpa using run, sr, by simpa using er⟩
    | cons r R =>
      have : ¬Term.compare (Term.fuel (Term.list (r :: R)) .nil) (Term.list (r :: R)) .nil = .eq := by simp
      simp only [this, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L (r :: R) Rs Z len' sc kc gzx kz rs kl'
      exact ⟨Res, run, sr, by simpa using er⟩
  · intro X Y L R Rs S len sc kc sx ks rs kl
    cases L with
    | nil => exact uks11_end X Y S R Rs sc kc ks rs
    | cons Z L =>
    have kz := kl Z (by simp)
    have kl' : ∀ x ∈ L, (KdK I κ) x := fun x hx => kl x (by simp [hx])
    have len' : L.length ≤ n := by simp at len; omega
    have sc' := SD_cons.1 sc
    have yx : Term.compare (Term.fuel (κ X) (κ Y)) (κ X) (κ Y) = .lt := c_lt_of_gt (sc'.1 X (by simp))
    have sy := c_lt_trans sx yx
    rw [Erlang.lists.«ukeysplit_1_1/10».eq_def]
    simp only [kz.1, Lynx.Except.ok_bind, eq_ok, lt_ok, g_if]
    by_cases e1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
    · simp only [e1, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := Y)
        (z := Z) (by simp) e1
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e1, ↓reduceIte]
    have zy : Term.compare (Term.fuel (κ Z) (κ Y)) (κ Z) (κ Y) ≠ .eq := fun e => e1 (c_eq_symm e)
    by_cases l1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .lt
    · simp only [l1, Ordering.isLT_lt, ↓reduceIte]
      have gz := SD.gt_all sc (c_gt_of_lt l1)
      obtain ⟨Res, run, sr, er⟩ := ih2 Y Z L (X :: R) Rs S len' (SD_cons.2 ⟨gz, sc⟩)
        (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kc x (by simpa using hx))
        sy ks rs kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten) (A := []) (B := Y :: X :: R ++ [S]) (L := L)
        (z := Z) (fun y hy => by
          simp only [List.nil_append, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · have := gz y hy; rw [c_swap, this]; simp
          · rw [c_lt_trans sy l1]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l1' := not_islt l1
    simp only [l1', Bool.false_eq_true, ↓reduceIte]
    have gzy := lt_swap_of e1 l1
    by_cases e2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .eq
    · simp only [e2, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := X)
        (z := Z) (by simp) e2
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e2, ↓reduceIte]
    by_cases l2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .lt
    · simp only [l2, Ordering.isLT_lt, ↓reduceIte]
      have gzx := SD.gt_all sc'.2 (c_gt_of_lt l2)
      obtain ⟨Res, run, sr, er⟩ := ih2 Z Y L (X :: R) Rs S len'
        (SD_cons.2 ⟨fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact c_gt_of_lt gzy
            · exact sc'.1 w (by simpa using hw), SD_cons.2 ⟨gzx, sc'.2⟩⟩)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact kc x (by simp)
          · exact kz
          · exact kc x (by simp [hx]))
        (c_lt_trans sx l2) ks rs kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten) (A := [Y]) (B := X :: R ++ [S]) (L := L) (z := Z)
        (fun y hy => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | hy | rfl
          · intro e; exact zy (c_eq_symm e)
          · rw [c_swap, gzx _ (by simp)]; simp
          · rw [c_swap, gzx y (by simp [hy])]; simp
          · rw [c_lt_trans sx l2]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l2' := not_islt l2
    simp only [l2', Bool.false_eq_true, ↓reduceIte]
    have rs' : RunsD (κ := κ) (KdK I κ) ((Y :: X :: R) :: Rs) := by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨by simp, sc, kc⟩
      · exact rs r hr
    by_cases e3 : Term.compare (Term.fuel (κ S) (κ Z)) (κ S) (κ Z) = .eq
    · simp only [e3, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := S)
        (z := Z) (by simp) e3
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e3, ↓reduceIte]
    by_cases l3 : Term.compare (Term.fuel (κ S) (κ Z)) (κ S) (κ Z) = .lt
    · simp only [l3, Ordering.isLT_lt, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 S Z L [] ((Y :: X :: R) :: Rs) len'
        (by simp [SD]; exact c_gt_of_lt l3)
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact ks)
        rs' kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R) (A := []) (B := [S]) (L := L)
        (z := Z) (fun y hy => by simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact e3)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l3' := not_islt l3
    simp only [l3', Bool.false_eq_true, ↓reduceIte]
    have gzs := lt_swap_of e3 l3
    obtain ⟨Res, run, sr, er⟩ := ih1 Z S L [] ((Y :: X :: R) :: Rs) len'
      (by simp [SD]; exact c_gt_of_lt gzs)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ks; exact kz)
      rs' kl'
    exact ⟨Res, by simpa using run, sr, by simpa using er⟩

theorem uks2 (n : Nat) : ∀ Y L R, List.length L ≤ n → SA κ (Y :: R) → R ≠ [] → (∀ x ∈ Y :: R, (KdK I κ) x) →
    (∀ x ∈ L, (KdK I κ) x) →
    ∃ Res, Erlang.lists.«ukeysplit_2/5» I Y (κ Y) (Term.list L) (Term.list R) = .ok (Term.list Res) ∧
      SA κ Res ∧ Eqv κ Res ((Y :: R) ++ L) := by
  induction n with
  | zero =>
    intro Y L R len sr _ _ _
    cases L with
    | cons => simp at len
    | nil =>
      rw [Erlang.lists.«ukeysplit_2/5».eq_def]
      exact ⟨Y :: R, by simp, sr, by simpa using Eqv.refl (Y :: R)⟩
  | succ n ih =>
  intro Y L R len sr rn kr kl
  cases L with
  | nil =>
    rw [Erlang.lists.«ukeysplit_2/5».eq_def]
    exact ⟨Y :: R, by simp, sr, by simpa using Eqv.refl (Y :: R)⟩
  | cons Z L =>
  have kz := kl Z (by simp)
  have kl' : ∀ x ∈ L, (KdK I κ) x := fun x hx => kl x (by simp [hx])
  have len' : L.length ≤ n := by simp at len; omega
  have sr' := SA_cons.1 sr
  rw [Erlang.lists.«ukeysplit_2/5».eq_def]
  simp only [kz.1, Lynx.Except.ok_bind, eq_ok, lt_ok, g_if]
  by_cases e1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
  · simp only [e1, ↓reduceIte]
    obtain ⟨Res, run, s, er⟩ := ih Y L R len' sr rn kr kl'
    have dd := drop_at (κ := κ) (P := Y :: R) (L := L) (y := Y) (z := Z) (by simp) e1
    exact ⟨Res, run, s, er.trans dd⟩
  simp only [e1, ↓reduceIte]
  by_cases l1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .lt
  · simp only [l1, Ordering.isLT_lt, ↓reduceIte]
    have rv := rev2 R []
    simp only [List.append_nil] at rv
    simp only [rv, Lynx.Except.ok_bind]
    obtain ⟨Res, run, s, er⟩ := (uks1 (I := I) (κ := κ) L.length).1 Y Z L [] [R.reverse] (by omega)
      (by simp [SD]; exact c_gt_of_lt l1)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exact kz; exact kr _ (by simp))
      (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        exact ⟨by simpa using rn, SD_reverse.2 sr'.2, fun x hx => kr x (by simp at hx; simp [hx])⟩)
      kl'
    refine ⟨Res, by simpa using run, s, er.trans ?_⟩
    -- rev R ++ [Z, Y] ++ L ≈ Y :: R ++ Z :: L
    have e2 := eqv_move (κ := κ) (A := R ++ [Z]) (B := L) (x := Y) (by
      intro y hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with hy | rfl
      · rw [c_swap, sr'.1 y hy]; simp
      · intro e; exact e1 (c_eq_symm e))
    have e3 := (eqv_reverse (κ := κ) (SA.ne sr'.2)).append (Eqv.refl (Z :: Y :: L))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e2 e3 ⊢
    simpa using e3.trans e2
  have zy := lt_swap_of e1 l1
  simp only [not_islt l1, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Res, run, s, er⟩ := ih Z L (Y :: R) len' (SA_cons.2 ⟨SA.lt_all sr zy, sr⟩) (by simp)
    (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kr x (by simpa using hx))
    kl'
  have := eqv_move (κ := κ) (A := Y :: R) (B := L) (x := Z) (fun y hy => by
    have := SA.lt_all sr zy y hy; rw [c_swap, this]; simp)
  exact ⟨Res, by simpa using run, s, er.trans (by simpa using this.symm)⟩

theorem uksort1 (n : Nat) : ∀ X L, List.length L ≤ n → (KdK I κ) X → (∀ x ∈ L, (KdK I κ) x) →
    ∃ Res, Erlang.lists.«ukeysort_1/4» I X (κ X) (Term.list L) = .ok (Term.list Res) ∧
      SA κ Res ∧ Eqv κ Res (X :: L) := by
  induction n with
  | zero =>
    intro X L len _ _
    cases L with
    | cons => simp at len
    | nil =>
      rw [Erlang.lists.«ukeysort_1/4».eq_def]
      exact ⟨[X], by simp, by simp [SA], Eqv.refl _⟩
  | succ n ih =>
  intro X L len kx kl
  cases L with
  | nil =>
    rw [Erlang.lists.«ukeysort_1/4».eq_def]
    exact ⟨[X], by simp, by simp [SA], Eqv.refl _⟩
  | cons Z L =>
  have kz := kl Z (by simp)
  have kl' : ∀ x ∈ L, (KdK I κ) x := fun x hx => kl x (by simp [hx])
  rw [Erlang.lists.«ukeysort_1/4».eq_def]
  simp only [kz.1, Lynx.Except.ok_bind, eq_ok, lt_ok, g_if]
  by_cases e1 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .eq
  · simp only [e1, ↓reduceIte]
    obtain ⟨Res, run, s, er⟩ := ih X L (by simp at len; omega) kx kl'
    exact ⟨Res, run, s, er.trans (drop_at (P := [X]) (y := X) (by simp) e1)⟩
  simp only [e1, ↓reduceIte]
  have swap : Eqv κ ([Z, X] ++ L) (X :: Z :: L) := by
    have := eqv_move (κ := κ) (A := [X]) (B := L) (x := Z) (fun y hy => by
      simp at hy; subst hy; exact e1)
    simpa using this.symm
  by_cases l1 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .lt
  · simp only [l1, Ordering.isLT_lt, ↓reduceIte]
    obtain ⟨Res, run, s, er⟩ := (uks1 (I := I) (κ := κ) L.length).1 X Z L [] [] (by omega)
      (by simp [SD]; exact c_gt_of_lt l1)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact kx)
      (by simp [RunsD]) kl'
    exact ⟨Res, by simpa using run, s, er.trans (by simpa using swap)⟩
  have zx := lt_swap_of e1 l1
  simp only [not_islt l1, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Res, run, s, er⟩ := uks2 (I := I) (κ := κ) L.length Z L [X] (by omega)
    (by simp [SA]; exact zx) (by simp)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact kx)
    kl'
  exact ⟨Res, by simpa using run, s, er.trans (by simpa using swap)⟩

end
end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx
section
variable {κ : Term → Term}

theorem eqv_perm {A B : List Term} (p : A.Perm B)
    (h : A.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) : Eqv κ A B := by
  induction p with
  | nil => exact Eqv.refl _
  | cons x _ ih => exact Eqv.cons x (ih (List.pairwise_cons.1 h).2)
  | swap x y l =>
    have hyx : Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) ≠ .eq := (List.pairwise_cons.1 h).1 x (by simp)
    have := eqv_move (κ := κ) (A := [y]) (B := l) (x := x) (by simpa using hyx)
    simpa using this
  | trans p1 _ ih1 ih2 =>
    exact (ih1 h).trans (ih2 ((p1.pairwise_iff fun e => fun e' => e (c_eq_symm e')).1 h))

theorem and_tt : Erlang.erlang.«and/2» (.atom "true") (.atom "true") = .ok (.atom "true") := by
  simp [Erlang.erlang.«and/2»]

theorem small2 {a b : Term} (h : Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) = .lt) : SA κ [a, b] := by
  simp [SA, h]

theorem small3 {a b c : Term} (h1 : Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) = .lt) (h2 : Term.compare (Term.fuel (κ b) (κ c)) (κ b) (κ c) = .lt) :
    SA κ [a, b, c] := by
  simp [SA, h1, h2, c_lt_trans h1 h2]

/-- `lists:ukeysort/2` returns the strictly key-sorted list of the first element of each key. -/
theorem ukeysort_spec (i : Int) (hi : 0 < i) (L : List Term) (kl : ∀ x ∈ L, KdK (.integer i) κ x) :
    ∃ R, Erlang.lists.«ukeysort/2» (.integer i) (Term.list L) = .ok (Term.list R) ∧ SA κ R ∧
      Eqv κ R L := by
  rw [Erlang.lists.«ukeysort/2».eq_def]
  simp only [Erlang.erlang.«>/2_integers», hi, ↓reduceIte, Lynx.Except.ok_bind, Term.true, and_tt,
    Lynx.Except.guard_ok]
  match L with
  | [] => exact ⟨[], by simp, by simp, Eqv.refl _⟩
  | [x] => exact ⟨[x], by simp, by simp [SA], Eqv.refl _⟩
  | X :: Y :: T =>
  have kx := kl X (by simp)
  have ky := kl Y (by simp)
  have kt : ∀ x ∈ T, KdK (.integer i) κ x := fun x hx => kl x (by simp [hx])
  simp only [kx.1, ky.1, Lynx.Except.ok_bind, eq_ok, lt_ok, le_ok, g_if]
  by_cases e : Term.compare (Term.fuel (κ X) (κ Y)) (κ X) (κ Y) = .eq
  · simp only [e, ↓reduceIte]
    obtain ⟨R, run, s, er⟩ := uksort1 (I := .integer i) (κ := κ) T.length X T (by omega) kx kt
    exact ⟨R, run, s, er.trans (drop_at (P := [X]) (y := X) (by simp) e)⟩
  simp only [e, ↓reduceIte]
  by_cases l : Term.compare (Term.fuel (κ X) (κ Y)) (κ X) (κ Y) = .lt
  · simp only [l, Ordering.isLT_lt, ↓reduceIte]
    match T with
    | [] => exact ⟨[X, Y], by simp, small2 l, Eqv.refl _⟩
    | [Z] =>
      have kz := (kl Z (by simp)).1
      simp only [kz, Lynx.Except.ok_bind]
      by_cases e2 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
      · simp only [e2, ↓reduceIte]
        exact ⟨[X, Y], by simp, small2 l, drop_at (P := [X, Y]) (L := []) (y := Y) (by simp) e2⟩
      simp only [e2, ↓reduceIte]
      by_cases l2 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .lt
      · simp only [l2, Ordering.isLT_lt, ↓reduceIte]
        exact ⟨[X, Y, Z], by simp, small3 l l2, Eqv.refl _⟩
      simp only [not_islt l2, Bool.false_eq_true, ↓reduceIte]
      have zy := lt_swap_of e2 l2
      by_cases e3 : Term.compare (Term.fuel (κ Z) (κ X)) (κ Z) (κ X) = .eq
      · simp only [e3, ↓reduceIte]
        exact ⟨[X, Y], by simp, small2 l,
          drop_at (P := [X, Y]) (L := []) (y := X) (by simp) (c_eq_symm e3)⟩
      simp only [e3, ↓reduceIte]
      have e3' : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) ≠ .eq := fun h => e3 (c_eq_symm h)
      by_cases l3 : (Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z)).isLE = true
      · simp only [l3, ↓reduceIte]
        have xz := le_ne_lt l3 e3'
        have s := small3 xz zy
        exact ⟨[X, Z, Y], by simp, s, eqv_perm (.cons X (.swap Y Z [])) s.ne⟩
      simp only [l3, Bool.false_eq_true, ↓reduceIte]
      have s := small3 (not_le_lt l3) l
      exact ⟨[Z, X, Y], by simp, s, eqv_perm (List.perm_append_singleton Z [X, Y]).symm s.ne⟩
    | Z :: W :: T' =>
      simp only []
      obtain ⟨R, run, s, er⟩ := (uks1 (I := .integer i) (κ := κ) (T'.length + 2)).1 X Y (Z :: W :: T') []
        [] (by simp) (by simp [SD]; exact c_gt_of_lt l)
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ky; exact kx)
        (by simp [RunsD]) kt
      have := eqv_move (κ := κ) (A := [Y]) (B := Z :: W :: T') (x := X)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact fun h => e (c_eq_symm h))
      exact ⟨R, by simpa using run, s, er.trans (by simpa using this)⟩
  simp only [not_islt l, Bool.false_eq_true, ↓reduceIte]
  have yx := lt_swap_of e l
  have swap : ∀ T, Eqv κ (Y :: X :: T) (X :: Y :: T) := fun T => by
    have := eqv_move (κ := κ) (A := [Y]) (B := T) (x := X)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact fun h => e (c_eq_symm h))
    simpa using this
  match T with
  | [] => exact ⟨[Y, X], by simp, small2 yx, swap []⟩
  | [Z] =>
    have kz := (kl Z (by simp)).1
    simp only [kz, Lynx.Except.ok_bind]
    by_cases e2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .eq
    · simp only [e2, ↓reduceIte]
      exact ⟨[Y, X], by simp, small2 yx,
        (swap []).trans (drop_at (P := [X, Y]) (L := []) (y := X) (by simp) e2)⟩
    simp only [e2, ↓reduceIte]
    by_cases l2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .lt
    · simp only [l2, Ordering.isLT_lt, ↓reduceIte]
      exact ⟨[Y, X, Z], by simp, small3 yx l2, swap [Z]⟩
    simp only [not_islt l2, Bool.false_eq_true, ↓reduceIte]
    have zx := lt_swap_of e2 l2
    by_cases e3 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
    · simp only [e3, ↓reduceIte]
      exact ⟨[Y, X], by simp, small2 yx,
        (swap []).trans (drop_at (P := [X, Y]) (L := []) (y := Y) (by simp) e3)⟩
    simp only [e3, ↓reduceIte]
    by_cases l3 : (Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z)).isLE = true
    · simp only [l3, ↓reduceIte]
      have s := small3 (le_ne_lt l3 e3) zx
      exact ⟨[Y, Z, X], by simp, s, eqv_perm (List.perm_append_singleton X [Y, Z]) s.ne⟩
    simp only [l3, Bool.false_eq_true, ↓reduceIte]
    have s := small3 (not_le_lt l3) yx
    exact ⟨[Z, Y, X], by simp, s, eqv_perm (List.reverse_perm [X, Y, Z]) s.ne⟩
  | Z :: W :: T' =>
    simp only []
    obtain ⟨R, run, s, er⟩ := uks2 (I := .integer i) (κ := κ) (T'.length + 2) Y (Z :: W :: T') [X]
      (by simp) (small2 yx) (by simp)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ky; exact kx)
      kt
    exact ⟨R, by simpa using run, s, er.trans (by simpa using swap (Z :: W :: T'))⟩

end
end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

theorem isgt_lt {a b : Term} (h : (Term.compare (Term.fuel a b) a b).isGT = true) : Term.compare (Term.fuel b a) b a = .lt := by
  cases e : Term.compare (Term.fuel a b) a b <;> simp_all [c_lt_of_gt]

theorem islt_lt {a b : Term} (h : (Term.compare (Term.fuel a b) a b).isLT = true) : Term.compare (Term.fuel a b) a b = .lt := by
  cases e : Term.compare (Term.fuel a b) a b <;> simp_all

theorem not_islt' {a b : Term} (h : ¬(Term.compare (Term.fuel a b) a b).isLT = true) : Term.compare (Term.fuel a b) a b ≠ .lt := by
  intro e; simp [e] at h

theorem gt_of_ne {a b : Term} (l : Term.compare (Term.fuel a b) a b ≠ .lt) (e : ¬Term.compare (Term.fuel a b) a b = .eq) :
    Term.compare (Term.fuel b a) b a = .lt := by
  cases h : Term.compare (Term.fuel a b) a b
  · exact absurd h l
  · exact absurd h e
  · exact c_lt_of_gt h

/-- After an ascending `previous :: terms`, `usortAfter` keeps a strictly ascending tail. -/
theorem usortAfter_sa : ∀ {previous : Term} {terms : List Term}, Term.Ascending (previous :: terms) →
    SA (fun x : Term => x) (previous :: Term.usortAfter previous terms)
  | _, [], _ => by simp [Term.usortAfter, SA]
  | previous, head :: rest, asc => by
    unfold Term.usortAfter
    split
    · exact usortAfter_sa (asc.sublist (.cons_cons _ (.cons _ (.refl _))))
    · rename_i ne
      have ph : Term.compare (Term.fuel previous head) previous head = .lt := by
        have le := List.rel_of_pairwise_cons asc List.mem_cons_self
        simp only [Term.sortLE] at le
        cases h : Term.compare (Term.fuel previous head) previous head <;> simp_all
      refine SA_cons.mpr ⟨fun x hx => ?_, usortAfter_sa asc.of_cons⟩
      rcases List.mem_cons.mp hx with rfl | inner
      · exact ph
      · exact c_lt_le ph (List.rel_of_pairwise_cons asc.of_cons (Term.mem_of_mem_usortAfter inner))

/-- `lists:usort/1` returns a strictly sorted list of terms it was given, keeping one that compares
equal to each of them. -/
theorem usort_spec (L : List Term) :
    ∃ R, Erlang.lists.«usort/1» (Term.list L) = .ok (Term.list R) ∧ SA (fun x : Term => x) R ∧
      (∀ x ∈ R, x ∈ L) ∧ ∀ x ∈ L, ∃ k ∈ R, Term.compare (Term.fuel k x) k x = .eq := by
  refine ⟨Term.usort L, by simp [Erlang.lists.«usort/1»], ?_, fun _ => Term.mem_of_mem_usort,
    fun _ => Term.usort_covers⟩
  unfold Term.usort
  split
  · simp [SA]
  · rename_i sorted
    exact usortAfter_sa (sorted ▸ Term.ascending_sort L)

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- The pair function `map_to_list/1` passes. -/
def mtlF : Term := .function false "Elixir.Module.Types.Descr" "-map_to_list/1-fun-0-" 2 #[]

end Elixir.STTDescrProofsTest.Nest
