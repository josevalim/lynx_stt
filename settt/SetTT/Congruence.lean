import SetTT.Eval

/-!
# Extensional equality is a congruence

Two values are *bisimilar* (`Ext`) when they are equal data, or functions that, applied to any
argument, terminate together with bisimilar results, to any depth. This file proves that
bisimilarity is preserved by substitution into any term (`ext_subst`): evaluating a term with
bisimilar values for its variables, or with a terminating term in place of its value, gives
bisimilar results. It is what makes extensional equality usable as Leibniz equality.

The proof goes through a step-indexed logical relation `V n`, where functions are related when
*related* arguments give related results within `n` steps. Its fundamental lemma is proven by
structural induction on terms, with Löb induction for recursive closures, avoiding Howe's
method. Bisimilarity is included in `V`, and `V` in both directions is bisimilarity.
-/

namespace SetTT

/-! ## Applicative bisimilarity

Two values are bisimilar when they are equal data, or functions that, applied to any argument,
terminate together with bisimilar results, to any depth. -/

def Bisim : Nat → Val → Val → Prop
  | 0, _, _ => True
  | _ + 1, .atom a, .atom b => a = b
  | _ + 1, .int a, .int b => a = b
  | n + 1, .pair v₁ v₂, .pair w₁ w₂ => Bisim (n + 1) v₁ w₁ ∧ Bisim (n + 1) v₂ w₂
  | n + 1, .code f A B, .code g A' B' => f = g ∧ Bisim (n + 1) A A' ∧ Bisim (n + 1) B B'
  | n + 1, .clo b, .clo b' => ∀ u,
      (∀ r, Eval (b.inst2 (.clo b) u) r → ∃ r', Eval (b'.inst2 (.clo b') u) r' ∧ Bisim n r r') ∧
      (∀ r', Eval (b'.inst2 (.clo b') u) r' → ∃ r, Eval (b.inst2 (.clo b) u) r ∧ Bisim n r r')
  | _ + 1, _, _ => False
termination_by n v => (n, sizeOf v)

def Ext (v w : Val) : Prop := ∀ n, Bisim n v w

theorem Bisim.refl : ∀ (n : Nat) (v : Val), Bisim n v v := by
  intro n
  induction n with
  | zero => intro v; simp [Bisim]
  | succ n ih =>
    intro v
    induction v with
    | atom a => simp [Bisim]
    | int a => simp [Bisim]
    | pair v w ihv ihw => simp only [Bisim]; exact ⟨ihv, ihw⟩
    | code f A B ihA ihB => simp only [Bisim]; exact ⟨trivial, ihA, ihB⟩
    | clo b =>
      simp only [Bisim]
      exact fun u => ⟨fun r er => ⟨r, er, ih r⟩, fun r er => ⟨r, er, ih r⟩⟩

theorem Bisim.symm : ∀ (n : Nat) (v w : Val), Bisim n v w → Bisim n w v := by
  intro n
  induction n with
  | zero => intro v w _; simp [Bisim]
  | succ n ih =>
    intro v
    induction v with
    | atom a => intro w h; cases w <;> simp_all [Bisim]
    | int a => intro w h; cases w <;> simp_all [Bisim]
    | pair v₁ v₂ ih₁ ih₂ =>
      intro w h; cases w <;> simp only [Bisim] at h ⊢
      exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
    | code f A B ihA ihB =>
      intro w h; cases w <;> simp only [Bisim] at h ⊢
      exact ⟨h.1.symm, ihA _ h.2.1, ihB _ h.2.2⟩
    | clo b =>
      intro w h; cases w <;> simp only [Bisim] at h ⊢
      intro u
      obtain ⟨h₁, h₂⟩ := h u
      exact ⟨fun r er => let ⟨r', er', hr⟩ := h₂ r er; ⟨r', er', ih _ _ hr⟩,
        fun r er => let ⟨r', er', hr⟩ := h₁ r er; ⟨r', er', ih _ _ hr⟩⟩

theorem Bisim.trans : ∀ (n : Nat) (u v w : Val), Bisim n u v → Bisim n v w → Bisim n u w := by
  intro n
  induction n with
  | zero => intro u v w _ _; simp [Bisim]
  | succ n ih =>
    intro u
    induction u with
    | atom a => intro v w h h'; cases v <;> cases w <;> simp_all [Bisim]
    | int a => intro v w h h'; cases v <;> cases w <;> simp_all [Bisim]
    | pair u₁ u₂ ih₁ ih₂ =>
      intro v w h h'; cases v <;> cases w <;> simp only [Bisim] at h h' ⊢
      exact ⟨ih₁ _ _ h.1 h'.1, ih₂ _ _ h.2 h'.2⟩
    | code f A B ihA ihB =>
      intro v w h h'; cases v <;> cases w <;> simp only [Bisim] at h h' ⊢
      exact ⟨h.1.trans h'.1, ihA _ _ h.2.1 h'.2.1, ihB _ _ h.2.2 h'.2.2⟩
    | clo b =>
      intro v w h h'; cases v <;> cases w <;> simp only [Bisim] at h h' ⊢
      intro x
      obtain ⟨h₁, h₂⟩ := h x
      obtain ⟨h₁', h₂'⟩ := h' x
      exact ⟨fun r er => let ⟨r', er', hr⟩ := h₁ r er; let ⟨r'', er'', hr'⟩ := h₁' r' er'; ⟨r'', er'', ih _ _ _ hr hr'⟩,
        fun r er => let ⟨r', er', hr⟩ := h₂' r er; let ⟨r'', er'', hr'⟩ := h₂ r' er'; ⟨r'', er'', ih _ _ _ hr' hr⟩⟩

/-- On data, extensional equality is equality. -/
theorem Bisim.data : ∀ (v w : Val), v.isData → Bisim 1 v w → v = w := by
  intro v
  induction v with
  | atom a => intro w _ h; cases w <;> simp_all [Bisim]
  | int a => intro w _ h; cases w <;> simp_all [Bisim]
  | pair v₁ v₂ ih₁ ih₂ =>
    intro w hd h
    simp only [Val.isData, Bool.and_eq_true] at hd
    cases w <;> simp only [Bisim] at h
    rw [ih₁ _ hd.1 h.1, ih₂ _ hd.2 h.2]
  | _ => intro w hd; simp [Val.isData] at hd


theorem Bisim.mono : ∀ (n : Nat) (v w : Val), Bisim n v w → ∀ m, m ≤ n → Bisim m v w := by
  intro n
  induction n with
  | zero => intro v w _ m hm; cases hm; simp [Bisim]
  | succ n ih =>
    intro v
    induction v with
    | atom a => intro w h m hm; cases m with
      | zero => simp [Bisim]
      | succ m => cases w <;> simp_all [Bisim]
    | int a => intro w h m hm; cases m with
      | zero => simp [Bisim]
      | succ m => cases w <;> simp_all [Bisim]
    | pair v₁ v₂ ih₁ ih₂ => intro w h m hm; cases m with
      | zero => simp [Bisim]
      | succ m =>
        cases w <;> simp only [Bisim] at h ⊢
        exact ⟨ih₁ _ h.1 _ hm, ih₂ _ h.2 _ hm⟩
    | code f A B ihA ihB => intro w h m hm; cases m with
      | zero => simp [Bisim]
      | succ m =>
        cases w <;> simp only [Bisim] at h ⊢
        exact ⟨h.1, ihA _ h.2.1 _ hm, ihB _ h.2.2 _ hm⟩
    | clo b => intro w h m hm; cases m with
      | zero => simp [Bisim]
      | succ m =>
        cases w <;> simp only [Bisim] at h ⊢
        intro u
        obtain ⟨h₁, h₂⟩ := h u
        exact ⟨fun r er => let ⟨r', er', hr⟩ := h₁ r er; ⟨r', er', ih _ _ hr _ (by omega)⟩,
          fun r er => let ⟨r', er', hr⟩ := h₂ r er; ⟨r', er', ih _ _ hr _ (by omega)⟩⟩

theorem Bisim.mono_pair_left {n : Nat} {v₁ v₂ w₁ w₂ : Val}
    (h : Bisim (n + 1) v₁ w₁ ∧ Bisim (n + 1) v₂ w₂) : Bisim n v₁ w₁ := Bisim.mono _ _ _ h.1 _ (by omega)
theorem Bisim.mono_pair_right {n : Nat} {v₁ v₂ w₁ w₂ : Val}
    (h : Bisim (n + 1) v₁ w₁ ∧ Bisim (n + 1) v₂ w₂) : Bisim n v₂ w₂ := Bisim.mono _ _ _ h.2 _ (by omega)
theorem Bisim.mono_code_left {n : Nat} {f g : Former} {A B A' B' : Val}
    (h : f = g ∧ Bisim (n + 1) A A' ∧ Bisim (n + 1) B B') : Bisim n A A' := Bisim.mono _ _ _ h.2.1 _ (by omega)
theorem Bisim.mono_code_right {n : Nat} {f g : Former} {A B A' B' : Val}
    (h : f = g ∧ Bisim (n + 1) A A' ∧ Bisim (n + 1) B B') : Bisim n B B' := Bisim.mono _ _ _ h.2.2 _ (by omega)

/-! ## Evaluation with a count of applications -/

inductive EvalN : Nat → Tm → Val → Prop where
  | atom (a : String) : EvalN 0 (.atom a) (.atom a)
  | int (n : Int) : EvalN 0 (.int n) (.int n)
  | pair {k k' a b v w} : EvalN k a v → EvalN k' b w → EvalN (k + k') (.pair a b) (.pair v w)
  | fst {k a v w} : EvalN k a (.pair v w) → EvalN k (.fst a) v
  | snd {k a v w} : EvalN k a (.pair v w) → EvalN k (.snd a) w
  | fix (b : Tm) : EvalN 0 (.fix b) (.clo b)
  | clo (b : Tm) : EvalN 0 (.clo b) (.clo b)
  | app {k₁ k₂ k₃ f a b v w} : EvalN k₁ f (.clo b) → EvalN k₂ a v → EvalN k₃ (b.inst2 (.clo b) v) w →
      EvalN (k₁ + k₂ + k₃ + 1) (.app f a) w
  | caseT {k₁ k₂ e t e₁ e₂ v w} : EvalN k₁ e v → t.check v = true → EvalN k₂ e₁ w →
      EvalN (k₁ + k₂) (.case e t e₁ e₂) w
  | caseF {k₁ k₂ e t e₁ e₂ v w} : EvalN k₁ e v → t.check v = false → EvalN k₂ e₂ w →
      EvalN (k₁ + k₂) (.case e t e₁ e₂) w
  | code {k k' f a b A B} : EvalN k a A → EvalN k' b B → EvalN (k + k') (.code f a b) (.code f A B)
  | prim {k k' p a b A B w} : EvalN k a A → EvalN k' b B → primOp p A B = some w →
      EvalN (k + k') (.prim p a b) w

theorem EvalN.eval {k : Nat} {e : Tm} {v : Val} (h : EvalN k e v) : Eval e v := by
  induction h with
  | atom => exact .atom _
  | int => exact .int _
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | fix => exact .fix _
  | clo => exact .clo _
  | app _ _ _ ihf iha ihb => exact .app ihf iha ihb
  | caseT _ hc _ ih ih₁ => exact .caseT ih hc ih₁
  | caseF _ hc _ ih ih₂ => exact .caseF ih hc ih₂
  | code _ _ iha ihb => exact .code iha ihb
  | prim _ _ hp iha ihb => exact .prim iha ihb hp

theorem Eval.evalN {e : Tm} {v : Val} (h : Eval e v) : ∃ k, EvalN k e v := by
  induction h with
  | atom => exact ⟨_, .atom _⟩
  | int => exact ⟨_, .int _⟩
  | pair _ _ iha ihb => obtain ⟨_, a⟩ := iha; obtain ⟨_, b⟩ := ihb; exact ⟨_, .pair a b⟩
  | fst _ ih => obtain ⟨_, a⟩ := ih; exact ⟨_, .fst a⟩
  | snd _ ih => obtain ⟨_, a⟩ := ih; exact ⟨_, .snd a⟩
  | fix => exact ⟨_, .fix _⟩
  | clo => exact ⟨_, .clo _⟩
  | app _ _ _ ihf iha ihb =>
    obtain ⟨_, f⟩ := ihf; obtain ⟨_, a⟩ := iha; obtain ⟨_, b⟩ := ihb; exact ⟨_, .app f a b⟩
  | caseT _ hc _ ih ih₁ => obtain ⟨_, a⟩ := ih; obtain ⟨_, b⟩ := ih₁; exact ⟨_, .caseT a hc b⟩
  | caseF _ hc _ ih ih₂ => obtain ⟨_, a⟩ := ih; obtain ⟨_, b⟩ := ih₂; exact ⟨_, .caseF a hc b⟩
  | code _ _ iha ihb => obtain ⟨_, a⟩ := iha; obtain ⟨_, b⟩ := ihb; exact ⟨_, .code a b⟩
  | prim _ _ hp iha ihb => obtain ⟨_, a⟩ := iha; obtain ⟨_, b⟩ := ihb; exact ⟨_, .prim a b hp⟩

theorem EvalN.tm (v : Val) : EvalN 0 v.tm v := by
  induction v with
  | atom a => exact .atom a
  | int n => exact .int n
  | pair v w ihv ihw => exact .pair ihv ihw
  | clo b => exact .clo b
  | code f A B ihA ihB => exact .code ihA ihB

/-- A value evaluates in no step. -/
theorem EvalN.tm_inv {v w : Val} {k : Nat} (h : EvalN k v.tm w) : k = 0 ∧ w = v := by
  induction v generalizing k w with
  | atom a => cases h; exact ⟨rfl, rfl⟩
  | int n => cases h; exact ⟨rfl, rfl⟩
  | clo b => cases h; exact ⟨rfl, rfl⟩
  | pair v₁ v₂ ih₁ ih₂ =>
    cases h with
    | pair h₁ h₂ => obtain ⟨rfl, rfl⟩ := ih₁ h₁; obtain ⟨rfl, rfl⟩ := ih₂ h₂; exact ⟨rfl, rfl⟩
  | code f A B ihA ihB =>
    cases h with
    | code h₁ h₂ => obtain ⟨rfl, rfl⟩ := ihA h₁; obtain ⟨rfl, rfl⟩ := ihB h₂; exact ⟨rfl, rfl⟩

/-! ## The logical relation -/

/-- `V n v v'`: within `n` steps, `v` is approximated by `v'`. Functions are related when related
arguments give related results. -/
def V : Nat → Val → Val → Prop
  | 0, _, _ => True
  | _ + 1, .atom a, .atom b => a = b
  | _ + 1, .int a, .int b => a = b
  | n + 1, .pair v₁ v₂, .pair w₁ w₂ => V (n + 1) v₁ w₁ ∧ V (n + 1) v₂ w₂
  | n + 1, .code f A B, .code g A' B' => f = g ∧ V (n + 1) A A' ∧ V (n + 1) B B'
  | n + 1, .clo b, .clo b' => ∀ j, j ≤ n → ∀ u u', V j u u' →
      ∀ k w, k < j → EvalN k (b.inst2 (.clo b) u) w → ∃ w', Eval (b'.inst2 (.clo b') u') w' ∧ V (j - k) w w'
  | _ + 1, _, _ => False
termination_by n v => (n, sizeOf v)

/-- Terms related within `n` steps. -/
def E (n : Nat) (e e' : Tm) : Prop := ∀ k w, k < n → EvalN k e w → ∃ w', Eval e' w' ∧ V (n - k) w w'

theorem V.mono : ∀ (n : Nat) (v w : Val), V n v w → ∀ m, m ≤ n → V m v w := by
  intro n
  induction n with
  | zero => intro v w _ m hm; cases hm; simp [V]
  | succ n ih =>
    intro v
    induction v with
    | atom a =>
      intro w h m hm; cases m with
      | zero => simp [V]
      | succ m => cases w <;> simp_all [V]
    | int a =>
      intro w h m hm; cases m with
      | zero => simp [V]
      | succ m => cases w <;> simp_all [V]
    | pair v₁ v₂ ih₁ ih₂ =>
      intro w h m hm; cases m with
      | zero => simp [V]
      | succ m =>
        cases w <;> simp only [V] at h ⊢
        exact ⟨ih₁ _ h.1 _ hm, ih₂ _ h.2 _ hm⟩
    | code f A B ihA ihB =>
      intro w h m hm; cases m with
      | zero => simp [V]
      | succ m =>
        cases w <;> simp only [V] at h ⊢
        exact ⟨h.1, ihA _ h.2.1 _ hm, ihB _ h.2.2 _ hm⟩
    | clo b =>
      intro w h m hm; cases m with
      | zero => simp [V]
      | succ m =>
        cases w <;> simp only [V] at h ⊢
        exact fun j hj => h j (by omega)

theorem E.mono {n m : Nat} {e e' : Tm} (h : E n e e') (hm : m ≤ n) : E m e e' := by
  intro k w hk ev
  obtain ⟨w', ew', hv⟩ := h k w (by omega) ev
  exact ⟨w', ew', V.mono _ _ _ hv _ (by omega)⟩

theorem E.of_V {n : Nat} {v v' : Val} (h : V n v v') : E n v.tm v'.tm := by
  intro k w _ ev
  obtain ⟨rfl, rfl⟩ := EvalN.tm_inv ev
  exact ⟨v', Eval.tm v', by simpa using h⟩

/-- Related values pass the same tests. -/
theorem V.check {n : Nat} (t : Test) : ∀ {v v' : Val}, V (n + 1) v v' → t.check v = t.check v' := by
  induction t with
  | any => intro v v' _; rfl
  | atom a => intro v v' h; cases v <;> cases v' <;> simp_all [V, Test.check]
  | atoms => intro v v' h; cases v <;> cases v' <;> simp_all [V, Test.check]
  | int => intro v v' h; cases v <;> cases v' <;> simp_all [V, Test.check]
  | fn => intro v v' h; cases v <;> cases v' <;> simp_all [V, Test.check]
  | prod s t ihs iht =>
    intro v v' h
    cases v <;> cases v' <;> simp only [V] at h <;> simp only [Test.check]
    rw [ihs h.1, iht h.2]
  | or s t ihs iht => intro v v' h; simp only [Test.check, ihs h, iht h]
  | and s t ihs iht => intro v v' h; simp only [Test.check, ihs h, iht h]
  | not t ih => intro v v' h; simp only [Test.check, ih h]

/-- Related data are equal. -/
theorem V.data {n : Nat} : ∀ {v v' : Val}, v.isData → V (n + 1) v v' → v' = v := by
  intro v
  induction v with
  | atom a => intro v' _ h; cases v' <;> simp_all [V]
  | int a => intro v' _ h; cases v' <;> simp_all [V]
  | pair v₁ v₂ ih₁ ih₂ =>
    intro v' hd h
    simp only [Val.isData, Bool.and_eq_true] at hd
    cases v' <;> simp only [V] at h
    rw [ih₁ hd.1 h.1, ih₂ hd.2 h.2]
  | _ => intro v' hd; simp [Val.isData] at hd

theorem V.isData {n : Nat} : ∀ {v v' : Val}, V (n + 1) v v' → v.isData = v'.isData := by
  intro v
  induction v with
  | atom a => intro v' h; cases v' <;> simp_all [V, Val.isData]
  | int a => intro v' h; cases v' <;> simp_all [V, Val.isData]
  | clo b => intro v' h; cases v' <;> simp_all [V, Val.isData]
  | code f A B => intro v' h; cases v' <;> simp_all [V, Val.isData]
  | pair v₁ v₂ ih₁ ih₂ =>
    intro v' h
    cases v' <;> simp only [V] at h
    simp only [Val.isData, ih₁ h.1, ih₂ h.2]

/-- Results of primitive operations are atoms or integers, related to themselves. -/
theorem V.prim_result {p : Prim} {A B w : Val} (h : primOp p A B = some w) (n : Nat) : V n w w := by
  cases n with
  | zero => simp [V]
  | succ n =>
    cases p <;> cases A <;> cases B <;> simp [primOp] at h <;>
      first
        | (subst h; simp [V, Val.ofBool])
        | (obtain ⟨_, rfl⟩ := h; simp [V, Val.ofBool])
        | skip

theorem V.prim {n : Nat} {p : Prim} {A A' B B' w : Val} (hA : V (n + 1) A A') (hB : V (n + 1) B B')
    (h : primOp p A B = some w) : primOp p A' B' = some w := by
  cases p with
  | eqv =>
    simp only [primOp] at h ⊢
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      rw [V.data hd.1 hA, V.data hd.2 hB]
      simp [hd.1, hd.2, h]
    · cases h
  | _ =>
    cases A <;> cases B <;> simp [primOp] at h <;> cases A' <;> cases B' <;> simp_all [V, primOp]

/-! ## The fundamental lemma -/

def Tm.isVar : Tm → Bool
  | .var _ => true
  | _ => false

/-- Related substitutions: the same variable, or related terms. -/
def RelSub (n : Nat) (σ σ' : Nat → Tm) : Prop := ∀ i, (σ i = σ' i ∧ (σ i).isVar = true) ∨ E n (σ i) (σ' i)

theorem RelSub.mono {n m : Nat} {σ σ' : Nat → Tm} (h : RelSub n σ σ') (hm : m ≤ n) : RelSub m σ σ' := by
  intro i
  rcases h i with h | h
  · exact .inl h
  · exact .inr (h.mono hm)

theorem RelSub.var (n : Nat) : RelSub n Tm.var Tm.var := fun _ => .inl ⟨rfl, rfl⟩

theorem subst_ups_inst2 (b : Tm) (σ : Nat → Tm) (c v : Val) :
    (b.subst (ups (ups σ))).inst2 c v = b.subst (c.tm ⊳ v.tm ⊳ σ) := by
  simp only [Tm.inst2, Tm.subst_subst]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 =>
    simp only [ups, scons_succ, Tm.shift, Tm.subst_rename]
    show (σ i).subst _ = σ i
    exact Tm.subst_var _

theorem V.pair_intro {m : Nat} {v v' w w' : Val} (h₁ : V m v v') (h₂ : V m w w') : V m (.pair v w) (.pair v' w') := by
  cases m with
  | zero => simp [V]
  | succ m => simp only [V]; exact ⟨h₁, h₂⟩

theorem V.code_intro {m : Nat} {f : Former} {A A' B B' : Val} (h₁ : V m A A') (h₂ : V m B B') :
    V m (.code f A B) (.code f A' B') := by
  cases m with
  | zero => simp [V]
  | succ m => simp only [V]; exact ⟨by trivial, h₁, h₂⟩

theorem V.atom_refl (m : Nat) (a : String) : V m (.atom a) (.atom a) := by cases m <;> simp [V]
theorem V.int_refl (m : Nat) (a : Int) : V m (.int a) (.int a) := by cases m <;> simp [V]

/-- A recursive closure is related to its counterpart, when its body is related under related
substitutions: Löb induction on the index. -/
theorem V.clo_rel {b : Tm} (ihb : ∀ m τ τ', RelSub m τ τ' → E m (b.subst τ) (b.subst τ')) {n : Nat}
    {σ σ' : Nat → Tm} (hσ : RelSub n σ σ') :
    ∀ m, m ≤ n → V m (.clo (b.subst (ups (ups σ)))) (.clo (b.subst (ups (ups σ')))) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    cases m with
    | zero => simp [V]
    | succ m =>
      simp only [V]
      intro j hj u u' hu k w hk ev
      rw [subst_ups_inst2] at ev
      rw [subst_ups_inst2]
      apply ihb j _ _ _ k w hk ev
      intro i
      match i with
      | 0 => exact .inr (E.of_V (ih j (by omega) (by omega)))
      | 1 => exact .inr (E.of_V hu)
      | i + 2 => exact (hσ.mono (by omega)) i

theorem fundamental (t : Tm) : ∀ (n : Nat) (σ σ' : Nat → Tm), RelSub n σ σ' → E n (t.subst σ) (t.subst σ') := by
  induction t with
  | var i =>
    intro n σ σ' hσ
    rcases hσ i with ⟨he, hv⟩ | h
    · intro k w _ ev
      simp only [Tm.subst] at ev
      revert ev hv; generalize σ i = x
      intro hv ev
      cases x <;> simp [Tm.isVar] at hv
      cases ev
    · exact h
  | atom a =>
    intro n σ σ' _ k w _ ev
    cases ev
    exact ⟨_, .atom a, V.atom_refl _ a⟩
  | int a =>
    intro n σ σ' _ k w _ ev
    cases ev
    exact ⟨_, .int a, V.int_refl _ a⟩
  | clo b ih =>
    intro n σ σ' _ k w _ ev
    cases ev
    have := V.clo_rel ih (RelSub.var n) n (Nat.le_refl _)
    simp only [Tm.ups_var, Tm.subst_var] at this
    exact ⟨_, .clo b, by simpa using this⟩
  | fix b ih =>
    intro n σ σ' hσ k w _ ev
    simp only [Tm.subst] at ev ⊢
    cases ev
    exact ⟨_, .fix _, by simpa using V.clo_rel ih hσ n (Nat.le_refl _)⟩
  | pair a b iha ihb =>
    intro n σ σ' hσ k w hk ev
    simp only [Tm.subst] at ev ⊢
    cases ev with
    | pair e₁ e₂ =>
      rename_i k₁ k₂ v₁ v₂
      obtain ⟨v₁', ev₁, h₁⟩ := iha n σ σ' hσ k₁ v₁ (by omega) e₁
      obtain ⟨v₂', ev₂, h₂⟩ := ihb n σ σ' hσ k₂ v₂ (by omega) e₂
      exact ⟨_, .pair ev₁ ev₂, V.pair_intro (V.mono _ _ _ h₁ _ (by omega)) (V.mono _ _ _ h₂ _ (by omega))⟩
  | code f a b iha ihb =>
    intro n σ σ' hσ k w hk ev
    simp only [Tm.subst] at ev ⊢
    cases ev with
    | code e₁ e₂ =>
      rename_i k₁ k₂ v₁ v₂
      obtain ⟨v₁', ev₁, h₁⟩ := iha n σ σ' hσ k₁ v₁ (by omega) e₁
      obtain ⟨v₂', ev₂, h₂⟩ := ihb n σ σ' hσ k₂ v₂ (by omega) e₂
      exact ⟨_, .code ev₁ ev₂, V.code_intro (V.mono _ _ _ h₁ _ (by omega)) (V.mono _ _ _ h₂ _ (by omega))⟩
  | fst a ih =>
    intro n σ σ' hσ k w hk ev
    simp only [Tm.subst] at ev ⊢
    cases ev with
    | fst e =>
      obtain ⟨X, ex, h⟩ := ih n σ σ' hσ k _ hk e
      obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      rw [hm] at h
      cases X <;> simp only [V] at h
      exact ⟨_, .fst ex, by rw [hm]; exact h.1⟩
  | snd a ih =>
    intro n σ σ' hσ k w hk ev
    simp only [Tm.subst] at ev ⊢
    cases ev with
    | snd e =>
      obtain ⟨X, ex, h⟩ := ih n σ σ' hσ k _ hk e
      obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      rw [hm] at h
      cases X <;> simp only [V] at h
      exact ⟨_, .snd ex, by rw [hm]; exact h.2⟩
  | app f a ihf iha =>
    intro n σ σ' hσ K w hK ev
    simp only [Tm.subst] at ev ⊢
    cases ev with
    | app ef ea eb =>
      rename_i k₁ k₂ k₃ b u
      obtain ⟨F', eF', hF⟩ := ihf n σ σ' hσ k₁ _ (by omega) ef
      obtain ⟨u', eu', hu⟩ := iha n σ σ' hσ k₂ _ (by omega) ea
      obtain ⟨m, hm⟩ : ∃ m, n - k₁ = m + 1 := ⟨n - k₁ - 1, by omega⟩
      rw [hm] at hF
      cases F' <;> simp only [V] at hF
      rename_i b'
      obtain ⟨w', ew', hw⟩ := hF (n - k₁ - k₂ - 1) (by omega) u u' (V.mono _ _ _ hu _ (by omega)) k₃ w (by omega) eb
      exact ⟨w', .app eF' eu' ew', by
        have : n - k₁ - k₂ - 1 - k₃ = n - (k₁ + k₂ + k₃ + 1) := by omega
        rw [← this]; exact hw⟩
  | case e t e₁ e₂ ih ih₁ ih₂ =>
    intro n σ σ' hσ K w hK ev
    simp only [Tm.subst] at ev ⊢
    cases ev with
    | caseT ee hc e1 =>
      rename_i k₁ k₂ v
      obtain ⟨v', ev', hv⟩ := ih n σ σ' hσ k₁ _ (by omega) ee
      obtain ⟨m, hm⟩ : ∃ m, n - k₁ = m + 1 := ⟨n - k₁ - 1, by omega⟩
      rw [hm] at hv
      obtain ⟨w', ew', hw⟩ := ih₁ n σ σ' hσ k₂ w (by omega) e1
      exact ⟨w', .caseT ev' ((V.check t hv) ▸ hc) ew', V.mono _ _ _ hw _ (by omega)⟩
    | caseF ee hc e2 =>
      rename_i k₁ k₂ v
      obtain ⟨v', ev', hv⟩ := ih n σ σ' hσ k₁ _ (by omega) ee
      obtain ⟨m, hm⟩ : ∃ m, n - k₁ = m + 1 := ⟨n - k₁ - 1, by omega⟩
      rw [hm] at hv
      obtain ⟨w', ew', hw⟩ := ih₂ n σ σ' hσ k₂ w (by omega) e2
      exact ⟨w', .caseF ev' ((V.check t hv) ▸ hc) ew', V.mono _ _ _ hw _ (by omega)⟩
  | prim p a b iha ihb =>
    intro n σ σ' hσ K w hK ev
    simp only [Tm.subst] at ev ⊢
    cases ev with
    | prim ea eb hp =>
      rename_i k₁ k₂ A B
      obtain ⟨A', eA', hA⟩ := iha n σ σ' hσ k₁ _ (by omega) ea
      obtain ⟨B', eB', hB⟩ := ihb n σ σ' hσ k₂ _ (by omega) eb
      obtain ⟨m, hm⟩ : ∃ m, n - k₁ = m + 1 := ⟨n - k₁ - 1, by omega⟩
      obtain ⟨m', hm'⟩ : ∃ m', n - k₂ = m' + 1 := ⟨n - k₂ - 1, by omega⟩
      rw [hm] at hA
      rw [hm'] at hB
      have hA0 := V.mono _ _ _ hA 1 (by omega)
      have hB0 := V.mono _ _ _ hB 1 (by omega)
      exact ⟨w, .prim eA' eB' (V.prim (n := 0) hA0 hB0 hp), V.prim_result hp _⟩

theorem V.refl (n : Nat) (v : Val) : V n v v := by
  have h := fundamental v.tm (n + 1) Tm.var Tm.var (RelSub.var _) 0 v (by omega) (by
    rw [Val.tm_subst]; exact EvalN.tm v)
  obtain ⟨w', ew', hv⟩ := h
  rw [Val.tm_subst] at ew'
  cases Eval.tm_iff.mp ew'
  exact V.mono _ _ _ hv _ (by omega)

/-! ## From the logical relation to bisimilarity -/

theorem Ext.refl (v : Val) : Ext v v := fun n => Bisim.refl n v
theorem Ext.symm {v w : Val} (h : Ext v w) : Ext w v := fun n => Bisim.symm n v w (h n)
theorem Ext.trans {u v w : Val} (h : Ext u v) (h' : Ext v w) : Ext u w :=
  fun n => Bisim.trans n u v w (h n) (h' n)

theorem Ext.atom {a : String} {w : Val} (h : Ext (.atom a) w) : w = .atom a := by
  have := h 1; cases w <;> simp_all [Bisim]

theorem Ext.int {a : Int} {w : Val} (h : Ext (.int a) w) : w = .int a := by
  have := h 1; cases w <;> simp_all [Bisim]

theorem Ext.pair {v₁ v₂ w : Val} (h : Ext (.pair v₁ v₂) w) :
    ∃ w₁ w₂, w = .pair w₁ w₂ ∧ Ext v₁ w₁ ∧ Ext v₂ w₂ := by
  have h1 := h 1
  cases w <;> simp only [Bisim] at h1
  rename_i w₁ w₂
  refine ⟨w₁, w₂, rfl, fun n => ?_, fun n => ?_⟩
  · have := h (n + 1); simp only [Bisim] at this; exact Bisim.mono_pair_left this
  · have := h (n + 1); simp only [Bisim] at this; exact Bisim.mono_pair_right this

theorem Ext.code {f : Former} {A B w : Val} (h : Ext (.code f A B) w) :
    ∃ A' B', w = .code f A' B' ∧ Ext A A' ∧ Ext B B' := by
  have h1 := h 1
  cases w with
  | code g A' B' =>
    simp only [Bisim] at h1
    obtain ⟨rfl, _⟩ := h1
    refine ⟨A', B', rfl, fun n => ?_, fun n => ?_⟩
    · have := h (n + 1); simp only [Bisim] at this; exact Bisim.mono _ _ _ this.2.1 _ (by omega)
    · have := h (n + 1); simp only [Bisim] at this; exact Bisim.mono _ _ _ this.2.2 _ (by omega)
  | _ => simp [Bisim] at h1

theorem Ext.clo {b : Tm} {w : Val} (h : Ext (.clo b) w) :
    ∃ b', w = .clo b' ∧ ∀ u r, Eval (b.inst2 (.clo b) u) r → ∃ r', Eval (b'.inst2 (.clo b') u) r' ∧ Ext r r' := by
  have h1 := h 1
  cases w with
  | clo b' =>
    refine ⟨b', rfl, fun u r er => ?_⟩
    simp only [Bisim] at h1
    obtain ⟨r', er', _⟩ := (h1 u).1 r er
    refine ⟨r', er', fun n => ?_⟩
    have := h (n + 1)
    simp only [Bisim] at this
    obtain ⟨r'', er'', hb⟩ := (this u).1 r er
    cases er'.det er''
    exact hb
  | _ => simp [Bisim] at h1

/-- Bisimilarity on the right preserves the relation. -/
theorem V.ext_right : ∀ (n : Nat) (v w w' : Val), V n v w → Ext w w' → V n v w' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => intro _ _ _ _ _; simp [V]
    | succ n =>
      intro v
      induction v with
      | atom a => intro w w' h e; cases w <;> simp only [V] at h; subst h; rw [Ext.atom e]; simp [V]
      | int a => intro w w' h e; cases w <;> simp only [V] at h; subst h; rw [Ext.int e]; simp [V]
      | pair v₁ v₂ ih₁ ih₂ =>
        intro w w' h e
        cases w <;> simp only [V] at h
        obtain ⟨w₁, w₂, rfl, e₁, e₂⟩ := Ext.pair e
        simp only [V]; exact ⟨ih₁ _ _ h.1 e₁, ih₂ _ _ h.2 e₂⟩
      | code f A B ihA ihB =>
        intro w w' h e
        cases w <;> simp only [V] at h
        obtain ⟨rfl, hA, hB⟩ := h
        obtain ⟨A', B', rfl, eA, eB⟩ := Ext.code e
        simp only [V]; exact ⟨by trivial, ihA _ _ hA eA, ihB _ _ hB eB⟩
      | clo b =>
        intro w w' h e
        cases w <;> simp only [V] at h
        rename_i c
        obtain ⟨c', rfl, ec⟩ := Ext.clo e
        simp only [V]
        intro j hj u u' hu k r hk er
        obtain ⟨s, es, hs⟩ := h j hj u u' hu k r hk er
        obtain ⟨s', es', hss⟩ := ec u' s es
        exact ⟨s', es', ih (j - k) (by omega) r s s' hs hss⟩

/-- Bisimilar values are related. -/
theorem Ext.toV : ∀ (n : Nat) (v v' : Val), Ext v v' → V n v v' := by
  intro n
  cases n with
  | zero => intro _ _ _; simp [V]
  | succ n =>
    intro v
    induction v with
    | atom a => intro v' e; rw [Ext.atom e]; simp [V]
    | int a => intro v' e; rw [Ext.int e]; simp [V]
    | pair v₁ v₂ ih₁ ih₂ =>
      intro v' e
      obtain ⟨w₁, w₂, rfl, e₁, e₂⟩ := Ext.pair e
      simp only [V]; exact ⟨ih₁ _ e₁, ih₂ _ e₂⟩
    | code f A B ihA ihB =>
      intro v' e
      obtain ⟨A', B', rfl, eA, eB⟩ := Ext.code e
      simp only [V]; exact ⟨by trivial, ihA _ eA, ihB _ eB⟩
    | clo b =>
      intro v' e
      obtain ⟨b', rfl, eb⟩ := Ext.clo e
      simp only [V]
      intro j _ u u' hu k r hk er
      have hσ : RelSub j ((Val.clo b).tm ⊳ u.tm ⊳ Tm.var) ((Val.clo b).tm ⊳ u'.tm ⊳ Tm.var) := by
        intro i
        match i with
        | 0 => exact .inr (E.of_V (V.refl j _))
        | 1 => exact .inr (E.of_V hu)
        | i + 2 => exact .inl ⟨rfl, rfl⟩
      obtain ⟨r₁, er₁, hr₁⟩ := fundamental b j _ _ hσ k r hk er
      obtain ⟨r₂, er₂, hr₂⟩ := eb u' r₁ er₁
      exact ⟨r₂, er₂, V.ext_right _ _ _ _ hr₁ hr₂⟩

/-- Values related both ways, at every index, are bisimilar. -/
theorem V.toExt : ∀ (n : Nat) (v w : Val), (∀ m, V m v w) → (∀ m, V m w v) → Bisim n v w := by
  intro n
  induction n with
  | zero => intro _ _ _ _; simp [Bisim]
  | succ n ih =>
    intro v
    induction v with
    | atom a => intro w h _; have := h 1; cases w <;> simp only [V] at this <;> simp [Bisim, this]
    | int a => intro w h _; have := h 1; cases w <;> simp only [V] at this <;> simp [Bisim, this]
    | pair v₁ v₂ ih₁ ih₂ =>
      intro w h h'
      have := h 1
      cases w <;> simp only [V] at this
      simp only [Bisim]
      constructor
      · apply ih₁
        · intro m; cases m with
          | zero => simp [V]
          | succ m => have := h (m + 1); simp only [V] at this; exact this.1
        · intro m; cases m with
          | zero => simp [V]
          | succ m => have := h' (m + 1); simp only [V] at this; exact this.1
      · apply ih₂
        · intro m; cases m with
          | zero => simp [V]
          | succ m => have := h (m + 1); simp only [V] at this; exact this.2
        · intro m; cases m with
          | zero => simp [V]
          | succ m => have := h' (m + 1); simp only [V] at this; exact this.2
    | code f A B ihA ihB =>
      intro w h h'
      have := h 1
      cases w <;> simp only [V] at this
      obtain ⟨rfl, _⟩ := this
      simp only [Bisim]
      refine ⟨by trivial, ?_, ?_⟩
      · apply ihA
        · intro m; cases m with
          | zero => simp [V]
          | succ m => have := h (m + 1); simp only [V] at this; exact this.2.1
        · intro m; cases m with
          | zero => simp [V]
          | succ m => have := h' (m + 1); simp only [V] at this; exact this.2.1
      · apply ihB
        · intro m; cases m with
          | zero => simp [V]
          | succ m => have := h (m + 1); simp only [V] at this; exact this.2.2
        · intro m; cases m with
          | zero => simp [V]
          | succ m => have := h' (m + 1); simp only [V] at this; exact this.2.2
    | clo b =>
      intro w h h'
      have := h 1
      cases w <;> simp only [V] at this
      rename_i b'
      -- Applied to the same argument, related closures give results related at every index.
      have run : ∀ c c' : Tm, (∀ m, V m (.clo c) (.clo c')) → ∀ u r, Eval (c.inst2 (.clo c) u) r →
          ∃ r', Eval (c'.inst2 (.clo c') u) r' ∧ ∀ p, V p r r' := by
        intro c c' hc u r er
        obtain ⟨k, ek⟩ := er.evalN
        have go : ∀ p, ∃ r', Eval (c'.inst2 (.clo c') u) r' ∧ V p r r' := by
          intro p
          have := hc (p + k + 2)
          simp only [V] at this
          obtain ⟨r', er', hr⟩ := this (p + k + 1) (by omega) u u (V.refl _ u) k r (by omega) ek
          exact ⟨r', er', V.mono _ _ _ hr _ (by omega)⟩
        obtain ⟨r', er', _⟩ := go 0
        refine ⟨r', er', fun p => ?_⟩
        obtain ⟨r'', er'', hr⟩ := go p
        cases er'.det er''
        exact hr
      simp only [Bisim]
      intro u
      constructor
      · intro r er
        obtain ⟨r', er', hr⟩ := run b b' h u r er
        obtain ⟨r'', er'', hr'⟩ := run b' b h' u r' er'
        cases er.det er''
        exact ⟨r', er', ih r r' hr hr'⟩
      · intro r' er'
        obtain ⟨r, er, hr'⟩ := run b' b h' u r' er'
        obtain ⟨r'', er'', hr⟩ := run b b' h u r er
        cases er'.det er''
        exact ⟨r, er, ih r r' hr hr'⟩

/-! ## Bisimilarity is substitutive -/

/-- Substitutions related extensionally: the same variable, or terms that evaluate to related
values in both directions. -/
def ExtSub (σ σ' : Nat → Tm) : Prop :=
  ∀ i, (σ i = σ' i ∧ (σ i).isVar = true) ∨ ((∀ n, E n (σ i) (σ' i)) ∧ (∀ n, E n (σ' i) (σ i)))

theorem ExtSub.symm {σ σ' : Nat → Tm} (h : ExtSub σ σ') : ExtSub σ' σ := by
  intro i
  rcases h i with ⟨he, hv⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨he.symm, he ▸ hv⟩
  · exact .inr ⟨h₂, h₁⟩

theorem ExtSub.rel {σ σ' : Nat → Tm} (h : ExtSub σ σ') (n : Nat) : RelSub n σ σ' := by
  intro i
  rcases h i with h | ⟨h₁, _⟩
  · exact .inl h
  · exact .inr (h₁ n)

/-- Bisimilar values. -/
theorem ExtSub.val_entry {v v' : Val} (h : Ext v v') :
    (∀ n, E n v.tm v'.tm) ∧ (∀ n, E n v'.tm v.tm) :=
  ⟨fun n => E.of_V (Ext.toV n _ _ h), fun n => E.of_V (Ext.toV n _ _ h.symm)⟩

/-- A terminating term and its value. -/
theorem ExtSub.eval_entry {a : Tm} {u : Val} (h : Eval a u) :
    (∀ n, E n a u.tm) ∧ (∀ n, E n u.tm a) := by
  constructor
  · intro n k w _ ev
    cases h.det ev.eval
    exact ⟨u, Eval.tm u, V.refl _ u⟩
  · intro n k w _ ev
    obtain ⟨rfl, rfl⟩ := EvalN.tm_inv ev
    exact ⟨w, h, V.refl _ w⟩

/-- **Extensional equality is a congruence**: substituting related terms into any term gives
bisimilar results, and termination is preserved. -/
theorem ext_subst (t : Tm) {σ σ' : Nat → Tm} (h : ExtSub σ σ') {v : Val} (ev : Eval (t.subst σ) v) :
    ∃ v', Eval (t.subst σ') v' ∧ Ext v v' := by
  obtain ⟨k, ek⟩ := ev.evalN
  have go : ∀ p, ∃ v', Eval (t.subst σ') v' ∧ V p v v' := by
    intro p
    obtain ⟨v', ev', hv⟩ := fundamental t (p + k + 1) σ σ' (h.rel _) k v (by omega) ek
    exact ⟨v', ev', V.mono _ _ _ hv _ (by omega)⟩
  obtain ⟨v', ev', _⟩ := go 0
  have fwd : ∀ p, V p v v' := fun p => by
    obtain ⟨v'', ev'', hv⟩ := go p
    cases ev'.det ev''
    exact hv
  obtain ⟨k', ek'⟩ := ev'.evalN
  have bwd : ∀ p, V p v' v := fun p => by
    obtain ⟨v'', ev'', hv⟩ := fundamental t (p + k' + 1) σ' σ (h.symm.rel _) k' v' (by omega) ek'
    cases ev.det ev''
    exact V.mono _ _ _ hv _ (by omega)
  exact ⟨v', ev', fun n => V.toExt n v v' fwd bwd⟩

end SetTT
