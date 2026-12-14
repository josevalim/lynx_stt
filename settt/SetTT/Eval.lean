import SetTT.Subst

/-!
# Evaluation

Call-by-value big-step evaluation of closed terms. Open terms are stuck: there is no rule for
variables.
-/

namespace SetTT

/-- Whether a value passes a runtime test. -/
def Test.check : Test → Val → Bool
  | .any, _ => true
  | .atom a, .atom b => a == b
  | .atoms, .atom _ => true
  | .int, .int _ => true
  | .prod s t, .pair v w => s.check v && t.check w
  | .fn, .clo _ => true
  | .or s t, v => s.check v || t.check v
  | .and s t, v => s.check v && t.check v
  | .not t, v => !t.check v
  | _, _ => false

/-- Data: values made of atoms, integers and pairs. -/
def Val.isData : Val → Bool
  | .atom _ | .int _ => true
  | .pair v w => v.isData && w.isData
  | _ => false

def Val.ofBool (b : Bool) : Val := .atom (if b then "true" else "false")

/-- The result of a primitive operation, when defined. -/
def primOp : Prim → Val → Val → Option Val
  | .add, .int m, .int n => some (.int (m + n))
  | .sub, .int m, .int n => some (.int (m - n))
  | .mul, .int m, .int n => some (.int (m * n))
  | .lt, .int m, .int n => some (.ofBool (decide (m < n)))
  | .le, .int m, .int n => some (.ofBool (decide (m ≤ n)))
  | .eqv, v, w => if v.isData && w.isData then some (.ofBool (v == w)) else none
  | _, _, _ => none

inductive Eval : Tm → Val → Prop where
  | atom (a : String) : Eval (.atom a) (.atom a)
  | int (n : Int) : Eval (.int n) (.int n)
  | pair {a b v w} : Eval a v → Eval b w → Eval (.pair a b) (.pair v w)
  | fst {a v w} : Eval a (.pair v w) → Eval (.fst a) v
  | snd {a v w} : Eval a (.pair v w) → Eval (.snd a) w
  | fix (b : Tm) : Eval (.fix b) (.clo b)
  | clo (b : Tm) : Eval (.clo b) (.clo b)
  | app {f a b v w} : Eval f (.clo b) → Eval a v → Eval (b.inst2 (.clo b) v) w → Eval (.app f a) w
  | caseT {e t e₁ e₂ v w} : Eval e v → t.check v = true → Eval e₁ w → Eval (.case e t e₁ e₂) w
  | caseF {e t e₁ e₂ v w} : Eval e v → t.check v = false → Eval e₂ w → Eval (.case e t e₁ e₂) w
  | code {f a b A B} : Eval a A → Eval b B → Eval (.code f a b) (.code f A B)
  | prim {p a b A B w} : Eval a A → Eval b B → primOp p A B = some w → Eval (.prim p a b) w

namespace Eval

theorem det {t : Tm} {v : Val} (h : Eval t v) : ∀ {w}, Eval t w → v = w := by
  induction h with
  | atom | int | fix | clo => intro w h'; cases h'; rfl
  | pair _ _ iha ihb => intro w h'; cases h' with | pair ha hb => rw [iha ha, ihb hb]
  | code _ _ iha ihb => intro w h'; cases h' with | code ha hb => rw [iha ha, ihb hb]
  | prim _ _ hp iha ihb =>
    intro w h'
    cases h' with
    | prim ha hb hp' => cases iha ha; cases ihb hb; rw [hp] at hp'; cases hp'; rfl
  | fst _ ih => intro w h'; cases h' with | fst ha => cases ih ha; rfl
  | snd _ ih => intro w h'; cases h' with | snd ha => cases ih ha; rfl
  | app _ _ _ ihf iha ihb =>
    intro w h'
    cases h' with
    | app hf ha hb => cases ihf hf; cases iha ha; exact ihb hb
  | caseT _ hc _ ihe ih₁ =>
    intro w h'
    cases h' with
    | caseT he _ h₁ => exact ih₁ h₁
    | caseF he hc' _ => cases ihe he; simp [hc] at hc'
  | caseF _ hc _ ihe ih₂ =>
    intro w h'
    cases h' with
    | caseT he hc' _ => cases ihe he; simp [hc] at hc'
    | caseF he _ h₂ => exact ih₂ h₂

theorem tm (v : Val) : Eval v.tm v := by
  induction v with
  | atom a => exact .atom a
  | int n => exact .int n
  | pair v w ihv ihw => exact .pair ihv ihw
  | code f v w ihv ihw => exact .code ihv ihw
  | clo b => exact .clo b

theorem tm_iff {v w : Val} : Eval v.tm w ↔ w = v :=
  ⟨fun h => (tm v).det h |>.symm, fun h => h ▸ tm v⟩

end Eval

/-- Two closed terms are equivalent when they evaluate to the same values. -/
def Equiv (a b : Tm) : Prop := ∀ w, Eval a w ↔ Eval b w

theorem Equiv.of_eval {a : Tm} {v : Val} (h : Eval a v) : Equiv a v.tm :=
  fun _ => ⟨fun h' => Eval.tm_iff.mpr (h.det h').symm, fun h' => Eval.tm_iff.mp h' ▸ h⟩

/-! ## Occurrences

`occ i t` holds when variable `i` occurs in `t`, and `fo i t` when it occurs only in first-order
positions: never inside the body of a `fix`. Substituting a term for a first-order variable
does not change what evaluation computes, as long as the term evaluates to the value it stands
for; it would inside a closure body, which evaluation keeps as syntax. -/

namespace Tm

def occ (i : Nat) : Tm → Bool
  | .var j => i == j
  | .pair a b | .code _ a b | .prim _ a b => a.occ i || b.occ i
  | .fst a | .snd a => a.occ i
  | .fix b => b.occ (i + 2)
  | .app f a => f.occ i || a.occ i
  | .case e _ e₁ e₂ => e.occ i || e₁.occ i || e₂.occ i
  | _ => false

def fo (i : Nat) : Tm → Bool
  | .pair a b | .code _ a b | .prim _ a b => a.fo i && b.fo i
  | .fst a | .snd a => a.fo i
  | .fix b => !b.occ (i + 2)
  | .app f a => f.fo i && a.fo i
  | .case e _ e₁ e₂ => e.fo i && e₁.fo i && e₂.fo i
  | _ => true

theorem ups_congr {σ τ : Nat → Tm} {p : Nat → Prop} (h : ∀ i, p (i + 1) → σ i = τ i) :
    ∀ i, p i → ups σ i = ups τ i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => simp [ups, h i hi]

theorem subst_congr (t : Tm) : ∀ {σ τ : Nat → Tm}, (∀ i, t.occ i → σ i = τ i) → t.subst σ = t.subst τ := by
  induction t with
  | var j => intro σ τ h; exact h j (by simp [occ])
  | atom | int | clo => intro σ τ h; rfl
  | pair a b iha ihb | code f a b iha ihb | prim p a b iha ihb =>
    intro σ τ h
    simp only [subst, iha fun i hi => h i (by simp [occ, hi]), ihb fun i hi => h i (by simp [occ, hi])]
  | fst a ih | snd a ih => intro σ τ h; simp only [subst, ih fun i hi => h i (by simp [occ, hi])]
  | fix b ih =>
    intro σ τ h
    simp only [subst]
    congr 1
    apply ih
    intro i hi
    refine ups_congr (p := fun i => b.occ i = true) ?_ i hi
    intro i hi
    refine ups_congr (p := fun i => b.occ (i + 1) = true) ?_ i hi
    intro i hi
    exact h i (by simpa [occ] using hi)
  | app f a ihf iha =>
    intro σ τ h
    simp only [subst, ihf fun i hi => h i (by simp [occ, hi]), iha fun i hi => h i (by simp [occ, hi])]
  | case e t e₁ e₂ ih ih₁ ih₂ =>
    intro σ τ h
    simp only [subst, ih fun i hi => h i (by simp [occ, hi]), ih₁ fun i hi => h i (by simp [occ, hi]),
      ih₂ fun i hi => h i (by simp [occ, hi])]

/-- Substitutions that agree, or that substitute equivalent terms for first-order variables,
give equivalent terms. -/
theorem subst_equiv (t : Tm) : ∀ {σ τ : Nat → Tm},
    (∀ i, t.occ i → σ i = τ i ∨ (t.fo i ∧ Equiv (σ i) (τ i))) → Equiv (t.subst σ) (t.subst τ) := by
  induction t with
  | var j =>
    intro σ τ h w
    rcases h j (by simp [occ]) with h | h
    · simp [subst, h]
    · exact h.2 w
  | atom | int | clo => intro σ τ _ w; exact Iff.rfl
  | pair a b iha ihb =>
    intro σ τ h w
    have ha := iha (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    have hb := ihb (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    simp only [subst]
    constructor
    · intro e; cases e with | pair e₁ e₂ => exact .pair ((ha _).mp e₁) ((hb _).mp e₂)
    · intro e; cases e with | pair e₁ e₂ => exact .pair ((ha _).mpr e₁) ((hb _).mpr e₂)
  | code f a b iha ihb =>
    intro σ τ h w
    have ha := iha (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    have hb := ihb (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    simp only [subst]
    constructor
    · intro e; cases e with | code e₁ e₂ => exact .code ((ha _).mp e₁) ((hb _).mp e₂)
    · intro e; cases e with | code e₁ e₂ => exact .code ((ha _).mpr e₁) ((hb _).mpr e₂)
  | prim p a b iha ihb =>
    intro σ τ h w
    have ha := iha (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    have hb := ihb (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    simp only [subst]
    constructor
    · intro e; cases e with | prim e₁ e₂ e₃ => exact .prim ((ha _).mp e₁) ((hb _).mp e₂) e₃
    · intro e; cases e with | prim e₁ e₂ e₃ => exact .prim ((ha _).mpr e₁) ((hb _).mpr e₂) e₃
  | fst a ih =>
    intro σ τ h w
    have ha := ih (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    simp only [subst]
    constructor
    · intro e; cases e with | fst e => exact .fst ((ha _).mp e)
    · intro e; cases e with | fst e => exact .fst ((ha _).mpr e)
  | snd a ih =>
    intro σ τ h w
    have ha := ih (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    simp only [subst]
    constructor
    · intro e; cases e with | snd e => exact .snd ((ha _).mp e)
    · intro e; cases e with | snd e => exact .snd ((ha _).mpr e)
  | fix b _ =>
    intro σ τ h w
    have : (Tm.fix b).subst σ = (Tm.fix b).subst τ := by
      apply subst_congr
      intro i hi
      rcases h i hi with h | h
      · exact h
      · simp_all [fo, occ]
    rw [this]
  | app f a ihf iha =>
    intro σ τ h w
    have hf := ihf (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    have ha := iha (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    simp only [subst]
    constructor
    · intro e; cases e with | app e₁ e₂ e₃ => exact .app ((hf _).mp e₁) ((ha _).mp e₂) e₃
    · intro e; cases e with | app e₁ e₂ e₃ => exact .app ((hf _).mpr e₁) ((ha _).mpr e₂) e₃
  | case e t e₁ e₂ ih ih₁ ih₂ =>
    intro σ τ h w
    have he := ih (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    have h₁ := ih₁ (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    have h₂ := ih₂ (σ := σ) (τ := τ) fun i hi => by
      rcases h i (by simp [occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [fo], h.2⟩
    simp only [subst]
    constructor
    · intro ev
      cases ev with
      | caseT a b c => exact .caseT ((he _).mp a) b ((h₁ _).mp c)
      | caseF a b c => exact .caseF ((he _).mp a) b ((h₂ _).mp c)
    · intro ev
      cases ev with
      | caseT a b c => exact .caseT ((he _).mpr a) b ((h₁ _).mpr c)
      | caseF a b c => exact .caseF ((he _).mpr a) b ((h₂ _).mpr c)

end Tm

end SetTT
