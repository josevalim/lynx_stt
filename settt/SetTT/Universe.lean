import SetTT.Conv

/-!
# Universes

Types are values: `Tm.code f a b` builds the code of a type, `univ j` is the type of the codes
of level `j`, and `el a` is the type that the code `a` denotes. With them come polymorphism
(quantifying over `univ j`), type families (functions into `univ j`), and large elimination
(computing codes by `case`).

The kernel relates codes to types by decoding: `decode t` is the type that a code tree `t`
denotes, where any other term `a` stands for `el a`. `wfCode` checks that a code tree is
well-formed at a level, and `wfCode_sound` proves that it then denotes its decoding.
-/

namespace SetTT

/-- The body of a function that does not refer to itself, with its argument as variable `0`. -/
def Tm.unlam (c : Tm) : Tm := c.subst (.atom "_" ⊳ .var)

/-- The term of a thunk `fun _ => a`, as `quote` builds them for the codes of propositions. -/
def Tm.unthunk : Tm → Option Tm
  | .fix c => if c.occ 0 || c.occ 1 then none else some (c.subst (.atom "_" ⊳ .atom "_" ⊳ .var))
  | _ => none

/-- The codomain of a code of a dependent type, as a type in the scope of its argument. -/
def codTy (dec : Tm → Ty) : Tm → Ty
  | .fix c => if c.occ 0 then .el (.app (Tm.fix c).shift (.var 0)) else dec c.unlam
  | b => .el (.app b.shift (.var 0))

/-- The type a code tree denotes. -/
def decode : Nat → Tm → Ty
  | n + 1, .code f a b =>
    match f with
    | .univ k => .univ k
    | .any => .any
    | .empty => .empty
    | .atom s => .atom s
    | .atoms => .atoms
    | .int => .int
    | .prod => .prod (decode n a) (decode n b)
    | .or => .or (decode n a) (decode n b)
    | .and => .and (decode n a) (decode n b)
    | .not => .not (decode n a)
    | .arr => .arr (decode n a) (codTy (decode n) b)
    | .all => .all (decode n a) (codTy (decode n) b)
    | .ex => .ex (decode n a) (codTy (decode n) b)
    | .eq =>
      match a.unthunk, b.unthunk with
      | some a', some b' => .eq a' b'
      | _, _ => .el (.code .eq a b)
    | .lt =>
      match a.unthunk, b.unthunk with
      | some a', some b' => .lt a' b'
      | _, _ => .el (.code .lt a b)
    | .sing =>
      match a.unthunk with
      | some a' => .sing a'
      | none => .el (.code .sing a b)
    | .tvar k => .tvar k
    | .mu => .mu (decode n a)
    | .lfp => .lfp (decode n a)
    | .univV => .univL a
  | _, t => .el t

/-- The level of a code tree: a number, or a term whose value is the level. -/
inductive Lv where
  | lit (j : Nat)
  | tm (L : Tm)
  deriving DecidableEq

def Lv.shift : Lv → Lv
  | .lit j => .lit j
  | .tm L => .tm L.shift

/-- `j` is the level `lv` under `ρ`. -/
def Lv.OK : Lv → Env → Nat → Prop
  | .lit j, _, k => k = j
  | .tm L, ρ, k => Eval (L.close ρ) (.int k)

theorem Lv.OK_shift {lv : Lv} {ρ : Env} {u : Val} {j : Nat} (h : lv.OK ρ j) : lv.shift.OK (u ⊳ ρ) j := by
  cases lv with
  | lit k => exact h
  | tm L => simpa [Lv.shift, Lv.OK] using h

/-- A variable's type makes it a code of the level. -/
def leafOK : Lv → Ty → Bool
  | .lit j, .univ k => decide (k ≤ j)
  | .tm L, .univL L' => L == L'
  | _, _ => false

/-- Well-formed code trees at a level, with `d` type variables bound by enclosing `mu`.
Their leaves are variables of a universe, and the arguments that formers ignore or take as
values are atomic, so that they evaluate. -/
def wfCode : Nat → Ctx → Nat → Lv → Tm → Bool
  | _, Γ, _, lv, .var i =>
    match Γ.lookup i with
    | some T => leafOK lv T
    | none => false
  | n + 1, Γ, d, lv, .code f a b =>
    match f with
    | .univ k =>
      (match lv with
       | .lit j => decide (k < j)
       | .tm _ => false) && a.atomic && b.atomic
    | .univV =>
      (match lv, a with
       | .lit j, .int k => decide (0 ≤ k ∧ k.toNat < j)
       | _, _ => false) && b.atomic
    | .any | .empty | .atom _ | .atoms | .int => a.atomic && b.atomic
    | .prod | .or | .and => wfCode n Γ d lv a && wfCode n Γ d lv b
    | .not => wfCode n Γ d lv a && b.atomic
    | .arr | .all | .ex =>
      match b with
      | .fix c => d == 0 && wfCode n Γ 0 lv a && !c.occ 0 && wfCode n (decode n a :: Γ) 0 lv.shift c.unlam
      | _ => false
    | .eq | .lt => a.unthunk.isSome && b.unthunk.isSome
    | .sing => a.unthunk.isSome && b.atomic
    | .tvar k => decide (k < d) && a.atomic && b.atomic
    | .mu | .lfp => wfCode n Γ (d + 1) lv a && b.atomic
  | _, _, _, _, _ => false

/-! ## Soundness -/

/-- Type environments from partial ones. -/
def ηP (η : TEnvO) : TEnv := fun n => (η n).getD fun _ => False

theorem ηP_cons (X : Val → Prop) (η : TEnvO) : ηP (some X ⊳ η) = X ⊳ ηP η := by
  funext n v; cases n <;> rfl

theorem ηP_o : ηP ηo = η₀ := rfl

theorem InterpAt.weaken {L : Nat → Val → (Val → Prop) → Prop} {j : Nat} {η : TEnvO} {c : Val} {S : Val → Prop}
    (h : InterpAt L j η c S) : ∀ {η' : TEnvO}, (∀ k X, η k = some X → η' k = some X) → InterpAt L j η' c S := by
  induction h with
  | univ k hk => intro _ _; exact .univ k hk
  | any => intro _ _; exact .any
  | empty => intro _ _; exact .empty
  | atom a => intro _ _; exact .atom a
  | atoms => intro _ _; exact .atoms
  | int => intro _ _; exact .int
  | eq => intro _ _; exact .eq
  | lt => intro _ _; exact .lt
  | sing => intro _ _; exact .sing
  | prod _ _ iha ihb => intro _ h; exact .prod (iha h) (ihb h)
  | or _ _ iha ihb => intro _ h; exact .or (iha h) (ihb h)
  | and _ _ iha ihb => intro _ h; exact .and (iha h) (ihb h)
  | not _ iha => intro _ h; exact .not (iha h)
  | tvar n X hX => intro _ h; exact .tvar n X (h n X hX)
  | mu F _ ih =>
    intro η' h
    exact .mu F fun X => ih X fun k Y hk => by
      cases k with
      | zero => exact hk
      | succ k => exact h k Y hk
  | lfp F _ ih =>
    intro η' h
    exact .lfp F fun X => ih X fun k Y hk => by
      cases k with
      | zero => exact hk
      | succ k => exact h k Y hk
  | univV k hk => intro _ _; exact .univV k hk
  | arr C SB _ he _ iha ihb => intro _ h; exact .arr C SB (iha h) he fun u hu => ihb u hu h
  | all C SB _ he _ iha ihb => intro _ h; exact .all C SB (iha h) he fun u hu => ihb u hu h
  | ex C SB _ he _ iha ihb => intro _ h; exact .ex C SB (iha h) he fun u hu => ihb u hu h

theorem atomic_eval {a : Tm} (h : a.atomic) (ρ : Env) : ∃ u, Eval (a.close ρ) u := by
  obtain ⟨u, hu⟩ := Tm.atomic_close h ρ
  exact ⟨u, hu ▸ Eval.tm u⟩

/-- Evaluating the code of a dependent type at an argument evaluates the body. -/
theorem eval_unlam {c : Tm} (hc : c.occ 0 = false) (ρ : Env) (u w : Val) :
    Eval (.app (Val.clo (c.subst (ups (ups fun i => (ρ i).tm)))).tm u.tm) w ↔ Eval (c.unlam.close (u ⊳ ρ)) w := by
  have e : c.unlam.close (u ⊳ ρ) = (c.subst (ups (ups fun i => (ρ i).tm))).inst2
      (.clo (c.subst (ups (ups fun i => (ρ i).tm)))) u := by
    rw [close_fix_inst2, Tm.unlam, Tm.close_subst, Tm.close]
    apply Tm.subst_congr
    intro i hi
    match i with
    | 0 => rw [hc] at hi; cases hi
    | 1 => rfl
    | i + 2 => rfl
  rw [e]
  constructor
  · intro ev; cases ev with | app e₁ e₂ e₃ => cases e₁; cases Eval.tm_iff.mp e₂; exact e₃
  · intro ev; exact .app (.clo _) (Eval.tm u) ev

/-- Forcing the value of a thunk evaluates its term. -/
theorem force_unthunk {a a' : Tm} (h : a.unthunk = some a') (ρ : Env) :
    ∃ A, Eval (a.close ρ) A ∧ ∀ w, force A w ↔ Eval (a'.close ρ) w := by
  match a, h with
  | .fix c, h =>
    simp only [Tm.unthunk] at h
    split at h
    · cases h
    · cases h
      rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      refine ⟨_, .fix _, fun w => ?_⟩
      have e : (c.subst (.atom "_" ⊳ .atom "_" ⊳ .var)).close ρ = (c.subst (ups (ups fun i => (ρ i).tm))).inst2
          (.clo (c.subst (ups (ups fun i => (ρ i).tm)))) (.atom "_") := by
        rw [close_fix_inst2, Tm.close_subst, Tm.close]
        apply Tm.subst_congr
        intro i hi
        match i with
        | 0 => rw [hc.1] at hi; cases hi
        | 1 => rw [hc.2] at hi; cases hi
        | i + 2 => rfl
      rw [e, force]
      constructor
      · intro ev; cases ev with | app e₁ e₂ e₃ => cases e₁; cases e₂; exact e₃
      · intro ev; exact .app (.clo _) (.atom _) ev

theorem den_univ_iff {j : Nat} {ρ : Env} {η : TEnv} {c : Val} : den (.univ j) ρ η c ↔ ∃ S, Interp j c S := Iff.rfl

/-- A variable leaf of a code tree. -/
theorem wfCode_leaf {Γ : Ctx} {lv : Lv} {i : Nat} (h : wfCode 0 Γ 0 lv (.var i) = true) {ρ : Env} {ηG : TEnv}
    (hρ : Good Γ ρ ηG) {j : Nat} (hj : lv.OK ρ j) (n : Nat) (η : TEnvO) :
    ∃ c S, Eval ((Tm.var i).close ρ) c ∧ InterpAt (levels j) j η c S ∧
      ∀ v, S v ↔ den (decode n (.var i)) ρ (ηP η) v := by
  simp only [wfCode] at h
  split at h
  · rename_i T hT
    have hv := hρ.lookup hT
    obtain ⟨S', hS'⟩ : ∃ S, Interp j (ρ i) S := by
      cases lv with
      | lit j' =>
        cases T <;> simp [leafOK] at h
        obtain ⟨S, hS⟩ := hv
        simp only [Lv.OK] at hj; subst hj
        exact ⟨S, Interp.mono h hS⟩
      | tm L =>
        cases T <;> simp [leafOK] at h
        subst h
        obtain ⟨k, ek, S, hS⟩ := hv
        have : (Val.int k) = .int j := ek.det hj
        simp only [Val.int.injEq, Int.natCast_inj] at this
        subst this
        exact ⟨S, hS⟩
    refine ⟨ρ i, S', Eval.tm _, hS'.weaken (by simp [ηo]), fun v => ?_⟩
    cases n <;> simp only [decode, den, Tm.close, Tm.subst] <;>
    · constructor
      · intro hv; exact ⟨_, S', j, Eval.tm _, hS', hv⟩
      · rintro ⟨c, S'', j', ec, hc, hv⟩
        cases Eval.tm_iff.mp ec
        exact (hc.det hS') ▸ hv
  · cases h

/-- A well-formed code tree evaluates to a code whose interpretation is the decoding. -/
theorem wfCode_sound : ∀ (n : Nat) (Γ : Ctx) (d : Nat) (lv : Lv) (t : Tm), wfCode n Γ d lv t = true →
    ∀ ρ ηG, Good Γ ρ ηG → ∀ j, lv.OK ρ j → ∀ η : TEnvO, (∀ k, k < d → (η k).isSome) →
    ∃ c S, Eval (t.close ρ) c ∧ InterpAt (levels j) j η c S ∧ ∀ v, S v ↔ den (decode n t) ρ (ηP η) v := by
  intro n
  induction n with
  | zero =>
    intro Γ d lv t h ρ ηG hρ j hj η _
    match t, h with
    | .var i, h =>
      have h' : wfCode 0 Γ 0 lv (.var i) = true := by simpa [wfCode] using h
      exact wfCode_leaf h' hρ hj 0 η
  | succ n ih =>
    intro Γ d lv t h ρ ηG hρ j hj η hη
    match t, h with
    | .var i, h =>
      have h' : wfCode 0 Γ 0 lv (.var i) = true := by simpa [wfCode] using h
      exact wfCode_leaf h' hρ hj (n + 1) η
    | .code f a b, h =>
      have ev2 : a.atomic → b.atomic → ∃ A B, Eval ((Tm.code f a b).close ρ) (.code f A B) := fun ha hb => by
        obtain ⟨A, eA⟩ := atomic_eval ha ρ
        obtain ⟨B, eB⟩ := atomic_eval hb ρ
        exact ⟨A, B, .code eA eB⟩
      have evF : ∀ A c', Eval (a.close ρ) A → b = .fix c' →
          Eval ((Tm.code f a b).close ρ) (.code f A (.clo (c'.subst (ups (ups fun i => (ρ i).tm))))) := by
        intro A c' eA hb; subst hb; exact .code eA (.fix _)
      revert h
      cases f with
      | univ k =>
        intro h
        simp only [wfCode, Bool.and_eq_true] at h
        obtain ⟨⟨hk, ha⟩, hb⟩ := h
        cases lv with
        | tm _ => simp at hk
        | lit j' =>
          simp only [decide_eq_true_eq] at hk
          simp only [Lv.OK] at hj; subst hj
          obtain ⟨A, B, ev⟩ := ev2 ha hb
          refine ⟨_, _, ev, .univ k hk, fun c => ?_⟩
          simp only [decode, den, levels_lt hk]
      | univV =>
        intro h
        simp only [wfCode, Bool.and_eq_true] at h
        obtain ⟨hk, hb⟩ := h
        cases lv with
        | tm _ => simp at hk
        | lit j' =>
          cases a with
          | int z =>
            simp only [decide_eq_true_eq] at hk
            simp only [Lv.OK] at hj; subst hj
            obtain ⟨B, eB⟩ := atomic_eval hb ρ
            have hz : (z : Int) = (z.toNat : Int) := (Int.toNat_of_nonneg hk.1).symm
            have ev : Eval ((Tm.code .univV (.int z) b).close ρ) (.code .univV (.int z.toNat) B) := by
              rw [← hz]; exact .code (.int z) eB
            refine ⟨_, _, ev, .univV z.toNat hk.2, fun c => ?_⟩
            simp only [decode, den, levels_lt hk.2, Tm.close, Tm.subst]
            constructor
            · intro h; exact ⟨z.toNat, hz ▸ Eval.int z, h⟩
            · rintro ⟨k, ek, h⟩
              have e2 := ek.det (Eval.int z)
              simp only [Val.int.injEq] at e2
              have : k = z.toNat := by omega
              subst this; exact h
          | _ => simp at hk
      | any | empty | atoms | int =>
        intro h
        simp only [wfCode, Bool.and_eq_true] at h
        obtain ⟨A, B, ev⟩ := ev2 h.1 h.2
        first
          | exact ⟨_, _, ev, .any, fun v => by simp [decode, den]⟩
          | exact ⟨_, _, ev, .empty, fun v => by simp [decode, den]⟩
          | exact ⟨_, _, ev, .atoms, fun v => by simp [decode, den]⟩
          | exact ⟨_, _, ev, .int, fun v => by simp [decode, den]⟩
      | atom s =>
        intro h
        simp only [wfCode, Bool.and_eq_true] at h
        obtain ⟨A, B, ev⟩ := ev2 h.1 h.2
        exact ⟨_, _, ev, .atom s, fun v => by simp [decode, den]⟩
      | eq | lt =>
        intro h
        simp only [wfCode, Bool.and_eq_true, Option.isSome_iff_exists] at h
        obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := h
        obtain ⟨A, eA, fA⟩ := force_unthunk ha' ρ
        obtain ⟨B, eB, fB⟩ := force_unthunk hb' ρ
        first
          | refine ⟨_, _, .code eA eB, .eq, fun v => ?_⟩
            simp only [decode, ha', hb', den, fA, fB]
          | refine ⟨_, _, .code eA eB, .lt, fun v => ?_⟩
            simp only [decode, ha', hb', den, fA, fB]
      | sing =>
        intro h
        simp only [wfCode, Bool.and_eq_true, Option.isSome_iff_exists] at h
        obtain ⟨⟨a', ha'⟩, hb⟩ := h
        obtain ⟨A, eA, fA⟩ := force_unthunk ha' ρ
        obtain ⟨B, eB⟩ := atomic_eval hb ρ
        refine ⟨_, _, .code eA eB, .sing, fun v => ?_⟩
        simp only [decode, ha', den, fA]
      | tvar k =>
        intro h
        simp only [wfCode, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨A, B, ev⟩ := ev2 h.1.2 h.2
        obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp (hη k h.1.1)
        refine ⟨_, _, ev, .tvar k X hX, fun v => ?_⟩
        simp [decode, den, ηP, hX]
      | prod | or | and =>
        intro h
        simp only [wfCode, Bool.and_eq_true] at h
        obtain ⟨A, SA, eA, iA, hA⟩ := ih Γ d lv a h.1 ρ ηG hρ j hj η hη
        obtain ⟨B, SB, eB, iB, hB⟩ := ih Γ d lv b h.2 ρ ηG hρ j hj η hη
        first
          | refine ⟨_, _, .code eA eB, .prod iA iB, fun v => ?_⟩
            simp only [decode, den, ← hA, ← hB]
          | refine ⟨_, _, .code eA eB, .or iA iB, fun v => ?_⟩
            simp only [decode, den, ← hA, ← hB]
          | refine ⟨_, _, .code eA eB, .and iA iB, fun v => ?_⟩
            simp only [decode, den, ← hA, ← hB]
      | not =>
        intro h
        simp only [wfCode, Bool.and_eq_true] at h
        obtain ⟨A, SA, eA, iA, hA⟩ := ih Γ d lv a h.1 ρ ηG hρ j hj η hη
        obtain ⟨B, eB⟩ := atomic_eval h.2 ρ
        refine ⟨_, _, .code eA eB, .not iA, fun v => ?_⟩
        simp only [decode, den, ← hA]
      | mu | lfp =>
        intro h
        simp only [wfCode, Bool.and_eq_true] at h
        obtain ⟨B, eB⟩ := atomic_eval h.2 ρ
        have hX := fun X : Val → Prop => ih Γ (d + 1) lv a h.1 ρ ηG hρ j hj (some X ⊳ η) fun k hk => by
          cases k with
          | zero => rfl
          | succ k => exact hη k (by omega)
        obtain ⟨A, _, eA, _, _⟩ := hX (fun _ => False)
        have iF : ∀ X, InterpAt (levels j) j (some X ⊳ η) A (fun v => den (decode n a) ρ (X ⊳ ηP η) v) := by
          intro X
          obtain ⟨A', S, eA', iA', hA'⟩ := hX X
          cases eA.det eA'
          have : S = fun v => den (decode n a) ρ (X ⊳ ηP η) v := by
            funext v; rw [← ηP_cons]; exact propext (hA' v)
          exact this ▸ iA'
        first
          | exact ⟨_, _, .code eA eB, .mu _ iF, fun v => by simp only [decode, den]⟩
          | exact ⟨_, _, .code eA eB, .lfp _ iF, fun v => by simp only [decode, den]⟩
      | arr | all | ex =>
        intro h
        simp only [wfCode] at h
        split at h
        · rename_i c
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
          obtain ⟨⟨⟨hd, ha⟩, hc⟩, hb⟩ := h
          subst hd
          obtain ⟨A, SA, eA, iA, hA⟩ := ih Γ 0 lv a ha ρ ηG hρ j hj η hη
          obtain ⟨A', SA₀, eA', iA₀, _⟩ := ih Γ 0 lv a ha ρ ηG hρ j hj ηo (by simp)
          obtain ⟨A'', SAG, eA'', iAG, hAG⟩ := ih Γ 0 lv a ha ρ ηG hρ j hj (fun k => some (ηG k)) (by simp)
          cases eA.det eA'
          cases eA.det eA''
          have eSA : SA = SA₀ := iA.det (L' := levels j) (fun _ _ _ => rfl) (iA₀.weaken (by simp [ηo]))
          have eSAG : SAG = SA₀ := iAG.det (L' := levels j) (fun _ _ _ => rfl) (iA₀.weaken (by simp [ηo]))
          subst SA₀
          subst SAG
          have hB : ∀ u, SA u → ∃ C S, Eval (c.unlam.close (u ⊳ ρ)) C ∧ InterpAt (levels j) j η C S ∧
              ∀ v, S v ↔ den (decode n c.unlam) (u ⊳ ρ) (ηP η) v := fun u hu =>
            ih (decode n a :: Γ) 0 lv.shift c.unlam hb (u ⊳ ρ) ηG ⟨(hAG u).mp hu, hρ⟩ j (Lv.OK_shift hj) η hη
          let C : Val → Val := fun u =>
            @dite _ (∃ C, Eval (c.unlam.close (u ⊳ ρ)) C) (Classical.propDecidable _)
              (fun h => Classical.choose h) (fun _ => .atom "")
          have hC : ∀ u, SA u → Eval (c.unlam.close (u ⊳ ρ)) (C u) := fun u hu => by
            obtain ⟨C', _, eC, _⟩ := hB u hu
            have h : ∃ C, Eval (c.unlam.close (u ⊳ ρ)) C := ⟨C', eC⟩
            simp only [C]; rw [dite_eq_left_of_eq_true (eq_true h)]
            exact Classical.choose_spec h
          let SB : Val → Val → Prop := fun u v => den (decode n c.unlam) (u ⊳ ρ) (ηP η) v
          have iB : ∀ u, SA u → InterpAt (levels j) j η (C u) (SB u) := fun u hu => by
            obtain ⟨C', S, eC, iC, hS⟩ := hB u hu
            cases eC.det (hC u hu)
            have : S = SB u := funext fun v => propext (hS v)
            exact this ▸ iC
          have eF : ∀ u, SA u → Eval (.app (Val.clo (c.subst (ups (ups fun i => (ρ i).tm)))).tm u.tm) (C u) :=
            fun u hu => (eval_unlam hc ρ u _).mpr (hC u hu)
          have ev := evF A c eA rfl
          first
            | refine ⟨_, _, ev, .arr C SB iA eF iB, fun v => ?_⟩
              simp only [decode, codTy, hc, Bool.false_eq_true, ite_false, den, hA, SB]
            | refine ⟨_, _, ev, .all C SB iA eF iB, fun v => ?_⟩
              simp only [decode, codTy, hc, Bool.false_eq_true, ite_false, den, hA, SB]
            | refine ⟨_, _, ev, .ex C SB iA eF iB, fun v => ?_⟩
              simp only [decode, codTy, hc, Bool.false_eq_true, ite_false, den, hA, SB]
        · cases h
    | .atom _, h | .int _, h | .pair _ _, h | .fst _, h | .snd _, h | .fix _, h | .clo _, h
    | .app _ _, h | .case _ _ _ _, h | .prim _ _ _, h => simp [wfCode] at h

/-! ## Rules -/

/-- Levels: the natural numbers, as integers. -/
def lvlTy : Ty := Ty.int.refine (.eq (.prim .le (.int 0) (.var 0)) (.atom "true"))

/-- A comparison that evaluates to `true` compares integers in order. -/
theorem eval_le_true {a b : Tm} (h : Eval (.prim .le a b) (.atom "true")) :
    ∃ m n : Int, Eval a (.int m) ∧ Eval b (.int n) ∧ m ≤ n := by
  cases h with
  | prim ea eb hp =>
    rename_i A B
    cases A <;> cases B <;> simp [primOp] at hp
    rename_i m n
    simp only [Val.ofBool] at hp
    split at hp
    · exact ⟨m, n, ea, eb, by simpa using (by assumption : decide (m ≤ n) = true)⟩
    · simp at hp

/-- An equation with an atom: the term evaluates to it. -/
theorem eval_of_eq_atom {a : Tm} {c : String} (h : ∃ v w, Eval a v ∧ Eval (.atom c) w ∧ Ext v w) :
    Eval a (.atom c) := by
  obtain ⟨v, w, ev, ew, hvw⟩ := h
  cases ew
  rw [← Ext.atom hvw.symm]; exact ev

theorem lvl_val {Γ : Ctx} {L : Tm} (h : Has Γ L lvlTy) {ρ : Env} {η : TEnv} (hρ : Good Γ ρ η) :
    ∃ k : Nat, Eval (L.close ρ) (.int k) := by
  obtain ⟨v, ev, u, ⟨n, rfl⟩, hs, hp⟩ := h ρ η hρ
  have hv : v = .int n := Ext.int (sing_var0 hs).symm
  subst hv
  have e₁ := eval_of_eq_atom hp
  simp only [Tm.close, Tm.subst, scons_zero, Val.tm] at e₁
  obtain ⟨m, n', e₀, en, hle⟩ := eval_le_true e₁
  cases e₀
  cases en
  refine ⟨n.toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact ev

/-- Evidence that a level has a value under every environment of the context. -/
def LvEv (Γ : Ctx) (lv : Lv) : Prop := ∀ ρ η, Good Γ ρ η → ∃ j, lv.OK ρ j

theorem LvEv.lit (Γ : Ctx) (j : Nat) : LvEv Γ (.lit j) := fun _ _ _ => ⟨j, rfl⟩

theorem LvEv.ofHas {Γ : Ctx} {L : Tm} (h : Has Γ L lvlTy) : LvEv Γ (.tm L) := fun _ _ hρ => lvl_val h hρ

/-- A variable of universe `univL L` evaluates `L`. -/
theorem LvEv.ofVar {Γ : Ctx} {i : Nat} {L : Tm} (h : Γ.lookup i = some (.univL L)) : LvEv Γ (.tm L) :=
  fun _ _ hρ => let ⟨k, ek, _⟩ := hρ.lookup h; ⟨k, ek⟩

/-- A well-formed code tree is a code of its universe. -/
theorem Has.code {n : Nat} {Γ : Ctx} {j : Nat} {t : Tm} (h : wfCode n Γ 0 (.lit j) t = true) : Has Γ t (.univ j) :=
  fun ρ η hρ =>
    let ⟨c, S, ec, ic, _⟩ := wfCode_sound n Γ 0 _ t h ρ η hρ j rfl ηo (by simp)
    ⟨c, ec, S, ic⟩

theorem Has.codeL {n : Nat} {Γ : Ctx} {L t : Tm} (h : wfCode n Γ 0 (.tm L) t = true) (hL : LvEv Γ (.tm L)) :
    Has Γ t (.univL L) := fun ρ η hρ => by
  obtain ⟨j, hj⟩ := hL ρ η hρ
  obtain ⟨c, S, ec, ic, _⟩ := wfCode_sound n Γ 0 _ t h ρ η hρ j hj ηo (by simp)
  exact ⟨c, ec, j, hj, S, ic⟩

/-- A code tree denotes its decoding, under every interpretation of the type variables. -/
theorem den_el_decode_all {n : Nat} {Γ : Ctx} {lv : Lv} {t : Tm} (h : wfCode n Γ 0 lv t = true) {ρ : Env} {ηG : TEnv}
    (hρ : Good Γ ρ ηG) {j : Nat} (hj : lv.OK ρ j) (η : TEnv) (v : Val) :
    den (.el t) ρ η v ↔ den (decode n t) ρ η v := by
  obtain ⟨c, S, ec, ic, hS⟩ := wfCode_sound n Γ 0 lv t h ρ ηG hρ j hj (fun k => some (η k)) (by simp)
  obtain ⟨c₀, S₀, ec₀, ic₀, _⟩ := wfCode_sound n Γ 0 lv t h ρ ηG hρ j hj ηo (by simp)
  cases ec.det ec₀
  have e : S₀ = S := InterpAt.det (L' := levels j) (fun _ _ _ => rfl) (ic₀.weaken (by simp [ηo])) ic
  have hη : ηP (fun k => some (η k)) = η := rfl
  rw [← hη, ← hS]
  constructor
  · rintro ⟨c', S', j', ec', ic', hv⟩
    cases ec₀.det ec'
    have e' : S' = S₀ := (ic' : Interp j' c S').det (ic₀ : Interp j c S₀)
    rw [← e, ← e']; exact hv
  · intro hv; exact ⟨c, S₀, j, ec₀, ic₀, e ▸ hv⟩

theorem Sub.el_decode {n : Nat} {Γ : Ctx} {lv : Lv} {t : Tm} (h : wfCode n Γ 0 lv t = true) (hL : LvEv Γ lv) :
    Sub Γ (.el t) (decode n t) := fun ρ η hρ v hv =>
  let ⟨_, hj⟩ := hL ρ η hρ
  (den_el_decode_all h hρ hj η v).mp hv

theorem Sub.decode_el {n : Nat} {Γ : Ctx} {lv : Lv} {t : Tm} (h : wfCode n Γ 0 lv t = true) (hL : LvEv Γ lv) :
    Sub Γ (decode n t) (.el t) := fun ρ η hρ v hv =>
  let ⟨_, hj⟩ := hL ρ η hρ
  (den_el_decode_all h hρ hj η v).mpr hv

/-- Convertible codes denote the same type: this is large elimination. -/
theorem Sub.el_conv {Γ : Ctx} {t t' : Tm} (h : Conv Γ t t') : Sub Γ (.el t) (.el t') := by
  intro ρ η hρ v ⟨c, S, j, ec, ic, hv⟩
  exact ⟨c, S, j, (h ρ η hρ c).mp ec, ic, hv⟩

/-- The code of the universe of level `ℓ` is in the universe of level `ℓ + 1`. -/
theorem Has.codeUnivV {Γ : Ctx} {l b : Tm} (hl : Has Γ l lvlTy) (hb : b.atomic) :
    Has Γ (.code .univV l b) (.univL (.prim .add l (.int 1))) := fun ρ η hρ => by
  obtain ⟨k, ek⟩ := lvl_val hl hρ
  obtain ⟨B, eB⟩ := atomic_eval hb ρ
  refine ⟨_, .code ek eB, k + 1, ?_, _, .univV k (by omega)⟩
  exact .prim ek (.int 1) (by simp [primOp])

/-- Cumulativity, at levels given by terms. -/
theorem Sub.univL_le {Γ : Ctx} {L L' : Tm} (h : Holds Γ (.eq (.prim .le L L') (.atom "true"))) :
    Sub Γ (.univL L) (.univL L') := by
  intro ρ η hρ c ⟨k, ek, S, hS⟩
  obtain ⟨_, _, hp⟩ := h ρ η hρ
  have e₁ := eval_of_eq_atom hp
  simp only [Tm.close, Tm.subst] at e₁
  obtain ⟨m, n, em, en, hle⟩ := eval_le_true e₁
  have e := ek.det em
  simp only [Val.int.injEq] at e
  refine ⟨n.toNat, ?_, S, Interp.mono (by omega) hS⟩
  rw [Int.toNat_of_nonneg (by omega)]; exact en

/-- The universes of literal levels. -/
theorem univL_int {ρ : Env} {η : TEnv} {k : Nat} (c : Val) :
    den (.univL (.int k)) ρ η c ↔ den (.univ k) ρ η c := by
  simp only [den, Tm.close, Tm.subst]
  constructor
  · rintro ⟨k', ek, h⟩
    have e := ek.det (Eval.int k)
    simp only [Val.int.injEq, Int.natCast_inj] at e
    subst e; exact h
  · intro h; exact ⟨k, Eval.int k, h⟩

/-! ## Propositions from types -/

theorem Holds.holds_of_el {Γ : Ctx} {e t : Tm} (h : Has Γ e (.el t)) : Holds Γ (.holds t) := fun ρ η hρ =>
  let ⟨v, _, c, S, j, ec, ic, hv⟩ := h ρ η hρ
  ⟨_, .atom _, c, S, j, ec, ic, v, hv⟩

/-- Using the inhabitant of a type to prove a proposition. -/
theorem Holds.holds_elim {Γ : Ctx} {t : Tm} {Q : Ty} (h : Holds Γ (.holds t)) (hq : Holds (.el t :: Γ) Q.shift)
    (hQ : Q.isProp) : Holds Γ Q := fun ρ η hρ => by
  obtain ⟨_, _, c, S, j, ec, ic, w, hw⟩ := h ρ η hρ
  obtain ⟨v, _, hv⟩ := hq (w ⊳ ρ) η ⟨⟨c, S, j, ec, ic, hw⟩, hρ⟩
  simp only [den_shift] at hv
  exact ⟨_, .atom _, (den_prop hQ ρ η v _).mp hv⟩

/-! ## Decoding codes in subtyping -/

/-- The fuel of decoding and checking codes. -/
def codeFuel : Nat := 64

/-- The levels a code tree may be checked at in a context: small literals, and the levels of
the universes of its variables. -/
def candidateLvs (Γ : Ctx) : List Lv :=
  [.lit 0, .lit 1, .lit 2, .lit 3] ++
    (List.range Γ.length).filterMap fun i =>
      match Γ.lookup i with
      | some (.univL L) => some (.tm L)
      | _ => none

theorem candidateLvs_ev {Γ : Ctx} {lv : Lv} (h : lv ∈ candidateLvs Γ) : LvEv Γ lv := by
  simp only [candidateLvs, List.mem_append, List.mem_cons, List.mem_filterMap] at h
  rcases h with (h | h | h | h | h) | ⟨i, _, hi⟩
  all_goals first | (subst h; exact LvEv.lit _ _) | skip
  · simp at h
  · split at hi
    · cases hi; rename_i L hL; exact LvEv.ofVar hL
    · cases hi

/-- The decoding of `el t`, when `t` is a well-formed code tree. -/
def elDecode (Γ : Ctx) (t : Tm) : Option Ty :=
  (candidateLvs Γ).findSome? fun lv => if wfCode codeFuel Γ 0 lv t then some (decode codeFuel t) else none

theorem elDecode_sound {Γ : Ctx} {t : Tm} {T : Ty} (h : elDecode Γ t = some T) {ρ : Env} {ηG : TEnv}
    (hρ : Good Γ ρ ηG) (η : TEnv) (v : Val) : den (.el t) ρ η v ↔ den T ρ η v := by
  simp only [elDecode, List.findSome?_eq_some_iff] at h
  obtain ⟨_, lv, _, hm, h, _⟩ := h
  split at h
  · cases h
    rename_i hw
    have hl : lv ∈ candidateLvs Γ := by simp_all
    obtain ⟨j, hj⟩ := candidateLvs_ev hl ρ ηG hρ
    exact den_el_decode_all hw hρ hj η v
  · cases h

/-- Elaborate a type for the subtyping algorithm: decode codes, and write universes of literal
levels and implications between propositions in the forms the algorithm knows. -/
def unEl (Γ : Ctx) : Ty → Ty
  | .el t => (elDecode Γ t).getD (.el t)
  | .univL (.int k) => if 0 ≤ k then .univ k.toNat else .univL (.int k)
  | .prod A B => .prod (unEl Γ A) (unEl Γ B)
  | .or A B => .or (unEl Γ A) (unEl Γ B)
  | .and A B => .and (unEl Γ A) (unEl Γ B)
  | .not A => .not (unEl Γ A)
  | .mu A => .mu (unEl Γ A)
  | .lfp A => .lfp (unEl Γ A)
  | .allT A => .allT (unEl Γ A)
  | .exT A => .exT (unEl Γ A)
  | .all P Q =>
    if P.isProp && Q.isProp then
      match nd Q with
      | some Q' => .or (.not P) Q'
      | none => .all P Q
    else .all P Q
  | .ex P Q =>
    if P.isProp && Q.isProp then
      match nd Q with
      | some Q' => .and P Q'
      | none => .ex P Q
    else .ex P Q
  | A => A

theorem den_unEl {Γ : Ctx} {ρ : Env} {ηG : TEnv} (hρ : Good Γ ρ ηG) (A : Ty) :
    ∀ (η : TEnv) (v : Val), den (unEl Γ A) ρ η v ↔ den A ρ η v := by
  induction A with
  | el t =>
    intro η v
    simp only [unEl]
    cases h : elDecode Γ t with
    | none => rfl
    | some T => exact (elDecode_sound h hρ η v).symm
  | univL a =>
    intro η v
    cases a with
    | int k =>
      simp only [unEl]
      split
      · rename_i hk
        have : (k : Int) = (k.toNat : Int) := (Int.toNat_of_nonneg hk).symm
        rw [this]; exact (univL_int v).symm
      · rfl
    | _ => rfl
  | prod A B iha ihb => intro η v; simp only [unEl, den, iha, ihb]
  | or A B iha ihb | and A B iha ihb => intro η v; simp only [unEl, den, iha, ihb]
  | not A ih => intro η v; simp only [unEl, den, ih]
  | mu A ih | lfp A ih | allT A ih | exT A ih =>
    intro η v
    have hp : ∀ X w, den (unEl Γ A) ρ (X ⊳ η) w ↔ den A ρ (X ⊳ η) w := fun X w => ih _ w
    have : (fun X => den (unEl Γ A) ρ (X ⊳ η)) = (fun X => den A ρ (X ⊳ η)) :=
      funext fun X => funext fun w => propext (hp X w)
    simp only [unEl, den, this, hp]
  | all P Q _ _ | ex P Q _ _ =>
    intro η v
    simp only [unEl]
    split
    · rename_i hpq
      simp only [Bool.and_eq_true] at hpq
      split
      · rename_i Q' hQ
        simp only [den, fun u => den_nd hQ ρ η u v]
        have hP : ∀ u, den P ρ η u ↔ den P ρ η (.atom "") := fun u => den_prop hpq.1 ρ η u _
        simp only [hP]
        by_cases hp : den P ρ η (.atom "") <;> simp [hp]
        all_goals first
          | exact ⟨fun h _ => h, fun h => h (.atom "")⟩
          | exact ⟨fun h => ⟨.atom "", h⟩, fun ⟨_, h⟩ => h⟩
      · rfl
    · rfl
  | _ => intro η v; rfl

/-- The subtyping of the kernel: the algorithm, after elaboration of the types and of the
hypotheses of the context. -/
def subK (Γ : Ctx) (A B : Ty) : Bool :=
  subC Γ (.and (unEl Γ A) (unEl Γ (bigAnd (hyps Γ)))) (unEl Γ B)

theorem subK_sound {Γ : Ctx} {A B : Ty} (h : subK Γ A B = true) : Sub Γ A B := fun ρ η hρ v hv =>
  (den_unEl hρ B η v).mp (subC_sound h ρ η hρ v
    ⟨(den_unEl hρ A η v).mpr hv, (den_unEl hρ _ η v).mpr (hρ.hyps v)⟩)

end SetTT
