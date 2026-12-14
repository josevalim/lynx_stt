import SetTT.Universe

/-!
# More logic

The semantic rules behind the kernel's extensions: dependent projections, well-founded
recursion on measures, mutual recursion, primitive operations and guards, deciding closed
propositions by evaluation, linear integer arithmetic, inductive predicates as least
fixpoints, impredicative quantification over sets, and choice over the naturals.
-/

namespace SetTT

/-! ## Dependent pairs -/

/-- `Σ x : A. B x`, as the union over `x : A` of `{x} × B x`. -/
def Ty.sigma (A B : Ty) : Ty := .ex A (.prod (.sing (.var 0)) B)

/-- Applying a function to bisimilar arguments gives bisimilar results. -/
theorem ext_app_arg {F u u' r : Val} (hu : Ext u u') (h : Eval (.app F.tm u.tm) r) :
    ∃ r', Eval (.app F.tm u'.tm) r' ∧ Ext r r' := by
  have hσ : ExtSub (u.tm ⊳ Tm.var) (u'.tm ⊳ Tm.var) := by
    intro i
    cases i with
    | zero => exact .inr (ExtSub.val_entry hu)
    | succ i => exact .inl ⟨rfl, rfl⟩
  have e : ∀ x : Val, (Tm.app F.tm (.var 0)).subst (x.tm ⊳ Tm.var) = .app F.tm x.tm := by
    intro x; simp [Tm.subst, Val.tm_subst]
  have := ext_subst (.app F.tm (.var 0)) hσ (v := r) (by rw [e]; exact h)
  rwa [e] at this

theorem eval_app_clo {b : Tm} {u r : Val} : Eval (.app (Val.clo b).tm u.tm) r ↔ Eval (b.inst2 (.clo b) u) r := by
  constructor
  · intro e; cases e with | app e₁ e₂ e₃ => cases e₁; cases Eval.tm_iff.mp e₂; exact e₃
  · intro e; exact .app (.clo b) (Eval.tm u) e

/-- A closure result transfers to a bisimilar argument. -/
theorem clo_result_ext {b : Tm} {B : Ty} {ρ : Env} {η : TEnv} (hη : ClosedEnv η) {y y' : Val} (hy : Ext y y')
    (h : ∃ w, Eval (b.inst2 (.clo b) y') w ∧ den B (y' ⊳ ρ) η w) :
    ∃ w, Eval (b.inst2 (.clo b) y) w ∧ den B (y ⊳ ρ) η w := by
  obtain ⟨w', ew', hw'⟩ := h
  obtain ⟨w, ew, hww⟩ := ext_app_arg hy.symm (eval_app_clo.mpr ew')
  refine ⟨w, eval_app_clo.mp ew, ?_⟩
  have := (den_env B (ρ := y' ⊳ ρ) (ρ' := y ⊳ ρ) (fun i => by cases i with
    | zero => exact hy.symm
    | succ i => exact Ext.refl _) η w').mp hw'
  exact den_closed B _ η hη _ _ this hww

theorem Has.fstDep {Γ : Ctx} {p : Tm} {A B : Ty} (h : Has Γ p (Ty.sigma A B)) : Has Γ (.fst p) A :=
  fun ρ η hρ => by
    obtain ⟨_, ev, u, hu, v₁, v₂, rfl, h₁, _⟩ := h ρ η hρ
    exact ⟨_, .fst ev, den_closed A ρ η hρ.closed _ _ hu (sing_var0 h₁).symm⟩

theorem Has.sndDep {Γ : Ctx} {p : Tm} {A B : Ty} (h : Has Γ p (Ty.sigma A B)) :
    Has Γ (.snd p) (B.inst (.fst p)) := fun ρ η hρ => by
  obtain ⟨_, ev, u, _, v₁, v₂, rfl, h₁, h₂⟩ := h ρ η hρ
  have e : Ext v₁ u := sing_var0 h₁
  refine ⟨_, .snd ev, (den_inst_ext (a := .fst p) (.fst ev) η v₂).mpr ?_⟩
  exact (den_env B (ρ := u ⊳ ρ) (ρ' := v₁ ⊳ ρ) (fun i => by cases i with
    | zero => exact e.symm
    | succ i => exact Ext.refl _) η v₂).mp h₂

/-! ## The size order -/

theorem Holds.lt_trans {Γ : Ctx} {a b c : Tm} (h : Holds Γ (.lt a b)) (h' : Holds Γ (.lt b c)) :
    Holds Γ (.lt a c) := fun ρ η hρ => by
  obtain ⟨_, _, u, w, ea, eb, hl⟩ := h ρ η hρ
  obtain ⟨_, _, w', x, eb', ec, hl'⟩ := h' ρ η hρ
  cases eb.det eb'
  exact ⟨_, .atom _, u, x, ea, ec, by omega⟩

theorem Holds.lt_pairL {Γ : Ctx} {a b : Tm} {A B : Ty} (ha : Has Γ a A) (hb : Has Γ b B) :
    Holds Γ (.lt a (.pair a b)) := fun ρ η hρ => by
  obtain ⟨v, ev, _⟩ := ha ρ η hρ
  obtain ⟨w, ew, _⟩ := hb ρ η hρ
  exact ⟨_, .atom _, v, .pair v w, ev, .pair ev ew, by have := Val.size_pos w; simp [Val.size]; omega⟩

theorem Holds.lt_pairR {Γ : Ctx} {a b : Tm} {A B : Ty} (ha : Has Γ a A) (hb : Has Γ b B) :
    Holds Γ (.lt b (.pair a b)) := fun ρ η hρ => by
  obtain ⟨v, ev, _⟩ := ha ρ η hρ
  obtain ⟨w, ew, _⟩ := hb ρ η hρ
  exact ⟨_, .atom _, w, .pair v w, ew, .pair ev ew, by have := Val.size_pos v; simp [Val.size]; omega⟩

/-- Pairs with atoms on the left compare as their right components. -/
theorem Holds.lt_pair_congr {Γ : Ctx} {a a' b b' : Tm} (ha : Has Γ a .atoms) (ha' : Has Γ a' .atoms)
    (h : Holds Γ (.lt b b')) : Holds Γ (.lt (.pair a b) (.pair a' b')) := fun ρ η hρ => by
  obtain ⟨_, ea, s, rfl⟩ := ha ρ η hρ
  obtain ⟨_, ea', s', rfl⟩ := ha' ρ η hρ
  obtain ⟨_, _, u, w, eb, eb', hl⟩ := h ρ η hρ
  exact ⟨_, .atom _, _, _, .pair ea eb, .pair ea' eb', by simp [Val.size]; omega⟩

/-! ## Recursion on measures -/

/-- `y` is below `x` in the lexicographic order of the measures `m₁`, `m₂` (variables `0` and `1`,
in a scope two binders below the measures). -/
def lexBelow (m₁ m₂ : Tm) : Ty :=
  let a₁ := Tm.app m₁.shift.shift (.var 0)
  let b₁ := Tm.app m₁.shift.shift (.var 1)
  let a₂ := Tm.app m₂.shift.shift (.var 0)
  let b₂ := Tm.app m₂.shift.shift (.var 1)
  .or (.lt a₁ b₁) (.and (.eq a₁ b₁) (.lt a₂ b₂))

/-- The type of the function itself in a recursion on measures. -/
def selfM (A B : Ty) (m₁ m₂ : Tm) : Ty := .arr (A.shift.refine (lexBelow m₁ m₂)) (B.rename (upr Nat.succ))

/-- A total function on `A` measures its argument. -/
theorem measure_eval {Γ : Ctx} {m : Tm} {A : Ty} (h : Has Γ m (.arr A .any)) {ρ : Env} {η : TEnv}
    (hρ : Good Γ ρ η) {u : Val} (hu : den A ρ η u) : ∃ w, Eval (.app (m.close ρ) u.tm) w := by
  obtain ⟨_, em, b, rfl, hb⟩ := h ρ η hρ
  obtain ⟨w, ew, _⟩ := hb u hu
  exact ⟨w, .app em (Eval.tm u) ew⟩

theorem close_app_shift2 (m : Tm) (i : Nat) (y x : Val) (ρ : Env) :
    (Tm.app m.shift.shift (.var i)).close (y ⊳ x ⊳ ρ) = .app (m.close ρ) ((y ⊳ x ⊳ ρ) i).tm := by
  show Tm.app (m.shift.shift.close (y ⊳ x ⊳ ρ)) _ = _
  rw [Tm.close_shift, Tm.close_shift]
  rfl

/-- Recursion that terminates because its calls decrease lexicographically in two measures. -/
theorem Has.fixM {Γ : Ctx} {b m₁ m₂ : Tm} {A B : Ty}
    (hm₁ : Has Γ m₁ (.arr A .any)) (hm₂ : Has Γ m₂ (.arr A .any))
    (h : Has (selfM A B m₁ m₂ :: A :: Γ) b B.shift) : Has Γ (.fix b) (.arr A B) := by
  intro ρ η hρ
  refine ⟨_, .fix _, _, rfl, ?_⟩
  generalize hb' : b.subst (ups (ups fun i => (ρ i).tm)) = b'
  -- The measures of an argument.
  let μ (m : Tm) (u : Val) : Nat :=
    @dite _ (∃ w, Eval (.app (m.close ρ) u.tm) w) (Classical.propDecidable _)
      (fun h => (Classical.choose h).size) (fun _ => 0)
  have hμ : ∀ m, Has Γ m (.arr A .any) → ∀ u, den A ρ η u → ∀ w, Eval (.app (m.close ρ) u.tm) w → μ m u = w.size := by
    intro m hm u hu w ew
    have h' : ∃ w, Eval (.app (m.close ρ) u.tm) w := ⟨w, ew⟩
    simp only [μ]; rw [dite_eq_left_of_eq_true (eq_true h')]
    rw [(Classical.choose_spec h').det ew]
  suffices ∀ n₁ n₂ u, μ m₁ u = n₁ → μ m₂ u = n₂ → den A ρ η u →
      ∃ w, Eval (b'.inst2 (.clo b') u) w ∧ den B (u ⊳ ρ) η w from
    fun u hu => this _ _ u rfl rfl hu
  intro n₁
  induction n₁ using Nat.strongRecOn with
  | ind n₁ ih₁ =>
    intro n₂
    induction n₂ using Nat.strongRecOn with
    | ind n₂ ih₂ =>
      intro u hn₁ hn₂ hu
      subst hb'
      rw [close_fix_inst2]
      have hF : den (selfM A B m₁ m₂) (u ⊳ ρ) η (.clo (b.subst (ups (ups fun i => (ρ i).tm)))) := by
        refine ⟨_, rfl, fun y hy => ?_⟩
        obtain ⟨y', hy', hs, hlex⟩ := hy
        have hyy : Ext y y' := sing_var0 hs
        apply clo_result_ext hρ.closed hyy
        have hlex' : den (lexBelow m₁ m₂) (y' ⊳ u ⊳ ρ) η y' :=
          (den_prop (by simp [lexBelow, Ty.isProp]) _ η _ _).mp hlex
        clear hs hyy hlex y
        revert hy' hlex'
        generalize y' = y
        intro hy' hlex
        simp only [den_shift] at hy'
        have below : μ m₁ y < n₁ ∨ (μ m₁ y = n₁ ∧ μ m₂ y < n₂) := by
          simp only [lexBelow, den, close_app_shift2, scons_zero, scons_succ] at hlex
          rcases hlex with ⟨w, x, ew, ex, hl⟩ | ⟨⟨w, w₂, ew, ex, hww⟩, ⟨w', x', ew', ex', hl'⟩⟩
          · left; rw [← hn₁, hμ _ hm₁ y hy' w ew, hμ _ hm₁ u hu x ex]; exact hl
          · right
            refine ⟨?_, ?_⟩
            · rw [← hn₁, hμ _ hm₁ y hy' w ew, hμ _ hm₁ u hu w₂ ex, Ext.size hww]
            · rw [← hn₂, hμ _ hm₂ y hy' w' ew', hμ _ hm₂ u hu x' ex']; exact hl'
        obtain ⟨w, ev, hw⟩ : ∃ w, Eval ((b.subst (ups (ups fun i => (ρ i).tm))).inst2
            (.clo (b.subst (ups (ups fun i => (ρ i).tm)))) y) w ∧ den B (y ⊳ ρ) η w := by
          rcases below with hl | ⟨he, hl⟩
          · exact ih₁ _ hl _ y rfl rfl hy'
          · exact ih₂ _ hl y he rfl hy'
        refine ⟨w, ev, ?_⟩
        rw [den_rename]
        have : (fun i => (y ⊳ (u ⊳ ρ)) (upr Nat.succ i)) = y ⊳ ρ := by
          funext i; cases i <;> rfl
        rw [this]; exact hw
      obtain ⟨w, ev, hw⟩ := h (.clo (b.subst (ups (ups fun i => (ρ i).tm))) ⊳ u ⊳ ρ) η ⟨hF, hu, hρ⟩
      exact ⟨w, ev, by simpa using hw⟩

/-! ## Mutual recursion -/

/-- The type of a function itself in a mutual recursion, as an intersection of arrows. -/
def self2 (A₁ B₁ A₂ B₂ : Ty) : Ty :=
  .and (.arr (A₁.shift.smaller 0) (B₁.rename (upr Nat.succ))) (.arr (A₂.shift.smaller 0) (B₂.rename (upr Nat.succ)))

/-- Mutually recursive functions are one function with an intersection of arrow types. -/
theorem Has.fix2 {Γ : Ctx} {b : Tm} {A₁ B₁ A₂ B₂ : Ty}
    (h₁ : Has (self2 A₁ B₁ A₂ B₂ :: A₁ :: Γ) b B₁.shift) (h₂ : Has (self2 A₁ B₁ A₂ B₂ :: A₂ :: Γ) b B₂.shift) :
    Has Γ (.fix b) (.and (.arr A₁ B₁) (.arr A₂ B₂)) := by
  intro ρ η hρ
  generalize hb' : b.subst (ups (ups fun i => (ρ i).tm)) = b'
  suffices ∀ n u, u.size = n →
      (den A₁ ρ η u → ∃ w, Eval (b'.inst2 (.clo b') u) w ∧ den B₁ (u ⊳ ρ) η w) ∧
      (den A₂ ρ η u → ∃ w, Eval (b'.inst2 (.clo b') u) w ∧ den B₂ (u ⊳ ρ) η w) by
    refine ⟨_, .fix _, ⟨_, rfl, fun u hu => ?_⟩, ⟨_, rfl, fun u hu => ?_⟩⟩
    · rw [hb']; exact (this _ u rfl).1 hu
    · rw [hb']; exact (this _ u rfl).2 hu
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hn
    subst hb'
    have hF : den (self2 A₁ B₁ A₂ B₂) (u ⊳ ρ) η (.clo (b.subst (ups (ups fun i => (ρ i).tm)))) := by
      have side : ∀ (A B : Ty), (∀ y, y.size < n → den A ρ η y →
          ∃ w, Eval ((b.subst (ups (ups fun i => (ρ i).tm))).inst2 (.clo (b.subst (ups (ups fun i => (ρ i).tm)))) y) w ∧
            den B (y ⊳ ρ) η w) →
          den (.arr (A.shift.smaller 0) (B.rename (upr Nat.succ))) (u ⊳ ρ) η
            (.clo (b.subst (ups (ups fun i => (ρ i).tm)))) := by
        intro A B hrec
        refine ⟨_, rfl, fun y hy => ?_⟩
        obtain ⟨y', hy', hs, x, z, ex, ez, hlt⟩ := hy
        have e1 : Ext y y' := sing_var0 hs
        simp only [Tm.close, Tm.subst, scons_zero, scons_succ] at ex ez
        have e2 : x = y' := Eval.tm_iff.mp ex
        have e3 : z = u := Eval.tm_iff.mp ez
        have hlt' : y.size < n := by rw [Ext.size e1, ← e2, ← hn, ← e3]; exact hlt
        simp only [den_shift] at hy'
        obtain ⟨w, ev, hw⟩ := hrec y hlt' (den_closed A ρ η hρ.closed _ _ hy' e1.symm)
        refine ⟨w, ev, ?_⟩
        rw [den_rename]
        have : (fun i => (y ⊳ (u ⊳ ρ)) (upr Nat.succ i)) = y ⊳ ρ := by
          funext i; cases i <;> rfl
        rw [this]; exact hw
      exact ⟨side A₁ B₁ fun y hy hA => (ih _ hy y rfl).1 hA, side A₂ B₂ fun y hy hA => (ih _ hy y rfl).2 hA⟩
    constructor
    · intro hu
      rw [close_fix_inst2]
      obtain ⟨w, ev, hw⟩ := h₁ (.clo (b.subst (ups (ups fun i => (ρ i).tm))) ⊳ u ⊳ ρ) η ⟨hF, hu, hρ⟩
      exact ⟨w, ev, by simpa using hw⟩
    · intro hu
      rw [close_fix_inst2]
      obtain ⟨w, ev, hw⟩ := h₂ (.clo (b.subst (ups (ups fun i => (ρ i).tm))) ⊳ u ⊳ ρ) η ⟨hF, hu, hρ⟩
      exact ⟨w, ev, by simpa using hw⟩

/-! ## Primitive operations and guards -/

/-- A guard on equality that holds makes its sides equal, -/
theorem Holds.eqv_true {Γ : Ctx} {a b : Tm} (h : Holds Γ (.eq (.prim .eqv a b) (.atom "true"))) :
    Holds Γ (.eq a b) := fun ρ η hρ => by
  obtain ⟨_, _, hp⟩ := h ρ η hρ
  have e₁ := eval_of_eq_atom hp
  simp only [Tm.close, Tm.subst] at e₁
  cases e₁ with
  | prim ea eb hp =>
    simp only [primOp] at hp
    split at hp
    · simp only [Option.some.injEq, Val.ofBool] at hp
      split at hp
      · rename_i he; simp only [beq_iff_eq] at he; subst he; exact ⟨_, .atom _, _, _, ea, eb, Ext.refl _⟩
      · simp at hp
    · cases hp

/-- and one that fails makes them different. -/
theorem Holds.eqv_false {Γ : Ctx} {a b : Tm} (h : Holds Γ (.eq (.prim .eqv a b) (.atom "false"))) :
    Holds Γ (.not (.eq a b)) := fun ρ η hρ => by
  obtain ⟨_, _, hp⟩ := h ρ η hρ
  have e₁ := eval_of_eq_atom hp
  simp only [Tm.close, Tm.subst] at e₁
  cases e₁ with
  | prim ea eb hp =>
    rename_i A B
    simp only [primOp] at hp
    split at hp
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      have hne : A ≠ B := by
        intro e; subst e
        simp [Val.ofBool] at hp
      refine ⟨_, .atom _, fun ⟨x, y, ex, ey, hxy⟩ => ?_⟩
      cases ea.det ex
      cases eb.det ey
      exact hne (Bisim.data _ _ hd.1 (hxy 1))
    · cases hp

/-! ## Deciding closed propositions by evaluation -/

/-- Evaluation with fuel. -/
def evalF : Nat → Tm → Option Val
  | 0, _ => none
  | n + 1, t =>
    match t with
    | .atom a => some (.atom a)
    | .int k => some (.int k)
    | .pair a b => do pure (.pair (← evalF n a) (← evalF n b))
    | .fst a => do
      match ← evalF n a with
      | .pair v _ => pure v
      | _ => none
    | .snd a => do
      match ← evalF n a with
      | .pair _ w => pure w
      | _ => none
    | .fix b => some (.clo b)
    | .clo b => some (.clo b)
    | .app f a => do
      match ← evalF n f with
      | .clo b => evalF n (b.inst2 (.clo b) (← evalF n a))
      | _ => none
    | .case e τ e₁ e₂ => do
      let v ← evalF n e
      if τ.check v then evalF n e₁ else evalF n e₂
    | .code g a b => do pure (.code g (← evalF n a) (← evalF n b))
    | .prim p a b => do primOp p (← evalF n a) (← evalF n b)
    | .var _ => none

theorem evalF_sound : ∀ (n : Nat) (t : Tm) (v : Val), evalF n t = some v → Eval t v := by
  intro n
  induction n with
  | zero => intro t v h; simp [evalF] at h
  | succ n ih =>
    intro t v h
    cases t with
    | var i => simp [evalF] at h
    | atom a => simp only [evalF, Option.some.injEq] at h; subst h; exact .atom a
    | int k => simp only [evalF, Option.some.injEq] at h; subst h; exact .int k
    | fix b => simp only [evalF, Option.some.injEq] at h; subst h; exact .fix b
    | clo b => simp only [evalF, Option.some.injEq] at h; subst h; exact .clo b
    | pair a b =>
      simp only [evalF, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨A, ha, B, hb, rfl⟩ := h
      exact .pair (ih _ _ ha) (ih _ _ hb)
    | code g a b =>
      simp only [evalF, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨A, ha, B, hb, rfl⟩ := h
      exact .code (ih _ _ ha) (ih _ _ hb)
    | prim p a b =>
      simp only [evalF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨A, ha, B, hb, h⟩ := h
      exact .prim (ih _ _ ha) (ih _ _ hb) h
    | fst a =>
      simp only [evalF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨A, ha, h⟩ := h
      split at h
      · simp only [Option.pure_def, Option.some.injEq] at h; subst h; exact .fst (ih _ _ ha)
      · cases h
    | snd a =>
      simp only [evalF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨A, ha, h⟩ := h
      split at h
      · simp only [Option.pure_def, Option.some.injEq] at h; subst h; exact .snd (ih _ _ ha)
      · cases h
    | app f a =>
      simp only [evalF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨F, hf, h⟩ := h
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨A, ha, h⟩ := h
        exact .app (ih _ _ hf) (ih _ _ ha) (ih _ _ h)
      · cases h
    | case e τ e₁ e₂ =>
      simp only [evalF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨V, he, h⟩ := h
      split at h
      · exact .caseT (ih _ _ he) (by assumption) (ih _ _ h)
      · exact .caseF (ih _ _ he) (by simpa using (by assumption : ¬ τ.check V = true)) (ih _ _ h)

theorem close_closed {a : Tm} (h : a.closedN 0) (ρ : Env) : a.close ρ = a := by
  rw [Tm.close, subst_closedN h (τ := Tm.var) (fun _ hi => absurd hi (Nat.not_lt_zero _)), Tm.subst_var]

/-- The truth value of a closed proposition, computed by evaluation. -/
def evalProp (n : Nat) : Ty → Option Bool
  | .any => some true
  | .empty => some false
  | .eq a b =>
    if a.closedN 0 && b.closedN 0 then do
      let v ← evalF n a
      let w ← evalF n b
      if v == w then pure true else if v.isData && w.isData then pure false else none
    else none
  | .lt a b =>
    if a.closedN 0 && b.closedN 0 then do pure (decide ((← evalF n a).size < (← evalF n b).size)) else none
  | .not P => (evalProp n P).map (!·)
  | .and P Q => do pure ((← evalProp n P) && (← evalProp n Q))
  | .or P Q => do pure ((← evalProp n P) || (← evalProp n Q))
  | _ => none

theorem evalProp_sound (n : Nat) : ∀ (P : Ty) (b : Bool), evalProp n P = some b →
    ∀ ρ η v, (den P ρ η v ↔ b = true) := by
  intro P
  induction P with
  | any => intro b h; simp only [evalProp, Option.some.injEq] at h; subst h; simp [den]
  | empty => intro b h; simp only [evalProp, Option.some.injEq] at h; subst h; simp [den]
  | eq a c =>
    intro b h ρ η v
    simp only [evalProp] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨A, ha, C, hc', h⟩ := h
      have ea := evalF_sound _ _ _ ha
      have ec := evalF_sound _ _ _ hc'
      simp only [den, close_closed hc.1, close_closed hc.2]
      split at h
      · rename_i he
        simp only [beq_iff_eq] at he; subst he
        simp only [Option.pure_def, Option.some.injEq] at h; subst h
        simp only [iff_true]
        exact ⟨A, A, ea, ec, Ext.refl A⟩
      · rename_i he
        split at h
        · rename_i hd
          simp only [Option.pure_def, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hd
          simp only [Bool.false_eq_true, iff_false]
          rintro ⟨x, y, ex, ey, hxy⟩
          cases ea.det ex; cases ec.det ey
          exact he (by simp [Bisim.data _ _ hd.1 (hxy 1)])
        · cases h
    · cases h
  | lt a c =>
    intro b h ρ η v
    simp only [evalProp] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨A, ha, C, hc', rfl⟩ := h
      have ea := evalF_sound _ _ _ ha
      have ec := evalF_sound _ _ _ hc'
      simp only [den, close_closed hc.1, close_closed hc.2, decide_eq_true_eq]
      exact ⟨fun ⟨u, w, e₁, e₂, hl⟩ => by cases ea.det e₁; cases ec.det e₂; exact hl,
        fun hl => ⟨A, C, ea, ec, hl⟩⟩
    · cases h
  | not P ih =>
    intro b h ρ η v
    simp only [evalProp, Option.map_eq_some_iff] at h
    obtain ⟨b', h', rfl⟩ := h
    simp only [den, ih b' h' ρ η v]
    cases b' <;> simp
  | and P Q ihp ihq | or P Q ihp ihq =>
    intro b h ρ η v
    simp only [evalProp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    simp only [den, ihp p hp ρ η v, ihq q hq ρ η v]
    cases p <;> cases q <;> simp
  | _ => intro b h; simp [evalProp] at h

theorem Holds.decide {Γ : Ctx} {P : Ty} {n : Nat} (h : evalProp n P = some true) : Holds Γ P :=
  fun ρ η _ => ⟨_, .atom _, (evalProp_sound n P true h ρ η _).mpr rfl⟩

/-! ## Linear integer arithmetic

A linear expression is a list of atoms with coefficients, and a constant. Linear facts are
`e ≥ 0`. The kernel checks certificates: nonnegative combinations of the hypotheses and of the
negated goal whose atoms cancel to a negative constant. Certificates are found outside the
kernel. -/

structure Lin where
  atoms : List (Tm × Int)
  const : Int

def Lin.insert : Tm × Int → List (Tm × Int) → List (Tm × Int)
  | ac, [] => [ac]
  | ac, bd :: l => if ac.1 == bd.1 then (bd.1, ac.2 + bd.2) :: l else bd :: Lin.insert ac l

def Lin.add (e f : Lin) : Lin := ⟨f.atoms.foldr Lin.insert e.atoms, e.const + f.const⟩

def Lin.scale (k : Int) (e : Lin) : Lin := ⟨e.atoms.map fun ac => (ac.1, k * ac.2), k * e.const⟩

def Lin.evalL (f : Tm → Int) (l : List (Tm × Int)) : Int := (l.map fun ac => ac.2 * f ac.1).sum

def Lin.eval (f : Tm → Int) (e : Lin) : Int := Lin.evalL f e.atoms + e.const

theorem Lin.evalL_insert (f : Tm → Int) (ac : Tm × Int) :
    ∀ l, Lin.evalL f (Lin.insert ac l) = Lin.evalL f l + ac.2 * f ac.1
  | [] => by simp [Lin.insert, Lin.evalL]
  | bd :: l => by
    simp only [Lin.insert]
    split
    · rename_i h; simp only [beq_iff_eq] at h
      simp only [Lin.evalL, List.map_cons, List.sum_cons, h]; rw [Int.add_mul]; omega
    · have := Lin.evalL_insert f ac l
      simp only [Lin.evalL, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem Lin.eval_add (f : Tm → Int) (e g : Lin) : (e.add g).eval f = e.eval f + g.eval f := by
  simp only [Lin.add, Lin.eval]
  suffices ∀ l m, Lin.evalL f (List.foldr Lin.insert m l) = Lin.evalL f m + Lin.evalL f l by
    rw [this]; omega
  intro l m
  induction l with
  | nil => simp [Lin.evalL]
  | cons ac l ih =>
    simp only [List.foldr_cons, Lin.evalL_insert, ih]
    simp only [Lin.evalL, List.map_cons, List.sum_cons]; omega

theorem Lin.eval_scale (f : Tm → Int) (k : Int) (e : Lin) : (e.scale k).eval f = k * e.eval f := by
  simp only [Lin.scale, Lin.eval, Lin.evalL, List.map_map]
  rw [Int.mul_add]
  congr 1
  induction e.atoms with
  | nil => simp
  | cons ac l ih => simp only [List.map_cons, List.sum_cons, Function.comp, ih]; rw [Int.mul_add, Int.mul_assoc]

/-- The linear form of an integer term, over its non-linear subterms as atoms. -/
def lin : Tm → Lin
  | .int k => ⟨[], k⟩
  | .prim .add a b => (lin a).add (lin b)
  | .prim .sub a b => (lin a).add ((lin b).scale (-1))
  | .prim .mul (.int k) b => (lin b).scale k
  | t => ⟨[(t, 1)], 0⟩

/-- The integer value of a term under an environment, when it has one. -/
noncomputable def intVal (ρ : Env) (t : Tm) : Int :=
  @dite _ (∃ z : Int, Eval (t.close ρ) (.int z)) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

theorem intVal_eq {ρ : Env} {t : Tm} {z : Int} (h : Eval (t.close ρ) (.int z)) : intVal ρ t = z := by
  have h' : ∃ z : Int, Eval (t.close ρ) (.int z) := ⟨z, h⟩
  simp only [intVal]; rw [dite_eq_left_of_eq_true (eq_true h')]
  have := (Classical.choose_spec h').det h
  simpa using this

theorem lin_sound (ρ : Env) : ∀ (t : Tm) (z : Int), Eval (t.close ρ) (.int z) → (lin t).eval (intVal ρ) = z := by
  intro t
  induction t using lin.induct with
  | case1 k => intro z h; simp only [Tm.close, Tm.subst] at h; cases h; simp [lin, Lin.eval, Lin.evalL]
  | case2 a b iha ihb =>
    intro z h
    simp only [Tm.close, Tm.subst] at h
    cases h with
    | prim ea eb hp =>
      rename_i A B
      cases A <;> cases B <;> simp [primOp] at hp
      subst hp
      simp only [lin, Lin.eval_add, iha _ ea, ihb _ eb]
  | case3 a b iha ihb =>
    intro z h
    simp only [Tm.close, Tm.subst] at h
    cases h with
    | prim ea eb hp =>
      rename_i A B
      cases A <;> cases B <;> simp [primOp] at hp
      subst hp
      simp only [lin, Lin.eval_add, Lin.eval_scale, iha _ ea, ihb _ eb]; omega
  | case4 k b ihb =>
    intro z h
    simp only [Tm.close, Tm.subst] at h
    cases h with
    | prim ea eb hp =>
      cases ea
      rename_i B
      cases B <;> simp [primOp] at hp
      subst hp
      simp only [lin, Lin.eval_scale, ihb _ eb]
  | case5 t _ _ _ _ =>
    intro z h
    simp [lin, Lin.eval, Lin.evalL, intVal_eq h]

/-- Linear facts, from comparisons that evaluate to booleans: `(l, r, k)` stands for
`l + k ≤ r`. -/
def factOf : Ty → Option (Tm × Tm × Int)
  | .eq (.prim p a b) (.atom s) =>
    match p with
    | .le => if s = "true" then some (a, b, 0) else if s = "false" then some (b, a, 1) else none
    | .lt => if s = "true" then some (a, b, 1) else if s = "false" then some (b, a, 0) else none
    | _ => none
  | _ => none

/-- `r - l - k ≥ 0`. -/
def factLin (f : Tm × Tm × Int) : Lin := ((lin f.2.1).add ((lin f.1).scale (-1))).add ⟨[], -f.2.2⟩

/-- What a fact means: both sides are integers, in order. -/
def FactHolds (ρ : Env) (f : Tm × Tm × Int) : Prop :=
  ∃ x y : Int, Eval (f.1.close ρ) (.int x) ∧ Eval (f.2.1.close ρ) (.int y) ∧ x + f.2.2 ≤ y

theorem factLin_nonneg {ρ : Env} {f : Tm × Tm × Int} (h : FactHolds ρ f) : 0 ≤ (factLin f).eval (intVal ρ) := by
  obtain ⟨x, y, ex, ey, hl⟩ := h
  simp only [factLin, Lin.eval_add, Lin.eval_scale, lin_sound ρ _ _ ex, lin_sound ρ _ _ ey]
  simp only [Lin.eval, Lin.evalL]; simp; omega

theorem factOf_sound {P : Ty} {f : Tm × Tm × Int} (h : factOf P = some f) {ρ : Env} {η : TEnv} {v : Val} :
    den P ρ η v ↔ FactHolds ρ f := by
  match P, h with
  | .eq (.prim p a b) (.atom s), h =>
    simp only [den, FactHolds, Tm.close, Tm.subst]
    cases p <;> simp only [factOf] at h
    case le =>
      split at h
      · cases h; rename_i hs; subst hs
        constructor
        · rintro ⟨w, w', e₁, e₂, hww⟩
          cases e₂
          cases Ext.atom hww.symm
          cases e₁ with
          | prim ea eb hp =>
            rename_i A B
            cases A <;> cases B <;> simp [primOp, Val.ofBool] at hp
            exact ⟨_, _, ea, eb, by simp only; omega⟩
        · rintro ⟨x, y, ex, ey, hl⟩
          exact ⟨_, _, .prim ex ey rfl, .atom _, by simp only at hl; simp only [Val.ofBool, decide_eq_true_eq]; split <;> first | exact Ext.refl _ | (exfalso; omega)⟩
      · split at h
        · cases h; rename_i hs; subst hs
          constructor
          · rintro ⟨w, w', e₁, e₂, hww⟩
            cases e₂
            cases Ext.atom hww.symm
            cases e₁ with
            | prim ea eb hp =>
              rename_i A B
              cases A <;> cases B <;> simp [primOp, Val.ofBool] at hp
              exact ⟨_, _, eb, ea, by simp only; omega⟩
          · rintro ⟨x, y, ex, ey, hl⟩
            exact ⟨_, _, .prim ey ex rfl, .atom _, by simp only at hl; simp only [Val.ofBool, decide_eq_true_eq]; split <;> first | exact Ext.refl _ | (exfalso; omega)⟩
        · cases h
    case lt =>
      split at h
      · cases h; rename_i hs; subst hs
        constructor
        · rintro ⟨w, w', e₁, e₂, hww⟩
          cases e₂
          cases Ext.atom hww.symm
          cases e₁ with
          | prim ea eb hp =>
            rename_i A B
            cases A <;> cases B <;> simp [primOp, Val.ofBool] at hp
            exact ⟨_, _, ea, eb, by simp only; omega⟩
        · rintro ⟨x, y, ex, ey, hl⟩
          exact ⟨_, _, .prim ex ey rfl, .atom _, by simp only at hl; simp only [Val.ofBool, decide_eq_true_eq]; split <;> first | exact Ext.refl _ | (exfalso; omega)⟩
      · split at h
        · cases h; rename_i hs; subst hs
          constructor
          · rintro ⟨w, w', e₁, e₂, hww⟩
            cases e₂
            cases Ext.atom hww.symm
            cases e₁ with
            | prim ea eb hp =>
              rename_i A B
              cases A <;> cases B <;> simp [primOp, Val.ofBool] at hp
              exact ⟨_, _, eb, ea, by simp only; omega⟩
          · rintro ⟨x, y, ex, ey, hl⟩
            exact ⟨_, _, .prim ey ex rfl, .atom _, by simp only at hl; simp only [Val.ofBool, decide_eq_true_eq]; split <;> first | exact Ext.refl _ | (exfalso; omega)⟩
        · cases h
    all_goals cases h

/-- A certificate refutes the facts when its combination cancels to a negative constant. -/
def certOK (fs : List (Tm × Tm × Int)) (cs : List Nat) : Bool :=
  let e : Lin := (fs.zip cs).foldr (fun fc acc => acc.add ((factLin fc.1).scale fc.2)) ⟨[], 0⟩
  e.atoms.all (fun ac => ac.2 == 0) && decide (e.const < 0)

theorem certOK_sound {fs : List (Tm × Tm × Int)} {cs : List Nat} (h : certOK fs cs) {ρ : Env}
    (hf : ∀ f ∈ fs, FactHolds ρ f) : False := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hz, hneg⟩ := h
  generalize he : (fs.zip cs).foldr (fun fc acc => acc.add ((factLin fc.1).scale fc.2)) (⟨[], 0⟩ : Lin) = e at hz hneg
  -- The combination is nonnegative, as a sum of nonnegative facts.
  have hnn : ∀ (l : List ((Tm × Tm × Int) × Nat)), (∀ p ∈ l, FactHolds ρ p.1) →
      0 ≤ (l.foldr (fun fc acc => acc.add ((factLin fc.1).scale fc.2)) (⟨[], 0⟩ : Lin)).eval (intVal ρ) := by
    intro l hl
    induction l with
    | nil => simp [Lin.eval, Lin.evalL]
    | cons p l ih =>
      simp only [List.foldr_cons, Lin.eval_add, Lin.eval_scale]
      have h1 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have h2 := factLin_nonneg (hl p List.mem_cons_self)
      have : (0 : Int) ≤ (p.2 : Int) := Int.natCast_nonneg _
      have := Int.mul_nonneg this h2
      omega
  have h1 := hnn (fs.zip cs) fun p hp => hf p.1 (List.of_mem_zip hp).1
  rw [he] at h1
  -- and it is its constant, as its atoms cancel.
  have hc : Lin.evalL (intVal ρ) e.atoms = 0 := by
    simp only [Lin.evalL]
    suffices ∀ l : List (Tm × Int), (∀ ac ∈ l, ac.2 = 0) → (l.map fun ac => ac.2 * intVal ρ ac.1).sum = 0 from
      this _ hz
    intro l hl
    induction l with
    | nil => rfl
    | cons ac l ih =>
      simp only [List.map_cons, List.sum_cons, hl ac List.mem_cons_self, Int.zero_mul, Int.zero_add]
      exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
  simp only [Lin.eval, hc] at h1
  omega

/-- A goal fact holds when its negation contradicts the facts of the context. -/
theorem Holds.linarith {Γ : Ctx} {P : Ty} {f : Tm × Tm × Int} (hP : factOf P = some f)
    (hl : Has Γ f.1 .int) (hr : Has Γ f.2.1 .int) (cs : List Nat)
    (hc : certOK (((hyps Γ).filterMap factOf) ++ [(f.2.1, f.1, 1 - f.2.2)]) cs) : Holds Γ P := by
  intro ρ η hρ
  obtain ⟨_, el, x, rfl⟩ := hl ρ η hρ
  obtain ⟨_, er, y, rfl⟩ := hr ρ η hρ
  by_cases hxy : x + f.2.2 ≤ y
  · exact ⟨_, .atom _, (factOf_sound hP).mpr ⟨x, y, el, er, hxy⟩⟩
  · exfalso
    apply certOK_sound hc (ρ := ρ)
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨Q, hQ, hg⟩ := List.mem_filterMap.mp hg
      have := hρ.hyps (.atom "")
      exact (factOf_sound hg).mp (den_bigAnd.mp this Q hQ)
    · simp only [List.mem_singleton] at hg
      subst hg
      exact ⟨y, x, er, el, by simp only; omega⟩

/-! ## Inductive predicates: least fixpoints -/

/-- `A.pol p k`: type variable `k` occurs in `A` only positively (`p = true`) or only
negatively (`p = false`). -/
def Ty.pol : Bool → Nat → Ty → Bool
  | p, k, .tvar n => p || n != k
  | p, k, .prod A B | p, k, .or A B | p, k, .and A B => A.pol p k && B.pol p k
  | p, k, .not A => A.pol (!p) k
  | p, k, .arr A B | p, k, .all A B => A.pol (!p) k && B.pol p k
  | p, k, .ex A B => A.pol p k && B.pol p k
  | p, k, .mu A => A.pol p (k + 1) && A.pol true 0
  | p, k, .lfp A | p, k, .allT A | p, k, .exT A => A.pol p (k + 1)
  | _, _, _ => true

def Mono (p : Bool) (x y : Prop) : Prop := if p then x → y else y → x

theorem den_pol (A : Ty) : ∀ (p : Bool) (k : Nat) (η η' : TEnv), A.pol p k →
    (∀ j, j ≠ k → η j = η' j) → (∀ v, η k v → η' k v) → ∀ ρ v, Mono p (den A ρ η v) (den A ρ η' v) := by
  induction A with
  | any | empty | atom | atoms | int | eq | lt | sing | univ | el | univL | holds | ext =>
    intro p k η η' _ _ _ ρ v; cases p <;> simp [Mono, den]
  | tvar n =>
    intro p k η η' hp he hk ρ v
    by_cases hn : n = k
    · subst hn
      cases p <;> simp [Ty.pol] at hp
      exact hk v
    · cases p <;> simp [Mono, den, he n hn]
  | prod A B iha ihb =>
    intro p k η η' hp he hk ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha p k η η' hp.1 he hk ρ
    have hb := ihb p k η η' hp.2 he hk ρ
    cases p <;> simp only [Mono] at ha hb ⊢
    all_goals rintro ⟨v₁, v₂, rfl, h₁, h₂⟩; exact ⟨v₁, v₂, rfl, ha _ h₁, hb _ h₂⟩
  | or A B iha ihb =>
    intro p k η η' hp he hk ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha p k η η' hp.1 he hk ρ v
    have hb := ihb p k η η' hp.2 he hk ρ v
    cases p <;> simp only [Mono, den] at ha hb ⊢
    all_goals rintro (h | h); exact .inl (ha h); exact .inr (hb h)
  | and A B iha ihb =>
    intro p k η η' hp he hk ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha p k η η' hp.1 he hk ρ v
    have hb := ihb p k η η' hp.2 he hk ρ v
    cases p <;> simp only [Mono, den] at ha hb ⊢
    all_goals rintro ⟨h, h'⟩; exact ⟨ha h, hb h'⟩
  | not A ih =>
    intro p k η η' hp he hk ρ v
    have ha := ih (!p) k η η' hp he hk ρ v
    cases p <;> simp only [Mono, den, Bool.not_false, Bool.not_true] at ha ⊢
    all_goals exact fun h h' => h (ha h')
  | arr A B iha ihb =>
    intro p k η η' hp he hk ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha (!p) k η η' hp.1 he hk ρ
    have hb := fun u => ihb p k η η' hp.2 he hk (u ⊳ ρ)
    cases p <;> simp only [Mono, den, Bool.not_false, Bool.not_true] at ha hb ⊢
    all_goals
      rintro ⟨b, rfl, h⟩
      exact ⟨b, rfl, fun u hu => let ⟨w, ew, hw⟩ := h u (ha u hu); ⟨w, ew, hb u w hw⟩⟩
  | all A B iha ihb =>
    intro p k η η' hp he hk ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha (!p) k η η' hp.1 he hk ρ
    have hb := fun u => ihb p k η η' hp.2 he hk (u ⊳ ρ) v
    cases p <;> simp only [Mono, den, Bool.not_false, Bool.not_true] at ha hb ⊢
    all_goals exact fun h u hu => hb u (h u (ha u hu))
  | ex A B iha ihb =>
    intro p k η η' hp he hk ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha p k η η' hp.1 he hk ρ
    have hb := fun u => ihb p k η η' hp.2 he hk (u ⊳ ρ) v
    cases p <;> simp only [Mono, den] at ha hb ⊢
    all_goals rintro ⟨u, hu, h⟩; exact ⟨u, ha u hu, hb u h⟩
  | allT A ih | exT A ih =>
    intro p k η η' hp he hk ρ v
    have h := fun X => ih p (k + 1) (X ⊳ η) (X ⊳ η') hp
      (fun j hj => by cases j with | zero => rfl | succ j => exact he j (by omega)) hk ρ v
    cases p <;> simp only [Mono, den] at h ⊢
    all_goals first
      | exact fun h' X hX => h X (h' X hX)
      | exact fun ⟨X, hX, h'⟩ => ⟨X, hX, h X h'⟩
  | lfp A ih =>
    intro p k η η' hp he hk ρ v
    have h := fun X w => ih p (k + 1) (X ⊳ η) (X ⊳ η') hp
      (fun j hj => by cases j with | zero => rfl | succ j => exact he j (by omega)) hk ρ w
    cases p <;> simp only [Mono, den] at h ⊢
    · exact fun h' X hc hX => h' X hc fun w hw => hX w (h X w hw)
    · exact fun h' X hc hX => h' X hc fun w hw => hX w (h X w hw)
  | mu A ih =>
    intro p k η η' hp he hk ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    -- Changing the outer variable, then the iterated one, at each iteration.
    have hit : ∀ n w, Mono p (iter (fun X => den A ρ (X ⊳ η)) n w) (iter (fun X => den A ρ (X ⊳ η')) n w) := by
      intro n
      induction n with
      | zero => intro w; cases p <;> simp [Mono, iter]
      | succ n ihn =>
        intro w
        simp only [iter]
        have outer := fun (X : Val → Prop) => ih p (k + 1) (X ⊳ η) (X ⊳ η') hp.1
          (fun j hj => by cases j with | zero => rfl | succ j => exact he j (by omega)) hk ρ w
        cases p
        · -- negative: from η' to η
          intro h
          have h1 := outer (iter (fun X => den A ρ (X ⊳ η')) n)
          simp only [Mono] at h1
          have h2 := ih true 0 (iter (fun X => den A ρ (X ⊳ η')) n ⊳ η) (iter (fun X => den A ρ (X ⊳ η)) n ⊳ η) hp.2
            (fun j hj => by cases j with | zero => exact absurd rfl hj | succ j => rfl)
            (fun u hu => by have := ihn u; simp only [Mono] at this; exact this hu) ρ w
          simp only [Mono] at h2
          exact h2 (h1 h)
        · intro h
          have h2 := ih true 0 (iter (fun X => den A ρ (X ⊳ η)) n ⊳ η) (iter (fun X => den A ρ (X ⊳ η')) n ⊳ η) hp.2
            (fun j hj => by cases j with | zero => exact absurd rfl hj | succ j => rfl)
            (fun u hu => by have := ihn u; simp only [Mono] at this; exact this hu) ρ w
          have h1 := outer (iter (fun X => den A ρ (X ⊳ η')) n)
          simp only [Mono] at h1 h2
          exact h1 (h2 h)
    exact hit _ v

/-- A positive least fixpoint is a fixpoint (Knaster–Tarski). -/
theorem den_lfp {A : Ty} (hp : A.pol true 0) (ρ : Env) (η : TEnv) (hη : ClosedEnv η) (v : Val) :
    den (.lfp A) ρ η v ↔ den A ρ (den (.lfp A) ρ η ⊳ η) v := by
  have mono : ∀ X Y : Val → Prop, (∀ w, X w → Y w) → ∀ w, den A ρ (X ⊳ η) w → den A ρ (Y ⊳ η) w := by
    intro X Y hXY w
    have := den_pol A true 0 (X ⊳ η) (Y ⊳ η) hp
      (fun j hj => by cases j with | zero => exact absurd rfl hj | succ j => rfl) hXY ρ w
    simpa [Mono] using this
  have hL : Closed (den (.lfp A) ρ η) := den_closed (.lfp A) ρ η hη
  have back : ∀ w, den A ρ (den (.lfp A) ρ η ⊳ η) w → den (.lfp A) ρ η w := by
    intro w hw X hc hX
    exact hX w (mono _ X (fun u hu => hu X hc hX) w hw)
  constructor
  · intro hv
    exact hv _ (den_closed A ρ _ (ClosedEnv.cons hL hη)) fun w hw => mono _ _ back w hw
  · exact back v

/-- Unfolding a closed, positive least fixpoint. -/
theorem den_lfp_unfold {A : Ty} (hp : A.pol true 0) (hc : (Ty.lfp A).tclosed 0) (ρ : Env) (η : TEnv)
    (hη : ClosedEnv η) (v : Val) : den (.lfp A) ρ η v ↔ den (A.tsubst 0 (.lfp A)) ρ η v := by
  rw [den_lfp hp ρ η hη, den_tsubst A 0 _ ρ η v hc]
  have : den (.lfp A) ρ η = den (.lfp A) ρ η₀ :=
    funext fun w => propext (den_tclosed _ 0 ρ η η₀ hc (by simp) w)
  rw [this]
  rfl

theorem Has.lfp_fold {Γ : Ctx} {e : Tm} {A : Ty} (hp : A.pol true 0) (hc : (Ty.lfp A).tclosed 0)
    (h : Has Γ e (A.tsubst 0 (.lfp A))) : Has Γ e (.lfp A) := fun ρ η hρ =>
  let ⟨v, ev, hv⟩ := h ρ η hρ
  ⟨v, ev, (den_lfp_unfold hp hc ρ η hρ.closed v).mpr hv⟩

theorem Has.lfp_unfold {Γ : Ctx} {e : Tm} {A : Ty} (hp : A.pol true 0) (hc : (Ty.lfp A).tclosed 0)
    (h : Has Γ e (.lfp A)) : Has Γ e (A.tsubst 0 (.lfp A)) := fun ρ η hρ =>
  let ⟨v, ev, hv⟩ := h ρ η hρ
  ⟨v, ev, (den_lfp_unfold hp hc ρ η hρ.closed v).mp hv⟩

/-- Rule induction: a set closed under the rules contains the least fixpoint. -/
theorem Sub.lfp_ind {Γ : Ctx} {A Q : Ty} (hc : Q.tclosed 0) (h : Has (A.tsubst 0 Q :: Γ) (.var 0) Q.shift) :
    Sub Γ (.lfp A) Q := by
  intro ρ η hρ v hv
  apply hv (den Q ρ η) (den_closed Q ρ η hρ.closed)
  intro w hw
  have hw' : den (A.tsubst 0 Q) ρ η w := by
    rw [den_tsubst A 0 Q ρ η w hc]
    have : den Q ρ η = den Q ρ η₀ := funext fun u => propext (den_tclosed _ 0 ρ η η₀ hc (by simp) u)
    rw [← this]; exact hw
  obtain ⟨x, ex, hx⟩ := h (w ⊳ ρ) η ⟨by simpa using hw', hρ⟩
  simp only [Tm.close, Tm.subst, scons_zero] at ex
  cases Eval.tm_iff.mp ex
  simpa using hx

/-! ## Impredicative quantification over sets -/

/-- Rename type variables. -/
def Ty.trename (r : Nat → Nat) : Ty → Ty
  | .tvar n => .tvar (r n)
  | .prod A B => .prod (A.trename r) (B.trename r)
  | .arr A B => .arr (A.trename r) (B.trename r)
  | .or A B => .or (A.trename r) (B.trename r)
  | .and A B => .and (A.trename r) (B.trename r)
  | .not A => .not (A.trename r)
  | .all A B => .all (A.trename r) (B.trename r)
  | .ex A B => .ex (A.trename r) (B.trename r)
  | .mu A => .mu (A.trename (upr r))
  | .lfp A => .lfp (A.trename (upr r))
  | .allT A => .allT (A.trename (upr r))
  | .exT A => .exT (A.trename (upr r))
  | A => A

def Ty.tshift (A : Ty) : Ty := A.trename Nat.succ

theorem den_trename (A : Ty) : ∀ (r : Nat → Nat) (ρ : Env) (η : TEnv) (v : Val),
    den (A.trename r) ρ η v ↔ den A ρ (fun i => η (r i)) v := by
  have up : ∀ (r : Nat → Nat) (X : Val → Prop) (η : TEnv), (fun i => (X ⊳ η) (upr r i)) = X ⊳ fun i => η (r i) := by
    intro r X η; funext i; cases i <;> rfl
  induction A with
  | any | empty | atom | atoms | int | eq | lt | sing | univ | el | univL | holds | ext => intro r ρ η v; exact Iff.rfl
  | tvar n => intro r ρ η v; exact Iff.rfl
  | prod A B iha ihb =>
    intro r ρ η v; simp only [Ty.trename, den, iha, ihb]
  | or A B iha ihb | and A B iha ihb => intro r ρ η v; simp only [Ty.trename, den, iha, ihb]
  | arr A B iha ihb | all A B iha ihb | ex A B iha ihb => intro r ρ η v; simp only [Ty.trename, den, iha, ihb]
  | not A ih => intro r ρ η v; simp only [Ty.trename, den, ih]
  | mu A ih | lfp A ih | allT A ih | exT A ih =>
    intro r ρ η v
    have hp : ∀ X w, den (A.trename (upr r)) ρ (X ⊳ η) w ↔ den A ρ (X ⊳ fun i => η (r i)) w := fun X w => by
      rw [ih, up]
    have : (fun X => den (A.trename (upr r)) ρ (X ⊳ η)) = (fun X => den A ρ (X ⊳ fun i => η (r i))) :=
      funext fun X => funext fun w => propext (hp X w)
    simp only [Ty.trename, den, this, hp]

@[simp] theorem den_tshift (A : Ty) (ρ : Env) (X : Val → Prop) (η : TEnv) (v : Val) :
    den A.tshift ρ (X ⊳ η) v ↔ den A ρ η v := by
  rw [Ty.tshift, den_trename]; rfl

theorem Good.tshift {Γ : Ctx} {ρ : Env} {X : Val → Prop} {η : TEnv} (hX : Closed X) :
    Good (Γ.map Ty.tshift) ρ (X ⊳ η) ↔ Good Γ ρ η := by
  induction Γ generalizing ρ with
  | nil =>
    show ClosedEnv (X ⊳ η) ↔ ClosedEnv η
    exact ⟨fun h n => h (n + 1), fun h => ClosedEnv.cons hX h⟩
  | cons A Γ ih => simp only [List.map_cons, Good, den_tshift, ih]

theorem closed_empty : Closed (fun _ => False) := fun _ _ h _ => h

theorem Has.allT_intro {Γ : Ctx} {e : Tm} {A : Ty} (h : Has (Γ.map Ty.tshift) e A) : Has Γ e (.allT A) := by
  intro ρ η hρ
  obtain ⟨v, ev, _⟩ := h ρ ((fun _ => False) ⊳ η) ((Good.tshift closed_empty).mpr hρ)
  refine ⟨v, ev, fun X hX => ?_⟩
  obtain ⟨v', ev', hv'⟩ := h ρ (X ⊳ η) ((Good.tshift hX).mpr hρ)
  exact ev.det ev' ▸ hv'

theorem Has.allT_elim {Γ : Ctx} {e : Tm} {A T : Ty} (hT : T.tclosed 0) (h : Has Γ e (.allT A)) :
    Has Γ e (A.tsubst 0 T) := fun ρ η hρ => by
  obtain ⟨v, ev, hv⟩ := h ρ η hρ
  exact ⟨v, ev, (den_tsubst A 0 T ρ η v hT).mpr (hv _ (den_closed T ρ η₀ closedEnv_η₀))⟩

theorem Has.exT_intro {Γ : Ctx} {e : Tm} {A T : Ty} (hT : T.tclosed 0) (h : Has Γ e (A.tsubst 0 T)) :
    Has Γ e (.exT A) := fun ρ η hρ => by
  obtain ⟨v, ev, hv⟩ := h ρ η hρ
  exact ⟨v, ev, _, den_closed T ρ η₀ closedEnv_η₀, (den_tsubst A 0 T ρ η v hT).mp hv⟩

theorem Holds.exT_elim {Γ : Ctx} {e : Tm} {P Q : Ty} (h : Has Γ e (.exT P))
    (hq : Holds (P :: Γ.map Ty.tshift) Q.tshift.shift) (hQ : Q.isProp) : Holds Γ Q := fun ρ η hρ => by
  obtain ⟨v, _, X, hX, hv⟩ := h ρ η hρ
  obtain ⟨w, _, hw⟩ := hq (v ⊳ ρ) (X ⊳ η) ⟨hv, (Good.tshift hX).mpr hρ⟩
  simp only [den_shift, den_tshift] at hw
  exact ⟨_, .atom _, (den_prop hQ ρ η w _).mp hw⟩

/-! ## Choice over the naturals

A proof of `∃ n : nat. p n = true`, for a total `p`, yields the least such `n`, computed by
search. Choice in general has no computational content: proofs carry no data. -/

def natTy : Ty := .mu (.or (.atom "zero") (.prod (.atom "succ") (.tvar 0)))

def natV : Nat → Val
  | 0 => .atom "zero"
  | k + 1 => .pair (.atom "succ") (natV k)

theorem den_natTy (ρ : Env) (η : TEnv) : ∀ v, den natTy ρ η v ↔ ∃ k, v = natV k := by
  intro v
  induction v with
  | atom a =>
    rw [natTy, den_unfold (by decide) (by decide)]
    simp only [Ty.tsubst, den]
    constructor
    · rintro (h | ⟨_, _, h, _⟩)
      · exact ⟨0, h⟩
      · cases h
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact .inl hk
      | succ k => cases hk
  | pair v w _ ihw =>
    have ihw' : den (.mu (.or (.atom "zero") (.prod (.atom "succ") (.tvar 0)))) ρ η w ↔ ∃ k, w = natV k := ihw
    rw [natTy, den_unfold (by decide) (by decide)]
    simp only [Ty.tsubst, den]
    constructor
    · rintro (h | ⟨_, _, h, h₁, h₂⟩)
      · cases h
      · simp only [Val.pair.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨k, rfl⟩ := ihw'.mp h₂
        cases h₁
        exact ⟨k + 1, rfl⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => cases hk
      | succ k =>
        simp only [natV, Val.pair.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact .inr ⟨_, _, rfl, rfl, ihw'.mpr ⟨k, rfl⟩⟩
  | _ =>
    rw [natTy, den_unfold (by decide) (by decide)]
    simp only [Ty.tsubst, den]
    constructor
    · rintro (h | ⟨_, _, h, _⟩) <;> cases h
    · rintro ⟨k, hk⟩; cases k <;> cases hk

/-- Search upwards from the second component for a value the first component maps to `true`. -/
def searchBody : Tm :=
  .case (.app (.fst (.var 1)) (.snd (.var 1))) (.atom "true") (.snd (.var 1))
    (.app (.var 0) (.pair (.fst (.var 1)) (.pair (.atom "succ") (.snd (.var 1)))))

def findTm (p : Tm) : Tm := .app (.fix searchBody) (.pair p (.atom "zero"))

theorem searchBody_closed : searchBody.closedN 2 := by decide

theorem Has.find {Γ : Ctx} {p : Tm} (hp : Has Γ p (.arr natTy boolTy))
    (hex : Holds Γ (.ex natTy (.eq (.app p.shift (.var 0)) (.atom "true")))) :
    Has Γ (findTm p) (natTy.refine (.eq (.app p.shift (.var 0)) (.atom "true"))) := by
  intro ρ η hρ
  obtain ⟨_, ep, pb, rfl, hpb⟩ := hp ρ η hρ
  obtain ⟨_, _, u, hu, hpu⟩ := hex ρ η hρ
  have closeApp : ∀ x : Val, (Tm.app p.shift (.var 0)).close (x ⊳ ρ) = .app (p.close ρ) x.tm := by
    intro x; show Tm.app (p.shift.close (x ⊳ ρ)) _ = _; rw [Tm.close_shift]; rfl
  have ew := eval_of_eq_atom hpu
  rw [closeApp] at ew
  obtain ⟨kw, rfl⟩ := (den_natTy ρ η u).mp hu
  -- Applying the predicate.
  have appP : ∀ x, Eval (.app (p.close ρ) x.tm) = Eval (pb.inst2 (.clo pb) x) := by
    intro x; funext r; apply propext
    constructor
    · intro e; cases e with | app e₁ e₂ e₃ => cases ep.det e₁; cases Eval.tm_iff.mp e₂; exact e₃
    · intro e; exact .app ep (Eval.tm x) e
  have hB : searchBody.subst (ups (ups fun i => (ρ i).tm)) = searchBody := by
    rw [subst_closedN searchBody_closed (τ := Tm.var) (fun i hi => by
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl), Tm.subst_var]
  let P : Val := .clo pb
  -- The search, from `k` up to the witness.
  have search : ∀ d k, k + d = kw → ∃ r, Eval (searchBody.inst2 (.clo searchBody) (.pair P (natV k))) r ∧
      (∃ k', r = natV k') ∧ Eval (.app (p.close ρ) r.tm) (.atom "true") := by
    intro d
    induction d with
    | zero =>
      intro k hk
      simp at hk; subst hk
      refine ⟨natV k, ?_, ⟨k, rfl⟩, ew⟩
      have ea : Eval (Tm.app (Tm.fst (Val.pair P (natV k)).tm) (Tm.snd (Val.pair P (natV k)).tm)) (.atom "true") := by
        rw [appP] at ew
        exact .app (.fst (Eval.tm _)) (.snd (Eval.tm _)) ew
      exact .caseT ea rfl (.snd (Eval.tm _))
    | succ d ihd =>
      intro k hk
      have hn : den natTy ρ η (natV k) := (den_natTy ρ η _).mpr ⟨k, rfl⟩
      obtain ⟨b, eb, hb⟩ := hpb (natV k) hn
      have ea : Eval (Tm.app (Tm.fst (Val.pair P (natV k)).tm) (Tm.snd (Val.pair P (natV k)).tm)) b :=
        .app (.fst (Eval.tm _)) (.snd (Eval.tm _)) eb
      rcases hb with rfl | rfl
      · refine ⟨natV k, .caseT ea rfl (.snd (Eval.tm _)), ⟨k, rfl⟩, ?_⟩
        rw [appP]; exact eb
      · obtain ⟨r, er, hr, hrt⟩ := ihd (k + 1) (by omega)
        refine ⟨r, .caseF ea rfl ?_, hr, hrt⟩
        refine .app (.clo _) (.pair (.fst (Eval.tm _)) (.pair (.atom _) (.snd (Eval.tm _)))) ?_
        exact er
  obtain ⟨r, er, ⟨k', rfl⟩, hrt⟩ := search kw 0 (by omega)
  refine ⟨natV k', ?_, natV k', (den_natTy ρ η _).mpr ⟨k', rfl⟩, ?_, ?_⟩
  · simp only [findTm, Tm.close, Tm.subst]
    rw [hB]
    exact .app (.fix _) (.pair ep (.atom _)) er
  · exact ⟨_, by simp only [Tm.close, Tm.subst, scons_zero]; exact Eval.tm _, Ext.refl _⟩
  · simp only [den]; rw [closeApp]; exact ⟨_, _, hrt, .atom _, Ext.refl _⟩

/-! ## Extensional equality -/

theorem Holds.ext_refl {Γ : Ctx} {a : Tm} {A : Ty} (h : Has Γ a A) : Holds Γ (.ext a a) := fun ρ η hρ =>
  let ⟨v, ev, _⟩ := h ρ η hρ
  ⟨_, .atom _, v, v, ev, ev, fun n => Bisim.refl n v⟩

theorem Holds.ext_symm {Γ : Ctx} {a b : Tm} (h : Holds Γ (.ext a b)) : Holds Γ (.ext b a) := fun ρ η hρ =>
  let ⟨_, _, v, w, ev, ew, hvw⟩ := h ρ η hρ
  ⟨_, .atom _, w, v, ew, ev, fun n => Bisim.symm n v w (hvw n)⟩

theorem Holds.ext_trans {Γ : Ctx} {a b c : Tm} (h : Holds Γ (.ext a b)) (h' : Holds Γ (.ext b c)) :
    Holds Γ (.ext a c) := fun ρ η hρ => by
  obtain ⟨_, _, u, v, eu, ev, huv⟩ := h ρ η hρ
  obtain ⟨_, _, v', w, ev', ew, hvw⟩ := h' ρ η hρ
  cases ev.det ev'
  exact ⟨_, .atom _, u, w, eu, ew, fun n => Bisim.trans n u v w (huv n) (hvw n)⟩

/-- Equality is extensional equality. -/
theorem Holds.ext_of_eq {Γ : Ctx} {a b : Tm} (h : Holds Γ (.eq a b)) : Holds Γ (.ext a b) := h

theorem Holds.eq_of_ext {Γ : Ctx} {a b : Tm} (h : Holds Γ (.ext a b)) : Holds Γ (.eq a b) := h

theorem close_app_shift (f : Tm) (u : Val) (ρ : Env) :
    (Tm.app f.shift (.var 0)).close (u ⊳ ρ) = .app (f.close ρ) u.tm := by
  show Tm.app (f.shift.close (u ⊳ ρ)) _ = _
  rw [Tm.close_shift]; rfl

/-- Function extensionality: functions that agree on every argument are equal. -/
theorem Holds.funext {Γ : Ctx} {f g : Tm} (hf : Has Γ f (.arr .empty .any)) (hg : Has Γ g (.arr .empty .any))
    (h : Holds Γ (.all .any (.ext (.app f.shift (.var 0)) (.app g.shift (.var 0))))) : Holds Γ (.ext f g) := by
  intro ρ η hρ
  obtain ⟨_, ef, b, rfl, _⟩ := hf ρ η hρ
  obtain ⟨_, eg, b', rfl, _⟩ := hg ρ η hρ
  obtain ⟨_, _, hall⟩ := h ρ η hρ
  have app : ∀ (t : Tm) (c : Tm), Eval (t.close ρ) (.clo c) → ∀ u r, Eval (.app (t.close ρ) u.tm) r ↔ Eval (c.inst2 (.clo c) u) r := by
    intro t c et u r
    constructor
    · intro e; cases e with | app e₁ e₂ e₃ => cases et.det e₁; cases Eval.tm_iff.mp e₂; exact e₃
    · intro e; exact .app et (Eval.tm u) e
  refine ⟨_, .atom _, _, _, ef, eg, fun n => ?_⟩
  cases n with
  | zero => simp [Bisim]
  | succ n =>
    simp only [Bisim]
    intro u
    obtain ⟨r, r', er, er', hrr⟩ := hall u trivial
    rw [close_app_shift, app f b ef] at er
    rw [close_app_shift, app g b' eg] at er'
    exact ⟨fun x ex => ⟨r', er', by cases ex.det er; exact hrr n⟩,
      fun x ex => ⟨r, er, by cases ex.det er'; exact hrr n⟩⟩

/-- Eta: a function is extensionally equal to the function that applies it. -/
theorem Holds.eta_fun {Γ : Ctx} {f : Tm} (hf : Has Γ f (.arr .empty .any)) :
    Holds Γ (.ext f (lam (.app f.shift (.var 0)))) := by
  intro ρ η hρ
  obtain ⟨_, ef, b, rfl, _⟩ := hf ρ η hρ
  refine ⟨_, .atom _, _, _, ef, .fix _, fun n => ?_⟩
  cases n with
  | zero => simp [Bisim]
  | succ n =>
    simp only [Bisim]
    intro u
    have e : ∀ r, Eval (((Tm.app f.shift (.var 0)).shift.subst (ups (ups fun i => (ρ i).tm))).inst2
        (.clo ((Tm.app f.shift (.var 0)).shift.subst (ups (ups fun i => (ρ i).tm)))) u) r ↔
        Eval (b.inst2 (.clo b) u) r := by
      intro r
      rw [close_fix_inst2]
      simp only [Tm.shift, Tm.close_rename]
      have : (Tm.app (f.rename Nat.succ) (.var 0)).close (fun i => (Val.clo ((Tm.app (f.rename Nat.succ) (.var 0)).rename Nat.succ |>.subst (ups (ups fun i => (ρ i).tm))) ⊳ u ⊳ ρ) (i + 1)) =
          .app (f.close ρ) u.tm := by
        have := close_app_shift f u ρ
        simpa [Tm.shift] using this
      rw [this]
      constructor
      · intro ev; cases ev with | app e₁ e₂ e₃ => cases ef.det e₁; cases Eval.tm_iff.mp e₂; exact e₃
      · intro ev; exact .app ef (Eval.tm u) ev
    exact ⟨fun r er => ⟨r, (e r).mpr er, Bisim.refl n r⟩, fun r er => ⟨r, (e r).mp er, Bisim.refl n r⟩⟩

/-! ## Extensional equality of types

Two types are equal when they have the same elements: membership is a proposition, and a term
moves along an inclusion. Propositions are equal types exactly when they are equivalent, which
is propositional extensionality. -/

/-- The term whose shift is `t`, when variable `0` does not occur in `t`. -/
def Tm.unshift? (t : Tm) : Option Tm := if t.occ 0 then none else some (t.subst (.atom "_" ⊳ .var))

/-- `a ∈ B`, as a proposition. -/
def Ty.mem (a : Tm) (B : Ty) : Ty := .ex B (.eq (.var 0) a.shift)

theorem Has.of_mem {Γ : Ctx} {a : Tm} {B : Ty} (h : Holds Γ (Ty.mem a B)) : Has Γ a B := fun ρ η hρ => by
  obtain ⟨_, _, u, hu, v, w, ev, ea, hvw⟩ := h ρ η hρ
  rw [Tm.close_shift] at ea
  simp only [Tm.close, Tm.subst, scons_zero] at ev
  cases Eval.tm_iff.mp ev
  exact ⟨_, ea, den_closed B ρ η hρ.closed _ _ hu hvw⟩

end SetTT
