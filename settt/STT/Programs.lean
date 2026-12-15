import STT.Rules
import STT.Closed

/-!
# Rules for programs and structural rules

* Closed programs as constants: a program has its own value (`Has.self`), its constant has
  every type the program has (`Sub.valHas`), and the β-rule (`Sub.valFix`) types the constant
  of a recursive function from its body, with the function itself known by its constant. With
  Park induction this verifies recursive programs from outside.
* Primitive operations, closed computation (`Has.run`), and structural well-foundedness of
  pairs (`Sub.accSub`).
* Structural rules for the binder: distributivity, naming the components of a pair, and
  unpacking a proposition from a refinement.
-/

namespace STT

/-! ## Propositions -/

/-- Propositions: types that hold for every value or none, syntactically. -/
def Ty.isProp : Ty → Bool
  | .empty => true
  | .not A => A.isProp
  | .or A B => A.isProp && B.isProp
  | .big _ B => B.isProp
  | _ => false

theorem den_prop (P : Ty) (h : P.isProp = true) : ∀ (ρ : Env) (η : TEnv) (v w : D),
    den P ρ η v → den P ρ η w := by
  induction P with
  | empty => intro _ _ _ _ h; exact h
  | not A ih =>
    simp only [Ty.isProp] at h
    intro ρ η v w hv hw; exact hv (ih h ρ η w v hw)
  | or A B iha ihb =>
    simp only [Ty.isProp, Bool.and_eq_true] at h
    intro ρ η v w hv
    rcases hv with hv | hv
    · exact .inl (iha h.1 ρ η v w hv)
    · exact .inr (ihb h.2 ρ η v w hv)
  | big A B _ ihb =>
    simp only [Ty.isProp] at h
    intro ρ η v w ⟨u, hu, hv⟩; exact ⟨u, hu, ihb h _ η v w hv⟩
  | _ => simp [Ty.isProp] at h

/-! ## Types used by the rules -/

def boolTy : Ty := .or (.atom "true") (.atom "false")

/-- The immediate components of the variable `0`, as a type in its scope: the `y` with
`z = (_, y)` or `z = (y, _)`. -/
def Ty.parts : Ty :=
  .big .any (.and (.sing 0) (.ne (.and (.sing 1) (.or (.prod .any (.sing 0)) (.prod (.sing 0) .any)))))

/-- Data as types. -/
def lit : D → Option Ty
  | .atom a => some (.atom a)
  | .int n => some (.num n)
  | .pair a b => do pure (.prod (← lit a) (← lit b))
  | _ => none

theorem den_lit {v : D} {T : Ty} (h : lit v = some T) (ρ : Env) (η : TEnv) : den T ρ η v := by
  induction v generalizing T with
  | atom => simp only [lit, Option.some.injEq] at h; subst h; rfl
  | int => simp only [lit, Option.some.injEq] at h; subst h; rfl
  | pair a b iha ihb =>
    simp only [lit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, ha, B, hb, rfl⟩ := h
    exact ⟨a, b, rfl, iha ha, ihb hb⟩
  | clo => simp [lit] at h
  | set => simp [lit] at h

/-- A fuel-bounded interpreter, for closed computations. -/
def run : Nat → (Nat → D) → Tm → Option D
  | 0, _, _ => none
  | f + 1, σ, t =>
    match t with
    | .var i => some (σ i)
    | .atom a => some (.atom a)
    | .int n => some (.int n)
    | .pair a b => do pure (.pair (← run f σ a) (← run f σ b))
    | .fst a => do
      match ← run f σ a with
      | .pair v _ => pure v
      | _ => none
    | .snd a => do
      match ← run f σ a with
      | .pair _ w => pure w
      | _ => none
    | .fix b => some (.clo σ b)
    | .app g a => do
      match ← run f σ g with
      | .clo τ b => run f ((← run f σ a) ⊳ .clo τ b ⊳ τ) b
      | _ => none
    | .case e t e₁ e₂ => do if t.check (← run f σ e) then run f σ e₁ else run f σ e₂
    | .prim p a b => do primOp p (← run f σ a) (← run f σ b)

theorem run_sound : ∀ (f : Nat) (σ : Nat → D) (t : Tm) (v : D), run f σ t = some v → Eval σ t v := by
  intro f
  induction f with
  | zero => intro _ _ _ h; simp [run] at h
  | succ f ih =>
    intro σ t v h
    cases t with
    | var i => simp only [run, Option.some.injEq] at h; subst h; exact .var σ i
    | atom a => simp only [run, Option.some.injEq] at h; subst h; exact .atom σ a
    | int n => simp only [run, Option.some.injEq] at h; subst h; exact .int σ n
    | pair a b =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact .pair (ih σ a x hx) (ih σ b y hy)
    | fst a =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases p <;> simp at h
      subst h; exact .fst (ih σ a _ hp)
    | snd a =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases p <;> simp at h
      subst h; exact .snd (ih σ a _ hp)
    | fix b => simp only [run, Option.some.injEq] at h; subst h; exact .fix σ b
    | app g a =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨c, hc, h⟩ := h
      cases c <;> simp only [reduceCtorEq, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      exact .app (ih σ g _ hc) (ih σ a u hu) (ih _ _ _ h)
    | case e t e₁ e₂ =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      cases hc : t.check x
      · rw [hc] at h; exact .caseF (ih σ e x hx) hc (ih σ e₂ v (by simpa using h))
      · rw [hc] at h; exact .caseT (ih σ e x hx) hc (ih σ e₁ v (by simpa using h))
    | prim p a b =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      exact .prim (ih σ a x hx) (ih σ b y hy) h

def runFuel : Nat := 1000

/-! ## Programs -/

namespace Has
variable {Γ : Ctx}

/-- A closed program has its own constant as a type. -/
theorem self {t : Tm} {A : Ty} (hc : t.closedAt 0 = true) (h : Has Γ t A) : Has Γ t (.val t) := by
  intro ρ hρ
  obtain ⟨v, hv, _⟩ := h ρ hρ
  obtain ⟨w, hw, e⟩ := closed_eval hc hv (fun _ => default)
  exact ⟨v, hv, w, hw, e⟩

theorem absurd {x : Nat} (e : Tm) (A : Ty) (h : Sub Γ (.sing x) .empty) : Has Γ e A :=
  fun ρ hρ => (h ρ hρ _ (Ext.refl _)).elim

/-- Dependent application to a function given by an intersection of singleton arrows. -/
theorem appAll {f a : Tm} {A B : Ty} (hf : Has Γ f (A.all (Ty.tarr (.sing 0) B))) (ha : Has Γ a A) :
    Has Γ (.app f a) (.big A B) := by
  intro ρ hρ
  obtain ⟨c, hc, hall⟩ := hf ρ hρ
  obtain ⟨u, hu, hA⟩ := ha ρ hρ
  rw [den_all] at hall
  obtain ⟨⟨τ, b, rfl⟩, hfun⟩ := (den_tarr _ _ _ _ _).1 (hall u hA)
  obtain ⟨w, hw, hB⟩ := hfun u (Ext.refl u)
  exact ⟨w, .app hc hu hw, u, hA, hB⟩

theorem arith {p : Prim} (hp : p = .add ∨ p = .sub ∨ p = .mul) {a b : Tm}
    (ha : Has Γ a .ints) (hb : Has Γ b .ints) : Has Γ (.prim p a b) .ints := by
  intro ρ hρ
  obtain ⟨_, hva, m, rfl⟩ := ha ρ hρ
  obtain ⟨_, hvb, n, rfl⟩ := hb ρ hρ
  rcases hp with rfl | rfl | rfl
  · exact ⟨_, .prim hva hvb rfl, _, rfl⟩
  · exact ⟨_, .prim hva hvb rfl, _, rfl⟩
  · exact ⟨_, .prim hva hvb rfl, _, rfl⟩

theorem ofBool_bool (b : Bool) (ρ : Env) (η : TEnv) : den boolTy ρ η (D.ofBool b) := by
  cases b
  · exact .inr rfl
  · exact .inl rfl

theorem cmp {p : Prim} (hp : p = .lt ∨ p = .le) {a b : Tm}
    (ha : Has Γ a .ints) (hb : Has Γ b .ints) : Has Γ (.prim p a b) boolTy := by
  intro ρ hρ
  obtain ⟨_, hva, m, rfl⟩ := ha ρ hρ
  obtain ⟨_, hvb, n, rfl⟩ := hb ρ hρ
  rcases hp with rfl | rfl
  · exact ⟨_, .prim hva hvb rfl, ofBool_bool _ ρ η₀⟩
  · exact ⟨_, .prim hva hvb rfl, ofBool_bool _ ρ η₀⟩

theorem Rk_zero_data {v : D} (h : Rk v 0) : v.isData = true := by
  induction v with
  | atom | int => rfl
  | pair a b iha ihb => simp only [D.isData, iha h.1, ihb h.2, Bool.and_self]
  | clo => exact h.elim
  | set => exact h.elim

theorem eqv {a b : Tm} (ha : Has Γ a (Ty.rank 0)) (hb : Has Γ b (Ty.rank 0)) :
    Has Γ (.prim .eqv a b) boolTy := by
  intro ρ hρ
  obtain ⟨A, hva, hA⟩ := ha ρ hρ
  obtain ⟨B, hvb, hB⟩ := hb ρ hρ
  rw [den_rank] at hA hB
  refine ⟨_, .prim hva hvb ?_, ofBool_bool (A.dataEq B) ρ η₀⟩
  simp [primOp, Rk_zero_data hA, Rk_zero_data hB]

/-- Closed computation: a closed program that runs to data has the type of that data. -/
theorem run {t : Tm} {v : D} {T : Ty} (hc : t.closedAt 0 = true)
    (hr : STT.run runFuel (fun _ => default) t = some v) (hT : lit v = some T) : Has Γ t T := by
  intro ρ hρ
  obtain ⟨v', hv', e⟩ := closed_eval hc (run_sound _ _ _ _ hr) ρ
  exact ⟨v', hv', den_closed T ρ η₀ η₀_closed _ _ (den_lit hT ρ η₀) e⟩

end Has

namespace Sub
variable {Γ : Ctx}

/-- The constant of a closed program has every type of the program. -/
theorem valHas {t : Tm} {A : Ty} (hc : t.closedAt 0 = true) (h : Has Γ t A) : Sub Γ (.val t) A := by
  intro ρ hρ x ⟨w, hw, e⟩
  obtain ⟨v, hv, hA⟩ := h ρ hρ
  obtain ⟨w', hw', e'⟩ := closed_eval hc hw ρ
  cases hv.det hw'
  exact den_closed A ρ η₀ η₀_closed _ _ hA (e.trans e').symm

/-- **β for constants.** The constant of a recursive function maps every `x` in `A` into
`B`, when the body does so with the function itself known by its constant. -/
theorem valFix {b : Tm} {A B : Ty} (hc : (Tm.fix b).closedAt 0 = true)
    (h : Has (A.shift :: .val (.fix b) :: Γ) b (B.rename (Ty.up Nat.succ))) :
    Sub Γ (.val (.fix b)) (A.all (Ty.tarr (.sing 0) B)) := by
  intro ρ hρ x ⟨c, hc', e⟩
  cases hc'
  rw [den_all]
  intro u hu
  rw [den_tarr]
  have hcl : b.closedAt 2 = true := hc
  refine ⟨Ext.clo_inv e.symm, fun u' eu => ?_⟩
  have eu' : Ext u' u := eu
  have hu' : den A ρ η₀ u' := den_closed A ρ η₀ η₀_closed _ _ hu eu'.symm
  have hgood : Good (A.shift :: .val (.fix b) :: Γ) (u' ⊳ .clo (fun _ => default) b ⊳ ρ) :=
    ⟨(den_shift _ _ _ _ _).2 hu', ⟨_, .fix _ b, Ext.refl _⟩, hρ⟩
  obtain ⟨r, hr, hB⟩ := h _ hgood
  -- The body evaluates the same way in the closure's own environment.
  obtain ⟨r', hr', rel⟩ := Eval.rel hr (u' ⊳ .clo (fun _ => default) b ⊳ fun _ => default) 2 hcl
    fun i hi => by
      match i with
      | 0 => exact .refl _
      | 1 => exact .refl _
  obtain ⟨r'', hr'', e''⟩ :=
    Ext.apply e.symm (show Apply (.clo (fun _ => default) b) u' r' from hr')
  refine ⟨r'', hr'', ?_⟩
  rw [den_rename] at hB
  have : (u' ⊳ D.clo (fun _ => default) b ⊳ ρ) ∘ Ty.up Nat.succ = u' ⊳ ρ := by
    funext i; cases i <;> rfl
  rw [this] at hB
  have hB' : den B (u' ⊳ ρ) η₀ r'' := den_closed B (u' ⊳ ρ) η₀ η₀_closed _ _ hB (rel.ext.trans e'')
  refine (den_env B (u' ⊳ ρ) (u ⊳ ρ) η₀ (fun i => ?_) r'').1 hB'
  cases i with
  | zero => exact eu'
  | succ => exact Ext.refl _

theorem den_parts (z : D) (ρ : Env) (η : TEnv) (y : D) :
    den Ty.parts (z ⊳ ρ) η y ↔ ∃ y₀, Ext y y₀ ∧ ∃ p, Ext p z ∧
      ((∃ c d, p = .pair c d ∧ Ext d y₀) ∨ (∃ c d, p = .pair c d ∧ Ext c y₀)) := by
  simp only [Ty.parts, den, den_and, den_ne, den_any, true_and, and_true, cons_zero, cons_succ]

/-- Every value is accessible through its components: pairs are finite. -/
theorem accSub (A : Ty) : Sub Γ A (Ty.acc A Ty.parts) := by
  intro ρ _ v hA X hX hpre
  clear hA
  have step : ∀ z, (∀ y y₀ p, Ext y y₀ → Ext p z →
      ((∃ c d, p = .pair c d ∧ Ext d y₀) ∨ (∃ c d, p = .pair c d ∧ Ext c y₀)) → X y) → X z := by
    intro z h
    refine hpre z ⟨z, fun h => h, ?_⟩
    rw [den_and, den_le]
    refine ⟨Ext.refl _, fun y hy => ?_⟩
    rw [den_and] at hy
    have hL := hy.2
    rw [den_trename] at hL
    obtain ⟨y₀, ey, p, ep, hp⟩ := (den_parts z ρ _ y).1 hL
    exact h y y₀ p ey ep hp
  induction v with
  | pair a b iha ihb =>
    refine step _ fun y y₀ p ey ep hp => ?_
    rcases hp with ⟨c, d, rfl, hd⟩ | ⟨c, d, rfl, hc⟩
    · obtain ⟨c', d', h', -, ed⟩ := ep.pair_inv
      cases h'
      exact hX _ _ ihb (ed.symm.trans (hd.trans ey.symm))
    · obtain ⟨c', d', h', ec, -⟩ := ep.pair_inv
      cases h'
      exact hX _ _ iha (ec.symm.trans (hc.trans ey.symm))
  | _ =>
    refine step _ fun y y₀ p ey ep hp => ?_
    rcases hp with ⟨c, d, rfl, -⟩ | ⟨c, d, rfl, -⟩ <;>
      first
      | (obtain ⟨_, _, h, _⟩ := ep.pair_inv; cases h)

/-- Intersection distributes over the binder. -/
theorem distrib (A B C : Ty) : Sub Γ (.and A (.big B C)) (.big B (.and A.shift C)) := by
  intro ρ _ v hv
  rw [den_and] at hv
  obtain ⟨hA, u, hu, hC⟩ := hv
  exact ⟨u, hu, (den_and _ _ _ _ _).2 ⟨(den_shift _ _ _ _ _).2 hA, hC⟩⟩

/-- Name the first component of a pair. -/
theorem prodEtaL (A B : Ty) : Sub Γ (.prod A B) (.big A (.prod (.sing 0) B.shift)) :=
  fun _ _ _ ⟨a, b, e, ha, hb⟩ => ⟨a, ha, a, b, e, Ext.refl a, (den_shift _ _ _ _ _).2 hb⟩

/-- Name the second component of a pair. -/
theorem prodEtaR (A B : Ty) : Sub Γ (.prod A B) (.big B (.prod A.shift (.sing 0))) :=
  fun _ _ _ ⟨a, b, e, ha, hb⟩ => ⟨b, hb, a, b, e, (den_shift _ _ _ _ _).2 ha, Ext.refl b⟩

/-- A variable in a refinement satisfies its proposition. -/
theorem unpack {x : Nat} {A P : Ty} (hp : P.isProp = true)
    (h : Sub Γ (.sing x) (.big A (.and (.sing 0) P))) : Sub Γ .any (P.inst x) := by
  intro ρ hρ v _
  obtain ⟨u, _, hu⟩ := h ρ hρ _ (Ext.refl _)
  rw [den_and] at hu
  obtain ⟨e, hP⟩ := hu
  rw [den_inst]
  refine (den_env P _ _ η₀ (fun i => ?_) v).1 (den_prop P hp _ η₀ _ v hP)
  cases i with
  | zero => exact (show Ext (ρ x) u from e).symm
  | succ => exact Ext.refl _

end Sub

end STT
