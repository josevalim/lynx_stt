import SetTT.Subtype

/-!
# Conversion

The kernel decides that two open terms are equal by normalizing them, under the context of their
variables. Normalization never goes under binders and only substitutes atomic terms (variables
and values), so it does not need to reason about the syntax of closures. It unfolds:

* closed recursive closures and non-recursive functions applied to atomic arguments,
* projections of pairs,
* `case` on a term whose type is included in the test or in its negation: the types of the
  variables in the context decide which branch evaluation takes.

Each step preserves evaluation under every environment satisfying the context (`Conv`).
-/

namespace SetTT

/-! ## Subtyping under the hypotheses of a context -/

/-- The propositions of a context, in its scope. -/
def hyps (Γ : Ctx) : List Ty :=
  (List.range Γ.length).filterMap fun i =>
    match Γ.lookup i with
    | some P => if P.isProp then some P else none
    | none => none

theorem Good.hyps {Γ : Ctx} {ρ : Env} {η : TEnv} (h : Good Γ ρ η) (v : Val) : den (bigAnd (SetTT.hyps Γ)) ρ η v := by
  apply den_bigAnd.mpr
  intro P hP
  simp only [SetTT.hyps, List.mem_filterMap] at hP
  obtain ⟨i, _, hi⟩ := hP
  split at hi
  · rename_i P' hl
    split at hi
    · cases hi
      rename_i hp
      exact (den_prop hp ρ η _ v).mp (h.lookup hl)
    · cases hi
  · cases hi

/-- Subtyping: the algorithm with the hypotheses of the context, or a structural rule for the
dependent constructors. -/
def subCtx : Nat → Ctx → Ty → Ty → Bool
  | 0, Γ, A, B => A == B || subAlg (.and A (bigAnd (hyps Γ))) B
  | f + 1, Γ, A, B =>
    A == B || subAlg (.and A (bigAnd (hyps Γ))) B ||
      match A, B with
      | .arr A₁ B₁, .arr A₂ B₂ => subCtx f Γ A₂ A₁ && subCtx f (A₂ :: Γ) B₁ B₂
      | .all A₁ B₁, .all A₂ B₂ => subCtx f Γ A₂ A₁ && subCtx f (A₂ :: Γ) B₁ B₂
      | .ex A₁ B₁, .ex A₂ B₂ =>
        (subCtx f Γ A₁ A₂ && subCtx f (A₁ :: Γ) B₁ B₂) || subCtx f (A₁ :: Γ) B₁ (Ty.ex A₂ B₂).shift
      | .ex A₁ B₁, C => subCtx f (A₁ :: Γ) B₁ C.shift
      | .sing (.var i), C =>
        match Γ.lookup i with
        | some A => subCtx f Γ A C
        | none => false
      | .and A₁ A₂, B => subCtx f Γ A₁ B || subCtx f Γ A₂ B
      | A, .and B₁ B₂ => subCtx f Γ A B₁ && subCtx f Γ A B₂
      | .univ j, .univ k => decide (j ≤ k)
      | _, _ => false

theorem subCtx_sound : ∀ (f : Nat) (Γ : Ctx) (A B : Ty), subCtx f Γ A B = true → Sub Γ A B := by
  intro f
  have base : ∀ Γ A B, (A == B || subAlg (.and A (bigAnd (hyps Γ))) B) = true → Sub Γ A B := by
    intro Γ A B h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact Sub.refl Γ A
    · intro ρ η hρ v hv
      exact subAlg_sound h ρ η v ⟨hv, hρ.hyps v⟩
  induction f with
  | zero => exact base
  | succ f ih =>
    intro Γ A B h
    simp only [subCtx, Bool.or_eq_true] at h
    rcases h with h | h
    · exact base Γ A B (by simpa using h)
    split at h <;> try simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    · exact Sub.arr (ih _ _ _ h.1) (ih _ _ _ h.2)
    · exact Sub.all (ih _ _ _ h.1) (ih _ _ _ h.2)
    · rcases h with h | h
      · exact Sub.ex (ih _ _ _ h.1) (ih _ _ _ h.2)
      · exact Sub.ex_le (ih _ _ _ h)
    · exact Sub.ex_le (ih _ _ _ h)
    · split at h
      · rename_i A hA; exact Sub.sing_var hA (ih _ _ _ h)
      · cases h
    · rcases h with h | h
      · exact fun ρ η hρ v hv => ih _ _ _ h ρ η hρ v hv.1
      · exact fun ρ η hρ v hv => ih _ _ _ h ρ η hρ v hv.2
    · exact fun ρ η hρ v hv => ⟨ih _ _ _ h.1 ρ η hρ v hv, ih _ _ _ h.2 ρ η hρ v hv⟩
    · exact fun ρ η hρ v ⟨S, hS⟩ => ⟨S, Interp.mono (by simpa using h) hS⟩
    · cases h

/-- Subtyping with default fuel. -/
def subC (Γ : Ctx) (A B : Ty) : Bool := subCtx 8 Γ A B

theorem subC_sound {Γ : Ctx} {A B : Ty} (h : subC Γ A B = true) : Sub Γ A B := subCtx_sound _ _ _ _ h

/-! ## Equivalence of terms -/

namespace Equiv

theorem refl (a : Tm) : Equiv a a := fun _ => Iff.rfl
theorem symm {a b : Tm} (h : Equiv a b) : Equiv b a := fun w => (h w).symm
theorem trans {a b c : Tm} (h : Equiv a b) (h' : Equiv b c) : Equiv a c := fun w => (h w).trans (h' w)

theorem pair {a a' b b' : Tm} (ha : Equiv a a') (hb : Equiv b b') : Equiv (.pair a b) (.pair a' b') := by
  intro w
  constructor
  · intro e; cases e with | pair e₁ e₂ => exact .pair ((ha _).mp e₁) ((hb _).mp e₂)
  · intro e; cases e with | pair e₁ e₂ => exact .pair ((ha _).mpr e₁) ((hb _).mpr e₂)

theorem fst {a a' : Tm} (ha : Equiv a a') : Equiv (.fst a) (.fst a') := by
  intro w
  constructor
  · intro e; cases e with | fst e => exact .fst ((ha _).mp e)
  · intro e; cases e with | fst e => exact .fst ((ha _).mpr e)

theorem snd {a a' : Tm} (ha : Equiv a a') : Equiv (.snd a) (.snd a') := by
  intro w
  constructor
  · intro e; cases e with | snd e => exact .snd ((ha _).mp e)
  · intro e; cases e with | snd e => exact .snd ((ha _).mpr e)

theorem app {f f' a a' : Tm} (hf : Equiv f f') (ha : Equiv a a') : Equiv (.app f a) (.app f' a') := by
  intro w
  constructor
  · intro e; cases e with | app e₁ e₂ e₃ => exact .app ((hf _).mp e₁) ((ha _).mp e₂) e₃
  · intro e; cases e with | app e₁ e₂ e₃ => exact .app ((hf _).mpr e₁) ((ha _).mpr e₂) e₃

theorem code {f : Former} {a a' b b' : Tm} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (.code f a b) (.code f a' b') := by
  intro w
  constructor
  · intro e; cases e with | code e₁ e₂ => exact .code ((ha _).mp e₁) ((hb _).mp e₂)
  · intro e; cases e with | code e₁ e₂ => exact .code ((ha _).mpr e₁) ((hb _).mpr e₂)

theorem prim {p : Prim} {a a' b b' : Tm} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (.prim p a b) (.prim p a' b') := by
  intro w
  constructor
  · intro e; cases e with | prim e₁ e₂ e₃ => exact .prim ((ha _).mp e₁) ((hb _).mp e₂) e₃
  · intro e; cases e with | prim e₁ e₂ e₃ => exact .prim ((ha _).mpr e₁) ((hb _).mpr e₂) e₃

theorem case {e e' e₁ e₂ : Tm} {t : Test} (he : Equiv e e') : Equiv (.case e t e₁ e₂) (.case e' t e₁ e₂) := by
  intro w
  constructor
  · intro ev
    cases ev with
    | caseT a b c => exact .caseT ((he _).mp a) b c
    | caseF a b c => exact .caseF ((he _).mp a) b c
  · intro ev
    cases ev with
    | caseT a b c => exact .caseT ((he _).mpr a) b c
    | caseF a b c => exact .caseF ((he _).mpr a) b c

end Equiv

namespace Conv

theorem refl (Γ : Ctx) (a : Tm) : Conv Γ a a := fun _ _ _ => Equiv.refl _
theorem symm {Γ : Ctx} {a b : Tm} (h : Conv Γ a b) : Conv Γ b a := fun ρ η hρ => (h ρ η hρ).symm
theorem trans {Γ : Ctx} {a b c : Tm} (h : Conv Γ a b) (h' : Conv Γ b c) : Conv Γ a c :=
  fun ρ η hρ => (h ρ η hρ).trans (h' ρ η hρ)

theorem pair {Γ : Ctx} {a a' b b' : Tm} (ha : Conv Γ a a') (hb : Conv Γ b b') : Conv Γ (.pair a b) (.pair a' b') :=
  fun ρ η hρ => Equiv.pair (ha ρ η hρ) (hb ρ η hρ)
theorem fst {Γ : Ctx} {a a' : Tm} (ha : Conv Γ a a') : Conv Γ (.fst a) (.fst a') :=
  fun ρ η hρ => Equiv.fst (ha ρ η hρ)
theorem snd {Γ : Ctx} {a a' : Tm} (ha : Conv Γ a a') : Conv Γ (.snd a) (.snd a') :=
  fun ρ η hρ => Equiv.snd (ha ρ η hρ)
theorem app {Γ : Ctx} {f f' a a' : Tm} (hf : Conv Γ f f') (ha : Conv Γ a a') : Conv Γ (.app f a) (.app f' a') :=
  fun ρ η hρ => Equiv.app (hf ρ η hρ) (ha ρ η hρ)
theorem code {Γ : Ctx} {f : Former} {a a' b b' : Tm} (ha : Conv Γ a a') (hb : Conv Γ b b') :
    Conv Γ (.code f a b) (.code f a' b') :=
  fun ρ η hρ => Equiv.code (ha ρ η hρ) (hb ρ η hρ)
theorem prim {Γ : Ctx} {p : Prim} {a a' b b' : Tm} (ha : Conv Γ a a') (hb : Conv Γ b b') :
    Conv Γ (.prim p a b) (.prim p a' b') :=
  fun ρ η hρ => Equiv.prim (ha ρ η hρ) (hb ρ η hρ)
theorem case {Γ : Ctx} {e e' e₁ e₂ : Tm} {t : Test} (he : Conv Γ e e') :
    Conv Γ (.case e t e₁ e₂) (.case e' t e₁ e₂) :=
  fun ρ η hρ => Equiv.case (he ρ η hρ)

/-- Branches of a `case` on a variable convert under the refined contexts. -/
theorem branches {Γ : Ctx} {i : Nat} {t : Test} {e₁ e₁' e₂ e₂' : Tm}
    (h₁ : Conv (Γ.refine i t.ty) e₁ e₁') (h₂ : Conv (Γ.refine i (.not t.ty)) e₂ e₂') :
    Conv Γ (.case (.var i) t e₁ e₂) (.case (.var i) t e₁' e₂') := by
  intro ρ η hρ w
  simp only [Tm.close, Tm.subst]
  cases hc : t.check (ρ i)
  · have hg := hρ.refine (i := i) (T := .not t.ty) (fun ρ ρ' v => by simp [den, Test.den_ty])
      (by simp [den, Test.den_ty, hc])
    constructor
    · intro ev
      cases ev with
      | caseT a b _ => cases Eval.tm_iff.mp a; simp [hc] at b
      | caseF a b c => exact .caseF a b ((h₂ ρ η hg w).mp c)
    · intro ev
      cases ev with
      | caseT a b _ => cases Eval.tm_iff.mp a; simp [hc] at b
      | caseF a b c => exact .caseF a b ((h₂ ρ η hg w).mpr c)
  · have hg := hρ.refine (i := i) (T := t.ty) (fun ρ ρ' v => by simp [Test.den_ty])
      (by simp [Test.den_ty, hc])
    constructor
    · intro ev
      cases ev with
      | caseT a b c => exact .caseT a b ((h₁ ρ η hg w).mp c)
      | caseF a b _ => cases Eval.tm_iff.mp a; simp [hc] at b
    · intro ev
      cases ev with
      | caseT a b c => exact .caseT a b ((h₁ ρ η hg w).mpr c)
      | caseF a b _ => cases Eval.tm_iff.mp a; simp [hc] at b

end Conv

/-! ## Atomic terms and closed terms -/

namespace Tm

/-- Atomic terms close to values: substituting them never duplicates evaluation. -/
def atomic : Tm → Bool
  | .var _ | .atom _ | .int _ | .clo _ => true
  | .pair a b | .code _ a b => a.atomic && b.atomic
  | _ => false

theorem atomic_close {a : Tm} (h : a.atomic) (ρ : Env) : ∃ u : Val, a.close ρ = u.tm := by
  induction a with
  | var i => exact ⟨ρ i, rfl⟩
  | atom s => exact ⟨.atom s, rfl⟩
  | int n => exact ⟨.int n, rfl⟩
  | clo b => exact ⟨.clo b, rfl⟩
  | pair a b iha ihb =>
    simp only [atomic, Bool.and_eq_true] at h
    obtain ⟨u, hu⟩ := iha h.1
    obtain ⟨w, hw⟩ := ihb h.2
    exact ⟨.pair u w, by simp [close, subst] at hu hw ⊢; simp [hu, hw, Val.tm]⟩
  | code f a b iha ihb =>
    simp only [atomic, Bool.and_eq_true] at h
    obtain ⟨u, hu⟩ := iha h.1
    obtain ⟨w, hw⟩ := ihb h.2
    exact ⟨.code f u w, by simp [close, subst] at hu hw ⊢; simp [hu, hw, Val.tm]⟩
  | _ => simp [atomic] at h

/-- The free variables of `t` are below `n`. -/
def closedN : Nat → Tm → Bool
  | n, .var i => i < n
  | n, .pair a b | n, .code _ a b | n, .prim _ a b => a.closedN n && b.closedN n
  | n, .fst a | n, .snd a => a.closedN n
  | n, .fix b => b.closedN (n + 2)
  | n, .app f a => f.closedN n && a.closedN n
  | n, .case e _ e₁ e₂ => e.closedN n && e₁.closedN n && e₂.closedN n
  | _, _ => true

theorem occ_of_closedN {t : Tm} : ∀ {n i}, t.closedN n → t.occ i → i < n := by
  induction t with
  | var j => intro n i h ho; simp [closedN] at h; simp [occ] at ho; omega
  | atom | int | clo => intro n i _ ho; simp [occ] at ho
  | pair a b iha ihb | app a b iha ihb | code _ a b iha ihb | prim _ a b iha ihb =>
    intro n i h ho
    simp only [closedN, Bool.and_eq_true] at h
    simp only [occ, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    · exact iha h.1 ho
    · exact ihb h.2 ho
  | fst a ih | snd a ih => intro n i h ho; exact ih h ho
  | fix b ih => intro n i h ho; have := ih h ho; omega
  | case e t e₁ e₂ ih ih₁ ih₂ =>
    intro n i h ho
    simp only [closedN, Bool.and_eq_true] at h
    simp only [occ, Bool.or_eq_true] at ho
    rcases ho with (ho | ho) | ho
    · exact ih h.1.1 ho
    · exact ih₁ h.1.2 ho
    · exact ih₂ h.2 ho

end Tm

/-- The value of a term made of constructors, without variables. -/
def Tm.toVal? : Tm → Option Val
  | .atom a => some (.atom a)
  | .int n => some (.int n)
  | .clo b => some (.clo b)
  | .pair a b => do pure (.pair (← a.toVal?) (← b.toVal?))
  | .code f a b => do pure (.code f (← a.toVal?) (← b.toVal?))
  | _ => none

theorem Tm.toVal?_close : ∀ {t : Tm} {v : Val}, t.toVal? = some v → ∀ ρ, t.close ρ = v.tm := by
  intro t
  induction t with
  | atom a => intro v h ρ; cases h; rfl
  | int n => intro v h ρ; cases h; rfl
  | clo b => intro v h ρ; cases h; rfl
  | pair a b iha ihb | code _ a b iha ihb =>
    intro v h ρ
    simp only [toVal?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨A, ha, B, hb, rfl⟩ := h
    have := iha ha ρ
    have := ihb hb ρ
    simp_all [close, subst, Val.tm]
  | _ => intro v h; simp [toVal?] at h

/-! ## Head reduction -/

/-! ## Primitive operations -/

def boolTy : Ty := .or (.atom "true") (.atom "false")

/-- Data: atoms, integers, and pairs of data. -/
def dataTy : Ty := .mu (.or .atoms (.or .int (.prod (.tvar 0) (.tvar 0))))

theorem den_dataTy (ρ : Env) (η : TEnv) : ∀ v, den dataTy ρ η v ↔ v.isData = true := by
  intro v
  induction v with
  | atom a => rw [dataTy, den_unfold (by decide) (by decide)]; simp [Ty.tsubst, den, Val.isData]
  | int n => rw [dataTy, den_unfold (by decide) (by decide)]; simp [Ty.tsubst, den, Val.isData]
  | clo b => rw [dataTy, den_unfold (by decide) (by decide)]; simp [Ty.tsubst, den, Val.isData]
  | code f A B => rw [dataTy, den_unfold (by decide) (by decide)]; simp [Ty.tsubst, den, Val.isData]
  | pair v w ihv ihw =>
    have ihv' : den (.mu (.or .atoms (.or .int (.prod (.tvar 0) (.tvar 0))))) ρ η v ↔ v.isData = true := ihv
    have ihw' : den (.mu (.or .atoms (.or .int (.prod (.tvar 0) (.tvar 0))))) ρ η w ↔ w.isData = true := ihw
    rw [dataTy, den_unfold (by decide) (by decide)]
    simp only [Ty.tsubst, den, Val.isData, Bool.and_eq_true]
    simp only [← ihv', ← ihw']
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, h₁, h₂⟩)
      · cases h
      · cases h
      · simp only [Val.pair.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩; exact .inr (.inr ⟨_, _, rfl, h₁, h₂⟩)

theorem Has.prim_arith {Γ : Ctx} {p : Prim} {a b : Tm} (hp : p = .add ∨ p = .sub ∨ p = .mul)
    (ha : Has Γ a .int) (hb : Has Γ b .int) : Has Γ (.prim p a b) .int := fun ρ η hρ => by
  obtain ⟨_, ea, m, rfl⟩ := ha ρ η hρ
  obtain ⟨_, eb, n, rfl⟩ := hb ρ η hρ
  rcases hp with rfl | rfl | rfl
  · exact ⟨_, .prim ea eb rfl, _, rfl⟩
  · exact ⟨_, .prim ea eb rfl, _, rfl⟩
  · exact ⟨_, .prim ea eb rfl, _, rfl⟩

theorem den_ofBool (ρ : Env) (η : TEnv) (b : Bool) : den boolTy ρ η (.ofBool b) := by
  cases b <;> simp [boolTy, den, Val.ofBool]

theorem Has.prim_cmp {Γ : Ctx} {p : Prim} {a b : Tm} (hp : p = .lt ∨ p = .le)
    (ha : Has Γ a .int) (hb : Has Γ b .int) : Has Γ (.prim p a b) boolTy := fun ρ η hρ => by
  obtain ⟨_, ea, m, rfl⟩ := ha ρ η hρ
  obtain ⟨_, eb, n, rfl⟩ := hb ρ η hρ
  rcases hp with rfl | rfl
  · exact ⟨_, .prim ea eb rfl, den_ofBool ρ η _⟩
  · exact ⟨_, .prim ea eb rfl, den_ofBool ρ η _⟩

theorem Has.prim_eqv {Γ : Ctx} {a b : Tm} (ha : Has Γ a dataTy) (hb : Has Γ b dataTy) :
    Has Γ (.prim .eqv a b) boolTy := fun ρ η hρ => by
  obtain ⟨A, ea, hA⟩ := ha ρ η hρ
  obtain ⟨B, eb, hB⟩ := hb ρ η hρ
  rw [den_dataTy] at hA hB
  exact ⟨_, .prim (w := .ofBool (A == B)) ea eb (by simp [primOp, hA, hB]), den_ofBool ρ η _⟩


/-- A type of an atomic term. -/
def atomType (Γ : Ctx) : Tm → Option Ty
  | .var i => Γ.lookup i
  | .atom a => some (.atom a)
  | .int _ => some .int
  | .clo _ => some (.arr .empty .any)
  | .pair a b => do pure (.prod (← atomType Γ a) (← atomType Γ b))
  | _ => none

theorem atomType_sound {Γ : Ctx} : ∀ {e : Tm} {T : Ty}, atomType Γ e = some T → Has Γ e T := by
  intro e
  induction e with
  | var i => intro T h; exact Has.var h
  | atom a => intro T h; cases h; exact Has.atom Γ a
  | int n => intro T h; cases h; exact Has.int Γ n
  | clo b =>
    intro T h; cases h
    exact fun ρ _ _ => ⟨.clo b, .clo b, b, rfl, fun _ hu => hu.elim⟩
  | pair a b iha ihb =>
    intro T h
    simp only [atomType, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, ha, B, hb, rfl⟩ := h
    exact Has.pair (iha ha) (ihb hb)
  | _ => intro T h; simp [atomType] at h

/-- A type of a term, synthesized from the context: enough to know that it terminates. -/
def synth (Γ : Ctx) : Tm → Option Ty
  | .var i => Γ.lookup i
  | .atom a => some (.atom a)
  | .int _ => some .int
  | .clo _ => some (.arr .empty .any)
  | .fix _ => some (.arr .empty .any)
  | .pair a b => do pure (.prod (← synth Γ a) (← synth Γ b))
  | .fst a => do
    let T ← synth Γ a
    match T with
    | .prod A _ => pure A
    | T => if subC Γ T (.prod .any .any) then pure .any else none
  | .snd a => do
    let T ← synth Γ a
    match T with
    | .prod _ B => pure B
    | T => if subC Γ T (.prod .any .any) then pure .any else none
  | .prim p a b => do
    let A ← synth Γ a
    let B ← synth Γ b
    match p with
    | .add | .sub | .mul => if subC Γ A .int && subC Γ B .int then pure .int else none
    | .lt | .le => if subC Γ A .int && subC Γ B .int then pure boolTy else none
    | .eqv => if subC Γ A dataTy && subC Γ B dataTy then pure boolTy else none
  | .app f a => do
    let F ← synth Γ f
    let A' ← synth Γ a
    match F with
    | .arr A B => if subC Γ A' A && B.fo 0 then pure (B.inst a) else none
    | _ => none
  | _ => none

theorem synth_sound {Γ : Ctx} : ∀ {t : Tm} {T : Ty}, synth Γ t = some T → Has Γ t T := by
  intro t
  induction t with
  | var i => intro T h; exact Has.var h
  | atom a => intro T h; cases h; exact Has.atom Γ a
  | int n => intro T h; cases h; exact Has.int Γ n
  | clo b => intro T h; cases h; exact fun ρ _ _ => ⟨.clo b, .clo b, b, rfl, fun _ hu => hu.elim⟩
  | fix b =>
    intro T h; cases h
    exact fun ρ _ _ => ⟨_, .fix _, _, rfl, fun _ hu => hu.elim⟩
  | pair a b iha ihb =>
    intro T h
    simp only [synth, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨A, ha, B, hb, rfl⟩ := h
    exact Has.pair (iha ha) (ihb hb)
  | fst a ih | snd a ih =>
    intro T h
    simp only [synth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨U, hU, h⟩ := h
    have hu := ih hU
    revert hu
    split at h <;> intro hu
    · cases h
      first | exact Has.fst hu | exact Has.snd hu
    · split at h
      · cases h; rename_i hs
        first
          | exact Has.fst (B := .any) (hu.sub (subC_sound hs))
          | exact Has.snd (A := .any) (hu.sub (subC_sound hs))
      · cases h
  | prim p a b iha ihb =>
    intro T h
    simp only [synth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨A, ha, B, hb, h⟩ := h
    have ha' := iha ha
    have hb' := ihb hb
    cases p <;> simp only at h <;> split at h <;> (try cases h) <;> rename_i hc <;>
      simp only [Bool.and_eq_true] at hc
    · exact Has.prim_arith (.inl rfl) (ha'.sub (subC_sound hc.1)) (hb'.sub (subC_sound hc.2))
    · exact Has.prim_arith (.inr (.inl rfl)) (ha'.sub (subC_sound hc.1)) (hb'.sub (subC_sound hc.2))
    · exact Has.prim_arith (.inr (.inr rfl)) (ha'.sub (subC_sound hc.1)) (hb'.sub (subC_sound hc.2))
    · exact Has.prim_cmp (.inl rfl) (ha'.sub (subC_sound hc.1)) (hb'.sub (subC_sound hc.2))
    · exact Has.prim_cmp (.inr rfl) (ha'.sub (subC_sound hc.1)) (hb'.sub (subC_sound hc.2))
    · exact Has.prim_eqv (ha'.sub (subC_sound hc.1)) (hb'.sub (subC_sound hc.2))
  | app f a ihf iha =>
    intro T h
    simp only [synth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨F, hf, A', ha, h⟩ := h
    have hf' := ihf hf
    revert hf'
    split at h <;> intro hf'
    · split at h
      · cases h; rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact Has.app hf' ((iha ha).sub (subC_sound hc.1))
      · cases h
    · cases h
  | _ => intro T h; simp [synth] at h

/-- An atom the hypotheses equate a term to. -/
def hypAtom (Γ : Ctx) (e : Tm) : Option String :=
  (hyps Γ).findSome? fun P =>
    match P with
    | .eq e' (.atom c) => if e' == e then some c else none
    | _ => none

theorem hypAtom_sound {Γ : Ctx} {e : Tm} {c : String} (h : hypAtom Γ e = some c) {ρ : Env} {η : TEnv}
    (hρ : Good Γ ρ η) : Eval (e.close ρ) (.atom c) := by
  simp only [hypAtom, List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, P, l₂, hm, h, _⟩ := h
  have hP : P ∈ hyps Γ := by rw [hm]; simp
  revert hP
  split at h <;> intro hP
  · split at h
    · cases h; rename_i he; simp only [beq_iff_eq] at he; subst he
      obtain ⟨v, w, e₁, e₂, hvw⟩ := den_bigAnd.mp (hρ.hyps (.atom "")) _ hP
      simp only [Tm.close, Tm.subst] at e₂
      cases e₂; rw [← Ext.atom hvw.symm]; exact e₁
    · cases h
  · cases h

def head (Γ : Ctx) : Tm → Option Tm
  | .fix b => if b.closedN 2 then some (.clo b) else none
  | .app (.clo b) a =>
    if b.closedN 2 && (a.atomic || (b.fo 1 && (synth Γ a).isSome)) then some (b.subst (.clo b ⊳ a ⊳ .var)) else none
  | .app (.fix c) a =>
    if c.fo 0 && (a.atomic || (c.fo 1 && (synth Γ a).isSome)) then some (c.subst (.fix c ⊳ a ⊳ .var)) else none
  | .fst (.pair a b) => if b.atomic || (synth Γ b).isSome then some a else none
  | .snd (.pair a b) => if a.atomic || (synth Γ a).isSome then some b else none
  | .prim p a b =>
    match a.toVal?, b.toVal? with
    | some A, some B => (primOp p A B).map Val.tm
    | _, _ => none
  | .case e t e₁ e₂ =>
    match hypAtom Γ e with
    | some c => if t.check (.atom c) then some e₁ else some e₂
    | none =>
      match synth Γ e with
      | some T => if subC Γ T t.ty then some e₁ else if subC Γ T (.not t.ty) then some e₂ else none
      | none => none
  | _ => none

theorem subst_closedN {b : Tm} {n : Nat} (h : b.closedN n) {σ τ : Nat → Tm} (he : ∀ i, i < n → σ i = τ i) :
    b.subst σ = b.subst τ :=
  Tm.subst_congr b fun i hi => he i (Tm.occ_of_closedN h hi)

theorem head_sound {Γ : Ctx} : ∀ {t t' : Tm}, head Γ t = some t' → Conv Γ t t' := by
  intro t t' h ρ η hρ
  match t, h with
  | .fix b, h =>
    simp only [head] at h
    split at h
    · cases h
      rename_i hb
      have : b.subst (ups (ups fun i => (ρ i).tm)) = b := by
        rw [subst_closedN hb (τ := Tm.var) (fun i hi => by
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl), Tm.subst_var]
      intro w
      simp only [Tm.close, Tm.subst, this]
      exact ⟨fun e => by cases e; exact .clo b, fun e => by cases e; exact .fix b⟩
    · cases h
  | .app (.clo b) a, h =>
    simp only [head] at h
    split at h
    · cases h
      rename_i hb
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hb
      obtain ⟨hcl, hb1⟩ := hb
      have harg : ∃ u, Eval (a.close ρ) u ∧ (a.close ρ = u.tm ∨ b.fo 1 = true) := by
        rcases hb1 with ha | ⟨hf1, hs⟩
        · obtain ⟨u, hu⟩ := Tm.atomic_close ha ρ; exact ⟨u, hu ▸ Eval.tm u, .inl hu⟩
        · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨u, eu, _⟩ := synth_sound hT ρ η hρ
          exact ⟨u, eu, .inr hf1⟩
      obtain ⟨u, eu, hu⟩ := harg
      have e : Equiv ((b.subst (.clo b ⊳ a ⊳ .var)).close ρ) (b.inst2 (.clo b) u) := by
        rw [Tm.close_subst, Tm.inst2]
        apply Tm.subst_equiv
        intro i hi
        match i with
        | 0 => left; rfl
        | 1 =>
          rcases hu with hu | hf1
          · left; exact hu
          · right; exact ⟨hf1, Equiv.of_eval eu⟩
        | i + 2 => exact absurd (Tm.occ_of_closedN hcl hi) (by omega)
      intro w
      refine Iff.trans ?_ (e w).symm
      simp only [Tm.close, Tm.subst]
      constructor
      · intro ev
        cases ev with
        | app e₁ e₂ e₃ => cases e₁; cases eu.det e₂; exact e₃
      · intro ev
        exact .app (.clo b) eu ev
    · cases h
  | .app (.fix c) a, h =>
    simp only [head] at h
    split at h
    · cases h
      rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      obtain ⟨hc0, hc1⟩ := hc
      have harg : ∃ u, Eval (a.close ρ) u ∧ (a.close ρ = u.tm ∨ c.fo 1 = true) := by
        rcases hc1 with ha | ⟨hf1, hs⟩
        · obtain ⟨u, hu⟩ := Tm.atomic_close ha ρ; exact ⟨u, hu ▸ Eval.tm u, .inl hu⟩
        · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨u, eu, _⟩ := synth_sound hT ρ η hρ
          exact ⟨u, eu, .inr hf1⟩
      obtain ⟨u, eu, hu⟩ := harg
      generalize hc' : c.subst (ups (ups fun i => (ρ i).tm)) = c'
      have e : Equiv ((c.subst (.fix c ⊳ a ⊳ .var)).close ρ) (c'.inst2 (.clo c') u) := by
        rw [← hc', close_fix_inst2, Tm.close_subst, Tm.close]
        apply Tm.subst_equiv
        intro i _
        match i with
        | 0 =>
          right
          refine ⟨hc0, fun w => ?_⟩
          simp only [scons_zero, Tm.close, Tm.subst, Val.tm]
          exact ⟨fun ev => by cases ev; exact .clo _, fun ev => by cases ev; exact .fix _⟩
        | 1 =>
          rcases hu with hu | hf1
          · left; exact hu
          · right; exact ⟨hf1, Equiv.of_eval eu⟩
        | i + 2 => left; rfl
      intro w
      refine Iff.trans ?_ (e w).symm
      simp only [Tm.close, Tm.subst]
      rw [hc']
      constructor
      · intro ev
        cases ev with
        | app e₁ e₂ e₃ => cases e₁; cases eu.det e₂; exact e₃
      · intro ev
        exact .app (.fix _) eu ev
    · cases h
  | .fst (.pair a b), h =>
    simp only [head] at h
    split at h
    · cases h
      rename_i hb
      have : ∃ u, Eval (b.close ρ) u := by
        simp only [Bool.or_eq_true] at hb
        rcases hb with hb | hb
        · obtain ⟨u, hu⟩ := Tm.atomic_close hb ρ; exact ⟨u, hu ▸ Eval.tm u⟩
        · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hb
          obtain ⟨u, eu, _⟩ := synth_sound hT ρ η hρ
          exact ⟨u, eu⟩
      obtain ⟨u, eu⟩ := this
      intro w
      simp only [Tm.close, Tm.subst] at eu ⊢
      constructor
      · intro ev; cases ev with | fst e => cases e with | pair e₁ _ => exact e₁
      · intro ev; exact .fst (.pair ev eu)
    · cases h
  | .snd (.pair a b), h =>
    simp only [head] at h
    split at h
    · cases h
      rename_i ha
      have : ∃ u, Eval (a.close ρ) u := by
        simp only [Bool.or_eq_true] at ha
        rcases ha with ha | ha
        · obtain ⟨u, hu⟩ := Tm.atomic_close ha ρ; exact ⟨u, hu ▸ Eval.tm u⟩
        · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ha
          obtain ⟨u, eu, _⟩ := synth_sound hT ρ η hρ
          exact ⟨u, eu⟩
      obtain ⟨u, eu⟩ := this
      intro w
      simp only [Tm.close, Tm.subst] at eu ⊢
      constructor
      · intro ev; cases ev with | snd e => cases e with | pair _ e₂ => exact e₂
      · intro ev; exact .snd (.pair eu ev)
    · cases h
  | .case e t e₁ e₂, h =>
    -- A scrutinee that evaluates to `v` takes the branch of its test.
    have decided : ∀ v, Eval (e.close ρ) v → ∀ e', ((t.check v = true ∧ e' = e₁) ∨ (t.check v = false ∧ e' = e₂)) →
        Equiv ((Tm.case e t e₁ e₂).close ρ) (e'.close ρ) := by
      intro v ev e' he' w
      rcases he' with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
      · constructor
        · intro ev'
          cases ev' with
          | caseT a _ c => exact c
          | caseF a b _ => cases ev.det a; simp [hc] at b
        · intro ev'; exact .caseT ev hc ev'
      · constructor
        · intro ev'
          cases ev' with
          | caseT a b _ => cases ev.det a; simp [hc] at b
          | caseF a _ c => exact c
        · intro ev'; exact .caseF ev hc ev'
    simp only [head] at h
    split at h
    · rename_i c hc
      have ev := hypAtom_sound hc hρ
      split at h
      · cases h; exact decided _ ev _ (.inl ⟨by assumption, rfl⟩)
      · cases h; exact decided _ ev _ (.inr ⟨by simpa using (by assumption : ¬ t.check (.atom c) = true), rfl⟩)
    · split at h
      · rename_i T hT
        obtain ⟨v, ev, hv⟩ := synth_sound hT ρ η hρ
        split at h
        · cases h
          rename_i hs
          exact decided v ev _ (.inl ⟨(Test.den_ty t ρ η v).mp (subC_sound hs ρ η hρ v hv), rfl⟩)
        · split at h
          · cases h
            rename_i hs
            have hc : t.check v = false := by
              have := subC_sound hs ρ η hρ v hv
              simp only [den, Test.den_ty] at this
              simpa using this
            exact decided v ev _ (.inr ⟨hc, rfl⟩)
          · cases h
      · cases h
  | .prim p a b, h =>
    simp only [head] at h
    split at h
    · rename_i A B hA hB
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x
      have ea := Tm.toVal?_close hA ρ
      have eb := Tm.toVal?_close hB ρ
      simp only [Tm.close, Tm.subst] at ea eb ⊢
      rw [ea, eb, Val.tm_subst, Eval.tm_iff]
      constructor
      · intro ev
        cases ev with
        | prim e₁ e₂ e₃ => cases Eval.tm_iff.mp e₁; cases Eval.tm_iff.mp e₂; rw [hw] at e₃; cases e₃; rfl
      · rintro rfl; exact .prim (Eval.tm A) (Eval.tm B) hw
    · cases h
  | .var _, h | .atom _, h | .int _, h | .clo _, h | .pair _ _, h | .code _ _ _, h => simp [head] at h
  | .app (.var _) _, h | .app (.atom _) _, h | .app (.int _) _, h | .app (.pair _ _) _, h
  | .app (.fst _) _, h | .app (.snd _) _, h | .app (.app _ _) _, h | .app (.case _ _ _ _) _, h
  | .app (.code _ _ _) _, h | .app (.prim _ _ _) _, h =>
    simp [head] at h
  | .fst (.var _), h | .fst (.atom _), h | .fst (.int _), h | .fst (.clo _), h | .fst (.fst _), h
  | .fst (.snd _), h | .fst (.fix _), h | .fst (.app _ _), h | .fst (.case _ _ _ _), h
  | .fst (.code _ _ _), h | .fst (.prim _ _ _), h =>
    simp [head] at h
  | .snd (.var _), h | .snd (.atom _), h | .snd (.int _), h | .snd (.clo _), h | .snd (.fst _), h
  | .snd (.snd _), h | .snd (.fix _), h | .snd (.app _ _), h | .snd (.case _ _ _ _), h
  | .snd (.code _ _ _), h | .snd (.prim _ _ _), h =>
    simp [head] at h

/-! ## Normalization -/

def norm : Nat → Ctx → Tm → Tm
  | 0, _, t => t
  | f + 1, Γ, t =>
    let t₁ := match t with
      | .pair a b => .pair (norm f Γ a) (norm f Γ b)
      | .fst a => .fst (norm f Γ a)
      | .snd a => .snd (norm f Γ a)
      | .app g a => .app (norm f Γ g) (norm f Γ a)
      | .case e τ e₁ e₂ => .case (norm f Γ e) τ e₁ e₂
      | .code g a b => .code g (norm f Γ a) (norm f Γ b)
      | .prim p a b => .prim p (norm f Γ a) (norm f Γ b)
      | t => t
    match head Γ t₁ with
    | some t₂ => norm f Γ t₂
    | none =>
      match t₁ with
      | .case (.var i) τ e₁ e₂ =>
        .case (.var i) τ (norm f (Γ.refine i τ.ty) e₁) (norm f (Γ.refine i (.not τ.ty)) e₂)
      | t₁ => t₁

theorem norm_sound : ∀ (f : Nat) (Γ : Ctx) (t : Tm), Conv Γ t (norm f Γ t) := by
  intro f
  induction f with
  | zero => intro Γ t; exact Conv.refl Γ t
  | succ f ih =>
    intro Γ t
    have h₁ : Conv Γ t (match t with
        | .pair a b => .pair (norm f Γ a) (norm f Γ b)
        | .fst a => .fst (norm f Γ a)
        | .snd a => .snd (norm f Γ a)
        | .app g a => .app (norm f Γ g) (norm f Γ a)
        | .case e τ e₁ e₂ => .case (norm f Γ e) τ e₁ e₂
        | .code g a b => .code g (norm f Γ a) (norm f Γ b)
        | .prim p a b => .prim p (norm f Γ a) (norm f Γ b)
        | t => t) := by
      split
      · exact Conv.pair (ih Γ _) (ih Γ _)
      · exact Conv.fst (ih Γ _)
      · exact Conv.snd (ih Γ _)
      · exact Conv.app (ih Γ _) (ih Γ _)
      · exact Conv.case (ih Γ _)
      · exact Conv.code (ih Γ _) (ih Γ _)
      · exact Conv.prim (ih Γ _) (ih Γ _)
      · exact Conv.refl Γ _
    simp only [norm]
    split
    · rename_i t₂ hh
      exact h₁.trans ((head_sound hh).trans (ih Γ t₂))
    · split
      · rename_i i τ e₁ e₂ _ heq
        rw [heq] at h₁
        exact h₁.trans (Conv.branches (ih _ _) (ih _ _))
      · exact h₁

/-- The fuel of normalization. -/
def normFuel : Nat := 256

/-- Convertibility, decided by comparing normal forms. -/
def convAlg (Γ : Ctx) (a b : Tm) : Bool := norm normFuel Γ a == norm normFuel Γ b

theorem convAlg_sound {Γ : Ctx} {a b : Tm} (h : convAlg Γ a b = true) : Conv Γ a b := by
  simp only [convAlg, beq_iff_eq] at h
  exact (norm_sound _ Γ a).trans (h ▸ (norm_sound _ Γ b).symm)

end SetTT
