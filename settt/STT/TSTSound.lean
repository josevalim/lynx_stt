import STT.TST

/-!
# Simple type theory is derivable in the core

`Pf.translate`: every theorem of simple type theory with infinity translates to a derivable
inclusion of the core. The structural rules of natural deduction become the derived rules of
`ProvLib`, and each axiom has a derivation from the rules of the core: extensionality from set
extensionality, comprehension from comprehension, infinity from pairs of data.
-/

namespace STT.TST
open Prov

variable {Γ : Ctx}

/-! ## Helpers -/

theorem anyLe (A : Ty) : Prov Γ A .any := byTaut0 fun v _ => (Ty.pv_any v).2 trivial

theorem neSing (x : Nat) : Prov Γ .any (Ty.sing x).ne := bigIntro (B := .any) x (refl _)

theorem ofAny {A B : Ty} (h : Prov Γ .any B) : Prov Γ A B := trans (anyLe A) h

/-- The variable of a proposition-typed context entry holds it. -/
theorem hyp0 {X : Ty} (hX : X.isProp = true) : Prov (X :: Γ) .any X.shift := by
  refine propOf (x := 0) ?_ (Prov.lookup 0)
  rw [Ty.shift, Ty.isProp_rename]; exact hX

@[simp] theorem pv_imp (v : Ty → Prop) (a b : Fm) :
    (Fm.imp a b).tr.pv v ↔ (a.tr.pv v → b.tr.pv v) := by
  simp only [Fm.tr, Ty.pv_or, Ty.pv_not]
  exact ⟨fun h ha => h.resolve_left (Classical.not_not.2 ha), fun h =>
    (Classical.em (a.tr.pv v)).elim (fun ha => .inr (h ha)) .inl⟩

@[simp] theorem pv_bot (v : Ty → Prop) : Fm.bot.tr.pv v ↔ False := Iff.rfl

@[simp] theorem pv_neg (v : Ty → Prop) (a : Fm) : (Fm.neg a).tr.pv v ↔ ¬a.tr.pv v := by
  simp [Fm.neg]

@[simp] theorem pv_fand (v : Ty → Prop) (a b : Fm) : (Fm.and a b).tr.pv v ↔ a.tr.pv v ∧ b.tr.pv v := by
  simp only [Fm.and, pv_neg, pv_imp, Classical.not_imp, Classical.not_not]

@[simp] theorem pv_iff (v : Ty → Prop) (a b : Fm) :
    (Fm.iff a b).tr.pv v ↔ (a.tr.pv v ↔ b.tr.pv v) := by
  simp only [Fm.iff, pv_fand, pv_imp]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.1, h.2⟩⟩

theorem impTr {a b : Fm} (h : Prov (a.tr :: Γ) .any b.tr.shift) : Prov Γ .any (Fm.imp a b).tr :=
  byTaut1 (underHyp h) fun v f _ => (pv_imp v a b).2 f

theorem impTrE {a b : Fm} (h : Prov Γ .any (Fm.imp a b).tr) : Prov Γ a.tr b.tr :=
  byTaut1 h fun v f ha => (pv_imp v a b).1 (f ((Ty.pv_any v).2 trivial)) ha

theorem iffTr {a b : Fm} (h₁ : Prov Γ a.tr b.tr) (h₂ : Prov Γ b.tr a.tr) :
    Prov Γ .any (Fm.iff a b).tr :=
  byTaut2 h₁ h₂ fun v f₁ f₂ _ => (pv_iff v a b).2 ⟨f₁, f₂⟩

theorem iffTrE₁ {a b : Fm} (h : Prov Γ .any (Fm.iff a b).tr) : Prov Γ a.tr b.tr :=
  byTaut1 h fun v f ha => ((pv_iff v a b).1 (f ((Ty.pv_any v).2 trivial))).1 ha

theorem iffTrE₂ {a b : Fm} (h : Prov Γ .any (Fm.iff a b).tr) : Prov Γ b.tr a.tr :=
  byTaut1 h fun v f hb => ((pv_iff v a b).1 (f ((Ty.pv_any v).2 trivial))).2 hb

/-- `∃` from a witness type. -/
theorem exTr {n : Nat} {φ : Fm} (h : Prov Γ .any (.big (lvl n) φ.tr)) : Prov Γ .any (Fm.ex n φ).tr := by
  have hm : Prov Γ (.big (lvl n) φ.tr) (.big (lvl n) (Ty.not (Fm.neg φ).tr)) :=
    bigMono (refl _) (byTaut0 fun v h => by simp [h])
  exact byTaut1 (trans h hm) fun v f _ => by
    have := f ((Ty.pv_any v).2 trivial)
    simp only [Fm.ex, pv_neg]
    simp only [Fm.tr, Ty.all, Ty.pv_not, Classical.not_not]
    exact this

theorem lvl_univ (n : Nat) : Prov Γ (lvl (n + 1)) (.univ n) :=
  bigElim (trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0))

theorem lvl_rank : ∀ n : Nat, Prov Γ (lvl n) (Ty.rank n)
  | 0 => refl _
  | n + 1 => trans (lvl_univ n) (univRank n)

theorem le_isProp (A B : Ty) : (A.le B).isProp = true := rfl

/-- The members of an object of level `n + 1` have level `n`. -/
theorem el_lvl {x n : Nat} (h : Prov Γ (.sing x) (lvl (n + 1))) : Prov Γ (.el x) (lvl n) := by
  have := unpack (A := .univ n) (P := Ty.le (.el 0) (lvl n)) (le_isProp _ _) h
  simp only [Ty.inst, Ty.le, Ty.ne, Ty.diff, Ty.and, Ty.rename, lvl_rename] at this
  exact leE this

/-- An object of level `n + 1`: a set of level `n` whose members have level `n`. -/
theorem mk_lvl {x n : Nat} (hu : Prov Γ (.sing x) (.univ n)) (he : Prov Γ (.el x) (lvl n)) :
    Prov Γ (.sing x) (lvl (n + 1)) := by
  have hi := bigIntro (B := .and (.sing 0) (Ty.le (.el 0) (lvl n))) x hu
  have e : (Ty.and (.sing 0) (Ty.le (.el 0) (lvl n))).inst x = .and (.sing x) (Ty.le (.el x) (lvl n)) := by
    simp only [Ty.inst, Ty.le, Ty.ne, Ty.diff, Ty.and, Ty.rename, lvl_rename]; rfl
  rw [e] at hi
  exact trans (byTaut1 (leI he) fun v f hx => (Ty.pv_and v _ _).2 ⟨hx, f ((Ty.pv_any v).2 trivial)⟩) hi

/-! ## Infinity -/

/-- A pair with an atom on the left and a singleton on the right is a singleton. -/
theorem pairAtomSing {p x : Nat} (a : String) (h : Prov Γ (.sing p) (.prod (.atom a) (.sing x))) :
    Prov Γ (.prod (.atom a) (.sing x)) (.sing p) := by
  refine trans (prodEtaL _ _) (bigElim ?_)
  -- In the context `[c : a]`, the pair is `(c, x)`.
  have hc : Prov (Ty.atom a :: Γ) (.atom a) (.sing 0) := constSing a (Prov.lookup 0)
  have hp : Prov (Ty.atom a :: Γ) (.sing (p + 1)) (.prod (.sing 0) (.sing (x + 1))) :=
    trans (weaken (Ty.atom a) h) (prod hc (refl _))
  exact pairSing hp

/-- A component of an inhabited product is inhabited. -/
theorem prodNeR {p : Nat} {A B : Ty} (h : Prov Γ (.sing p) (.prod A B)) : Prov Γ .any B.ne := by
  have h₁ : Prov Γ (.sing p) B.ne := trans h (trans (prodEtaR A B) (bigNe _ _))
  exact trans (neSing p) (trans (neMono h₁) (neProp rfl))

/-- A variable meeting an empty type is absurd. -/
theorem memEmpty {x : Nat} {A B : Ty} (hx : Prov Γ (.sing x) B) (hAB : Prov Γ (.and B A) .empty) :
    Prov Γ (Ty.mem x A) .empty := by
  refine bigElim (absurd (x := 0) _ _ ?_)
  exact byTaut3 (Prov.lookup (Γ := Ty.and (.sing x) A :: Γ) 0) (weaken _ hx) (weaken _ hAB) fun v f₁ f₂ f₃ h0 => by
    have : (Ty.and (.sing (x + 1)) A.shift).pv v := f₁ h0
    rw [Ty.pv_and] at this
    exact f₃ (show (Ty.and B.shift A.shift).pv v from (Ty.pv_and v _ _).2 ⟨f₂ this.1, this.2⟩)

theorem pair_lvl0 {x : Nat} (h : Prov Γ (.sing x) (lvl 0)) :
    Prov Γ (.prod (.atom "s") (.sing x)) (lvl 0) :=
  trans (prod (refl _) h) (alg (by decide))

theorem sucTotal_ok : Prov Γ .any sucTotal.tr := by
  refine allI (exTr (φ := .suc 1 0) ?_)
  have hp : Prov (lvl 0 :: Γ) .any (Ty.prod (.atom "s") (.sing 0)).ne := prodNe (atomNe _) (neSing 0)
  refine trans hp (bigMono (pair_lvl0 (Prov.lookup 0)) (memI (Prov.lookup 0)))

/-- Normal forms for comparing types: push renamings to the leaves and unfold the derived
types and the translation. -/
macro "norm" : tactic => `(tactic| simp only [Ty.shift, Ty.inst, Ty.rename, Ty.up, Ty.instVar,
  lvl_rename, Fm.tr, Fm.rename, Fm.shift, Fm.inst, Fm.iff, Fm.and, Fm.neg, Fm.ex, Ty.and, Ty.all,
  Ty.mem, Ty.ne, Ty.le, Ty.diff, Ty.any, eqP, STT.lookup, ctxOf, Nat.succ_eq_add_one, Nat.reduceAdd]
  at *)

theorem sucFun_ok : Prov Γ .any sucFun.tr := by
  refine allI (allI (allI (impTr ?_)))
  rw [Ty.shift, ← tr_rename]
  refine impTr ?_
  rw [Ty.shift, ← tr_rename]
  -- Context: [y' ∈ (s, x), y ∈ (s, x), y', y, x], so y' = 2, y = 3, x = 4.
  have h₂ : Prov ((Fm.suc 3 1).tr :: (Fm.suc 2 1).tr :: lvl 0 :: lvl 0 :: lvl 0 :: Γ)
      (.sing 2) (.prod (.atom "s") (.sing 4)) := memE (by have := Prov.hyp (Γ := (Fm.suc 3 1).tr :: (Fm.suc 2 1).tr :: lvl 0 :: lvl 0 :: lvl 0 :: Γ) 0 rfl; norm; exact this)
  have h₃ : Prov ((Fm.suc 3 1).tr :: (Fm.suc 2 1).tr :: lvl 0 :: lvl 0 :: lvl 0 :: Γ)
      (.sing 3) (.prod (.atom "s") (.sing 4)) := memE (by have := Prov.hyp (Γ := (Fm.suc 3 1).tr :: (Fm.suc 2 1).tr :: lvl 0 :: lvl 0 :: lvl 0 :: Γ) 1 rfl; norm; exact this)
  have := memI (trans h₃ (pairAtomSing "s" h₂))
  norm; exact this

theorem sucInj_ok : Prov Γ .any sucInj.tr := by
  refine allI (allI (allI (impTr ?_)))
  rw [Ty.shift, ← tr_rename]
  refine impTr ?_
  rw [Ty.shift, ← tr_rename]
  -- Context: [y ∈ (s, x'), y ∈ (s, x), y, x', x], so y = 2, x' = 3, x = 4.
  let Γ₅ := (Fm.suc 2 1).tr :: (Fm.suc 2 0).tr :: lvl 0 :: lvl 0 :: lvl 0 :: Γ
  have h₃ : Prov Γ₅ (.sing 2) (.prod (.atom "s") (.sing 3)) :=
    memE (by have := Prov.hyp (Γ := Γ₅) 0 rfl; norm; exact this)
  have h₄ : Prov Γ₅ (.sing 2) (.prod (.atom "s") (.sing 4)) :=
    memE (by have := Prov.hyp (Γ := Γ₅) 1 rfl; norm; exact this)
  have hi : Prov Γ₅ (.sing 2) (.prod (.and (.atom "s") (.atom "s")) (.and (.sing 4) (.sing 3))) :=
    trans (byTaut2 h₄ h₃ fun v f₁ f₂ h => (Ty.pv_and v _ _).2 ⟨f₁ h, f₂ h⟩) (prodInter _ _ _ _)
  have := prodNeR hi
  norm; exact this

theorem zero_ok : Prov Γ .any zeroAx.tr := by
  refine exTr (φ := .all 0 (.neg (.suc 0 1))) (trans (atomNe "z") (bigMono (alg (by decide)) ?_))
  refine allI ?_
  have hz : Prov (lvl 0 :: Ty.atom "z" :: Γ) (.sing 1) (.atom "z") := Prov.lookup 1
  have := memEmpty (A := .prod (.atom "s") (.sing 0)) hz (alg (by decide))
  exact byTaut1 this fun v f _ => by
    simp only [pv_neg]; exact fun h => f h

/-- The context of the extensionality proof: `[hyp, y, x]`. -/
private abbrev extCtx (Γ : Ctx) (n : Nat) : Ctx :=
  (Fm.all n (.iff (.mem 0 2) (.mem 0 1))).tr :: lvl (n + 1) :: lvl (n + 1) :: Γ

/-- One inclusion of extensionality: in the context `[hyp, y, x]`, the members of variable `a`
are members of variable `b`, where the hypothesis has `mem 0 3` for `x` and `mem 0 2` for `y`. -/
private theorem extSub (n : Nat) (a b : Nat) (ha : a = 2 ∨ a = 1) (hb : b = 3 - a)
    (hX : Prov (extCtx Γ n) .any (Fm.all n (.iff (.mem 0 3) (.mem 0 2))).tr)
    (hl : Prov (extCtx Γ n) (.sing a) (lvl (n + 1))) : Prov (extCtx Γ n) (.el a) (.el b) := by
  refine trans (selfBig _) (bigElim ?_)
  have hz : Prov (Ty.el a :: extCtx Γ n) (.sing 0) (.el (a + 1)) := Prov.lookup 0
  have hl' : Prov (Ty.el a :: extCtx Γ n) (.sing (a + 1)) (lvl (n + 1)) := by
    have := weaken (Ty.el a) hl; norm; exact this
  have hzl : Prov (Ty.el a :: extCtx Γ n) (.sing 0) (lvl n) := trans hz (el_lvl hl')
  have hX' : Prov (Ty.el a :: extCtx Γ n) .any ((lvl n).shift.all (Fm.iff (.mem 0 4) (.mem 0 3)).tr) := by
    have := weaken (Ty.el a) hX; norm; exact this
  have hzl' : Prov (Ty.el a :: extCtx Γ n) (.sing 0) (lvl n).shift := by rw [Ty.shift, lvl_rename]; exact hzl
  have h₁ := allE hX' hzl'
  have h₂ : Prov (Ty.el a :: extCtx Γ n) .any (Fm.iff (.mem 0 3) (.mem 0 2)).tr := by norm; exact h₁
  rcases ha with rfl | rfl <;> subst hb
  · have := memE (trans (memI hz) (iffTrE₁ h₂)); norm; exact this
  · have := memE (trans (memI hz) (iffTrE₂ h₂)); norm; exact this

theorem ext_ok (n : Nat) : Prov Γ .any (extAx n).tr := by
  refine allI (allI (impTr ?_))
  rw [Ty.shift, ← tr_rename]
  have hX : Prov (extCtx Γ n) .any (Fm.all n (.iff (.mem 0 3) (.mem 0 2))).tr := by
    have := Prov.hyp (Γ := extCtx Γ n) 0
      (by simp only [STT.lookup, Ty.shift, Ty.isProp_rename]; exact tr_isProp _)
    norm; exact this
  have hx : Prov (extCtx Γ n) (.sing 2) (lvl (n + 1)) := by
    have := Prov.lookup (Γ := extCtx Γ n) 2; norm; exact this
  have hy : Prov (extCtx Γ n) (.sing 1) (lvl (n + 1)) := by
    have := Prov.lookup (Γ := extCtx Γ n) 1; norm; exact this
  have := memI (setExt (trans hx (lvl_univ n)) (trans hy (lvl_univ n))
    (extSub n 2 1 (.inl rfl) rfl hX hx) (extSub n 1 2 (.inr rfl) rfl hX hy))
  norm; exact this

/-! ## Comprehension -/

theorem Fm.rename_rename (φ : Fm) : ∀ r s : Nat → Nat, (φ.rename s).rename r = φ.rename (r ∘ s) := by
  induction φ with
  | mem | eq | suc | bot => intros; rfl
  | imp φ ψ ihφ ihψ => intro r s; simp only [Fm.rename, ihφ, ihψ]
  | all n φ ih => intro r s; simp only [Fm.rename, ih, Ty.up_comp]

/-- The refinement `{z ∈ lvl n | φ z}`, moved under `k` binders. -/
def Tk (φ : Fm) (n k : Nat) : Ty := .big (lvl n) (.and (.sing 0) (φ.tr.rename (Ty.up (· + k))))

theorem Tk_shift (φ : Fm) (n k : Nat) : (Tk φ n k).shift = Tk φ n (k + 1) := by
  simp only [Tk, Ty.shift, Ty.rename, Ty.and, lvl_rename, Ty.rename_rename, Ty.up_comp]
  rfl

theorem Tk_lvl (φ : Fm) (n k : Nat) : Prov Γ (Tk φ n k) (lvl n) :=
  bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1)
    (by have := Prov.lookup (Γ := lvl n :: Γ) 0; simp only [STT.lookup] at this; exact this))

theorem andE₁ {C A B : Ty} (h : Prov Γ C (.and A B)) : Prov Γ C A :=
  Prov.trans h (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1)

theorem andE₂ {C A B : Ty} (h : Prov Γ C (.and A B)) : Prov Γ C B :=
  Prov.trans h (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).2)

/-- The comprehension body `∀ z. z ∈ y ↔ φ z`, over `y`. -/
def comprBody (n : Nat) (φ : Fm) : Fm := .all n (.iff (.mem 0 1) (φ.rename (Ty.up Nat.succ)))

theorem comprBody_rename (n : Nat) (φ : Fm) (ρ : Nat → Nat) :
    (comprBody n φ).rename ρ = .all n (.iff (.mem 0 (ρ 0 + 1)) (φ.rename (Ty.up (ρ ∘ Nat.succ)))) := by
  simp only [comprBody, Fm.rename, Fm.iff, Fm.and, Fm.neg, Fm.rename_rename, Ty.up_comp]
  rfl

/-- The two directions of the comprehension body, at the set `s` (variable `2`) under
`[z, X, s, Γ]`. -/
private theorem compr_dir (n : Nat) (φ : Fm)
    (h₁ : Prov (Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ) (.el 1) (Tk φ n 2))
    (h₂ : Prov (Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ) (Tk φ n 2) (.el 1)) :
    Prov (Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ) .any
      (Fm.all n (.iff (.mem 0 2) (φ.rename (Ty.up (· + 2))))).tr := by
  refine allI (iffTr ?_ ?_)
  · -- `z ∈ s` gives `z ∈ T`, hence `φ z`.
    refine underHyp ?_
    have hz : Prov ((Fm.mem 0 2).tr :: lvl n :: Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ)
        (.sing 1) (.el 3) :=
      memE (Prov.hyp (Γ := (Fm.mem 0 2).tr :: lvl n :: Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ) 0 rfl)
    have h₁' := weaken (Fm.mem 0 2).tr (weaken (lvl n) h₁)
    rw [Tk_shift, Tk_shift] at h₁'
    have hu := unpack (A := lvl n) (P := φ.tr.rename (Ty.up (· + 4))) (by rw [Ty.isProp_rename]; exact tr_isProp _)
      (Prov.trans hz h₁')
    have e : (φ.tr.rename (Ty.up (· + 4))).inst 1 = (Fm.rename (Ty.up (· + 2)) φ).tr.shift := by
      simp only [Ty.inst, Ty.shift, ← tr_rename, Fm.rename_rename]
      congr 2; funext i; cases i <;> rfl
    rw [e] at hu; exact hu
  · -- `φ z` gives `z ∈ T`, hence `z ∈ s`.
    refine underHyp ?_
    have hφ := Prov.hyp (Γ := (Fm.rename (Ty.up (· + 2)) φ).tr :: lvl n ::
        Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ) 0
      (by simp only [STT.lookup, Ty.shift, Ty.isProp_rename]; exact tr_isProp _)
    have hzl : Prov ((Fm.rename (Ty.up (· + 2)) φ).tr :: lvl n :: Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ) (.sing 1) (lvl n) := by
      have := Prov.lookup (Γ := (Fm.rename (Ty.up (· + 2)) φ).tr :: lvl n :: Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ) 1
      simp only [STT.lookup, Ty.shift, lvl_rename] at this; exact this
    have hi := bigIntro (B := Ty.and (.sing 0) (φ.tr.rename (Ty.up (· + 4)))) 1 hzl
    have e : (φ.tr.rename (Ty.up (· + 4))).inst 1 = STT.lookup ((Fm.rename (Ty.up (· + 2)) φ).tr :: lvl n :: Ty.and (Ty.le (.el 0) (Tk φ n 1)) (Ty.le (Tk φ n 1) (.el 0)) :: Ty.univ n :: Γ) 0 := by
      simp only [STT.lookup, Ty.inst, Ty.shift, ← tr_rename, Fm.rename_rename]
      congr 2; funext i; cases i <;> rfl
    have hT : Prov _ (.sing 1) (Tk φ n 4) :=
      Prov.trans (byTaut1 hφ fun v f h => (Ty.pv_and v _ _).2 ⟨h, by
        show Ty.pv v ((φ.tr.rename (Ty.up (· + 4))).inst 1)
        rw [e]; exact f ((Ty.pv_any v).2 trivial)⟩) hi
    have h₂' := weaken (Fm.rename (Ty.up (· + 2)) φ).tr (weaken (lvl n) h₂)
    rw [Tk_shift, Tk_shift] at h₂'
    exact memI (Prov.trans hT h₂')

theorem compr_ok (n : Nat) (φ : Fm) : Prov Γ .any (comprAx n φ).tr := by
  refine exTr (φ := comprBody n φ) ?_
  have hC := compr (n := n) (Prov.trans (Tk_lvl (Γ := Γ) φ n 0) (lvl_rank n))
  rw [Tk_shift] at hC
  refine Prov.trans hC (bigElim (underHyp ?_))
  -- Context [X, s, Γ]: the members of `s` are those of the refinement.
  have hX := Prov.hyp (Γ := Ty.and (Ty.le (.el 0) (Tk φ n (0 + 1))) (Ty.le (Tk φ n (0 + 1)) (.el 0)) :: Ty.univ n :: Γ) 0 rfl
  have e : STT.lookup (Ty.and (Ty.le (.el 0) (Tk φ n (0 + 1))) (Ty.le (Tk φ n (0 + 1)) (.el 0)) :: Ty.univ n :: Γ) 0 =
      Ty.and (Ty.le (.el 1) (Tk φ n (0 + 1)).shift) (Ty.le (Tk φ n (0 + 1)).shift (.el 1)) := rfl
  rw [e, Tk_shift] at hX
  have h₁ := leE (andE₁ hX)
  have h₂ := leE (andE₂ hX)
  have hu : Prov (Ty.and (Ty.le (.el 0) (Tk φ n (0 + 1))) (Ty.le (Tk φ n (0 + 1)) (.el 0)) :: Ty.univ n :: Γ) (.sing 1) (.univ n) :=
    Prov.lookup 1
  have hs := mk_lvl hu (Prov.trans h₁ (Tk_lvl φ n _))
  have e₁ : (Ty.big (lvl (n + 1)) (comprBody n φ).tr).shift.shift =
      .big (lvl (n + 1)) ((comprBody n φ).rename (Ty.up (· + 2))).tr := by
    simp only [Ty.shift, Ty.rename, lvl_rename, ← tr_rename, Fm.rename_rename, Ty.up_comp]
    rfl
  rw [e₁]
  refine Prov.trans ?_ (bigIntro 1 hs)
  have e₂ : (((comprBody n φ).rename (Ty.up (· + 2))).tr).inst 1 =
      (Fm.all n (.iff (.mem 0 2) (φ.rename (Ty.up (· + 2))))).tr := by
    rw [Ty.inst, ← tr_rename, Fm.rename_rename, comprBody_rename]
    rfl
  rw [e₂]
  exact compr_dir n φ h₁ h₂

/-! ## The translation theorem -/

theorem conj_shift (H : List Fm) : conj ((H.map Fm.shift).map Fm.tr) = (conj (H.map Fm.tr)).shift := by
  rw [Ty.shift, conj_rename, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro φ _
  simp only [Function.comp, Fm.shift, tr_rename]

theorem conj_tr_isProp (H : List Fm) : (conj (H.map Fm.tr)).isProp = true :=
  conj_isProp _ fun A hA => by
    obtain ⟨φ, _, rfl⟩ := List.mem_map.1 hA
    exact tr_isProp φ

/-- **Simple type theory is derivable in the core.** Every proof of natural deduction for TST
with infinity becomes a derivation of the corresponding inclusion. -/
theorem Pf.translate {Δ : List Nat} {H : List Fm} {φ : Fm} (h : Pf Δ H φ) :
    Prov (ctxOf Δ) (conj (H.map Fm.tr)) φ.tr := by
  induction h with
  | hyp hm =>
    exact byTaut0 fun v hH => (pv_conj v _).1 hH _ (List.mem_map_of_mem hm)
  | @impI Δ H φ ψ _ ih =>
    exact byTaut1 ih fun v f hH => (pv_imp v φ ψ).2 fun hφ => f ((Ty.pv_and v _ _).2 ⟨hφ, hH⟩)
  | @impE Δ H φ ψ _ _ ih₁ ih₂ =>
    exact byTaut2 ih₁ ih₂ fun v f₁ f₂ hH => (pv_imp v φ ψ).1 (f₁ hH) (f₂ hH)
  | @byContra Δ H φ _ ih =>
    exact byTaut1 ih fun v f hH => Classical.byContradiction fun hφ =>
      f ((Ty.pv_and v _ _).2 ⟨(pv_neg v φ).2 hφ, hH⟩)
  | @allI Δ H n φ _ ih =>
    rw [conj_shift] at ih
    exact Prov.allI ih
  | @allE Δ H n φ x _ hx ih =>
    have hl : Prov (ctxOf Δ) (.sing x) (lvl n) := by
      have := Prov.lookup (Γ := ctxOf Δ) x; rw [lookup_ctxOf Δ x n hx] at this; exact this
    have := Prov.allE ih hl
    rw [Fm.inst, tr_rename]; exact this
  | eqRefl x => exact ofAny (Prov.eqRefl x)
  | @eqSubst Δ H x y φ _ _ ih₁ ih₂ =>
    refine underHyp ?_
    have hX := hyp0 (Γ := ctxOf Δ) (conj_tr_isProp H)
    have he : Prov (conj (H.map Fm.tr) :: ctxOf Δ) (.sing (x + 1)) (.sing (y + 1)) :=
      singOfEq (Prov.trans hX (weaken _ ih₁))
    have hr := rewrite (φ.tr.rename (Ty.up Nat.succ)) he
    have h₂ := Prov.trans hX (weaken _ ih₂)
    rw [Fm.inst, tr_rename, ← Ty.inst, Ty.shift_inst] at h₂
    rw [Fm.inst, tr_rename, ← Ty.inst, Ty.shift_inst]
    exact Prov.trans h₂ hr
  | ext n => exact ofAny (ext_ok n)
  | compr n φ => exact ofAny (compr_ok n φ)
  | sucTotal => exact ofAny sucTotal_ok
  | sucFun => exact ofAny sucFun_ok
  | sucInj => exact ofAny sucInj_ok
  | zero => exact ofAny zero_ok

/-- A theorem of TST is a derivable proposition of the core, hence true in its model. -/
theorem Pf.valid {φ : Fm} (h : Pf [] [] φ) : Sub [] .any φ.tr :=
  (Pf.translate h).sound

/-- TST with infinity is consistent, relative to Lean. -/
theorem Pf.consistent : ¬Pf [] [] .bot := fun h => Prov.consistent (Pf.translate h)

/-! ## Adequacy: the translation means the standard interpretation -/

/-- The standard interpretation of TST in the model: level `n` ranges over `lvl n`, membership is
membership of sets, equality is extensional equality, successor is pairing with `:s`. -/
def Fm.sat (ρ : Env) : Fm → Prop
  | .mem x y => Mem (ρ x) (ρ y)
  | .eq x y => Ext (ρ x) (ρ y)
  | .suc x y => ∃ b, ρ y = .pair (.atom "s") b ∧ Ext b (ρ x)
  | .bot => False
  | .imp φ ψ => φ.sat ρ → ψ.sat ρ
  | .all n φ => ∀ u, den (lvl n) ρ η₀ u → φ.sat (u ⊳ ρ)

/-- **Adequacy.** A translated formula holds exactly when the formula is true in the standard
interpretation. So `Pf.translate` is not vacuous: it derives the intended statements. -/
theorem den_tr (φ : Fm) : ∀ (ρ : Env) (v : D), den φ.tr ρ η₀ v ↔ φ.sat ρ := by
  induction φ with
  | mem x y =>
    intro ρ v
    simp only [Fm.tr, Fm.sat, den_mem ρ η₀_closed, den]
  | eq x y =>
    intro ρ v
    simp only [Fm.tr, Fm.sat, eqP, den_ne, den_and, den]
    exact ⟨fun ⟨u, h₁, h₂⟩ => h₁.symm.trans h₂, fun h => ⟨_, Ext.refl _, h⟩⟩
  | suc x y =>
    intro ρ v
    simp only [Fm.tr, Fm.sat, den_mem ρ η₀_closed, den]
    constructor
    · rintro ⟨a, b, e, ha, hb⟩; subst ha; exact ⟨b, e, hb⟩
    · rintro ⟨b, e, hb⟩; exact ⟨_, b, e, rfl, hb⟩
  | bot => intro ρ v; simp [Fm.tr, Fm.sat, den]
  | imp φ ψ ihφ ihψ =>
    intro ρ v
    simp only [Fm.tr, Fm.sat, den, ihφ ρ v, ihψ ρ v]
    exact ⟨fun h hφ => h.resolve_left (Classical.not_not.2 hφ), fun h =>
      (Classical.em (φ.sat ρ)).elim (fun hφ => .inr (h hφ)) .inl⟩
  | all n φ ih =>
    intro ρ v
    simp only [Fm.tr, Fm.sat, den_all, ih]

/-- Level `n + 1` is the full power set of level `n`, up to extensional equality: every closed
predicate on level `n` is the membership of an object of level `n + 1`. -/
theorem lvl_full (n : Nat) (ρ : Env) {P : D → Prop} (hP : Closed P) (hl : ∀ v, P v → den (lvl n) ρ η₀ v) :
    ∃ s, den (lvl (n + 1)) ρ η₀ s ∧ ∀ v, Mem v s ↔ P v := by
  have hrk : ∀ v, P v → Rk v n := fun v hv =>
    (den_rank ρ η₀ n v).1 ((lvl_rank (Γ := []) n).sound ρ trivial v (hl v hv))
  obtain ⟨s, hs, hr, hm⟩ := comprehension hP n hrk
  refine ⟨s, ⟨s, ⟨hs, hr⟩, ?_⟩, hm⟩
  rw [den_and, den_le]
  refine ⟨Ext.refl _, fun v hv => ?_⟩
  have := den_shift (lvl n) s ρ η₀ v
  rw [Ty.shift, lvl_rename] at this
  exact this.2 (hl v ((hm v).1 hv))

end STT.TST
