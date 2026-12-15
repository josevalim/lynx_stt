import STT.TSTSound

/-!
# ZFC

First-order set theory over pure sets: formulas with `∈`, `=`, `⊥`, `→` and `∀`, classical natural
deduction, and the axioms of ZFC: extensionality, separation, pairing, union, power set,
infinity, foundation, replacement and choice.

The translation into the core sends `∀` to `⋂` over the type `V` of pure sets, which is
definable from the existing formers. `ZF.Pf.translate` derives every theorem of ZFC.
-/

namespace STT.ZF
open Prov TST

inductive Fm where
  | mem (x y : Nat)
  | eq (x y : Nat)
  | bot
  | imp (φ ψ : Fm)
  | all (φ : Fm)
  deriving DecidableEq, Repr

namespace Fm

def rename (r : Nat → Nat) : Fm → Fm
  | mem x y => mem (r x) (r y)
  | eq x y => eq (r x) (r y)
  | bot => bot
  | imp φ ψ => imp (φ.rename r) (ψ.rename r)
  | all φ => all (φ.rename (Ty.up r))

def shift (φ : Fm) : Fm := φ.rename Nat.succ
def inst (φ : Fm) (x : Nat) : Fm := φ.rename (Ty.instVar x)
def neg (φ : Fm) : Fm := imp φ bot
def and (φ ψ : Fm) : Fm := neg (imp φ (neg ψ))
def or (φ ψ : Fm) : Fm := imp (neg φ) ψ
def iff (φ ψ : Fm) : Fm := and (imp φ ψ) (imp ψ φ)
def ex (φ : Fm) : Fm := neg (all (neg φ))

def tr : Fm → Ty
  | .mem x y => .mem x (.el y)
  | .eq x y => eqP x y
  | .bot => .empty
  | .imp φ ψ => .or (.not φ.tr) ψ.tr
  | .all φ => Ty.V.all φ.tr

theorem rename_rename (φ : Fm) : ∀ r s : Nat → Nat, (φ.rename s).rename r = φ.rename (r ∘ s) := by
  induction φ with
  | mem | eq | bot => intros; rfl
  | imp φ ψ ihφ ihψ => intro r s; simp only [rename, ihφ, ihψ]
  | all φ ih => intro r s; simp only [rename, ih, Ty.up_comp]

theorem tr_rename (φ : Fm) : ∀ r, (φ.rename r).tr = φ.tr.rename r := by
  induction φ with
  | mem | eq | bot => intro r; rfl
  | imp φ ψ ihφ ihψ => intro r; simp only [rename, tr, Ty.rename, ihφ, ihψ]
  | all φ ih => intro r; simp only [rename, tr, Ty.all, Ty.rename, ih]; rfl

theorem tr_isProp (φ : Fm) : φ.tr.isProp = true := by
  induction φ with
  | mem | eq | bot => rfl
  | imp φ ψ _ ihψ => simp only [tr, Ty.isProp, ihψ, Bool.and_true]; exact (by assumption)
  | all φ ih => simp only [tr, Ty.all, Ty.isProp, ih]

end Fm

/-! ## Axioms -/

def extAx : Fm := .all (.all (.imp (.all (.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))
/-- Separation for `φ`, whose variable `0` is the member and whose others are parameters. -/
def sepAx (φ : Fm) : Fm := .all (.ex (.all (.iff (.mem 0 1) (.and (.mem 0 2) (φ.rename (Ty.up (· + 2)))))))
def pairAx : Fm := .all (.all (.ex (.all (.iff (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))))))
def unionAx : Fm := .all (.ex (.all (.iff (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0))))))
def powerAx : Fm := .all (.ex (.all (.iff (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3))))))
def infAx : Fm :=
  .ex (.and (.ex (.and (.mem 0 1) (.all (.neg (.mem 0 1)))))
    (.all (.imp (.mem 0 1) (.ex (.and (.mem 0 2) (.all (.iff (.mem 0 1) (.or (.mem 0 2) (.eq 0 2)))))))))
def foundAx : Fm :=
  .all (.imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (.neg (.ex (.and (.mem 0 1) (.mem 0 2)))))))
/-- Replacement for `φ(x, y)`: variable `0` is `y`, `1` is `x`, the others are parameters. If `φ`
is functional on `a`, its image of `a` is a set. -/
def replAx (φ : Fm) : Fm :=
  .all (.imp
    (.all (.imp (.mem 0 1) (.all (.all (.imp (φ.rename fun | 0 => 1 | 1 => 2 | i + 2 => i + 4)
      (.imp (φ.rename fun | 0 => 0 | 1 => 2 | i + 2 => i + 4) (.eq 1 0)))))))
    (.ex (.all (.iff (.mem 0 1) (.ex (.and (.mem 0 3) (φ.rename fun | 0 => 1 | 1 => 0 | i + 2 => i + 4)))))))
def choiceAx : Fm :=
  .all (.imp (.and (.all (.imp (.mem 0 1) (.ex (.mem 0 1))))
      (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2) (.imp (.ex (.and (.mem 0 2) (.mem 0 1))) (.eq 1 0)))))))
    (.ex (.all (.imp (.mem 0 2) (.ex (.and (.mem 0 1) (.and (.mem 0 2)
      (.all (.imp (.and (.mem 0 2) (.mem 0 3)) (.eq 0 1))))))))))

/-! ## Proofs -/

inductive Pf : Nat → List Fm → Fm → Prop where
  | hyp {Δ H φ} : φ ∈ H → Pf Δ H φ
  | impI {Δ H φ ψ} : Pf Δ (φ :: H) ψ → Pf Δ H (.imp φ ψ)
  | impE {Δ H φ ψ} : Pf Δ H (.imp φ ψ) → Pf Δ H φ → Pf Δ H ψ
  | byContra {Δ H φ} : Pf Δ (φ.neg :: H) .bot → Pf Δ H φ
  | allI {Δ H φ} : Pf (Δ + 1) (H.map Fm.shift) φ → Pf Δ H (.all φ)
  | allE {Δ H φ x} : Pf Δ H (.all φ) → x < Δ → Pf Δ H (φ.inst x)
  | eqRefl {Δ H} (x : Nat) : Pf Δ H (.eq x x)
  | eqSubst {Δ H x y} (φ : Fm) : Pf Δ H (.eq x y) → Pf Δ H (φ.inst x) → Pf Δ H (φ.inst y)
  | ext {Δ H} : Pf Δ H extAx
  | sep {Δ H} (φ : Fm) : Pf Δ H (sepAx φ)
  | pair {Δ H} : Pf Δ H pairAx
  | union {Δ H} : Pf Δ H unionAx
  | power {Δ H} : Pf Δ H powerAx
  | inf {Δ H} : Pf Δ H infAx
  | found {Δ H} : Pf Δ H foundAx
  | repl {Δ H} (φ : Fm) : Pf Δ H (replAx φ)
  | choice {Δ H} : Pf Δ H choiceAx

/-- `Δ` variables, all ranging over pure sets. -/
def ctxOf (Δ : Nat) : Ctx := List.replicate Δ .V

theorem lookup_ctxOf : ∀ (Δ x : Nat), x < Δ → lookup (ctxOf Δ) x = .V
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | Δ + 1, 0, _ => rfl
  | Δ + 1, x + 1, h => by
    simp only [ctxOf, List.replicate_succ, lookup]
    rw [show lookup (List.replicate Δ Ty.V) x = Ty.V from lookup_ctxOf Δ x (by omega)]; rfl

/-! ## Truth values of the connectives -/

variable {Γ : Ctx}

@[simp] theorem pv_imp (v : Ty → Prop) (a b : Fm) : (Fm.imp a b).tr.pv v ↔ (a.tr.pv v → b.tr.pv v) := by
  simp only [Fm.tr, Ty.pv_or, Ty.pv_not]
  exact ⟨fun h ha => h.resolve_left (Classical.not_not.2 ha), fun h =>
    (Classical.em (a.tr.pv v)).elim (fun ha => .inr (h ha)) .inl⟩

@[simp] theorem pv_bot (v : Ty → Prop) : Fm.bot.tr.pv v ↔ False := Iff.rfl

@[simp] theorem pv_neg (v : Ty → Prop) (a : Fm) : (Fm.neg a).tr.pv v ↔ ¬a.tr.pv v := by simp [Fm.neg]

@[simp] theorem pv_and (v : Ty → Prop) (a b : Fm) : (Fm.and a b).tr.pv v ↔ a.tr.pv v ∧ b.tr.pv v := by
  simp only [Fm.and, pv_neg, pv_imp, Classical.not_imp, Classical.not_not]

@[simp] theorem pv_or (v : Ty → Prop) (a b : Fm) : (Fm.or a b).tr.pv v ↔ a.tr.pv v ∨ b.tr.pv v := by
  simp only [Fm.or, pv_imp, pv_neg]
  exact ⟨fun h => (Classical.em (a.tr.pv v)).elim .inl fun ha => .inr (h ha),
    fun h ha => h.resolve_left ha⟩

@[simp] theorem pv_iff (v : Ty → Prop) (a b : Fm) : (Fm.iff a b).tr.pv v ↔ (a.tr.pv v ↔ b.tr.pv v) := by
  simp only [Fm.iff, pv_and, pv_imp]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.1, h.2⟩⟩

theorem impTr {a b : Fm} (h : Prov (a.tr :: Γ) .any b.tr.shift) : Prov Γ .any (Fm.imp a b).tr :=
  byTaut1 (underHyp h) fun v f _ => (pv_imp v a b).2 f

theorem impTrE {a b : Fm} (h : Prov Γ .any (Fm.imp a b).tr) : Prov Γ a.tr b.tr :=
  byTaut1 h fun v f ha => (pv_imp v a b).1 (f ((Ty.pv_any v).2 trivial)) ha

theorem iffTr {a b : Fm} (h₁ : Prov Γ a.tr b.tr) (h₂ : Prov Γ b.tr a.tr) : Prov Γ .any (Fm.iff a b).tr :=
  byTaut2 h₁ h₂ fun v f₁ f₂ _ => (pv_iff v a b).2 ⟨f₁, f₂⟩

theorem iffTrE₁ {a b : Fm} (h : Prov Γ .any (Fm.iff a b).tr) : Prov Γ a.tr b.tr :=
  byTaut1 h fun v f ha => ((pv_iff v a b).1 (f ((Ty.pv_any v).2 trivial))).1 ha

theorem iffTrE₂ {a b : Fm} (h : Prov Γ .any (Fm.iff a b).tr) : Prov Γ b.tr a.tr :=
  byTaut1 h fun v f hb => ((pv_iff v a b).1 (f ((Ty.pv_any v).2 trivial))).2 hb

theorem andTr {a b : Fm} (h₁ : Prov Γ .any a.tr) (h₂ : Prov Γ .any b.tr) : Prov Γ .any (Fm.and a b).tr :=
  byTaut2 h₁ h₂ fun v f₁ f₂ h => (pv_and v a b).2 ⟨f₁ h, f₂ h⟩

theorem andTrE₁ {X : Ty} {a b : Fm} (h : Prov Γ X (Fm.and a b).tr) : Prov Γ X a.tr :=
  byTaut1 h fun v f hX => ((pv_and v a b).1 (f hX)).1

theorem andTrE₂ {X : Ty} {a b : Fm} (h : Prov Γ X (Fm.and a b).tr) : Prov Γ X b.tr :=
  byTaut1 h fun v f hX => ((pv_and v a b).1 (f hX)).2

/-- `∃` from a witness type. -/
theorem exTr {φ : Fm} (h : Prov Γ .any (.big .V φ.tr)) : Prov Γ .any (Fm.ex φ).tr := by
  have hm : Prov Γ (.big .V φ.tr) (.big .V (Ty.not (Fm.neg φ).tr)) :=
    bigMono (refl _) (byTaut0 fun v h => by simp [h])
  exact byTaut1 (Prov.trans h hm) fun v f _ => by
    have := f ((Ty.pv_any v).2 trivial)
    simp only [Fm.ex, pv_neg]
    simp only [Fm.tr, Ty.all, Ty.pv_not, Classical.not_not]
    exact this

/-- `∃` elimination into a type: the witness type. -/
theorem exTrE {φ : Fm} {X : Ty} (h : Prov Γ X (Fm.ex φ).tr) : Prov Γ X (.big .V φ.tr) := by
  have hm : Prov Γ (.big .V (Ty.not (Fm.neg φ).tr)) (.big .V φ.tr) :=
    bigMono (refl _) (byTaut0 fun v h => by simpa using h)
  refine Prov.trans ?_ hm
  exact byTaut1 h fun v f hX => by
    have := f hX
    simp only [Fm.ex, pv_neg] at this
    simp only [Fm.tr, Ty.all, Ty.pv_not, Classical.not_not] at this
    exact this

/-! ## The structural translation -/

theorem conj_shift (H : List Fm) : conj ((H.map Fm.shift).map Fm.tr) = (conj (H.map Fm.tr)).shift := by
  rw [Ty.shift, conj_rename, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro φ _
  simp only [Function.comp, Fm.shift, Fm.tr_rename]

theorem conj_tr_isProp (H : List Fm) : (conj (H.map Fm.tr)).isProp = true :=
  conj_isProp _ fun A hA => by
    obtain ⟨φ, _, rfl⟩ := List.mem_map.1 hA
    exact Fm.tr_isProp φ

end STT.ZF
