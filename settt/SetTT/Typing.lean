import SetTT.Extensional

/-!
# Semantic typing

Judgments are defined by the semantics of types, and typing rules are theorems about them. A
context is a list of types, the head typing variable `0`; each type lives in the scope of the
variables after it.

* `Sub Γ A B`: under every environment satisfying `Γ`, `A` is included in `B`.
* `Has Γ e A`: under every environment satisfying `Γ`, `e` terminates with a value of `A`.

Propositions are types that denote either every value or none (`Ty.isProp`), so the Boolean
connectives of types are the connectives of classical logic, and subtyping is entailment.
-/

namespace SetTT

abbrev Ctx := List Ty

def tail (ρ : Env) : Env := fun i => ρ (i + 1)

@[simp] theorem tail_scons (v : Val) (ρ : Env) : tail (v ⊳ ρ) = ρ := rfl
@[simp] theorem scons_tail (ρ : Env) : (ρ 0 ⊳ tail ρ) = ρ := scons_eta ρ

/-- An environment satisfies a context, under an interpretation `η` of the type variables:
judgments hold under every interpretation, so free type variables are second-order variables. -/
def Good : Ctx → Env → TEnv → Prop
  | [], _, η => ClosedEnv η
  | A :: Γ, ρ, η => den A (tail ρ) η (ρ 0) ∧ Good Γ (tail ρ) η

theorem Good.closed : ∀ {Γ : Ctx} {ρ : Env} {η : TEnv}, Good Γ ρ η → ClosedEnv η
  | [], _, _, h => h
  | _ :: _, _, _, h => Good.closed h.2

/-- A value of a singleton of a variable is bisimilar to it. -/
theorem sing_var0 {ρ : Env} {η : TEnv} {v : Val} (h : den (.sing (.var 0)) ρ η v) : Ext v (ρ 0) := by
  obtain ⟨w, ew, hw⟩ := h
  simp only [Tm.close, Tm.subst] at ew
  cases Eval.tm_iff.mp ew
  exact hw

def Sub (Γ : Ctx) (A B : Ty) : Prop := ∀ ρ η, Good Γ ρ η → ∀ v, den A ρ η v → den B ρ η v

def Has (Γ : Ctx) (e : Tm) (A : Ty) : Prop := ∀ ρ η, Good Γ ρ η → ∃ v, Eval (e.close ρ) v ∧ den A ρ η v

/-- Two terms evaluate alike under every environment satisfying `Γ`. -/
def Conv (Γ : Ctx) (a b : Tm) : Prop := ∀ ρ η, Good Γ ρ η → Equiv (a.close ρ) (b.close ρ)

/-- The canonical proof: any value proves a true proposition. -/
def ok : Tm := .atom "ok"

/-- Lambda abstraction, a closure that ignores itself. -/
def lam (b : Tm) : Tm := .fix b.shift

/-- `let a b` binds the value of `a` as variable `0` in `b`. -/
def tlet (a b : Tm) : Tm := .app (lam b) a

/-- The refinement type `{x : A | P}`, as the union over `x : A` of `{x} ∩ P`. -/
def Ty.refine (A P : Ty) : Ty := .ex A (.and (.sing (.var 0)) P)

/-- The type of `y` smaller than `x`, for `x` the variable of index `i` -/
def Ty.smaller (A : Ty) (i : Nat) : Ty := A.refine (.lt (.var 0) (.var (i + 1)))

/-! ## Contexts -/

def Ctx.lookup : Ctx → Nat → Option Ty
  | [], _ => none
  | A :: _, 0 => some A.shift
  | _ :: Γ, i + 1 => (Ctx.lookup Γ i).map Ty.shift

theorem Good.lookup {Γ : Ctx} {ρ : Env} {η : TEnv} (h : Good Γ ρ η) : ∀ {i A}, Γ.lookup i = some A → den A ρ η (ρ i) := by
  induction Γ generalizing ρ with
  | nil => intro i A h; simp [Ctx.lookup] at h
  | cons B Γ ih =>
    intro i A hl
    cases i with
    | zero =>
      simp only [Ctx.lookup, Option.some.injEq] at hl
      subst hl
      rw [← scons_tail ρ, den_shift]
      exact h.1
    | succ i =>
      simp only [Ctx.lookup, Option.map_eq_some_iff] at hl
      obtain ⟨A', hA', rfl⟩ := hl
      rw [← scons_tail ρ, den_shift]
      exact ih h.2 hA'

/-- Refine the type of variable `i` by intersecting it with a type without term variables. -/
def Ctx.refine : Ctx → Nat → Ty → Ctx
  | [], _, _ => []
  | A :: Γ, 0, T => .and A T :: Γ
  | A :: Γ, i + 1, T => A :: Ctx.refine Γ i T

theorem Good.refine {T : Ty} {η : TEnv} (hT : ∀ ρ ρ' v, den T ρ η v ↔ den T ρ' η v) :
    ∀ {Γ : Ctx} {ρ : Env} {i}, Good Γ ρ η → den T ρ η (ρ i) → Good (Γ.refine i T) ρ η := by
  intro Γ
  induction Γ with
  | nil => intro ρ i _ _; trivial
  | cons A Γ ih =>
    intro ρ i h hT'
    cases i with
    | zero => exact ⟨⟨h.1, (hT _ _ _).mp hT'⟩, h.2⟩
    | succ i => exact ⟨h.1, ih h.2 ((hT _ _ _).mp hT')⟩

/-! ## Basic rules -/

theorem Has.var {Γ : Ctx} {i : Nat} {A : Ty} (h : Γ.lookup i = some A) : Has Γ (.var i) A :=
  fun ρ _ hρ => ⟨ρ i, Eval.tm _, hρ.lookup h⟩

theorem Has.sub {Γ : Ctx} {e : Tm} {A B : Ty} (h : Has Γ e A) (hs : Sub Γ A B) : Has Γ e B :=
  fun ρ η hρ => let ⟨v, ev, hv⟩ := h ρ η hρ; ⟨v, ev, hs ρ η hρ v hv⟩

theorem Has.atom (Γ : Ctx) (a : String) : Has Γ (.atom a) (.atom a) :=
  fun _ _ _ => ⟨_, .atom a, rfl⟩

theorem Has.int (Γ : Ctx) (n : Int) : Has Γ (.int n) .int :=
  fun _ _ _ => ⟨_, .int n, n, rfl⟩

theorem Has.pair {Γ : Ctx} {a b : Tm} {A B : Ty} (ha : Has Γ a A) (hb : Has Γ b B) :
    Has Γ (.pair a b) (.prod A B) := fun ρ η hρ =>
  let ⟨v, ev, hv⟩ := ha ρ η hρ
  let ⟨w, ew, hw⟩ := hb ρ η hρ
  ⟨.pair v w, .pair ev ew, v, w, rfl, hv, hw⟩

theorem Has.fst {Γ : Ctx} {a : Tm} {A B : Ty} (h : Has Γ a (.prod A B)) : Has Γ (.fst a) A := fun ρ η hρ =>
  let ⟨_, ev, v, _, e, hv, _⟩ := h ρ η hρ
  ⟨v, .fst (e ▸ ev), hv⟩

theorem Has.snd {Γ : Ctx} {a : Tm} {A B : Ty} (h : Has Γ a (.prod A B)) : Has Γ (.snd a) B := fun ρ η hρ =>
  let ⟨_, ev, _, w, e, _, hw⟩ := h ρ η hρ
  ⟨w, .snd (e ▸ ev), hw⟩

/-- An inconsistent context types everything. -/
theorem Has.absurd {Γ : Ctx} {e : Tm} {C : Ty} (h : ∀ ρ η, ¬ Good Γ ρ η) : Has Γ e C :=
  fun ρ η hρ => (h ρ η hρ).elim

theorem Has.empty {Γ : Ctx} {e e' : Tm} {C : Ty} (h : Has Γ e .empty) : Has Γ e' C :=
  fun ρ η hρ => let ⟨_, _, hv⟩ := h ρ η hρ; hv.elim

theorem Good.absurd_of_lookup {Γ : Ctx} {i : Nat} {A : Ty} (hl : Γ.lookup i = some A)
    (he : Sub Γ A .empty) : ∀ ρ η, ¬ Good Γ ρ η :=
  fun ρ η hρ => he ρ η hρ _ (hρ.lookup hl)

/-! ## Functions -/

theorem close_fix_inst2 (b : Tm) (ρ : Env) (c v : Val) :
    (b.subst (ups (ups fun i => (ρ i).tm))).inst2 c v = b.close (c ⊳ v ⊳ ρ) := by
  simp only [Tm.inst2, Tm.subst_subst, Tm.close]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 => simp [ups, Tm.shift, Val.tm_rename, Val.tm_subst]

theorem Has.lam {Γ : Ctx} {b : Tm} {A B : Ty} (h : Has (A :: Γ) b B) : Has Γ (lam b) (.arr A B) := by
  intro ρ η hρ
  refine ⟨_, .fix _, _, rfl, fun u hu => ?_⟩
  rw [close_fix_inst2]
  obtain ⟨w, ev, hw⟩ := h (u ⊳ ρ) η ⟨hu, hρ⟩
  refine ⟨w, ?_, hw⟩
  simpa [Tm.shift, Tm.close_rename] using ev

/-- Recursive functions terminate when they recur on smaller arguments: in the body, the
function itself (variable `0`) is typed only on arguments below the argument (variable `1`). -/
theorem Has.fix {Γ : Ctx} {b : Tm} {A B : Ty}
    (h : Has (.arr (A.shift.smaller 0) (B.rename (upr Nat.succ)) :: A :: Γ) b B.shift) :
    Has Γ (.fix b) (.arr A B) := by
  intro ρ η hρ
  refine ⟨_, .fix _, _, rfl, ?_⟩
  generalize hb' : b.subst (ups (ups fun i => (ρ i).tm)) = b'
  suffices ∀ n u, u.size = n → den A ρ η u →
      ∃ w, Eval (b'.inst2 (.clo b') u) w ∧ den B (u ⊳ ρ) η w from
    fun u hu => this _ u rfl hu
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hn hu
    subst hb'
    rw [close_fix_inst2]
    have hF : den (.arr (A.shift.smaller 0) (B.rename (upr Nat.succ))) (u ⊳ ρ) η
        (.clo (b.subst (ups (ups fun i => (ρ i).tm)))) := by
      refine ⟨_, rfl, fun y hy => ?_⟩
      obtain ⟨y', hy', hs, x, z, ex, ez, hlt⟩ := hy
      have h1 : Ext y y' := sing_var0 hs
      simp only [Tm.close, Tm.subst, scons_zero, scons_succ] at ex ez
      have h2 : x = y' := Eval.tm_iff.mp ex
      have h3 : z = u := Eval.tm_iff.mp ez
      have hlt' : y.size < n := by rw [Ext.size h1, ← h2, ← hn, ← h3]; exact hlt
      simp only [den_shift] at hy'
      have hy : den A ρ η y := den_closed A ρ η hρ.closed _ _ hy' h1.symm
      obtain ⟨w, ev, hw⟩ := ih _ hlt' y rfl hy
      refine ⟨w, ev, ?_⟩
      rw [den_rename]
      have : (fun i => (y ⊳ (u ⊳ ρ)) (upr Nat.succ i)) = y ⊳ ρ := by
        funext i; cases i <;> rfl
      rw [this]; exact hw
    obtain ⟨w, ev, hw⟩ := h (.clo (b.subst (ups (ups fun i => (ρ i).tm))) ⊳ u ⊳ ρ) η ⟨hF, hu, hρ⟩
    exact ⟨w, ev, by simpa using hw⟩

/-- Application, with the argument substituted in the result type. -/
theorem Has.app {Γ : Ctx} {f a : Tm} {A B : Ty} (hf : Has Γ f (.arr A B)) (ha : Has Γ a A) :
    Has Γ (.app f a) (B.inst a) := by
  intro ρ η hρ
  obtain ⟨_, ef, b, rfl, hb⟩ := hf ρ η hρ
  obtain ⟨u, eu, hu⟩ := ha ρ η hρ
  obtain ⟨w, ew, hw⟩ := hb u hu
  exact ⟨w, .app ef eu ew, (den_inst_ext eu η w).mpr hw⟩

/-! ## Occurrence typing -/

/-- `case` on a variable refines its type in each branch, by the test and by its negation. -/
theorem Has.case {Γ : Ctx} {i : Nat} {t : Test} {e₁ e₂ : Tm} {A C : Ty}
    (_hi : Γ.lookup i = some A)
    (h₁ : Has (Γ.refine i t.ty) e₁ C) (h₂ : Has (Γ.refine i (.not t.ty)) e₂ C) :
    Has Γ (.case (.var i) t e₁ e₂) C := by
  intro ρ η hρ
  cases hc : t.check (ρ i)
  · have hg := hρ.refine (i := i) (T := .not t.ty) (fun ρ ρ' v => by simp [den, Test.den_ty])
      (by simp [den, Test.den_ty, hc])
    obtain ⟨w, ew, hw⟩ := h₂ ρ η hg
    exact ⟨w, .caseF (Eval.tm _) hc ew, hw⟩
  · have hg := hρ.refine (i := i) (T := t.ty) (fun ρ ρ' v => by simp [Test.den_ty])
      (by simp [Test.den_ty, hc])
    obtain ⟨w, ew, hw⟩ := h₁ ρ η hg
    exact ⟨w, .caseT (Eval.tm _) hc ew, hw⟩

/-! ## Propositions -/

namespace Ty

/-- Propositions: types that denote every value or none. -/
def isProp : Ty → Bool
  | .any | .empty | .eq _ _ | .lt _ _ | .holds _ | .ext _ _ => true
  | .or A B | .and A B => A.isProp && B.isProp
  | .not A => A.isProp
  | .all _ B | .ex _ B => B.isProp
  | .allT B | .exT B => B.isProp
  | _ => false

def impl (P Q : Ty) : Ty := .or (.not P) Q

end Ty

theorem den_prop {P : Ty} (hP : P.isProp) : ∀ (ρ : Env) (η : TEnv) (v w : Val), den P ρ η v ↔ den P ρ η w := by
  induction P with
  | any | empty | eq | lt | holds | ext => intro _ _ _ _; exact Iff.rfl
  | or A B iha ihb | and A B iha ihb =>
    intro ρ η v w
    simp only [Ty.isProp, Bool.and_eq_true] at hP
    simp only [den, iha hP.1 ρ η v w, ihb hP.2 ρ η v w]
  | not A ih => intro ρ η v w; simp only [den, ih hP ρ η v w]
  | all A B _ ihb | ex A B _ ihb => intro ρ η v w; simp only [den, fun ρ => ihb hP ρ η v w]
  | allT A ih | exT A ih => intro ρ η v w; simp only [den, fun η => ih hP ρ η v w]
  | _ => simp [Ty.isProp] at hP

/-- A proposition is true under `Γ`. -/
def Holds (Γ : Ctx) (P : Ty) : Prop := Has Γ ok P

theorem holds_iff {Γ : Ctx} {P : Ty} (hP : P.isProp) :
    Holds Γ P ↔ ∀ ρ η, Good Γ ρ η → ∀ v, den P ρ η v := by
  constructor
  · intro h ρ η hρ v
    obtain ⟨w, _, hw⟩ := h ρ η hρ
    exact (den_prop hP ρ η w v).mp hw
  · intro h ρ η hρ
    exact ⟨_, .atom _, h ρ η hρ _⟩

/-- Any proof of a proposition makes it hold: proofs are irrelevant. -/
theorem Has.holds {Γ : Ctx} {e : Tm} {P : Ty} (h : Has Γ e P) (hP : P.isProp) : Holds Γ P := by
  rw [holds_iff hP]
  intro ρ η hρ v
  obtain ⟨w, _, hw⟩ := h ρ η hρ
  exact (den_prop hP ρ η w v).mp hw

/-- A hypothesis holds everywhere: true propositions are the top type. -/
theorem Sub.of_holds {Γ : Ctx} {P : Ty} (h : Holds Γ P) (hP : P.isProp) (A : Ty) : Sub Γ A P :=
  fun ρ η hρ v _ => (holds_iff hP).mp h ρ η hρ v

theorem Holds.of_sub {Γ : Ctx} {P : Ty} (h : Sub Γ .any P) : Holds Γ P :=
  fun ρ η hρ => ⟨_, .atom _, h ρ η hρ _ trivial⟩

/-! ### Equality -/

theorem Holds.refl {Γ : Ctx} {a : Tm} {A : Ty} (h : Has Γ a A) : Holds Γ (.eq a a) := fun ρ η hρ =>
  let ⟨v, ev, _⟩ := h ρ η hρ
  ⟨_, .atom _, v, v, ev, ev, Ext.refl v⟩

theorem Holds.symm {Γ : Ctx} {a b : Tm} (h : Holds Γ (.eq a b)) : Holds Γ (.eq b a) := fun ρ η hρ =>
  let ⟨_, _, v, w, ea, eb, hvw⟩ := h ρ η hρ
  ⟨_, .atom _, w, v, eb, ea, hvw.symm⟩

theorem Holds.trans {Γ : Ctx} {a b c : Tm} (h : Holds Γ (.eq a b)) (h' : Holds Γ (.eq b c)) :
    Holds Γ (.eq a c) := fun ρ η hρ => by
  obtain ⟨_, _, u, v, ea, eb, huv⟩ := h ρ η hρ
  obtain ⟨_, _, v', w, eb', ec, hvw⟩ := h' ρ η hρ
  cases eb.det eb'
  exact ⟨_, .atom _, u, w, ea, ec, huv.trans hvw⟩

/-- Terms that evaluate alike are equal, once one terminates. -/
theorem Holds.conv {Γ : Ctx} {a b : Tm} {A : Ty} (ha : Has Γ a A) (h : Conv Γ a b) : Holds Γ (.eq a b) :=
  fun ρ η hρ =>
    let ⟨v, ev, _⟩ := ha ρ η hρ
    ⟨_, .atom _, v, v, ev, (h ρ η hρ v).mp ev, Ext.refl v⟩

/-- A value of the singleton of `b` is equal to `b`. -/
theorem Holds.of_sing {Γ : Ctx} {a b : Tm} (h : Has Γ a (.sing b)) : Holds Γ (.eq a b) := fun ρ η hρ =>
  let ⟨v, ev, w, ew, hvw⟩ := h ρ η hρ
  ⟨_, .atom _, v, w, ev, ew, hvw⟩

/-- Every terminating term belongs to its singleton. -/
theorem Has.sing {Γ : Ctx} {a : Tm} {A : Ty} (h : Has Γ a A) : Has Γ a (.sing a) := fun ρ η hρ =>
  let ⟨v, ev, _⟩ := h ρ η hρ
  ⟨v, ev, v, ev, Ext.refl v⟩

/-- Rewriting with an equation, anywhere in a type: types respect extensional equality. -/
theorem Has.rewrite {Γ : Ctx} {a b e : Tm} {P : Ty} (hab : Holds Γ (.eq a b)) (h : Has Γ e (P.inst a)) :
    Has Γ e (P.inst b) := fun ρ η hρ =>
  let ⟨_, _, u, w, ea, eb, huw⟩ := hab ρ η hρ
  let ⟨v, ev, hv⟩ := h ρ η hρ
  ⟨v, ev, (den_inst_ext eb η v).mpr
    ((den_env P (ρ := u ⊳ ρ) (ρ' := w ⊳ ρ) (fun i => by cases i with
      | zero => exact huw
      | succ i => exact Ext.refl _) η v).mp ((den_inst_ext ea η v).mp hv))⟩

/-- The components of a pair are smaller than it. -/
theorem Holds.lt_fst {Γ : Ctx} {a : Tm} {A B : Ty} (h : Has Γ a (.prod A B)) : Holds Γ (.lt (.fst a) a) :=
  fun ρ η hρ =>
    let ⟨_, ev, v, w, e, _, _⟩ := h ρ η hρ
    ⟨_, .atom _, v, .pair v w, .fst (e ▸ ev), e ▸ ev, by simp [Val.size]; omega⟩

theorem Holds.lt_snd {Γ : Ctx} {a : Tm} {A B : Ty} (h : Has Γ a (.prod A B)) : Holds Γ (.lt (.snd a) a) :=
  fun ρ η hρ =>
    let ⟨_, ev, v, w, e, _, _⟩ := h ρ η hρ
    ⟨_, .atom _, w, .pair v w, .snd (e ▸ ev), e ▸ ev, by have := Val.size_pos v; simp [Val.size]; omega⟩

/-! ### Quantifiers and refinements -/

/-- A total function into a proposition proves it for all arguments. -/
theorem Holds.all_of_arr {Γ : Ctx} {f : Tm} {A P : Ty} (h : Has Γ f (.arr A P)) (hP : P.isProp) :
    Holds Γ (.all A P) := fun ρ η hρ =>
  let ⟨_, _, _, _, hb⟩ := h ρ η hρ
  ⟨_, .atom _, fun u hu => let ⟨w, _, hw⟩ := hb u hu; (den_prop hP _ η w _).mp hw⟩

/-- A proposition true for a fresh variable is true for all values. -/
theorem Holds.all_intro {Γ : Ctx} {A P : Ty} (h : Holds (A :: Γ) P) (hP : P.isProp) :
    Holds Γ (.all A P) := fun ρ η hρ =>
  ⟨_, .atom _, fun u hu => by
    obtain ⟨w, _, hw⟩ := h (u ⊳ ρ) η ⟨hu, hρ⟩
    exact (den_prop hP _ η w _).mp hw⟩

theorem Has.all_elim {Γ : Ctx} {e a : Tm} {A P : Ty} (h : Has Γ e (.all A P)) (ha : Has Γ a A) :
    Has Γ e (P.inst a) := fun ρ η hρ =>
  let ⟨v, ev, hv⟩ := h ρ η hρ
  let ⟨u, eu, hu⟩ := ha ρ η hρ
  ⟨v, ev, (den_inst_ext eu η v).mpr (hv u hu)⟩

theorem Has.ex_intro {Γ : Ctx} {e a : Tm} {A P : Ty} (ha : Has Γ a A) (h : Has Γ e (P.inst a)) :
    Has Γ e (.ex A P) := fun ρ η hρ =>
  let ⟨v, ev, hv⟩ := h ρ η hρ
  let ⟨u, eu, hu⟩ := ha ρ η hρ
  ⟨v, ev, u, hu, (den_inst_ext eu η v).mp hv⟩

/-- Eliminating an existential: a witness `x : A` and a proof of `P x` (variables `1` and `0`)
prove a proposition that does not mention them. -/
theorem Holds.ex_elim {Γ : Ctx} {e : Tm} {A P Q : Ty} (h : Has Γ e (.ex A P))
    (hq : Holds (P :: A :: Γ) Q.shift.shift) (hQ : Q.isProp) : Holds Γ Q := fun ρ η hρ => by
  obtain ⟨v, _, u, hu, hv⟩ := h ρ η hρ
  obtain ⟨w, _, hw⟩ := hq (v ⊳ u ⊳ ρ) η ⟨hv, hu, hρ⟩
  simp only [den_shift] at hw
  exact ⟨_, .atom _, (den_prop hQ ρ η w _).mp hw⟩

theorem Has.refine_intro {Γ : Ctx} {a : Tm} {A P : Ty} (ha : Has Γ a A) (hp : Holds Γ (P.inst a))
    (hP : P.isProp) : Has Γ a (A.refine P) := fun ρ η hρ =>
  let ⟨u, eu, hu⟩ := ha ρ η hρ
  let ⟨_, _, hp⟩ := hp ρ η hρ
  ⟨u, eu, u, hu, ⟨u, by simp [Tm.close, Tm.subst, Eval.tm], Ext.refl u⟩,
    (den_prop hP _ η _ _).mp ((den_inst_ext eu η _).mp hp)⟩

theorem Sub.refine_le {Γ : Ctx} {A P : Ty} : Sub Γ (A.refine P) A := by
  intro ρ η hρ v ⟨u, hu, hs, _⟩
  exact den_closed A ρ η hρ.closed u v hu (sing_var0 hs).symm

theorem Holds.refine_elim {Γ : Ctx} {a : Tm} {A P : Ty} (h : Has Γ a (A.refine P)) (hP : P.isProp) :
    Holds Γ (P.inst a) := fun ρ η hρ => by
  obtain ⟨v, ev, u, _, hs, hp⟩ := h ρ η hρ
  have e : Ext v u := sing_var0 hs
  refine ⟨_, .atom _, (den_inst_ext ev η _).mpr ?_⟩
  refine (den_env P (ρ := u ⊳ ρ) (ρ' := v ⊳ ρ) (fun i => by cases i with
    | zero => exact e.symm
    | succ i => exact Ext.refl _) η _).mp ?_
  exact (den_prop hP _ η _ _).mp hp

/-! ## Subtyping -/

theorem Sub.refl (Γ : Ctx) (A : Ty) : Sub Γ A A := fun _ _ _ _ h => h

theorem Sub.trans {Γ : Ctx} {A B C : Ty} (h : Sub Γ A B) (h' : Sub Γ B C) : Sub Γ A C :=
  fun ρ η hρ v hv => h' ρ η hρ v (h ρ η hρ v hv)

theorem Sub.arr {Γ : Ctx} {A A' B B' : Ty} (ha : Sub Γ A' A) (hb : Sub (A' :: Γ) B B') :
    Sub Γ (.arr A B) (.arr A' B') := by
  intro ρ η hρ v ⟨b, e, hf⟩
  refine ⟨b, e, fun u hu => ?_⟩
  obtain ⟨w, ew, hw⟩ := hf u (ha ρ η hρ u hu)
  exact ⟨w, ew, hb (u ⊳ ρ) η ⟨hu, hρ⟩ w hw⟩

theorem Sub.all {Γ : Ctx} {A A' B B' : Ty} (ha : Sub Γ A' A) (hb : Sub (A' :: Γ) B B') :
    Sub Γ (.all A B) (.all A' B') :=
  fun ρ η hρ v hv u hu => hb (u ⊳ ρ) η ⟨hu, hρ⟩ v (hv u (ha ρ η hρ u hu))

theorem Sub.ex {Γ : Ctx} {A A' B B' : Ty} (ha : Sub Γ A A') (hb : Sub (A :: Γ) B B') :
    Sub Γ (.ex A B) (.ex A' B') :=
  fun ρ η hρ v ⟨u, hu, hv⟩ => ⟨u, ha ρ η hρ u hu, hb (u ⊳ ρ) η ⟨hu, hρ⟩ v hv⟩

/-- A dependent pair is included in what its second component is, under its witness. -/
theorem Sub.ex_le {Γ : Ctx} {A B C : Ty} (h : Sub (A :: Γ) B C.shift) : Sub Γ (.ex A B) C :=
  fun ρ η hρ v ⟨u, hu, hv⟩ => by
    have := h (u ⊳ ρ) η ⟨hu, hρ⟩ v hv
    simpa using this

/-- The singleton of a variable is included in its type. -/
theorem Sub.sing_var {Γ : Ctx} {i : Nat} {A C : Ty} (hl : Γ.lookup i = some A) (h : Sub Γ A C) :
    Sub Γ (.sing (.var i)) C := fun ρ η hρ v hv => by
  obtain ⟨w, ew, hvw⟩ := hv
  simp only [Tm.close, Tm.subst] at ew
  cases Eval.tm_iff.mp ew
  exact h ρ η hρ _ (den_closed A ρ η hρ.closed _ _ (hρ.lookup hl) hvw.symm)

theorem Has.and {Γ : Ctx} {e : Tm} {A B : Ty} (ha : Has Γ e A) (hb : Has Γ e B) : Has Γ e (.and A B) :=
  fun ρ η hρ =>
    let ⟨v, ev, hv⟩ := ha ρ η hρ
    let ⟨_, ev', hw⟩ := hb ρ η hρ
    ⟨v, ev, hv, ev.det ev' ▸ hw⟩

end SetTT
