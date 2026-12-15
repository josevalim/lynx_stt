import STT.Semantics
import STT.Congr
import STT.Closed

/-!
# Judgments and rules

A context lists the types of value variables, innermost first; each type refers to the
variables after it. `Sub Γ A B` is inclusion and `Has Γ e A` says that `e` evaluates to a value
of `A`, under every environment satisfying `Γ`. Every rule is a theorem.

Propositions are types that hold for every value or none. They need no new former: `‖A‖`,
"`A` is inhabited", is `⋃ x : A. 1`, and the Boolean operations on such types are classical
connectives.
-/

namespace STT

/-! ## Derived types -/

namespace Ty

/-- `‖A‖`: `A` is inhabited. -/
def ne (A : Ty) : Ty := .big A .any
/-- `⋂ x : A. B`. -/
def all (A B : Ty) : Ty := .not (.big A (.not B))
/-- `A ⊆ B`, as a proposition. -/
def le (A B : Ty) : Ty := .not (.ne (.diff A B))
/-- `x ∈ A`, as a proposition. -/
def mem (x : Nat) (A : Ty) : Ty := .ne (.and (.sing x) A)
/-- Total arrows, derived from partial ones: a closure mapping `A` into `B` that returns on
every argument in `A` (it is not in `{x} → 0`, the closures that never return on `x`). -/
def tarr (A B : Ty) : Ty := .and (.arr A B) (.all A (.not (.arr (.sing 0) .empty)))
/-- `Π x : A. B`: a closure returning a value of `B` on every `x` in `A`. -/
def pi (A B : Ty) : Ty := .and (.arr .empty .any) (.all A (Ty.tarr (.sing 0) B))
/-- Values of rank at most `n`: data and sets of level below `n`. -/
def rank : Nat → Ty
  | 0 => .mu (.or .atoms (.or .ints (.or (.prod (.tvar 0) (.tvar 0)) (.arr .empty .any))))
  | n + 1 => .mu (.or .atoms (.or .ints (.or (.prod (.tvar 0) (.tvar 0)) (.or (.arr .empty .any) (.univ n)))))
/-- The variables below `n` hold program values. -/
def capt : Nat → Ty
  | 0 => .any
  | n + 1 => .and (.mem n (rank 0)) (capt n)
/-- Data: atoms, integers and pairs of data. -/
def dataT : Ty := .mu (.or .atoms (.or .ints (.prod (.tvar 0) (.tvar 0))))
/-- The values accessible for the relation "`y` is below `z`", given as the type `L` of the
`y` in `A` below the variable `0`. -/
def acc (A L : Ty) : Ty :=
  .mu (.big .any (.and (.sing 0) (.le (.and (A.shift.trename Nat.succ) (L.trename Nat.succ)) (.tvar 0))))

end Ty

/-- The type of the values that pass a test. -/
def testTy : Test → Ty
  | .any => .any
  | .atom a => .atom a
  | .atoms => .atoms
  | .int => .ints
  | .prod s t => .prod (testTy s) (testTy t)
  | .fn => .arr .empty .any
  | .or s t => .or (testTy s) (testTy t)
  | .not t => .not (testTy t)

section Lemmas
variable (ρ : Env) (η : TEnv)

@[simp] theorem den_ne (A : Ty) (v : D) : den A.ne ρ η v ↔ ∃ u, den A ρ η u := by
  simp [Ty.ne, den]

@[simp] theorem den_all (A B : Ty) (v : D) :
    den (A.all B) ρ η v ↔ ∀ u, den A ρ η u → den B (u ⊳ ρ) η v := by
  simp [Ty.all, den]

@[simp] theorem den_le (A B : Ty) (v : D) :
    den (A.le B) ρ η v ↔ ∀ u, den A ρ η u → den B ρ η u := by
  simp [Ty.le, den_ne, den]

theorem den_mem {η} (hη : ∀ X, Closed (η X)) (x : Nat) (A : Ty) (v : D) :
    den (Ty.mem x A) ρ η v ↔ den A ρ η (ρ x) := by
  simp only [Ty.mem, den_ne, den_and, den]
  exact ⟨fun ⟨u, e, h⟩ => den_closed A ρ η hη u _ h e, fun h => ⟨_, Ext.refl _, h⟩⟩

/-- **The derived total arrow means what the primitive total arrow meant.** -/
theorem den_tarr (A B : Ty) (v : D) : den (A.tarr B) ρ η v ↔
    (∃ σ b, v = .clo σ b) ∧ ∀ u, den A ρ η u → ∃ w, Apply v u w ∧ den B ρ η w := by
  simp only [Ty.tarr, den_and, den_all, den, cons_zero]
  constructor
  · rintro ⟨⟨hc, hf⟩, ht⟩
    refine ⟨hc, fun u hu => Classical.byContradiction fun hne => ht u hu ⟨hc, fun u' e w hw => ?_⟩⟩
    obtain ⟨w', hw', -⟩ := Apply.congr hw (Ext.refl v) e
    exact hne ⟨w', hw', hf u hu w' hw'⟩
  · rintro ⟨hc, hf⟩
    refine ⟨⟨hc, fun u hu w hw => ?_⟩, fun u hu ⟨_, h⟩ => ?_⟩
    · obtain ⟨w', hw', hB⟩ := hf u hu; cases Apply.det hw hw'; exact hB
    · obtain ⟨w', hw', _⟩ := hf u hu; exact h u (Ext.refl u) w' hw'

theorem den_pi {η} (hη : ∀ X, Closed (η X)) (A B : Ty) (f : D) :
    den (A.pi B) ρ η f ↔
      (∃ σ b, f = .clo σ b) ∧ ∀ u, den A ρ η u → ∃ w, Apply f u w ∧ den B (u ⊳ ρ) η w := by
  simp only [Ty.pi, den_and, den_all, den_tarr, den]
  constructor
  · rintro ⟨⟨hc, -⟩, hf⟩
    exact ⟨hc, fun u hu => (hf u hu).2 u (Ext.refl u)⟩
  · rintro ⟨hc, hf⟩
    refine ⟨⟨hc, fun _ h => h.elim⟩, fun u hu => ⟨hc, fun u' e => ?_⟩⟩
    obtain ⟨w, hw, hB⟩ := hf u hu
    obtain ⟨w', hw', e'⟩ := Apply.congr hw (Ext.refl f) e.symm
    exact ⟨w', hw', den_closed B _ η hη w w' hB e'⟩

theorem den_testTy (t : Test) (v : D) : den (testTy t) ρ η v ↔ t.check v = true := by
  induction t generalizing v with
  | any => simp [testTy, Test.check]
  | atom a =>
    cases v <;> simp [testTy, den, Test.check]
    exact eq_comm
  | atoms => cases v <;> simp [testTy, den, Test.check]
  | int => cases v <;> simp [testTy, den, Test.check]
  | prod s t ihs iht =>
    cases v <;> simp [testTy, den, Test.check, ihs, iht]
    exact ⟨fun ⟨_, _, ⟨h₁, h₂⟩, h⟩ => h₁ ▸ h₂ ▸ h, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
  | fn => cases v <;> simp [testTy, den, Test.check]
  | or s t ihs iht => simp [testTy, den, Test.check, ihs, iht]
  | not t ih => simp [testTy, den, Test.check, ih]

/-- The rank type denotes the values of rank `n`. -/
theorem den_rank (n : Nat) (v : D) : den (Ty.rank n) ρ η v ↔ Rk v n := by
  have hRk : Closed fun v => Rk v n := fun _ _ h e => h.ext e
  cases n with
  | zero =>
    simp only [Ty.rank, den, cons_zero]
    constructor
    · intro h
      refine h _ hRk fun w hw => ?_
      rcases hw with ⟨a, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨⟨σ, b, rfl⟩, -⟩
      · trivial
      · trivial
      · exact ⟨ha, hb⟩
      · trivial
    · intro h X _ hpre
      induction v with
      | atom a => exact hpre _ (.inl ⟨a, rfl⟩)
      | int k => exact hpre _ (.inr (.inl ⟨k, rfl⟩))
      | pair a b iha ihb => exact hpre _ (.inr (.inr (.inl ⟨a, b, rfl, iha h.1, ihb h.2⟩)))
      | clo σ b => exact hpre _ (.inr (.inr (.inr ⟨⟨σ, b, rfl⟩, fun _ h => h.elim⟩)))
      | set => exact h.elim
  | succ m =>
    simp only [Ty.rank, den, cons_zero]
    constructor
    · intro h
      refine h _ hRk fun w hw => ?_
      rcases hw with ⟨a, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨⟨σ, b, rfl⟩, -⟩ | ⟨_, hr⟩
      · trivial
      · trivial
      · exact ⟨ha, hb⟩
      · trivial
      · exact hr
    · intro h X _ hpre
      induction v with
      | atom a => exact hpre _ (.inl ⟨a, rfl⟩)
      | int k => exact hpre _ (.inr (.inl ⟨k, rfl⟩))
      | pair a b iha ihb => exact hpre _ (.inr (.inr (.inl ⟨a, b, rfl, iha h.1, ihb h.2⟩)))
      | clo σ b => exact hpre _ (.inr (.inr (.inr (.inl ⟨⟨σ, b, rfl⟩, fun _ h => h.elim⟩))))
      | set => exact hpre _ (.inr (.inr (.inr (.inr ⟨trivial, h⟩))))

/-- Data types denote data. -/
theorem den_dataT {v : D} (h : den Ty.dataT ρ η v) : v.isData = true := by
  refine h (fun w => w.isData = true) (fun v w hv e => by rw [Ext.data e hv]; exact hv) fun w hw => ?_
  rcases hw with ⟨a, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, rfl, ha, hb⟩
  · rfl
  · rfl
  · simp only [D.isData, Bool.and_eq_true]; exact ⟨ha, hb⟩

/-- Program values (Elixir's `term()`): the values of rank 0, which contain no sets. -/
theorem rk_zero_setFree : ∀ {v : D}, Rk v 0 → v.setFree
  | .atom _, _ | .int _, _ | .clo _ _, _ => trivial
  | .pair _ _, h => ⟨rk_zero_setFree h.1, rk_zero_setFree h.2⟩
  | .set _ _, h => h.elim

end Lemmas

/-! ## Contexts and judgments -/

abbrev Ctx := List Ty

def Good : Ctx → Env → Prop
  | [], _ => True
  | A :: Γ, ρ => den A (fun i => ρ (i + 1)) η₀ (ρ 0) ∧ Good Γ (fun i => ρ (i + 1))

theorem env_eta (ρ : Env) : ρ = ρ 0 ⊳ fun i => ρ (i + 1) := by
  funext i; cases i <;> rfl

/-- The type of variable `i`, moved into the whole context. -/
def lookup : Ctx → Nat → Ty
  | [], _ => .any
  | A :: _, 0 => A.shift
  | _ :: Γ, i + 1 => (lookup Γ i).shift

theorem Good.lookup {Γ : Ctx} {ρ : Env} (h : Good Γ ρ) (i : Nat) : den (lookup Γ i) ρ η₀ (ρ i) := by
  induction Γ generalizing ρ i with
  | nil => exact fun h => h
  | cons A Γ ih =>
    rw [env_eta ρ]
    cases i with
    | zero => exact (den_shift _ _ _ _ _).2 h.1
    | succ i => exact (den_shift _ _ _ _ _).2 (ih h.2 i)

/-- Refine the type of variable `x` by a type without value variables. -/
def refine : Ctx → Nat → Ty → Ctx
  | [], _, _ => []
  | A :: Γ, 0, T => .and A T :: Γ
  | A :: Γ, x + 1, T => A :: refine Γ x T

def Sub (Γ : Ctx) (A B : Ty) : Prop := ∀ ρ, Good Γ ρ → ∀ v, den A ρ η₀ v → den B ρ η₀ v

def Has (Γ : Ctx) (e : Tm) (A : Ty) : Prop := ∀ ρ, Good Γ ρ → ∃ v, Eval ρ e v ∧ den A ρ η₀ v

/-- A proposition holds: it is the whole domain. -/
def Holds (Γ : Ctx) (P : Ty) : Prop := Sub Γ .any P

/-! ## Inclusion -/

namespace Sub
variable {Γ : Ctx}

theorem refl (A : Ty) : Sub Γ A A := fun _ _ _ h => h

theorem trans {A B C : Ty} (h₁ : Sub Γ A B) (h₂ : Sub Γ B C) : Sub Γ A C :=
  fun ρ hρ v h => h₂ ρ hρ v (h₁ ρ hρ v h)

/-- Introduction of `⋃`: the union contains the instance at every member of the domain. -/
theorem big_intro {x : Nat} {A B : Ty} (h : Sub Γ (.sing x) A) : Sub Γ (B.inst x) (.big A B) :=
  fun ρ hρ v hv => ⟨ρ x, h ρ hρ _ (Ext.refl _), (den_inst B x ρ η₀ v).1 hv⟩

/-- Elimination of `⋃`: it is the least upper bound of its instances. -/
theorem big_elim {A B C : Ty} (h : Sub (A :: Γ) B C.shift) : Sub Γ (.big A B) C :=
  fun ρ hρ v ⟨u, hu, hv⟩ => (den_shift C u ρ η₀ v).1 (h (u ⊳ ρ) ⟨hu, hρ⟩ v hv)

/-- The value of a variable belongs to its type. -/
theorem sing_lookup (x : Nat) : Sub Γ (.sing x) (lookup Γ x) :=
  fun ρ hρ _ e => den_closed _ ρ η₀ η₀_closed _ _ (hρ.lookup x) e.symm

/-- Singletons are atoms: a singleton meeting a type is included in it. -/
theorem sing_atom (x : Nat) (A : Ty) : Sub Γ (.and (.sing x) (.mem x A)) A := by
  intro ρ _ v hv
  rw [den_and, den_mem ρ η₀_closed] at hv
  exact den_closed A ρ η₀ η₀_closed _ _ hv.2 hv.1.symm

/-- Leibniz rewriting, anywhere in a type. -/
theorem rewrite {x y : Nat} (B : Ty) (h : Sub Γ (.sing x) (.sing y)) : Sub Γ (B.inst x) (B.inst y) := by
  intro ρ hρ v hv
  have e : Ext (ρ x) (ρ y) := h ρ hρ _ (Ext.refl _)
  rw [den_inst] at hv ⊢
  refine (den_env B _ _ η₀ ?_ v).1 hv
  intro i; cases i with
  | zero => exact e
  | succ => exact Ext.refl _

/-- Extensionality of sets. -/
theorem set_ext {x y : Nat} {n m : Nat} (hx : Sub Γ (.sing x) (.univ n)) (hy : Sub Γ (.sing y) (.univ m))
    (h₁ : Sub Γ (.el x) (.el y)) (h₂ : Sub Γ (.el y) (.el x)) : Sub Γ (.sing x) (.sing y) := by
  intro ρ hρ v e
  refine e.trans (ext_of_mem (hx ρ hρ _ (Ext.refl _)).1 (hy ρ hρ _ (Ext.refl _)).1 fun m => ?_)
  exact ⟨h₁ ρ hρ m, h₂ ρ hρ m⟩

/-- Universes are cumulative. -/
theorem univ_succ (n : Nat) : Sub Γ (.univ n) (.univ (n + 1)) :=
  fun _ _ _ ⟨hs, hr⟩ => ⟨hs, hr.succ⟩

/-- The sets of level `n` have rank `n + 1`. -/
theorem univ_rank (n : Nat) : Sub Γ (.univ n) (Ty.rank (n + 1)) :=
  fun ρ _ v ⟨_, hr⟩ => (den_rank ρ η₀ _ v).2 hr

/-- The members of a set of level `n` have rank `n`. -/
theorem el_rank {x n : Nat} (h : Sub Γ (.sing x) (.univ n)) : Sub Γ (.el x) (Ty.rank n) := by
  intro ρ hρ v hv
  rw [den_rank]
  obtain ⟨_, hr⟩ := h ρ hρ _ (Ext.refl _)
  simp only [den] at hv
  generalize ρ x = s at hr hv
  cases s with
  | set α f => obtain ⟨a, e⟩ := hv; exact (hr a).ext e.symm
  | _ => simp [Mem] at hv

/-- **Comprehension.** A type of rank `n` is the set of members of a set of level `n`. -/
theorem compr {T : Ty} {n : Nat} (h : Sub Γ T (Ty.rank n)) :
    Holds Γ (.big (.univ n) (.and (.le (.el 0) T.shift) (.le T.shift (.el 0)))) := by
  intro ρ hρ v _
  obtain ⟨s, hs, hr, hm⟩ := comprehension (den_closed T ρ η₀ η₀_closed) n
    fun v hv => (den_rank ρ η₀ n v).1 (h ρ hρ v hv)
  refine ⟨s, ⟨hs, hr⟩, ?_⟩
  simp only [den_and, den_le, den_shift]
  exact ⟨fun u hu => (hm u).1 hu, fun u hu => (hm u).2 hu⟩

theorem fold {A : Ty} (hA : A.pol true 0 = true) : Sub Γ (A.open1 (.mu A)) (.mu A) :=
  fun ρ _ v h => mu_fold hA ρ η₀ v h

theorem unfold {A : Ty} (hA : A.pol true 0 = true) : Sub Γ (.mu A) (A.open1 (.mu A)) :=
  fun ρ _ v h => mu_unfold hA ρ η₀_closed v h

/-- Park induction: the least fixpoint is below every prefixpoint. -/
theorem park {A P : Ty} (h : Sub Γ (A.open1 P) P) : Sub Γ (.mu A) P :=
  fun ρ hρ v hv => mu_park ρ η₀_closed (h ρ hρ) v hv

end Sub

/-! ## Programs -/

namespace Has
variable {Γ : Ctx}

theorem sub {e : Tm} {A B : Ty} (h : Has Γ e A) (hs : Sub Γ A B) : Has Γ e B := by
  intro ρ hρ
  obtain ⟨v, hv, hA⟩ := h ρ hρ
  exact ⟨v, hv, hs ρ hρ v hA⟩

/-- A program has the intersection of its types, since evaluation is deterministic. -/
theorem inter {e : Tm} {A B : Ty} (h₁ : Has Γ e A) (h₂ : Has Γ e B) : Has Γ e (.and A B) := by
  intro ρ hρ
  obtain ⟨v, hv, hA⟩ := h₁ ρ hρ
  obtain ⟨w, hw, hB⟩ := h₂ ρ hρ
  cases hv.det hw
  exact ⟨v, hv, (den_and _ _ _ _ _).2 ⟨hA, hB⟩⟩

theorem var (x : Nat) : Has Γ (.var x) (.sing x) :=
  fun ρ _ => ⟨ρ x, .var ρ x, Ext.refl _⟩

theorem atom (a : String) : Has Γ (.atom a) (.atom a) :=
  fun ρ _ => ⟨_, .atom ρ a, rfl⟩

theorem int (n : Int) : Has Γ (.int n) (.num n) :=
  fun ρ _ => ⟨_, .int ρ n, rfl⟩

theorem pair {a b : Tm} {A B : Ty} (ha : Has Γ a A) (hb : Has Γ b B) : Has Γ (.pair a b) (.prod A B) := by
  intro ρ hρ
  obtain ⟨v, hv, hA⟩ := ha ρ hρ
  obtain ⟨w, hw, hB⟩ := hb ρ hρ
  exact ⟨_, .pair hv hw, v, w, rfl, hA, hB⟩

theorem fst {a : Tm} {A B : Ty} (h : Has Γ a (.prod A B)) : Has Γ (.fst a) A := by
  intro ρ hρ
  obtain ⟨_, hv, v, w, rfl, hA, _⟩ := h ρ hρ
  exact ⟨v, .fst hv, hA⟩

theorem snd {a : Tm} {A B : Ty} (h : Has Γ a (.prod A B)) : Has Γ (.snd a) B := by
  intro ρ hρ
  obtain ⟨_, hv, v, w, rfl, _, hB⟩ := h ρ hρ
  exact ⟨w, .snd hv, hB⟩

theorem app {f a : Tm} {A B : Ty} (hf : Has Γ f (Ty.tarr A B)) (ha : Has Γ a A) : Has Γ (.app f a) B := by
  intro ρ hρ
  obtain ⟨c, hc, hT⟩ := hf ρ hρ
  obtain ⟨⟨τ, b, rfl⟩, hfun⟩ := (den_tarr _ _ A B _).1 hT
  obtain ⟨u, hu, hA⟩ := ha ρ hρ
  obtain ⟨w, hw, hB⟩ := hfun u hA
  exact ⟨w, .app hc hu hw, hB⟩

/-- Dependent application: the result is in `B` at the value of the argument. -/
theorem app_pi {f a : Tm} {A B : Ty} (hf : Has Γ f (A.pi B)) (ha : Has Γ a A) :
    Has Γ (.app f a) (.big A B) := by
  intro ρ hρ
  obtain ⟨c, hc, hpi⟩ := hf ρ hρ
  rw [den_pi ρ η₀_closed] at hpi
  obtain ⟨⟨τ, b, rfl⟩, hfun⟩ := hpi
  obtain ⟨u, hu, hA⟩ := ha ρ hρ
  obtain ⟨w, hw, hB⟩ := hfun u hA
  exact ⟨w, .app hc hu hw, u, hA, hB⟩

/-- Occurrence typing: each branch of a test on a variable knows the outcome. -/
theorem case {x : Nat} {t : Test} {e₁ e₂ : Tm} {C : Ty}
    (h₁ : Has (refine Γ x (testTy t)) e₁ C) (h₂ : Has (refine Γ x (.not (testTy t))) e₂ C) :
    Has Γ (.case (.var x) t e₁ e₂) C := by
  have good : ∀ (T : Ty), (∀ ρ ρ' v, den T ρ η₀ v → den T ρ' η₀ v) →
      ∀ Γ x ρ, Good Γ ρ → den T ρ η₀ (ρ x) → Good (refine Γ x T) ρ := by
    intro T hT Γ
    induction Γ with
    | nil => intros; trivial
    | cons A Γ ih =>
      intro x ρ hρ hx
      cases x with
      | zero => exact ⟨(den_and _ _ _ _ _).2 ⟨hρ.1, hT _ _ _ hx⟩, hρ.2⟩
      | succ x => exact ⟨hρ.1, ih x _ hρ.2 (hT _ _ _ hx)⟩
  have closed : ∀ (t : Test) ρ ρ' v, den (testTy t) ρ η₀ v → den (testTy t) ρ' η₀ v := by
    intro t ρ ρ' v h; rw [den_testTy] at h ⊢; exact h
  intro ρ hρ
  cases hc : t.check (ρ x) with
  | true =>
    have hx : den (testTy t) ρ η₀ (ρ x) := (den_testTy ρ η₀ t _).2 hc
    obtain ⟨w, hw, hC⟩ := h₁ ρ (good _ (closed t) Γ x ρ hρ hx)
    exact ⟨w, .caseT (.var ρ x) hc hw, hC⟩
  | false =>
    have hx : den (.not (testTy t)) ρ η₀ (ρ x) := by
      simp only [den]; rw [den_testTy]; simp [hc]
    have hcl : ∀ ρ ρ' v, den (.not (testTy t)) ρ η₀ v → den (.not (testTy t)) ρ' η₀ v := by
      intro ρ ρ' v h h'; exact h (closed t _ _ _ h')
    obtain ⟨w, hw, hC⟩ := h₂ ρ (good _ hcl Γ x ρ hρ hx)
    exact ⟨w, .caseF (.var ρ x) hc hw, hC⟩

theorem capt_setFree {n : Nat} (h : Sub Γ .any (Ty.capt n)) (ρ : Env) (hρ : Good Γ ρ) :
    ∀ i, i < n → (ρ i).setFree := by
  have hv := h ρ hρ (.atom "x") (fun h => h)
  clear h
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Ty.capt, den_and] at hv
    intro i hi
    rcases Nat.lt_or_ge i n with hl | hl
    · exact ih hv.2 i hl
    · obtain rfl : i = n := by omega
      exact rk_zero_setFree ((den_rank ρ η₀ 0 _).1 ((den_mem ρ η₀_closed i _ _).1 hv.1))

/-- A closure's body runs in the captured environment, which agrees with the real one on the
program-valued variables the body can see. -/
theorem body_proj {ρ : Env} {n : Nat} {b : Tm} (hc : b.closedAt (n + 2) = true)
    (hsf : ∀ i, i < n → (ρ i).setFree) (u c : D) {w : D} (h : Eval (u ⊳ c ⊳ ρ) b w) :
    ∃ w', Eval (u ⊳ c ⊳ embE (toPVE ρ)) b w' ∧ Ext w w' := by
  obtain ⟨w', h', r⟩ := Eval.rel h (u ⊳ c ⊳ embE (toPVE ρ)) (n + 2) hc fun i hi => by
    match i with
    | 0 => exact .refl _
    | 1 => exact .refl _
    | i + 2 =>
      show Rel (ρ i) (ρ i).toPV.emb
      rw [D.emb_toPV (hsf i (by omega))]
      exact .refl _
  exact ⟨w', h', r.ext⟩

/-- A non-recursive function applied to an argument: `let x = a in b`. In `b`, variable `0`
is `x`, variable `1` is the (unused) function itself, and `i + 2` is variable `i` of `Γ`. The
variables the body can see hold program values, since closures capture only those. -/
theorem letIn {a b : Tm} {A B : Ty} {n : Nat} (hc : b.closedAt (n + 2) = true)
    (hcap : Sub Γ .any (Ty.capt n)) (ha : Has Γ a A)
    (hb : Has (A.shift :: .arr .empty .any :: Γ) b (B.rename (Ty.up Nat.succ))) :
    Has Γ (.app (.fix b) a) (.big A B) := by
  intro ρ hρ
  have hsf := capt_setFree hcap ρ hρ
  obtain ⟨u, hu, hA⟩ := ha ρ hρ
  have hgood : Good (A.shift :: .arr .empty .any :: Γ) (u ⊳ .clo (toPVE ρ) b ⊳ ρ) :=
    ⟨(den_shift _ _ _ _ _).2 hA, ⟨⟨_, b, rfl⟩, fun _ h => h.elim⟩, hρ⟩
  obtain ⟨w, hw, hB⟩ := hb _ hgood
  obtain ⟨w', hw', e⟩ := body_proj hc hsf u _ hw
  refine ⟨w', .app (.fix ρ b) hu hw', u, hA, ?_⟩
  rw [den_rename] at hB
  have : (u ⊳ D.clo (toPVE ρ) b ⊳ ρ) ∘ Ty.up Nat.succ = u ⊳ ρ := by funext i; cases i <;> rfl
  rw [this] at hB
  exact den_closed B _ η₀ η₀_closed _ _ hB e

/-- The induction hypothesis of a recursive function, in the context `z :: f :: Γ`: `f`
returns a value of `B` on every `y` of `A` below `z`, as given by `L`. -/
def recHyp (A L B : Ty) : Ty :=
  .mem 1 (.all (.and (A.rename (· + 2)) (L.rename (Ty.up Nat.succ)))
    (Ty.tarr (.sing 0) (B.rename (Ty.up (· + 2)))))

/-- **Recursion.** `fix b` is a function on `A` when every element of `A` is accessible for
the relation `L`, and the body returns a value of `B` assuming that the recursive calls on
elements below the argument do. In the body, variable `0` is the argument, which carries the
induction hypothesis in its type, and variable `1` is the function itself. -/
theorem fix {b : Tm} {A L B : Ty} {n : Nat} (hc : b.closedAt (n + 2) = true)
    (hcap : Sub Γ .any (Ty.capt n)) (hacc : Sub Γ A (Ty.acc A L))
    (hb : Has (.big A.shift (.and (.sing 0) (recHyp A L B)) :: .arr .empty .any :: Γ) b
      (B.rename (Ty.up Nat.succ))) :
    Has Γ (.fix b) (A.pi B) := by
  intro ρ hρ
  have hsf := capt_setFree hcap ρ hρ
  refine ⟨_, .fix ρ b, (den_pi ρ η₀_closed A B _).2 ⟨⟨_, b, rfl⟩, ?_⟩⟩
  let c := D.clo (toPVE ρ) b
  let P : D → Prop := fun u => ∀ u', Ext u u' → den A ρ η₀ u' →
    ∃ w, Apply c u' w ∧ den B (u' ⊳ ρ) η₀ w
  have hP : Closed P := fun u v hu e u' e' => hu u' (e.trans e')
  suffices ∀ u, den (Ty.acc A L) ρ η₀ u → P u from
    fun u hu => this u (hacc ρ hρ u hu) u (Ext.refl u) hu
  intro u hu
  refine hu P hP fun z hz u' e hA => ?_
  obtain ⟨z₀, -, hz⟩ := hz
  rw [den_and, den_le] at hz
  obtain ⟨ez, hbelow⟩ := hz
  have eu : Ext u' z₀ := e.symm.trans ez
  have below : ∀ y, den A ρ η₀ y → den L (z₀ ⊳ ρ) η₀ y → P y := by
    intro y hyA hyL
    refine hbelow y ((den_and _ _ _ _ _).2 ⟨?_, ?_⟩)
    · rw [den_trename, den_shift]; exact hyA
    · rw [den_trename]; exact hyL
  have up₁ : (u' ⊳ c ⊳ ρ) ∘ Ty.up Nat.succ = u' ⊳ ρ := by funext i; cases i <;> rfl
  have hgood : Good (.big A.shift (.and (.sing 0) (recHyp A L B)) :: .arr .empty .any :: Γ)
      (u' ⊳ c ⊳ ρ) := by
    refine ⟨⟨u', (den_shift _ _ _ _ _).2 hA, ?_⟩, ⟨⟨_, b, rfl⟩, fun _ h => h.elim⟩, hρ⟩
    change den (.and (.sing 0) (recHyp A L B)) (u' ⊳ c ⊳ ρ) η₀ u'
    rw [den_and, recHyp, den_mem _ η₀_closed, den_all]
    refine ⟨Ext.refl _, fun y hy => ?_⟩
    rw [den_and, den_rename, den_rename, up₁] at hy
    have hyA : den A ρ η₀ y := hy.1
    have hyL : den L (z₀ ⊳ ρ) η₀ y := by
      refine (den_env L _ _ η₀ ?_ y).1 hy.2
      intro i; cases i with
      | zero => exact eu
      | succ => exact Ext.refl _
    rw [den_tarr]; simp only [den]
    refine ⟨⟨_, b, rfl⟩, fun y' ey => ?_⟩
    obtain ⟨w, hw, hB⟩ := below y hyA hyL y' ey.symm (den_closed A ρ η₀ η₀_closed _ _ hyA ey.symm)
    refine ⟨w, hw, ?_⟩
    rw [den_rename]
    have : (y ⊳ u' ⊳ c ⊳ ρ) ∘ Ty.up (· + 2) = y ⊳ ρ := by funext i; cases i <;> rfl
    rw [this]
    refine (den_env B _ _ η₀ ?_ w).1 hB
    intro i; cases i with
    | zero => exact ey
    | succ => exact Ext.refl _
  obtain ⟨w, hw, hB⟩ := hb _ hgood
  rw [den_rename, up₁] at hB
  obtain ⟨w', hw', e⟩ := body_proj hc hsf u' c hw
  exact ⟨w', hw', den_closed B _ η₀ η₀_closed _ _ hB e⟩

end Has

end STT
