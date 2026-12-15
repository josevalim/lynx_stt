import STT.Programs

/-!
# Arithmetic

Types do not contain arithmetic terms, but they name closed programs. The constant
`primC p = fn p -> fst(p) op snd(p)` turns a primitive into a function on pairs, and arithmetic
facts are statements about what it returns: `x ≤ y` says that `primC le` maps `{(x, y)}` to
`true`. These atoms are ordinary propositions of the core.

`Sub.linarith` decides linear consequences of such facts by certificates: a nonnegative
combination of the hypotheses and the negated goal whose variables cancel and whose constant is
negative.
-/

namespace STT

/-- A binary primitive as a function on pairs. -/
def primC (p : Prim) : Tm := .fix (.prim p (.fst (.var 0)) (.snd (.var 0)))

theorem apply_primC {p : Prim} {σ : Nat → PV} {u w : D} :
    Apply (.clo σ (.prim p (.fst (.var 0)) (.snd (.var 0)))) u w ↔ ∃ A B, u = .pair A B ∧ primOp p A B = some w := by
  constructor
  · intro h
    cases h with
    | prim ha hb hp =>
      cases ha with
      | fst h₁ =>
        cases hb with
        | snd h₂ =>
          have e₁ := Eval.det (Eval.var _ 0) h₁
          have e₂ := Eval.det (Eval.var _ 0) h₂
          simp only [cons_zero] at e₁ e₂
          subst e₁
          simp only [D.pair.injEq] at e₂
          obtain ⟨rfl, rfl⟩ := e₂
          exact ⟨_, _, rfl, hp⟩
  · rintro ⟨A, B, rfl, hp⟩
    exact .prim (.fst (.var _ 0)) (.snd (.var _ 0)) hp

/-- The primitives that only accept integers. -/
def Prim.intOnly : Prim → Bool
  | .add | .sub | .mul | .lt | .le => true
  | .eqv => false

theorem primOp_int {p : Prim} (hp : p.intOnly = true) {A B w : D} (h : primOp p A B = some w) :
    ∃ m n, A = .int m ∧ B = .int n := by
  cases p <;> simp [Prim.intOnly] at hp <;> cases A <;> cases B <;> simp [primOp] at h <;> exact ⟨_, _, rfl, rfl⟩

/-- What the constant of an integer primitive does on a pair of variables. -/
theorem den_primC {p : Prim} (hp : p.intOnly = true) (x y : Nat) (T : Ty) (ρ : Env) {η : TEnv}
    (hη : ∀ X, Closed (η X)) (v : D) :
    den ((Ty.val (primC p)).le (Ty.tarr (.prod (.sing x) (.sing y)) T)) ρ η v ↔
      ∃ w, primOp p (ρ x) (ρ y) = some w ∧ den T ρ η w := by
  rw [den_le]
  let c := D.clo (fun _ => default) (.prim p (.fst (.var 0)) (.snd (.var 0)))
  have hc : den (.val (primC p)) ρ η c := ⟨c, .fix _ _, Ext.refl _⟩
  constructor
  · intro h
    obtain ⟨-, hf⟩ := (den_tarr _ _ _ _ _).1 (h c hc)
    obtain ⟨w, hw, hT⟩ := hf (.pair (ρ x) (ρ y)) ⟨_, _, rfl, Ext.refl _, Ext.refl _⟩
    obtain ⟨A, B, e, hp'⟩ := apply_primC.1 hw
    cases e
    exact ⟨w, hp', hT⟩
  · rintro ⟨w, hw, hT⟩ c' ⟨c₀, hc₀, e⟩
    cases hc₀
    refine den_closed _ ρ η hη c _ ?_ e.symm
    rw [den_tarr]
    refine ⟨⟨_, _, rfl⟩, fun u ⟨a, b, hu, ha, hb⟩ => ⟨w, ?_, hT⟩⟩
    subst hu
    obtain ⟨m, n, hm, hn⟩ := primOp_int hp hw
    have ha' : Ext a (ρ x) := ha
    have hb' : Ext b (ρ y) := hb
    rw [hm] at ha'; rw [hn] at hb'
    rw [Ext.int_iff.1 ha'.symm, Ext.int_iff.1 hb'.symm]
    exact apply_primC.2 ⟨_, _, rfl, by rw [← hm, ← hn]; exact hw⟩

/-! ## Atoms -/

def boolAtom (b : Bool) : Ty := .atom (if b then "true" else "false")

/-- Arithmetic atoms over variables. -/
inductive Atom where
  /-- `p x y` returns `b`, for `p` a comparison. -/
  | cmp (p : Prim) (b : Bool) (x y : Nat)
  /-- `z = p x y`, for `p` an addition or subtraction. -/
  | op (p : Prim) (x y z : Nat)
  /-- `x = n`. -/
  | num (x : Nat) (n : Int)
  deriving DecidableEq, Repr

def Atom.ty : Atom → Ty
  | .cmp p b x y => (Ty.val (primC p)).le (Ty.tarr (.prod (.sing x) (.sing y)) (boolAtom b))
  | .op p x y z => (Ty.val (primC p)).le (Ty.tarr (.prod (.sing x) (.sing y)) (.sing z))
  | .num x n => (Ty.sing x).le (.num n)

def Atom.wf : Atom → Bool
  | .cmp p _ _ _ => p == .le || p == .lt
  | .op p _ _ _ => p == .add || p == .sub
  | .num _ _ => true

def Atom.vars : Atom → List Nat
  | .cmp _ _ x y => [x, y]
  | .op _ x y z => [x, y, z]
  | .num x _ => [x]

def Atom.holds (ρ : Env) : Atom → Prop
  | .cmp p b x y => primOp p (ρ x) (ρ y) = some (D.ofBool b)
  | .op p x y z => ∃ w, primOp p (ρ x) (ρ y) = some w ∧ Ext w (ρ z)
  | .num x n => ρ x = .int n

theorem den_boolAtom (b : Bool) (ρ : Env) (η : TEnv) (w : D) : den (boolAtom b) ρ η w ↔ w = D.ofBool b := by
  cases b <;> rfl

theorem den_atom {a : Atom} (hw : a.wf = true) (ρ : Env) {η : TEnv} (hη : ∀ X, Closed (η X)) (v : D) :
    den a.ty ρ η v ↔ a.holds ρ := by
  cases a with
  | cmp p b x y =>
    have hp : p.intOnly = true := by
      simp only [Atom.wf, Bool.or_eq_true, beq_iff_eq] at hw; rcases hw with rfl | rfl <;> rfl
    rw [Atom.ty, den_primC hp x y _ ρ hη]
    simp only [den_boolAtom, Atom.holds]
    exact ⟨fun ⟨w, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩
  | op p x y z =>
    have hp : p.intOnly = true := by
      simp only [Atom.wf, Bool.or_eq_true, beq_iff_eq] at hw; rcases hw with rfl | rfl <;> rfl
    rw [Atom.ty, den_primC hp x y _ ρ hη]
    rfl
  | num x n =>
    simp only [Atom.ty, den_le, den, Atom.holds]
    constructor
    · intro h; exact h _ (Ext.refl _)
    · intro h u e; rw [h] at e; exact Ext.int_iff.1 (show Ext u (.int n) from e).symm ▸ rfl

/-! ## Linear forms -/

/-- `Σ cᵢ xᵢ + const`, over variables. -/
structure Lin where
  atoms : List (Nat × Int)
  const : Int
  deriving Repr

def Lin.insert : Nat × Int → List (Nat × Int) → List (Nat × Int)
  | ac, [] => [ac]
  | ac, bd :: l => if ac.1 == bd.1 then (bd.1, ac.2 + bd.2) :: l else bd :: Lin.insert ac l

def Lin.add (e f : Lin) : Lin := ⟨f.atoms.foldr Lin.insert e.atoms, e.const + f.const⟩

def Lin.scale (k : Int) (e : Lin) : Lin := ⟨e.atoms.map fun ac => (ac.1, k * ac.2), k * e.const⟩

def Lin.evalL (f : Nat → Int) (l : List (Nat × Int)) : Int := (l.map fun ac => ac.2 * f ac.1).sum

def Lin.eval (f : Nat → Int) (e : Lin) : Int := Lin.evalL f e.atoms + e.const

theorem Lin.evalL_insert (f : Nat → Int) (ac : Nat × Int) :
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

theorem Lin.eval_add (f : Nat → Int) (e g : Lin) : (e.add g).eval f = e.eval f + g.eval f := by
  simp only [Lin.add, Lin.eval]
  suffices ∀ l m, Lin.evalL f (List.foldr Lin.insert m l) = Lin.evalL f m + Lin.evalL f l by
    rw [this]; omega
  intro l m
  induction l with
  | nil => simp [Lin.evalL]
  | cons ac l ih =>
    simp only [List.foldr_cons, Lin.evalL_insert, ih]
    simp only [Lin.evalL, List.map_cons, List.sum_cons]; omega

theorem Lin.eval_scale (f : Nat → Int) (k : Int) (e : Lin) : (e.scale k).eval f = k * e.eval f := by
  simp only [Lin.scale, Lin.eval, Lin.evalL, List.map_map]
  rw [Int.mul_add]
  congr 1
  induction e.atoms with
  | nil => simp
  | cons ac l ih => simp only [List.map_cons, List.sum_cons, Function.comp, ih]; rw [Int.mul_add, Int.mul_assoc]

theorem Lin.evalL_zero (f : Nat → Int) : ∀ l : List (Nat × Int), l.all (fun ac => ac.2 == 0) = true →
    Lin.evalL f l = 0
  | [] => fun _ => rfl
  | ac :: l => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]
    intro ⟨h, hl⟩
    simp only [Lin.evalL, List.map_cons, List.sum_cons, h, Int.zero_mul, Int.zero_add]
    exact Lin.evalL_zero f l hl

/-- The constraints `e ≥ 0` that an atom gives. -/
def Atom.lins : Atom → List Lin
  | .cmp .le true x y => [⟨[(y, 1), (x, -1)], 0⟩]
  | .cmp .le false x y => [⟨[(x, 1), (y, -1)], -1⟩]
  | .cmp .lt true x y => [⟨[(y, 1), (x, -1)], -1⟩]
  | .cmp .lt false x y => [⟨[(x, 1), (y, -1)], 0⟩]
  | .op .add x y z => [⟨[(z, 1), (x, -1), (y, -1)], 0⟩, ⟨[(x, 1), (y, 1), (z, -1)], 0⟩]
  | .op .sub x y z => [⟨[(z, 1), (x, -1), (y, 1)], 0⟩, ⟨[(x, 1), (y, -1), (z, -1)], 0⟩]
  | .num x n => [⟨[(x, 1)], -n⟩, ⟨[(x, -1)], n⟩]
  | _ => []

/-- The integer value of a variable. -/
def ival (ρ : Env) (i : Nat) : Int :=
  match ρ i with
  | .int n => n
  | _ => 0

theorem Atom.lins_sound {a : Atom} {ρ : Env} (h : a.holds ρ) : ∀ e ∈ a.lins, 0 ≤ e.eval (ival ρ) := by
  cases a with
  | cmp p b x y =>
    simp only [Atom.holds] at h
    cases p <;> cases b <;> simp only [Atom.lins, List.not_mem_nil, false_imp_iff, implies_true,
      List.mem_singleton, forall_eq] <;>
      simp only [Lin.eval, Lin.evalL, ival, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
      (revert h; cases ρ x <;> cases ρ y <;> simp [primOp, D.ofBool] <;> omega)
  | op p x y z =>
    simp only [Atom.holds] at h
    obtain ⟨w, hw, e⟩ := h
    cases p <;> simp only [Atom.lins, List.not_mem_nil, false_imp_iff, implies_true]
    all_goals
      obtain ⟨m, n, hm, hn⟩ := primOp_int rfl hw
      rw [hm, hn] at hw
      simp only [primOp, Option.some.injEq] at hw
      subst hw
      have hz := Ext.int_iff.1 e
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Lin.eval, Lin.evalL, ival, hm, hn, hz, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      omega
  | num x n =>
    simp only [Atom.holds] at h
    simp only [Atom.lins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Lin.eval, Lin.evalL, ival, h, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

/-- The combination of constraints with nonnegative coefficients. -/
def Lin.combo : List Nat → List Lin → Lin
  | k :: ks, e :: es => (Lin.combo ks es).add (e.scale k)
  | _, _ => ⟨[], 0⟩

theorem Lin.combo_nonneg (f : Nat → Int) : ∀ (ks : List Nat) (es : List Lin), (∀ e ∈ es, 0 ≤ e.eval f) →
    0 ≤ (Lin.combo ks es).eval f
  | k :: ks, e :: es, h => by
    simp only [Lin.combo, Lin.eval_add, Lin.eval_scale]
    have h₁ := h e List.mem_cons_self
    have h₂ := Lin.combo_nonneg f ks es fun e' he => h e' (List.mem_cons_of_mem _ he)
    have : 0 ≤ (k : Int) * e.eval f := Int.mul_nonneg (Int.natCast_nonneg k) h₁
    omega
  | [], _, _ => by simp [Lin.combo, Lin.eval, Lin.evalL]
  | _ :: _, [], _ => by simp [Lin.combo, Lin.eval, Lin.evalL]

/-- A certificate: the combination has no variables and a negative constant. -/
def certOK (es : List Lin) (ks : List Nat) : Bool :=
  let c := Lin.combo ks es
  c.atoms.all (fun ac => ac.2 == 0) && decide (c.const < 0)

theorem certOK_sound {es : List Lin} {ks : List Nat} (h : certOK es ks = true) (f : Nat → Int)
    (hes : ∀ e ∈ es, 0 ≤ e.eval f) : False := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have := Lin.combo_nonneg f ks es hes
  simp only [Lin.eval, Lin.evalL_zero f _ h.1] at this
  omega

/-- The negation of a comparison. -/
def Atom.neg : Atom → Atom
  | .cmp p b x y => .cmp p (!b) x y
  | a => a

/-- The conditions of the `linarith` rule, checked by the kernel. -/
def linarithOK (Φ : List (Ty × Ty)) (hs : List Atom) (g : Atom) (ks : List Nat) : Bool :=
  (match g with
    | .cmp p _ x y => (p == .le || p == .lt) && hs.any (fun h => h.vars.contains x) && hs.any (fun h => h.vars.contains y)
    | _ => false) &&
  hs.all (fun h => h.wf && Φ.contains (.any, h.ty)) &&
  certOK (hs.flatMap Atom.lins ++ g.neg.lins) ks

theorem holds_int {a : Atom} (hw : a.wf = true) {ρ : Env} (h : a.holds ρ) :
    ∀ x ∈ a.vars, ∃ n, ρ x = .int n := by
  cases a with
  | cmp p b x y =>
    have hp : p.intOnly = true := by
      simp only [Atom.wf, Bool.or_eq_true, beq_iff_eq] at hw; rcases hw with rfl | rfl <;> rfl
    obtain ⟨m, n, hm, hn⟩ := primOp_int hp h
    simp only [Atom.vars, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact ⟨m, hm⟩
    · exact ⟨n, hn⟩
  | op p x y z =>
    have hp' : p = .add ∨ p = .sub := by simpa [Atom.wf] using hw
    have hp : p.intOnly = true := by rcases hp' with rfl | rfl <;> rfl
    obtain ⟨w, hw', e⟩ := h
    obtain ⟨m, n, hm, hn⟩ := primOp_int hp hw'
    simp only [Atom.vars, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    · exact ⟨m, hm⟩
    · exact ⟨n, hn⟩
    · rw [hm, hn] at hw'
      have : ∃ k, w = .int k := by
        rcases hp' with rfl | rfl <;> simp [primOp] at hw' <;> exact ⟨_, hw'.symm⟩
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, Ext.int_iff.1 e⟩
  | num x n =>
    simp only [Atom.vars, List.mem_singleton]
    rintro _ rfl; exact ⟨n, h⟩

/-- **Linear arithmetic.** A comparison follows from proven atoms when a certificate refutes
its negation. -/
theorem Sub.linarith {Γ : Ctx} {Φ : List (Ty × Ty)} (hΦ : ∀ f ∈ Φ, Sub Γ f.1 f.2)
    {hs : List Atom} {g : Atom} {ks : List Nat} (h : linarithOK Φ hs g ks = true) :
    Sub Γ .any g.ty := by
  intro ρ hρ v _
  simp only [linarithOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hg, hhs⟩, hcert⟩ := h
  have hh : ∀ a ∈ hs, a.wf = true ∧ a.holds ρ := by
    intro a ha
    obtain ⟨hw, hm⟩ := hhs a ha
    simp only [List.contains_iff_mem] at hm
    exact ⟨hw, (den_atom hw ρ η₀_closed v).1 (hΦ _ hm ρ hρ v (fun h => h))⟩
  have hint : ∀ x, (hs.any fun h => h.vars.contains x) = true → ∃ n, ρ x = .int n := by
    intro x hx
    simp only [List.any_eq_true, List.contains_iff_mem] at hx
    obtain ⟨a, ha, hx⟩ := hx
    exact holds_int (hh a ha).1 (hh a ha).2 x hx
  cases g with
  | cmp p b x y =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨hp, hx⟩, hy⟩ := hg
    have hw : (Atom.cmp p b x y).wf = true := by simp [Atom.wf, hp]
    rw [den_atom hw ρ η₀_closed]
    obtain ⟨m, hm⟩ := hint x hx
    obtain ⟨n, hn⟩ := hint y hy
    apply Classical.byContradiction
    intro hnot
    have hneg : (Atom.cmp p (!b) x y).holds ρ := by
      simp only [Atom.holds, hm, hn] at hnot ⊢
      rcases hp with rfl | rfl <;> cases b <;> simp_all [primOp, D.ofBool]
    refine certOK_sound hcert (ival ρ) fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
      exact Atom.lins_sound (hh a ha).2 e he
    · exact Atom.lins_sound hneg e he
  | op => simp at hg
  | num => simp at hg

/-! ## Comparisons record their outcome -/

/-- A comparison of two integer variables returns `true` with the atom, or `false` with its
negation. -/
def cmpTy (p : Prim) (x y : Nat) : Ty :=
  .or (.and (boolAtom true) (Atom.cmp p true x y).ty) (.and (boolAtom false) (Atom.cmp p false x y).ty)

theorem Has.cmpAtom {Γ : Ctx} {p : Prim} (hp : p = .le ∨ p = .lt) {a b : Tm} {x y : Nat}
    (ha : Has Γ a (.and (.sing x) .ints)) (hb : Has Γ b (.and (.sing y) .ints)) :
    Has Γ (.prim p a b) (cmpTy p x y) := by
  intro ρ hρ
  obtain ⟨A, hva, hA⟩ := ha ρ hρ
  obtain ⟨B, hvb, hB⟩ := hb ρ hρ
  rw [den_and] at hA hB
  obtain ⟨eA, m, rfl⟩ := hA
  obtain ⟨eB, n, rfl⟩ := hB
  have hx : ρ x = .int m := Ext.int_iff.1 eA
  have hy : ρ y = .int n := Ext.int_iff.1 eB
  have hwf : ∀ b, (Atom.cmp p b x y).wf = true := by intro b; rcases hp with rfl | rfl <;> rfl
  obtain ⟨w, hw⟩ : ∃ w, primOp p (.int m) (.int n) = some (D.ofBool w) := by
    rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩
  refine ⟨_, .prim hva hvb hw, ?_⟩
  simp only [cmpTy, den, den_and, den_boolAtom, den_atom (hwf _) ρ η₀_closed, Atom.holds, hx, hy]
  cases w
  · exact .inr ⟨rfl, hw⟩
  · exact .inl ⟨rfl, hw⟩

/-- A proposition met by a variable holds. -/
theorem Sub.propOf {Γ : Ctx} {x : Nat} {P : Ty} (hp : P.isProp = true) (h : Sub Γ (.sing x) P) :
    Sub Γ .any P :=
  fun ρ hρ v _ => den_prop P hp ρ η₀ _ v (h ρ hρ _ (Ext.refl _))

end STT
