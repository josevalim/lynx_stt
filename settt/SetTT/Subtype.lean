import SetTT.Typing

/-!
# Deciding subtyping

Castagna's algorithm for semantic subtyping, run on our types: `A ≤ B` when `A ∧ ¬B` is empty,
and emptiness is decided on disjunctive normal forms.

* Recursive types are unfolded; emptiness of products is memoized, which makes the algorithm
  coinductive. It is sound because unfolding goes through products, whose components are
  smaller values.
* Products are decomposed by the subsets of their negative literals, and arrows by the subsets
  of their positive literals, as in the thesis (Theorem "Emptiness of arrows").
* Literals of any other type (propositions, dependent types, singletons of terms) are opaque: a
  clause is empty when it holds an opaque literal and its negation, so the algorithm decides
  classical propositional logic over them.

The algorithm runs with fuel and answers `false` when it runs out, so it is sound without
termination arguments. We prove it sound: when it answers `true`, the type is empty in every
environment.
-/

namespace SetTT

/-! ## Substituting a type for a type variable -/

namespace Ty

/-- `A.tsubst k R` replaces type variable `k` with `R`, which has no free type variables. -/
def tsubst : Ty → Nat → Ty → Ty
  | .tvar n, k, R => if n = k then R else if n < k then .tvar n else .tvar (n - 1)
  | .prod A B, k, R => .prod (A.tsubst k R) (B.tsubst k R)
  | .arr A B, k, R => .arr (A.tsubst k R) (B.tsubst k R.shift)
  | .or A B, k, R => .or (A.tsubst k R) (B.tsubst k R)
  | .and A B, k, R => .and (A.tsubst k R) (B.tsubst k R)
  | .not A, k, R => .not (A.tsubst k R)
  | .mu A, k, R => .mu (A.tsubst (k + 1) R)
  | .all A B, k, R => .all (A.tsubst k R) (B.tsubst k R.shift)
  | .ex A B, k, R => .ex (A.tsubst k R) (B.tsubst k R.shift)
  | .lfp A, k, R => .lfp (A.tsubst (k + 1) R)
  | .allT A, k, R => .allT (A.tsubst (k + 1) R)
  | .exT A, k, R => .exT (A.tsubst (k + 1) R)
  | A, _, _ => A

theorem tclosed_rename (A : Ty) : ∀ (k : Nat) (r : Nat → Nat), (A.rename r).tclosed k = A.tclosed k := by
  induction A with
  | prod A B iha ihb | or A B iha ihb | and A B iha ihb =>
    intro k r; simp [rename, tclosed, iha, ihb]
  | arr A B iha ihb | all A B iha ihb | ex A B iha ihb =>
    intro k r; simp [rename, tclosed, iha, ihb]
  | not A ih => intro k r; simp [rename, tclosed, ih]
  | mu A ih | lfp A ih | allT A ih | exT A ih => intro k r; simp [rename, tclosed, ih]
  | _ => intro k r; rfl

end Ty

/-- Insert a set for type variable `k`. -/
def ins : Nat → (Val → Prop) → TEnv → TEnv
  | 0, X, η => X ⊳ η
  | k + 1, X, η => η 0 ⊳ ins k X (fun j => η (j + 1))

theorem ins_eq : ∀ (k : Nat) (X : Val → Prop) (η : TEnv), ins k X η k = X
  | 0, _, _ => rfl
  | k + 1, X, _ => ins_eq k X _

theorem ins_lt : ∀ (k n : Nat) (X : Val → Prop) (η : TEnv), n < k → ins k X η n = η n
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _ => rfl
  | k + 1, n + 1, X, η, h => ins_lt k n X (fun j => η (j + 1)) (by omega)

theorem ins_gt : ∀ (k n : Nat) (X : Val → Prop) (η : TEnv), k < n → ins k X η n = η (n - 1)
  | 0, n + 1, _, _, _ => rfl
  | k + 1, n + 1, X, η, h => by
    show ins k X (fun j => η (j + 1)) n = η (n + 1 - 1)
    rw [ins_gt k n X _ (by omega)]
    congr 1; omega
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)

theorem den_tsubst (A : Ty) : ∀ (k : Nat) (R : Ty) (ρ : Env) (η : TEnv) (v : Val), R.tclosed 0 →
    (den (A.tsubst k R) ρ η v ↔ den A ρ (ins k (den R ρ η₀) η) v) := by
  induction A with
  | any | empty | atom | atoms | int | eq | lt | sing | univ | el | univL | holds | ext =>
    intro k R ρ η v _; exact Iff.rfl
  | tvar n =>
    intro k R ρ η v hR
    simp only [Ty.tsubst]
    split
    · subst n; simp only [den, ins_eq]; exact den_tclosed R 0 ρ η η₀ hR (by simp) v
    · split
      · simp only [den, ins_lt k n _ _ (by assumption)]
      · simp only [den, ins_gt k n _ _ (by omega)]
  | prod A B iha ihb =>
    intro k R ρ η v hR
    simp only [Ty.tsubst, den, fun v => iha k R ρ η v hR, fun v => ihb k R ρ η v hR]
  | or A B iha ihb | and A B iha ihb =>
    intro k R ρ η v hR
    simp only [Ty.tsubst, den, iha k R ρ η v hR, ihb k R ρ η v hR]
  | not A ih => intro k R ρ η v hR; simp only [Ty.tsubst, den, ih k R ρ η v hR]
  | arr A B iha ihb =>
    intro k R ρ η v hR
    have hR' : R.shift.tclosed 0 := by simp [Ty.shift, Ty.tclosed_rename, hR]
    have e : ∀ u : Val, den R.shift (u ⊳ ρ) η₀ = den R ρ η₀ := fun u => by
      funext w; exact propext (den_shift R u ρ η₀ w)
    simp only [Ty.tsubst, den, fun v => iha k R ρ η v hR, fun u w => ihb k R.shift (u ⊳ ρ) η w hR', e]
  | all A B iha ihb | ex A B iha ihb =>
    intro k R ρ η v hR
    have hR' : R.shift.tclosed 0 := by simp [Ty.shift, Ty.tclosed_rename, hR]
    have e : ∀ u : Val, den R.shift (u ⊳ ρ) η₀ = den R ρ η₀ := fun u => by
      funext w; exact propext (den_shift R u ρ η₀ w)
    simp only [Ty.tsubst, den, fun v => iha k R ρ η v hR, fun u => ihb k R.shift (u ⊳ ρ) η v hR', e]
  | mu A ih | lfp A ih | allT A ih | exT A ih =>
    intro k R ρ η v hR
    have hp : ∀ X w, den (A.tsubst (k + 1) R) ρ (X ⊳ η) w ↔ den A ρ (X ⊳ ins k (den R ρ η₀) η) w :=
      fun X w => ih (k + 1) R ρ (X ⊳ η) w hR
    have : (fun X => den (A.tsubst (k + 1) R) ρ (X ⊳ η)) = (fun X => den A ρ (X ⊳ ins k (den R ρ η₀) η)) :=
      funext fun X => funext fun w => propext (hp X w)
    simp only [Ty.tsubst, den, this, hp]
    all_goals rfl

/-- Unfolding a closed, safe recursive type. -/
theorem den_unfold {A : Ty} (hs : (Ty.mu A).safe) (hc : (Ty.mu A).tclosed 0) (ρ : Env) (η : TEnv) (v : Val) :
    den (.mu A) ρ η v ↔ den (A.tsubst 0 (.mu A)) ρ η v := by
  simp only [Ty.safe, Bool.and_eq_true] at hs
  rw [den_mu hs.1 hs.2, den_tsubst A 0 _ ρ η v hc]
  have : den (.mu A) ρ η = den (.mu A) ρ η₀ :=
    funext fun w => propext (den_tclosed _ 0 ρ η η₀ hc (by simp) w)
  rw [this]
  rfl

/-! ## Normal forms -/

inductive Lit where
  | pos (T : Ty)
  | neg (T : Ty)
  deriving DecidableEq, Repr

abbrev Clause := List Lit

def Lit.den (ρ : Env) (η : TEnv) (v : Val) : Lit → Prop
  | .pos T => SetTT.den T ρ η v
  | .neg T => ¬ SetTT.den T ρ η v

def Clause.den (ρ : Env) (η : TEnv) (v : Val) (c : Clause) : Prop := ∀ l ∈ c, l.den ρ η v

def DNF.den (ρ : Env) (η : TEnv) (v : Val) (d : List Clause) : Prop := ∃ c ∈ d, Clause.den ρ η v c

def cross (a b : List Clause) : List Clause := a.flatMap fun c => b.map fun c' => c ++ c'

theorem DNF.den_append {ρ : Env} {η : TEnv} {v : Val} {a b : List Clause} :
    DNF.den ρ η v (a ++ b) ↔ DNF.den ρ η v a ∨ DNF.den ρ η v b := by
  simp [DNF.den, or_and_right, exists_or]

theorem DNF.den_cross {ρ : Env} {η : TEnv} {v : Val} {a b : List Clause} :
    DNF.den ρ η v (cross a b) ↔ DNF.den ρ η v a ∧ DNF.den ρ η v b := by
  simp only [DNF.den, cross, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, c', hc', rfl⟩, h⟩
    exact ⟨⟨c, hc, fun l hl => h l (List.mem_append_left _ hl)⟩,
      ⟨c', hc', fun l hl => h l (List.mem_append_right _ hl)⟩⟩
  · rintro ⟨⟨c, hc, h⟩, ⟨c', hc', h'⟩⟩
    refine ⟨c ++ c', ⟨c, hc, c', hc', rfl⟩, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact h l hl
    · exact h' l hl

def polDen (p : Bool) (T : Ty) (ρ : Env) (η : TEnv) (v : Val) : Prop :=
  if p then den T ρ η v else ¬ den T ρ η v

/-- The normal form of `T` (for `p = true`) or of its negation (for `p = false`). Every call
consumes fuel, so that the definition is structural and reduces in the kernel. -/
def dnf : Nat → Bool → Ty → Option (List Clause)
  | 0, _, _ => none
  | f + 1, p, T =>
    match p, T with
    | true, .any => some [[]]
    | false, .any => some []
    | true, .empty => some []
    | false, .empty => some [[]]
    | true, .or A B => do pure ((← dnf f true A) ++ (← dnf f true B))
    | false, .or A B => do pure (cross (← dnf f false A) (← dnf f false B))
    | true, .and A B => do pure (cross (← dnf f true A) (← dnf f true B))
    | false, .and A B => do pure ((← dnf f false A) ++ (← dnf f false B))
    | p, .not A => dnf f (!p) A
    | p, .mu A => if (Ty.mu A).safe && (Ty.mu A).tclosed 0 then dnf f p (A.tsubst 0 (.mu A)) else none
    | true, T => some [[.pos T]]
    | false, T => some [[.neg T]]

theorem dnf_sound : ∀ (f : Nat) (p : Bool) (T : Ty) (d : List Clause), dnf f p T = some d →
    ∀ ρ η v, (DNF.den ρ η v d ↔ polDen p T ρ η v) := by
  intro f
  induction f with
  | zero => intro p T d h; simp [dnf] at h
  | succ f ih =>
    intro p T d h ρ η v
    have leaf : ∀ (p : Bool) (T : Ty), d = [[if p then .pos T else .neg T]] → (DNF.den ρ η v d ↔ polDen p T ρ η v) := by
      intro p T e; subst e; cases p <;> simp [DNF.den, Clause.den, Lit.den, polDen]
    cases p <;> cases T <;> simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Bool.not_false, Bool.not_true] at h
    -- negative literals
    all_goals first
      | (subst h; simp [DNF.den, Clause.den, Lit.den, polDen, den]; done)
      | skip
    case false.or A B =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [DNF.den_cross, ih _ _ a ha ρ η v, ih _ _ b hb ρ η v]
      simp [polDen, den, not_or]
    case false.and A B =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [DNF.den_append, ih _ _ a ha ρ η v, ih _ _ b hb ρ η v]
      simp only [polDen, den, Bool.false_eq_true, ite_false]
      exact (Classical.not_and_iff_not_or_not).symm
    case true.or A B =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [DNF.den_append, ih _ _ a ha ρ η v, ih _ _ b hb ρ η v]
      simp [polDen, den]
    case true.and A B =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [DNF.den_cross, ih _ _ a ha ρ η v, ih _ _ b hb ρ η v]
      simp [polDen, den]
    case false.not A =>
      rw [ih _ _ d h ρ η v]; simp [polDen, den]
    case true.not A =>
      rw [ih _ _ d h ρ η v]; simp [polDen, den]
    case false.mu A | true.mu A =>
      split at h
      · rename_i hc
        rw [ih _ _ d h ρ η v]
        simp only [Bool.and_eq_true] at hc
        simp only [polDen, den_unfold hc.1 hc.2]
      · cases h
    all_goals first
      | (exact leaf false _ h.symm)
      | (exact leaf true _ h.symm)

/-! ## Emptiness of clauses -/

def bigAnd : List Ty → Ty
  | [] => .any
  | [A] => A
  | A :: As => .and A (bigAnd As)

def bigOr : List Ty → Ty
  | [] => .empty
  | [A] => A
  | A :: As => .or A (bigOr As)

theorem den_bigAnd {ρ : Env} {η : TEnv} {v : Val} : ∀ {As : List Ty}, den (bigAnd As) ρ η v ↔ ∀ A ∈ As, den A ρ η v
  | [] => by simp [bigAnd, den]
  | [A] => by simp [bigAnd]
  | A :: B :: As => by
    simp only [bigAnd, den, List.mem_cons, forall_eq_or_imp]
    rw [den_bigAnd (As := B :: As)]
    simp

theorem den_bigOr {ρ : Env} {η : TEnv} {v : Val} : ∀ {As : List Ty}, den (bigOr As) ρ η v ↔ ∃ A ∈ As, den A ρ η v
  | [] => by simp [bigOr, den]
  | [A] => by simp [bigOr]
  | A :: B :: As => by
    simp only [bigOr, den, List.mem_cons, exists_eq_or_imp]
    rw [den_bigOr (As := B :: As)]
    simp

/-- All ways to split a list in two. -/
def splits {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => (splits xs).flatMap fun sr => [(x :: sr.1, sr.2), (sr.1, x :: sr.2)]

theorem splits_exists {α : Type} (p : α → Prop) : ∀ (l : List α), ∃ sr ∈ splits l,
    (∀ x ∈ sr.1, p x) ∧ (∀ x ∈ sr.2, ¬ p x) ∧ (∀ x ∈ l, x ∈ sr.1 ∨ x ∈ sr.2)
  | [] => ⟨([], []), by simp [splits]⟩
  | x :: xs => by
    obtain ⟨⟨S, R⟩, hm, hS, hR, hl⟩ := splits_exists p xs
    by_cases hx : p x
    · refine ⟨(x :: S, R), ?_, ?_, hR, ?_⟩
      · simp only [splits, List.mem_flatMap]; exact ⟨_, hm, by simp⟩
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exact hx; exact hS y hy
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl List.mem_cons_self
        · rcases hl y hy with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr h
    · refine ⟨(S, x :: R), ?_, hS, ?_, ?_⟩
      · simp only [splits, List.mem_flatMap]; exact ⟨_, hm, by simp⟩
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exact hx; exact hR y hy
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr List.mem_cons_self
        · rcases hl y hy with h | h
          · exact .inl h
          · exact .inr (List.mem_cons_of_mem _ h)

theorem splits_sub {α : Type} : ∀ {l : List α} {sr : List α × List α}, sr ∈ splits l →
    (∀ x ∈ sr.1, x ∈ l) ∧ (∀ x ∈ sr.2, x ∈ l)
  | [], sr, h => by simp [splits] at h; subst h; simp
  | x :: xs, sr, h => by
    simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨⟨S, R⟩, hm, h⟩ := h
    have ih := splits_sub hm
    rcases h with rfl | rfl
    · exact ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.1 y hy), fun y hy => List.mem_cons_of_mem _ (ih.2 y hy)⟩
    · exact ⟨fun y hy => List.mem_cons_of_mem _ (ih.1 y hy), fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2 y hy)⟩

/-- The kinds of values: every value is of exactly one. -/
inductive Kind where
  | atom | int | prod | fn | code
  deriving DecidableEq

def Val.kind : Val → Kind
  | .atom _ => .atom
  | .int _ => .int
  | .pair _ _ => .prod
  | .clo _ => .fn
  | .code _ _ _ => .code

def Ty.kind : Ty → Option Kind
  | .atom _ | .atoms => some .atom
  | .int => some .int
  | .prod _ _ => some .prod
  | .arr _ _ => some .fn
  | .univ _ => some .code
  | _ => none

theorem Ty.kind_den {T : Ty} {k : Kind} (hk : T.kind = some k) {ρ : Env} {η : TEnv} {v : Val}
    (h : den T ρ η v) : v.kind = k := by
  cases T <;> simp [Ty.kind] at hk <;> subst hk
  · obtain rfl := h; rfl
  · obtain ⟨_, rfl⟩ := h; rfl
  · obtain ⟨_, rfl⟩ := h; rfl
  · obtain ⟨_, _, rfl, _⟩ := h; rfl
  · obtain ⟨_, rfl, _⟩ := h; rfl
  · obtain ⟨S, h⟩ := h; obtain ⟨_, _, _, rfl⟩ := InterpAt.code h; rfl

/-- The codomain of a non-dependent arrow, in the scope of the arrow. -/
def nd (B : Ty) : Option Ty := if B.occ 0 then none else some (B.inst (.atom "_"))

theorem den_nd {B B' : Ty} (h : nd B = some B') (ρ : Env) (η : TEnv) (u v : Val) :
    den B (u ⊳ ρ) η v ↔ den B' ρ η v := by
  simp only [nd] at h
  split at h
  · cases h
  · cases h
    rename_i hocc
    symm
    apply den_subst
    intro i hi
    cases i with
    | zero => exact absurd hi hocc
    | succ i => left; simp [Tm.close, Tm.subst]

def conflict (k : Kind) (c : Clause) : Bool :=
  c.any fun | .pos T => T.kind.isSome && T.kind != some k | _ => false

def contra (c : Clause) : Bool := c.any fun | .pos T => c.contains (.neg T) | _ => false

def atomPos (c : Clause) : List String := c.filterMap fun | .pos (.atom a) => some a | _ => none
def atomNeg (c : Clause) : List String := c.filterMap fun | .neg (.atom a) => some a | _ => none
def prodPos (c : Clause) : List (Ty × Ty) := c.filterMap fun | .pos (.prod A B) => some (A, B) | _ => none
def prodNeg (c : Clause) : List (Ty × Ty) := c.filterMap fun | .neg (.prod A B) => some (A, B) | _ => none
def arrPos (c : Clause) : List (Ty × Ty) := c.filterMap fun | .pos (.arr A B) => (nd B).map (A, ·) | _ => none
def arrNeg (c : Clause) : List (Ty × Ty) := c.filterMap fun | .neg (.arr A B) => (nd B).map (A, ·) | _ => none

def emptyAtom (c : Clause) : Bool :=
  conflict .atom c || c.contains (.neg .atoms) ||
    match atomPos c with
    | [] => false
    | a :: rest => rest.any (· != a) || (atomNeg c).contains a

def emptyInt (c : Clause) : Bool := conflict .int c || c.contains (.neg .int)

def emptyProd (recP : Ty → Bool) (c : Clause) : Bool :=
  conflict .prod c ||
    (splits (prodNeg c)).all fun sr =>
      recP (.and (bigAnd ((prodPos c).map Prod.fst)) (.not (bigOr (sr.1.map Prod.fst)))) ||
      recP (.and (bigAnd ((prodPos c).map Prod.snd)) (.not (bigOr (sr.2.map Prod.snd))))

def emptyFun (sub : Ty → Ty → Bool) (c : Clause) : Bool :=
  conflict .fn c ||
    (arrNeg c).any fun cd =>
      sub cd.1 (bigOr ((arrPos c).map Prod.fst)) &&
      (splits (arrPos c)).all fun sr =>
        sr.2.isEmpty || sub cd.1 (bigOr (sr.1.map Prod.fst)) || sub (bigAnd (sr.2.map Prod.snd)) cd.2

def emptyCode (c : Clause) : Bool := conflict .code c

def clauseEmpty (recP : Ty → Bool) (sub : Ty → Ty → Bool) (c : Clause) : Bool :=
  contra c || (emptyAtom c && emptyInt c && emptyProd recP c && emptyFun sub c && emptyCode c)

/-- Emptiness, with fuel and with a memo of the types assumed empty below the current value. -/
def emp : Nat → List Ty → Ty → Bool
  | 0, _, _ => false
  | f + 1, M, T =>
    M.contains T ||
      match dnf f true T with
      | none => false
      | some d => d.all (clauseEmpty (emp f (T :: M)) (fun A B => emp f [] (.and A (.not B))))

/-- The default fuel of the algorithm. -/
def fuel : Nat := 64

/-- Algorithmic subtyping. -/
def subAlg (A B : Ty) : Bool := emp fuel [] (.and A (.not B))

/-! ## Soundness -/

section
variable {ρ : Env} {η : TEnv} {v : Val} {c : Clause}

theorem mem_of_any {α : Type} {l : List α} {p : α → Bool} (h : l.any p = true) : ∃ x ∈ l, p x = true := by
  simpa using h

theorem conflict_sound {k : Kind} (h : conflict k c = true) (hc : Clause.den ρ η v c) : v.kind ≠ k := by
  obtain ⟨l, hl, hp⟩ := mem_of_any h
  cases l with
  | neg T => simp at hp
  | pos T =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, bne_iff_ne, ne_eq] at hp
    obtain ⟨⟨k', hk'⟩, hne⟩ := hp
    have := Ty.kind_den hk' (hc _ hl)
    rw [this]; intro e; subst e; exact hne hk'

theorem contra_sound (h : contra c = true) (hc : Clause.den ρ η v c) : False := by
  obtain ⟨l, hl, hp⟩ := mem_of_any h
  cases l with
  | neg T => simp at hp
  | pos T =>
    simp only [List.contains_iff_mem] at hp
    exact (hc _ hp) (hc _ hl)

theorem mem_atomPos {a : String} (h : a ∈ atomPos c) : .pos (.atom a) ∈ c := by
  simp only [atomPos, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; subst h; exact hl

theorem mem_atomNeg {a : String} (h : a ∈ atomNeg c) : .neg (.atom a) ∈ c := by
  simp only [atomNeg, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; subst h; exact hl

theorem mem_prodPos {A B : Ty} (h : (A, B) ∈ prodPos c) : .pos (.prod A B) ∈ c := by
  simp only [prodPos, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; obtain ⟨rfl, rfl⟩ := h; exact hl

theorem mem_prodNeg {A B : Ty} (h : (A, B) ∈ prodNeg c) : .neg (.prod A B) ∈ c := by
  simp only [prodNeg, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; obtain ⟨rfl, rfl⟩ := h; exact hl

theorem mem_arrPos {A B' : Ty} (h : (A, B') ∈ arrPos c) : ∃ B, nd B = some B' ∧ .pos (.arr A B) ∈ c := by
  simp only [arrPos, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h
  obtain ⟨hB, rfl⟩ := h
  exact ⟨_, hB, hl⟩

theorem mem_arrNeg {A B' : Ty} (h : (A, B') ∈ arrNeg c) : ∃ B, nd B = some B' ∧ .neg (.arr A B) ∈ c := by
  simp only [arrNeg, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h
  obtain ⟨hB, rfl⟩ := h
  exact ⟨_, hB, hl⟩

theorem emptyAtom_sound (h : emptyAtom c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .atom) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, v = .atom a := by cases v <;> simp [Val.kind] at hk; exact ⟨_, rfl⟩
  simp only [emptyAtom, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact conflict_sound h hc hk
  · exact hc _ h ⟨a, rfl⟩
  · split at h
    · cases h
    · rename_i b rest hb
      have hab : Val.atom a = .atom b := hc _ (mem_atomPos (hb ▸ List.mem_cons_self))
      simp only [Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
      rcases h with ⟨b', hb', hne⟩ | h
      · have : Val.atom a = .atom b' := hc _ (mem_atomPos (hb ▸ List.mem_cons_of_mem _ hb'))
        exact hne (by simp_all)
      · exact hc _ (mem_atomNeg h) hab

theorem emptyInt_sound (h : emptyInt c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .int) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, v = .int n := by cases v <;> simp [Val.kind] at hk; exact ⟨_, rfl⟩
  simp only [emptyInt, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact conflict_sound h hc hk
  · exact hc _ h ⟨n, rfl⟩

theorem emptyProd_sound {recP : Ty → Bool}
    (hrec : ∀ T, recP T = true → ∀ w : Val, w.size < v.size → ¬ den T ρ η w)
    (h : emptyProd recP c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .prod) : False := by
  obtain ⟨v₁, v₂, rfl⟩ : ∃ v₁ v₂, v = .pair v₁ v₂ := by
    cases v <;> simp [Val.kind] at hk; exact ⟨_, _, rfl⟩
  simp only [emptyProd, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · exact conflict_sound h hc hk
  have hpos : ∀ AB ∈ prodPos c, den AB.1 ρ η v₁ ∧ den AB.2 ρ η v₂ := by
    intro ⟨A, B⟩ hm
    obtain ⟨_, _, e, h₁, h₂⟩ := hc _ (mem_prodPos hm)
    simp only [Val.pair.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h₁, h₂⟩
  have hneg : ∀ CD ∈ prodNeg c, ¬ (den CD.1 ρ η v₁ ∧ den CD.2 ρ η v₂) := by
    intro ⟨C, D⟩ hm ⟨h₁, h₂⟩
    exact hc _ (mem_prodNeg hm) ⟨v₁, v₂, rfl, h₁, h₂⟩
  obtain ⟨sr, hm, hS, hR, _⟩ := splits_exists (fun CD : Ty × Ty => ¬ den CD.1 ρ η v₁) (prodNeg c)
  rcases h sr hm with h | h
  · apply hrec _ h v₁ (by simp [Val.size]; omega)
    refine ⟨den_bigAnd.mpr fun A hA => ?_, fun h' => ?_⟩
    · obtain ⟨AB, hAB, rfl⟩ := List.mem_map.mp hA
      exact (hpos AB hAB).1
    · obtain ⟨C, hC, h'⟩ := den_bigOr.mp h'
      obtain ⟨CD, hCD, rfl⟩ := List.mem_map.mp hC
      exact hS CD hCD h'
  · apply hrec _ h v₂ (by simp [Val.size]; omega)
    refine ⟨den_bigAnd.mpr fun A hA => ?_, fun h' => ?_⟩
    · obtain ⟨AB, hAB, rfl⟩ := List.mem_map.mp hA
      exact (hpos AB hAB).2
    · obtain ⟨D, hD, h'⟩ := den_bigOr.mp h'
      obtain ⟨CD, hCD, rfl⟩ := List.mem_map.mp hD
      exact hneg CD ((splits_sub hm).2 CD hCD) ⟨Classical.not_not.mp (hR CD hCD), h'⟩

theorem emptyFun_sound {sub : Ty → Ty → Bool}
    (hsub : ∀ A B, sub A B = true → ∀ w : Val, den A ρ η w → den B ρ η w)
    (h : emptyFun sub c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .fn) : False := by
  obtain ⟨b, rfl⟩ : ∃ b, v = .clo b := by cases v <;> simp [Val.kind] at hk; exact ⟨_, rfl⟩
  simp only [emptyFun, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨⟨C, D'⟩, hCD, hdom, hsplit⟩
  · exact conflict_sound h hc hk
  -- The positive arrows: on their domains, the closure terminates in their codomains.
  have hpos : ∀ AB ∈ arrPos c, ∀ u, den AB.1 ρ η u →
      ∃ w, Eval (b.inst2 (.clo b) u) w ∧ den AB.2 ρ η w := by
    intro ⟨A, B'⟩ hm u hu
    obtain ⟨B, hB, hl⟩ := mem_arrPos hm
    obtain ⟨_, e, hf⟩ := hc _ hl
    cases e
    obtain ⟨w, ew, hw⟩ := hf u hu
    exact ⟨w, ew, (den_nd hB ρ η u w).mp hw⟩
  -- The negative arrow: some argument in its domain does not terminate in its codomain.
  obtain ⟨D, hD, hl⟩ := mem_arrNeg hCD
  have hneg := hc _ hl
  obtain ⟨u, hu, hnu⟩ : ∃ u, den C ρ η u ∧ ∀ w, Eval (b.inst2 (.clo b) u) w → ¬ den D' ρ η w := by
    apply Classical.byContradiction
    intro hne
    apply hneg
    refine ⟨b, rfl, fun u hu => ?_⟩
    apply Classical.byContradiction
    intro hw
    apply hne
    refine ⟨u, hu, fun w ew hd => hw ⟨w, ew, (den_nd hD ρ η u w).mpr hd⟩⟩
  obtain ⟨A₀, hA₀, hu₀⟩ := den_bigOr.mp (hsub _ _ hdom u hu)
  obtain ⟨AB₀, hAB₀, rfl⟩ := List.mem_map.mp hA₀
  obtain ⟨sr, hm, hS, hR, hl⟩ := splits_exists (fun AB : Ty × Ty => ¬ den AB.1 ρ η u) (arrPos c)
  have hR₀ : AB₀ ∈ sr.2 := by
    rcases hl AB₀ hAB₀ with h | h
    · exact absurd hu₀ (hS AB₀ h)
    · exact h
  have hsr := hsplit sr hm
  simp only [List.isEmpty_iff] at hsr
  rcases hsr with (h | h) | h
  · rw [h] at hR₀; simp at hR₀
  · obtain ⟨A, hA, h'⟩ := den_bigOr.mp (hsub _ _ h u hu)
    obtain ⟨AB, hAB, rfl⟩ := List.mem_map.mp hA
    exact hS AB hAB h'
  · obtain ⟨w, ew, _⟩ := hpos AB₀ ((splits_sub hm).2 AB₀ hR₀) u hu₀
    apply hnu w ew
    apply hsub _ _ h w
    apply den_bigAnd.mpr
    intro B hB
    obtain ⟨AB, hAB, rfl⟩ := List.mem_map.mp hB
    obtain ⟨w', ew', hw'⟩ := hpos AB ((splits_sub hm).2 AB hAB) u (Classical.not_not.mp (hR AB hAB))
    exact (ew.det ew') ▸ hw'

theorem clauseEmpty_sound {recP : Ty → Bool} {sub : Ty → Ty → Bool}
    (hrec : ∀ T, recP T = true → ∀ w : Val, w.size < v.size → ¬ den T ρ η w)
    (hsub : ∀ A B, sub A B = true → ∀ w : Val, den A ρ η w → den B ρ η w)
    (h : clauseEmpty recP sub c = true) (hc : Clause.den ρ η v c) : False := by
  simp only [clauseEmpty, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨⟨⟨ha, hi⟩, hp⟩, hf⟩, hco⟩
  · exact contra_sound h hc
  · cases hk : v.kind
    · exact emptyAtom_sound ha hc hk
    · exact emptyInt_sound hi hc hk
    · exact emptyProd_sound hrec hp hc hk
    · exact emptyFun_sound hsub hf hc hk
    · exact conflict_sound hco hc hk

end

/-- The algorithm is sound: under the assumption that the memoized types are empty below `n`,
a type it finds empty is empty below `n`. -/
theorem emp_sound : ∀ (f : Nat) (M : List Ty) (T : Ty), emp f M T = true → ∀ (ρ : Env) (η : TEnv) (n : Nat),
    (∀ m ∈ M, ∀ v : Val, v.size < n → ¬ den m ρ η v) → ∀ v : Val, v.size < n → ¬ den T ρ η v := by
  intro f
  induction f with
  | zero => intro M T h; simp [emp] at h
  | succ f ih =>
    intro M T h ρ η n hM
    simp only [emp, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact hM T h
    split at h
    · cases h
    rename_i d hd
    simp only [List.all_eq_true] at h
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro v hv hT
      obtain ⟨c, hc, hcv⟩ := (dnf_sound f true T d hd ρ η v).mpr (by simpa [polDen] using hT)
      apply clauseEmpty_sound (v := v) (ρ := ρ) _ _ (h c hc) hcv
      · intro T' hT' w hw
        apply ih (T :: M) T' hT' ρ η v.size _ w hw
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ihn v.size hv (fun m hm u hu => hM m hm u (by omega))
        · exact fun u hu => hM m hm u (by omega)
      · intro A B hAB w hw
        apply Classical.byContradiction
        intro hB
        exact ih [] _ hAB ρ η (w.size + 1) (by simp) w (by omega) ⟨hw, hB⟩

theorem subAlg_sound {A B : Ty} (h : subAlg A B = true) (ρ : Env) (η : TEnv) (v : Val) (hv : den A ρ η v) :
    den B ρ η v :=
  Classical.byContradiction fun hB =>
    emp_sound fuel [] _ h ρ η (v.size + 1) (by simp) v (by omega) ⟨hv, hB⟩

/-- Algorithmic subtyping is semantic subtyping in every context. -/
theorem Sub.alg {Γ : Ctx} {A B : Ty} (h : subAlg A B = true) : Sub Γ A B :=
  fun ρ η _ v hv => subAlg_sound h ρ η v hv

end SetTT
