import STT.Semantics

/-!
# Castagna's subtyping algorithm

Inclusion `A ≤ B` is decided as emptiness of `A ∧ ¬B`: put the type in disjunctive normal form,
then show every clause empty, kind by kind. Products decompose into their components, arrows
by Castagna's rule. Positive recursive types are unfolded. The formers specific to the core
(`sing`, `big`, `el`) and type variables are opaque literals, so for them the algorithm decides
propositional reasoning only.

Memoization assumes a type empty while showing the components of a pair are not in it. This is
sound by induction on the depth of pairs, which is finite. The algorithm is sound but not
complete: total arrows make more types empty than Castagna's graph model does.
-/

namespace STT

inductive Lit where
  | pos (T : Ty)
  | neg (T : Ty)
  deriving DecidableEq, Repr

abbrev Clause := List Lit

def Lit.den (ρ : Env) (η : TEnv) (v : D) : Lit → Prop
  | .pos T => STT.den T ρ η v
  | .neg T => ¬STT.den T ρ η v

def Clause.den (ρ : Env) (η : TEnv) (v : D) (c : Clause) : Prop := ∀ l ∈ c, l.den ρ η v

def DNF.den (ρ : Env) (η : TEnv) (v : D) (d : List Clause) : Prop := ∃ c ∈ d, Clause.den ρ η v c

def cross (a b : List Clause) : List Clause := a.flatMap fun c => b.map fun c' => c ++ c'

theorem DNF.den_append {ρ : Env} {η : TEnv} {v : D} {a b : List Clause} :
    DNF.den ρ η v (a ++ b) ↔ DNF.den ρ η v a ∨ DNF.den ρ η v b := by
  simp [DNF.den, or_and_right, exists_or]

theorem DNF.den_cross {ρ : Env} {η : TEnv} {v : D} {a b : List Clause} :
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

def polDen (p : Bool) (T : Ty) (ρ : Env) (η : TEnv) (v : D) : Prop :=
  if p then den T ρ η v else ¬den T ρ η v

/-- The normal form of `T` (for `p = true`) or of its negation (for `p = false`). Every call
consumes fuel, so the definition is structural and reduces in the kernel. -/
def dnf : Nat → Bool → Ty → Option (List Clause)
  | 0, _, _ => none
  | f + 1, p, T =>
    match p, T with
    | true, .empty => some []
    | false, .empty => some [[]]
    | true, .or A B => do pure ((← dnf f true A) ++ (← dnf f true B))
    | false, .or A B => do pure (cross (← dnf f false A) (← dnf f false B))
    | p, .not A => dnf f (!p) A
    | p, .mu A => if A.pol true 0 then dnf f p (A.open1 (.mu A)) else none
    | true, T => some [[.pos T]]
    | false, T => some [[.neg T]]

theorem den_mu_iff {A : Ty} (hA : A.pol true 0 = true) (ρ : Env) {η : TEnv}
    (hη : ∀ X, Closed (η X)) (v : D) : den (.mu A) ρ η v ↔ den (A.open1 (.mu A)) ρ η v :=
  ⟨mu_unfold hA ρ hη v, mu_fold hA ρ η v⟩

theorem dnf_sound : ∀ (f : Nat) (p : Bool) (T : Ty) (d : List Clause), dnf f p T = some d →
    ∀ ρ η, (∀ X, Closed (η X)) → ∀ v, (DNF.den ρ η v d ↔ polDen p T ρ η v) := by
  intro f
  induction f with
  | zero => intro p T d h; simp [dnf] at h
  | succ f ih =>
    intro p T d h ρ η hη v
    have leaf : ∀ (p : Bool) (T : Ty), d = [[if p then .pos T else .neg T]] →
        (DNF.den ρ η v d ↔ polDen p T ρ η v) := by
      intro p T e; subst e; cases p <;> simp [DNF.den, Clause.den, Lit.den, polDen]
    cases p <;> cases T <;> simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Bool.not_false, Bool.not_true] at h
    all_goals first
      | (subst h; simp [DNF.den, Clause.den, polDen, den]; done)
      | skip
    case false.or A B =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [DNF.den_cross, ih _ _ a ha ρ η hη v, ih _ _ b hb ρ η hη v]
      simp [polDen, den, not_or]
    case true.or A B =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [DNF.den_append, ih _ _ a ha ρ η hη v, ih _ _ b hb ρ η hη v]
      simp [polDen, den]
    case false.not A =>
      rw [ih _ _ d h ρ η hη v]; simp [polDen, den]
    case true.not A =>
      rw [ih _ _ d h ρ η hη v]; simp [polDen, den]
    case false.mu A | true.mu A =>
      split at h
      · rename_i hc
        rw [ih _ _ d h ρ η hη v]
        simp only [polDen, den_mu_iff hc ρ hη]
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

theorem den_bigAnd {ρ : Env} {η : TEnv} {v : D} :
    ∀ {As : List Ty}, den (bigAnd As) ρ η v ↔ ∀ A ∈ As, den A ρ η v
  | [] => by simp [bigAnd]
  | [A] => by simp [bigAnd]
  | A :: B :: As => by
    simp only [bigAnd, den_and, List.mem_cons, forall_eq_or_imp]
    rw [den_bigAnd (As := B :: As)]
    simp

theorem den_bigOr {ρ : Env} {η : TEnv} {v : D} :
    ∀ {As : List Ty}, den (bigOr As) ρ η v ↔ ∃ A ∈ As, den A ρ η v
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
    (∀ x ∈ sr.1, p x) ∧ (∀ x ∈ sr.2, ¬p x) ∧ (∀ x ∈ l, x ∈ sr.1 ∨ x ∈ sr.2)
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
  | atom | int | prod | fn | set
  deriving DecidableEq

def D.kind : D → Kind
  | .atom _ => .atom
  | .int _ => .int
  | .pair _ _ => .prod
  | .clo _ _ => .fn
  | .set _ _ => .set

/-- The depth of nested pairs, which bounds the memoization. -/
def D.depth : D → Nat
  | .pair a b => max a.depth b.depth + 1
  | _ => 0

def Ty.kind : Ty → Option Kind
  | .atom _ | .atoms => some .atom
  | .num _ | .ints => some .int
  | .prod _ _ => some .prod
  | .arr _ _ => some .fn
  | .univ _ => some .set
  | _ => none

theorem Ty.kind_den {T : Ty} {k : Kind} (hk : T.kind = some k) {ρ : Env} {η : TEnv} {v : D}
    (h : den T ρ η v) : v.kind = k := by
  cases T <;> simp [Ty.kind] at hk <;> subst hk
  · obtain rfl := h; rfl
  · obtain ⟨_, rfl⟩ := h; rfl
  · obtain rfl := h; rfl
  · obtain ⟨_, rfl⟩ := h; rfl
  · obtain ⟨_, _, rfl, _⟩ := h; rfl
  · obtain ⟨⟨_, _, rfl⟩, _⟩ := h; rfl
  · obtain ⟨hs, _⟩ := h; cases v <;> simp_all [IsSet, D.kind]

def conflict (k : Kind) (c : Clause) : Bool :=
  c.any fun | .pos T => T.kind.isSome && T.kind != some k | _ => false

def contra (c : Clause) : Bool := c.any fun | .pos T => c.contains (.neg T) | _ => false

def atomPos (c : Clause) : List String := c.filterMap fun | .pos (.atom a) => some a | _ => none
def atomNeg (c : Clause) : List String := c.filterMap fun | .neg (.atom a) => some a | _ => none
def numPos (c : Clause) : List Int := c.filterMap fun | .pos (.num n) => some n | _ => none
def numNeg (c : Clause) : List Int := c.filterMap fun | .neg (.num n) => some n | _ => none
def univPos (c : Clause) : List Nat := c.filterMap fun | .pos (.univ n) => some n | _ => none
def univNeg (c : Clause) : List Nat := c.filterMap fun | .neg (.univ n) => some n | _ => none
def prodPos (c : Clause) : List (Ty × Ty) := c.filterMap fun | .pos (.prod A B) => some (A, B) | _ => none
def prodNeg (c : Clause) : List (Ty × Ty) := c.filterMap fun | .neg (.prod A B) => some (A, B) | _ => none
def arrPos (c : Clause) : List (Ty × Ty) := c.filterMap fun | .pos (.arr A B) => some (A, B) | _ => none
def arrNeg (c : Clause) : List (Ty × Ty) := c.filterMap fun | .neg (.arr A B) => some (A, B) | _ => none

def emptyAtom (c : Clause) : Bool :=
  conflict .atom c || c.contains (.neg .atoms) ||
    match atomPos c with
    | [] => false
    | a :: rest => rest.any (· != a) || (atomNeg c).contains a

def emptyInt (c : Clause) : Bool :=
  conflict .int c || c.contains (.neg .ints) ||
    match numPos c with
    | [] => false
    | n :: rest => rest.any (· != n) || (numNeg c).contains n

def emptySet (c : Clause) : Bool :=
  conflict .set c || (univPos c).any fun n => (univNeg c).any fun m => decide (n ≤ m)

/-- Remove duplicates. The components of pairs are deduplicated so that, for recursive types,
the types the algorithm explores come from a finite set. -/
def dedupT (l : List Ty) : List Ty := l.foldr List.insert []

theorem mem_dedupT {l : List Ty} {a : Ty} : a ∈ dedupT l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupT]
  | cons b l ih =>
    simp only [dedupT, List.foldr_cons] at ih ⊢
    rw [List.mem_insert_iff, ih, List.mem_cons]

def emptyProd (recP : Ty → Bool) (c : Clause) : Bool :=
  conflict .prod c ||
    (splits (prodNeg c)).all fun sr =>
      recP (.and (bigAnd (dedupT ((prodPos c).map Prod.fst))) (.not (bigOr (dedupT (sr.1.map Prod.fst))))) ||
      recP (.and (bigAnd (dedupT ((prodPos c).map Prod.snd))) (.not (bigOr (dedupT (sr.2.map Prod.snd)))))

def emptyFun (sub : Ty → Ty → Bool) (c : Clause) : Bool :=
  conflict .fn c ||
    (arrNeg c).any fun cd =>
      sub cd.1 (bigOr ((arrPos c).map Prod.fst)) &&
      (splits (arrPos c)).all fun sr =>
        sr.2.isEmpty || sub cd.1 (bigOr (sr.1.map Prod.fst)) || sub (bigAnd (sr.2.map Prod.snd)) cd.2

def clauseEmpty (recP : Ty → Bool) (sub : Ty → Ty → Bool) (c : Clause) : Bool :=
  contra c || (emptyAtom c && emptyInt c && emptyProd recP c && emptyFun sub c && emptySet c)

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

/-- Algorithmic subtyping, with the given fuel. Fuel never affects soundness: running out
answers "no". -/
def subAlgF (n : Nat) (A B : Ty) : Bool := emp n [] (.and A (.not B))

/-- Algorithmic subtyping. -/
def subAlg (A B : Ty) : Bool := subAlgF fuel A B

/-! ## Soundness -/

section
variable {ρ : Env} {η : TEnv} {v : D} {c : Clause}

theorem mem_of_any {α : Type} {l : List α} {p : α → Bool} (h : l.any p = true) :
    ∃ x ∈ l, p x = true := by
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

theorem mem_numPos {n : Int} (h : n ∈ numPos c) : .pos (.num n) ∈ c := by
  simp only [numPos, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; subst h; exact hl

theorem mem_numNeg {n : Int} (h : n ∈ numNeg c) : .neg (.num n) ∈ c := by
  simp only [numNeg, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; subst h; exact hl

theorem mem_univPos {n : Nat} (h : n ∈ univPos c) : .pos (.univ n) ∈ c := by
  simp only [univPos, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; subst h; exact hl

theorem mem_univNeg {n : Nat} (h : n ∈ univNeg c) : .neg (.univ n) ∈ c := by
  simp only [univNeg, List.mem_filterMap] at h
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

theorem mem_arrPos {A B : Ty} (h : (A, B) ∈ arrPos c) : .pos (.arr A B) ∈ c := by
  simp only [arrPos, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; obtain ⟨rfl, rfl⟩ := h; exact hl

theorem mem_arrNeg {A B : Ty} (h : (A, B) ∈ arrNeg c) : .neg (.arr A B) ∈ c := by
  simp only [arrNeg, List.mem_filterMap] at h
  obtain ⟨l, hl, h⟩ := h
  rcases l with ⟨T⟩ | ⟨T⟩ <;> cases T <;> simp at h; obtain ⟨rfl, rfl⟩ := h; exact hl

theorem emptyAtom_sound (h : emptyAtom c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .atom) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, v = .atom a := by cases v <;> simp [D.kind] at hk; exact ⟨_, rfl⟩
  simp only [emptyAtom, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact conflict_sound h hc hk
  · exact hc _ h ⟨a, rfl⟩
  · split at h
    · cases h
    · rename_i b rest hb
      have hab : D.atom a = .atom b := hc _ (mem_atomPos (hb ▸ List.mem_cons_self))
      simp only [Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
      rcases h with ⟨b', hb', hne⟩ | h
      · have : D.atom a = .atom b' := hc _ (mem_atomPos (hb ▸ List.mem_cons_of_mem _ hb'))
        exact hne (by simp_all)
      · exact hc _ (mem_atomNeg h) hab

theorem emptyInt_sound (h : emptyInt c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .int) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, v = .int a := by cases v <;> simp [D.kind] at hk; exact ⟨_, rfl⟩
  simp only [emptyInt, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact conflict_sound h hc hk
  · exact hc _ h ⟨a, rfl⟩
  · split at h
    · cases h
    · rename_i b rest hb
      have hab : D.int a = .int b := hc _ (mem_numPos (hb ▸ List.mem_cons_self))
      simp only [Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
      rcases h with ⟨b', hb', hne⟩ | h
      · have : D.int a = .int b' := hc _ (mem_numPos (hb ▸ List.mem_cons_of_mem _ hb'))
        exact hne (by simp_all)
      · exact hc _ (mem_numNeg h) hab

theorem emptySet_sound (h : emptySet c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .set) : False := by
  simp only [emptySet, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨n, hn, m, hm, hle⟩
  · exact conflict_sound h hc hk
  · obtain ⟨hs, hr⟩ := hc _ (mem_univPos hn)
    exact hc _ (mem_univNeg hm) ⟨hs, hr.mono (by omega)⟩

theorem emptyProd_sound {recP : Ty → Bool}
    (hrec : ∀ T, recP T = true → ∀ w : D, w.depth < v.depth → ¬den T ρ η w)
    (h : emptyProd recP c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .prod) : False := by
  obtain ⟨v₁, v₂, rfl⟩ : ∃ v₁ v₂, v = .pair v₁ v₂ := by
    cases v <;> simp [D.kind] at hk; exact ⟨_, _, rfl⟩
  simp only [emptyProd, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · exact conflict_sound h hc hk
  have hpos : ∀ AB ∈ prodPos c, den AB.1 ρ η v₁ ∧ den AB.2 ρ η v₂ := by
    intro ⟨A, B⟩ hm
    obtain ⟨_, _, e, h₁, h₂⟩ := hc _ (mem_prodPos hm)
    simp only [D.pair.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h₁, h₂⟩
  have hneg : ∀ CD ∈ prodNeg c, ¬(den CD.1 ρ η v₁ ∧ den CD.2 ρ η v₂) := by
    intro ⟨C, D⟩ hm ⟨h₁, h₂⟩
    exact hc _ (mem_prodNeg hm) ⟨v₁, v₂, rfl, h₁, h₂⟩
  obtain ⟨sr, hm, hS, hR, _⟩ := splits_exists (fun CD : Ty × Ty => ¬den CD.1 ρ η v₁) (prodNeg c)
  rcases h sr hm with h | h
  · apply hrec _ h v₁ (by simp [D.depth]; omega)
    refine (den_and _ _ _ _ _).2 ⟨den_bigAnd.mpr fun A hA => ?_, fun h' => ?_⟩
    · obtain ⟨AB, hAB, rfl⟩ := List.mem_map.mp (mem_dedupT.1 hA)
      exact (hpos AB hAB).1
    · obtain ⟨C, hC, h'⟩ := den_bigOr.mp h'
      obtain ⟨CD, hCD, rfl⟩ := List.mem_map.mp (mem_dedupT.1 hC)
      exact hS CD hCD h'
  · apply hrec _ h v₂ (by simp [D.depth]; omega)
    refine (den_and _ _ _ _ _).2 ⟨den_bigAnd.mpr fun A hA => ?_, fun h' => ?_⟩
    · obtain ⟨AB, hAB, rfl⟩ := List.mem_map.mp (mem_dedupT.1 hA)
      exact (hpos AB hAB).2
    · obtain ⟨D, hD, h'⟩ := den_bigOr.mp h'
      obtain ⟨CD, hCD, rfl⟩ := List.mem_map.mp (mem_dedupT.1 hD)
      exact hneg CD ((splits_sub hm).2 CD hCD) ⟨Classical.not_not.mp (hR CD hCD), h'⟩

theorem emptyFun_sound {sub : Ty → Ty → Bool}
    (hsub : ∀ A B, sub A B = true → ∀ w : D, den A ρ η w → den B ρ η w)
    (h : emptyFun sub c = true) (hc : Clause.den ρ η v c) (hk : v.kind = .fn) : False := by
  obtain ⟨σ, b, rfl⟩ : ∃ σ b, v = .clo σ b := by
    cases v <;> simp [D.kind] at hk; exact ⟨_, _, rfl⟩
  simp only [emptyFun, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨⟨C, D'⟩, hCD, hdom, hsplit⟩
  · exact conflict_sound h hc hk
  -- The positive arrows: on their domains, every result is in their codomains.
  have hpos : ∀ AB ∈ arrPos c, ∀ u, den AB.1 ρ η u → ∀ w, Apply (.clo σ b) u w → den AB.2 ρ η w := by
    intro ⟨A, B⟩ hm u hu
    exact (hc _ (mem_arrPos hm)).2 u hu
  -- The negative arrow: some argument in its domain returns a value outside its codomain.
  have hneg := hc _ (mem_arrNeg hCD)
  obtain ⟨u, hu, w, ew, hnu⟩ : ∃ u, den C ρ η u ∧ ∃ w, Apply (.clo σ b) u w ∧ ¬den D' ρ η w := by
    apply Classical.byContradiction
    intro hne
    apply hneg
    refine ⟨⟨σ, b, rfl⟩, fun u hu w ew => ?_⟩
    apply Classical.byContradiction
    intro hw
    exact hne ⟨u, hu, w, ew, hw⟩
  obtain ⟨A₀, hA₀, hu₀⟩ := den_bigOr.mp (hsub _ _ hdom u hu)
  obtain ⟨AB₀, hAB₀, rfl⟩ := List.mem_map.mp hA₀
  obtain ⟨sr, hm, hS, hR, hl⟩ := splits_exists (fun AB : Ty × Ty => ¬den AB.1 ρ η u) (arrPos c)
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
  · apply hnu
    apply hsub _ _ h w
    apply den_bigAnd.mpr
    intro B hB
    obtain ⟨AB, hAB, rfl⟩ := List.mem_map.mp hB
    exact hpos AB ((splits_sub hm).2 AB hAB) u (Classical.not_not.mp (hR AB hAB)) w ew

theorem clauseEmpty_sound {recP : Ty → Bool} {sub : Ty → Ty → Bool}
    (hrec : ∀ T, recP T = true → ∀ w : D, w.depth < v.depth → ¬den T ρ η w)
    (hsub : ∀ A B, sub A B = true → ∀ w : D, den A ρ η w → den B ρ η w)
    (h : clauseEmpty recP sub c = true) (hc : Clause.den ρ η v c) : False := by
  simp only [clauseEmpty, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨⟨⟨ha, hi⟩, hp⟩, hf⟩, hs⟩
  · exact contra_sound h hc
  · cases hk : v.kind
    · exact emptyAtom_sound ha hc hk
    · exact emptyInt_sound hi hc hk
    · exact emptyProd_sound hrec hp hc hk
    · exact emptyFun_sound hsub hf hc hk
    · exact emptySet_sound hs hc hk

end

/-- The algorithm is sound: under the assumption that the memoized types are empty below
depth `n`, a type it finds empty is empty below depth `n`. -/
theorem emp_sound : ∀ (f : Nat) (M : List Ty) (T : Ty), emp f M T = true → ∀ (ρ : Env) (η : TEnv),
    (∀ X, Closed (η X)) → ∀ n : Nat,
    (∀ m ∈ M, ∀ v : D, v.depth < n → ¬den m ρ η v) → ∀ v : D, v.depth < n → ¬den T ρ η v := by
  intro f
  induction f with
  | zero => intro M T h; simp [emp] at h
  | succ f ih =>
    intro M T h ρ η hη n hM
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
      obtain ⟨c, hc, hcv⟩ := (dnf_sound f true T d hd ρ η hη v).mpr (by simpa [polDen] using hT)
      apply clauseEmpty_sound (v := v) (ρ := ρ) _ _ (h c hc) hcv
      · intro T' hT' w hw
        apply ih (T :: M) T' hT' ρ η hη v.depth _ w hw
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ihn v.depth hv (fun m hm u hu => hM m hm u (by omega))
        · exact fun u hu => hM m hm u (by omega)
      · intro A B hAB w hw
        apply Classical.byContradiction
        intro hB
        exact ih [] _ hAB ρ η hη (w.depth + 1) (by simp) w (by omega) ((den_and _ _ _ _ _).2 ⟨hw, hB⟩)

theorem subAlgF_sound {n : Nat} {A B : Ty} (h : subAlgF n A B = true) (ρ : Env) {η : TEnv}
    (hη : ∀ X, Closed (η X)) (v : D) (hv : den A ρ η v) : den B ρ η v :=
  Classical.byContradiction fun hB =>
    emp_sound n [] _ h ρ η hη (v.depth + 1) (by simp) v (by omega) ((den_and _ _ _ _ _).2 ⟨hv, hB⟩)

theorem subAlg_sound {A B : Ty} (h : subAlg A B = true) (ρ : Env) {η : TEnv} (hη : ∀ X, Closed (η X))
    (v : D) (hv : den A ρ η v) : den B ρ η v :=
  subAlgF_sound h ρ hη v hv

end STT
