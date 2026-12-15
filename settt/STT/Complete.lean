import STT.Algorithm

/-!
# Completeness of the algorithm for data types

For data types (Castagna's formers over atoms, integers, pairs, and the set and function kinds,
without arrows between them), the algorithm is complete: if `A ⊆ B`, then with enough fuel
`subAlgF` answers yes (`subAlg_complete`). So a "no" with ample fuel means the inclusion is false.

The proof shows each clause of the normal form empty, kind by kind: if a kind's check failed,
a value of that kind would satisfy the clause. For pairs, the components are smaller (by depth
of pairs), so the components' emptiness comes from induction. This phase covers non-recursive
types; recursive ones need a finiteness argument for unfolding.
-/

namespace STT

/-- Non-recursive data types. -/
def Ty.dt : Ty → Bool
  | .atom _ | .atoms | .num _ | .ints | .empty | .univ _ => true
  | .prod A B | .or A B => A.dt && B.dt
  | .not A => A.dt
  | .arr .empty (.not .empty) => true
  | _ => false

/-- Leaves of the normal form. -/
def Ty.leaf : Ty → Bool
  | .atom _ | .atoms | .num _ | .ints | .univ _ => true
  | .prod A B => A.dt && B.dt
  | .arr .empty (.not .empty) => true
  | _ => false

/-- Leaves with a kind: what the witness constructions need. -/
def Ty.kleaf : Ty → Bool
  | .atom _ | .atoms | .num _ | .ints | .univ _ | .prod _ _ => true
  | .arr .empty (.not .empty) => true
  | _ => false

set_option linter.unusedSimpArgs false in
theorem Ty.leaf_kleaf {T : Ty} (h : T.leaf = true) : T.kleaf = true := by
  cases T <;> try simp_all [Ty.leaf, Ty.kleaf]
  rename_i A B
  cases A <;> try simp_all [Ty.leaf, Ty.kleaf]
  cases B <;> try simp_all [Ty.leaf, Ty.kleaf]
  rename_i C
  cases C <;> simp_all [Ty.leaf, Ty.kleaf]

/-- Depth of pairs. -/
def Ty.pd : Ty → Nat
  | .prod A B => max A.pd B.pd + 1
  | .or A B => max A.pd B.pd
  | .not A => A.pd
  | _ => 0

/-- Height of the Boolean structure, which bounds the fuel of `dnf`. -/
def Ty.hgt : Ty → Nat
  | .or A B => max A.hgt B.hgt + 1
  | .not A => A.hgt + 1
  | _ => 1

def Lit.ty : Lit → Ty
  | .pos T | .neg T => T

namespace Complete

/-! ## Fuel -/

theorem dnf_mono : ∀ (f : Nat) (p : Bool) (T : Ty) (d : List Clause), dnf f p T = some d →
    dnf (f + 1) p T = some d := by
  intro f
  induction f with
  | zero => intro p T d h; simp [dnf] at h
  | succ f ih =>
    intro p T d h
    cases p <;> cases T <;> simp only [dnf, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Bool.not_false, Bool.not_true] at h ⊢
    all_goals first
      | exact h
      | (obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, ih _ _ _ ha, b, ih _ _ _ hb, rfl⟩)
      | exact ih _ _ _ h
      | (split at h
         · split
           · exact ih _ _ _ h
           · contradiction
         · cases h)

theorem dnf_mono' {f g : Nat} {p : Bool} {T : Ty} {d : List Clause} (h : dnf f p T = some d)
    (hfg : f ≤ g) : dnf g p T = some d := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact dnf_mono _ _ _ _ ih

theorem emptyProd_mono {r r' : Ty → Bool} (hr : ∀ X, r X = true → r' X = true) {c : Clause}
    (h : emptyProd r c = true) : emptyProd r' c = true := by
  simp only [emptyProd, Bool.or_eq_true, List.all_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl h
  · exact .inr fun sr hs => by
      have := h sr hs
      rcases this with h' | h'
      · exact .inl (hr _ h')
      · exact .inr (hr _ h')

theorem emptyFun_mono {s s' : Ty → Ty → Bool} (hs : ∀ A B, s A B = true → s' A B = true) {c : Clause}
    (h : emptyFun s c = true) : emptyFun s' c = true := by
  simp only [emptyFun, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
  rcases h with h | ⟨cd, hcd, h₁, h₂⟩
  · exact .inl h
  · refine .inr ⟨cd, hcd, hs _ _ h₁, fun sr hsr => ?_⟩
    rcases h₂ sr hsr with (h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr (hs _ _ h))
    · exact .inr (hs _ _ h)

theorem clauseEmpty_mono {r r' : Ty → Bool} {s s' : Ty → Ty → Bool}
    (hr : ∀ X, r X = true → r' X = true) (hs : ∀ A B, s A B = true → s' A B = true) {c : Clause}
    (h : clauseEmpty r s c = true) : clauseEmpty r' s' c = true := by
  simp only [clauseEmpty, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with h | ⟨⟨⟨⟨ha, hi⟩, hp⟩, hf⟩, hst⟩
  · exact .inl h
  · exact .inr ⟨⟨⟨⟨ha, hi⟩, emptyProd_mono hr hp⟩, emptyFun_mono hs hf⟩, hst⟩

theorem emp_mono : ∀ (f : Nat) (M : List Ty) (T : Ty), emp f M T = true → emp (f + 1) M T = true := by
  intro f
  induction f with
  | zero => intro M T h; simp [emp] at h
  | succ f ih =>
    intro M T h
    simp only [emp, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl h
    · refine .inr ?_
      split at h
      · cases h
      · rename_i d hd
        rw [dnf_mono _ _ _ _ hd]
        simp only [List.all_eq_true] at h ⊢
        exact fun c hc => clauseEmpty_mono (ih _) (fun A B => ih _ _) (h c hc)

theorem emp_mono' {f g : Nat} {M : List Ty} {T : Ty} (h : emp f M T = true) (hfg : f ≤ g) :
    emp g M T = true := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact emp_mono _ _ _ ih

/-- Finitely many goals, each true with enough fuel, are all true with enough fuel. -/
theorem fuel_all {α : Type} {P : Nat → α → Prop} (hP : ∀ f g x, P f x → f ≤ g → P g x) :
    ∀ (l : List α), (∀ x ∈ l, ∃ f, P f x) → ∃ f, ∀ x ∈ l, P f x
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | x :: l, h => by
    obtain ⟨f₁, h₁⟩ := h x List.mem_cons_self
    obtain ⟨f₂, h₂⟩ := fuel_all hP l fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨max f₁ f₂, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hP _ _ _ h₁ (Nat.le_max_left _ _)
    · exact hP _ _ _ (h₂ y hy) (Nat.le_max_right _ _)

/-! ## The normal form of data types -/

theorem dnf_total : ∀ (f : Nat) (p : Bool) (T : Ty), T.dt = true → T.hgt ≤ f →
    ∃ d, dnf f p T = some d ∧ ∀ c ∈ d, ∀ l ∈ c, l.ty.leaf = true ∧ l.ty.pd ≤ T.pd := by
  intro f
  induction f with
  | zero => intro p T _ h; cases T <;> simp [Ty.hgt] at h
  | succ f ih =>
    intro p T hT hf
    cases T with
    | or A B =>
      simp only [Ty.dt, Bool.and_eq_true] at hT
      simp only [Ty.hgt] at hf
      obtain ⟨a, ha, la⟩ := ih p A hT.1 (by omega)
      obtain ⟨b, hb, lb⟩ := ih p B hT.2 (by omega)
      cases p
      · refine ⟨cross a b, by simp [dnf, ha, hb], fun c hc l hl => ?_⟩
        simp only [cross, List.mem_flatMap, List.mem_map] at hc
        obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
        rcases List.mem_append.1 hl with hl | hl
        · obtain ⟨h₁, h₂⟩ := la c₁ hc₁ l hl; exact ⟨h₁, by simp only [Ty.pd]; omega⟩
        · obtain ⟨h₁, h₂⟩ := lb c₂ hc₂ l hl; exact ⟨h₁, by simp only [Ty.pd]; omega⟩
      · refine ⟨a ++ b, by simp [dnf, ha, hb], fun c hc l hl => ?_⟩
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨h₁, h₂⟩ := la c hc l hl; exact ⟨h₁, by simp only [Ty.pd]; omega⟩
        · obtain ⟨h₁, h₂⟩ := lb c hc l hl; exact ⟨h₁, by simp only [Ty.pd]; omega⟩
    | not A =>
      simp only [Ty.dt] at hT
      simp only [Ty.hgt] at hf
      obtain ⟨a, ha, la⟩ := ih (!p) A hT (by omega)
      exact ⟨a, by cases p <;> simpa [dnf] using ha, fun c hc l hl => by
        obtain ⟨h₁, h₂⟩ := la c hc l hl; exact ⟨h₁, by simpa [Ty.pd] using h₂⟩⟩
    | empty => cases p <;> exact ⟨_, rfl, by simp⟩
    | arr A B =>
      have : A = .empty ∧ B = .not .empty := by
        cases A <;> try simp [Ty.dt] at hT
        cases B <;> try simp [Ty.dt] at hT
        rename_i C; cases C <;> simp_all [Ty.dt]
      obtain ⟨rfl, rfl⟩ := this
      cases p <;> exact ⟨_, rfl, by simp [Lit.ty, Ty.leaf, Ty.pd]⟩
    | prod A B =>
      cases p <;> exact ⟨_, rfl, by simp [Lit.ty, Ty.leaf, Ty.pd]; simpa [Ty.dt] using hT⟩
    | _ =>
      first
        | (simp [Ty.dt] at hT; done)
        | (cases p <;> exact ⟨_, rfl, by simp [Lit.ty, Ty.leaf, Ty.pd]⟩)

/-! ## Witnesses, kind by kind -/

section Witness
variable {ρ : Env} {η : TEnv} {c : Clause}

theorem leaf_kind {T : Ty} (h : T.kleaf = true) : ∃ k, T.kind = some k := by
  cases T <;> simp_all [Ty.kleaf, Ty.kind]

/-- A value of kind `k` satisfies a clause of leaves without conflict when it satisfies the
literals of kind `k`. -/
theorem clause_of_kind {k : Kind} {v : D} (hk : v.kind = k) (hl : ∀ l ∈ c, l.ty.kleaf = true)
    (hc : conflict k c = false) (h : ∀ l ∈ c, l.ty.kind = some k → l.den ρ η v) :
    Clause.den ρ η v c := by
  intro l hl'
  obtain ⟨k', hk'⟩ := leaf_kind (hl l hl')
  by_cases e : k' = k
  · subst e; exact h l hl' hk'
  · cases l with
    | pos T =>
      exfalso
      simp only [conflict, List.any_eq_false] at hc
      have := hc _ hl'
      simp only [Lit.ty] at hk'
      simp [hk', e] at this
    | neg T =>
      intro hT
      exact e ((Ty.kind_den hk' hT).symm.trans hk)

theorem mem_filterMap_of {α β : Type} {f : α → Option β} {l : List α} {a : α} {b : β}
    (h : a ∈ l) (e : f a = some b) : b ∈ l.filterMap f :=
  List.mem_filterMap.2 ⟨a, h, e⟩

theorem le_sum_of_mem : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | _ :: _, _, .head _ => by simp
  | b :: l, a, .tail _ h => by have := le_sum_of_mem h; simp; omega

theorem fresh_string (l : List String) : ∃ s : String, s ∉ l := by
  let L := (l.map String.length).sum
  have hL : ∀ t ∈ l, t.length ≤ L := fun t ht => le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩)
  refine ⟨"".pushn 'a' (L + 1), fun h => ?_⟩
  have := hL _ h
  have e : ("".pushn 'a' (L + 1)).length = L + 1 := by simp [String.length_pushn]
  omega

theorem fresh_int (l : List Int) : ∃ n : Int, n ∉ l := by
  let L : Int := (l.map Int.natAbs).sum
  have hL : ∀ m ∈ l, m ≤ L := fun m hm => by
    have : m.natAbs ≤ (l.map Int.natAbs).sum := le_sum_of_mem (List.mem_map.2 ⟨m, hm, rfl⟩)
    omega
  exact ⟨L + 1, fun h => by have := hL _ h; omega⟩

theorem atom_witness (hl : ∀ l ∈ c, l.ty.kleaf = true) (h : emptyAtom c = false) :
    ∃ v, Clause.den ρ η v c := by
  simp only [emptyAtom, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hconf, hatoms⟩, hm⟩ := h
  obtain ⟨a, hpos, hneg⟩ : ∃ a, (∀ b ∈ atomPos c, b = a) ∧ a ∉ atomNeg c := by
    split at hm
    · rename_i he
      obtain ⟨a, ha⟩ := fresh_string (atomNeg c)
      exact ⟨a, ⟨(fun b hb => by rw [he] at hb; cases hb), ha⟩⟩
    · rename_i a rest he
      simp only [Bool.or_eq_false_iff, List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not,
        List.contains_eq_mem, decide_eq_false_iff_not] at hm
      refine ⟨a, fun b hb => ?_, hm.2⟩
      rw [he] at hb
      rcases List.mem_cons.1 hb with rfl | hb
      · rfl
      · exact hm.1 b hb
  refine ⟨.atom a, clause_of_kind (k := .atom) rfl hl hconf fun l hl' hk => ?_⟩
  cases l with
  | pos T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hk
    · rename_i b
      exact (hpos b (mem_filterMap_of hl' rfl)).symm ▸ rfl
    · exact ⟨a, rfl⟩
  | neg T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hk
    · rename_i b
      intro e
      have : b ∈ atomNeg c := mem_filterMap_of hl' rfl
      cases e
      exact hneg this
    · simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hatoms
      exact absurd hl' hatoms

theorem int_witness (hl : ∀ l ∈ c, l.ty.kleaf = true) (h : emptyInt c = false) :
    ∃ v, Clause.den ρ η v c := by
  simp only [emptyInt, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hconf, hints⟩, hm⟩ := h
  obtain ⟨a, hpos, hneg⟩ : ∃ a, (∀ b ∈ numPos c, b = a) ∧ a ∉ numNeg c := by
    split at hm
    · rename_i he
      obtain ⟨a, ha⟩ := fresh_int (numNeg c)
      exact ⟨a, ⟨(fun b hb => by rw [he] at hb; cases hb), ha⟩⟩
    · rename_i a rest he
      simp only [Bool.or_eq_false_iff, List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not,
        List.contains_eq_mem, decide_eq_false_iff_not] at hm
      refine ⟨a, fun b hb => ?_, hm.2⟩
      rw [he] at hb
      rcases List.mem_cons.1 hb with rfl | hb
      · rfl
      · exact hm.1 b hb
  refine ⟨.int a, clause_of_kind (k := .int) rfl hl hconf fun l hl' hk => ?_⟩
  cases l with
  | pos T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hk
    · rename_i b
      exact (hpos b (mem_filterMap_of hl' rfl)).symm ▸ rfl
    · exact ⟨a, rfl⟩
  | neg T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hk
    · rename_i b
      intro e
      have : b ∈ numNeg c := mem_filterMap_of hl' rfl
      cases e
      exact hneg this
    · simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hints
      exact absurd hl' hints

/-- Sets of rank exactly `k`: `∅`, `{∅}`, `{{∅}}`, … -/
def sk : Nat → D
  | 0 => .set Empty Empty.elim
  | k + 1 => .set Unit fun _ => sk k

theorem rk_sk : ∀ (k n : Nat), Rk (sk k) n ↔ k < n
  | 0, 0 => by simp [sk, Rk]
  | 0, n + 1 => by simp only [sk, Rk]; exact ⟨fun _ => Nat.succ_pos _, fun _ a => a.elim⟩
  | k + 1, 0 => by simp [sk, Rk]
  | k + 1, n + 1 => by simp only [sk, Rk]; rw [rk_sk k n]; exact ⟨fun h => by have := h (); omega, fun h _ => by omega⟩

theorem max_above (l : List Nat) :
    (∀ m ∈ l, m < l.foldr (fun m k => max (m + 1) k) 0) ∧
      ∀ n, (∀ m ∈ l, m < n) → l.foldr (fun m k => max (m + 1) k) 0 ≤ n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨by omega, fun m hm => by have := ih.1 m hm; omega⟩, fun n ⟨h₁, h₂⟩ => ?_⟩
    have := ih.2 n h₂
    omega

theorem set_witness (hl : ∀ l ∈ c, l.ty.kleaf = true) (h : emptySet c = false) :
    ∃ v, Clause.den ρ η v c := by
  simp only [emptySet, Bool.or_eq_false_iff] at h
  obtain ⟨hconf, hm⟩ := h
  have hlt : ∀ n ∈ univPos c, ∀ m ∈ univNeg c, m < n := by
    intro n hn m hm'
    simp only [List.any_eq_false, List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hm
    have := hm n hn m hm'
    omega
  let k := (univNeg c).foldr (fun m k => max (m + 1) k) 0
  obtain ⟨habove, hleast⟩ := max_above (univNeg c)
  refine ⟨sk k, clause_of_kind (k := .set) (by cases k <;> rfl) hl hconf fun l hl' hkd => ?_⟩
  cases l with
  | pos T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hkd
    rename_i n
    have hn : n ∈ univPos c := mem_filterMap_of hl' rfl
    refine ⟨by cases k <;> trivial, (rk_sk k (n + 1)).2 ?_⟩
    have := hleast n (hlt n hn)
    omega
  | neg T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hkd
    rename_i m
    have hmn : m ∈ univNeg c := mem_filterMap_of hl' rfl
    intro ⟨_, hr⟩
    have := (rk_sk k (m + 1)).1 hr
    have := habove m hmn
    omega

theorem splits_cover {α : Type} : ∀ {l : List α} {sr : List α × List α}, sr ∈ splits l →
    ∀ x ∈ l, x ∈ sr.1 ∨ x ∈ sr.2
  | [], _, _, _, h => nomatch h
  | y :: ys, sr, h, x, hx => by
    simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨⟨S, R⟩, hm, h⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases h with rfl | rfl
      · exact .inl List.mem_cons_self
      · exact .inr List.mem_cons_self
    · have := splits_cover hm x hx
      rcases h with rfl | rfl
      · rcases this with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h
      · rcases this with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

/-- The two component types of a product split. -/
def X₁ (c : Clause) (sr : List (Ty × Ty) × List (Ty × Ty)) : Ty :=
  .and (bigAnd (dedupT ((prodPos c).map Prod.fst))) (.not (bigOr (dedupT (sr.1.map Prod.fst))))
def X₂ (c : Clause) (sr : List (Ty × Ty) × List (Ty × Ty)) : Ty :=
  .and (bigAnd (dedupT ((prodPos c).map Prod.snd))) (.not (bigOr (dedupT (sr.2.map Prod.snd))))

theorem prod_witness (hl : ∀ l ∈ c, l.ty.kleaf = true) (hconf : conflict .prod c = false)
    {sr : List (Ty × Ty) × List (Ty × Ty)} (hsr : sr ∈ splits (prodNeg c)) {a b : D}
    (ha : den (X₁ c sr) ρ η a) (hb : den (X₂ c sr) ρ η b) : Clause.den ρ η (.pair a b) c := by
  simp only [X₁, X₂, den_and, den_bigAnd, den_bigOr, den, mem_dedupT, List.mem_map] at ha hb
  refine clause_of_kind (k := .prod) rfl hl hconf fun l hl' hk => ?_
  cases l with
  | pos T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hk
    rename_i A B
    have hm : (A, B) ∈ prodPos c := mem_filterMap_of hl' rfl
    exact ⟨a, b, rfl, ha.1 A ⟨_, hm, rfl⟩, hb.1 B ⟨_, hm, rfl⟩⟩
  | neg T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hk
    rename_i A B
    have hm : (A, B) ∈ prodNeg c := mem_filterMap_of hl' rfl
    rintro ⟨a', b', e, hA, hB⟩
    cases e
    rcases splits_cover hsr _ hm with h | h
    · exact ha.2 ⟨A, ⟨_, h, rfl⟩, hA⟩
    · exact hb.2 ⟨B, ⟨_, h, rfl⟩, hB⟩

theorem fn_witness (hl : ∀ l ∈ c, l.ty.kleaf = true) (hconf : conflict .fn c = false)
    (hn : arrNeg c = []) : ∃ v, Clause.den ρ η v c := by
  refine ⟨.clo (fun _ => default) (.var 0), clause_of_kind (k := .fn) rfl hl hconf fun l hl' hk => ?_⟩
  cases l with
  | pos T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hk
    rename_i A B
    have := hl _ hl'
    simp only [Lit.ty] at this
    cases A <;> simp [Ty.kleaf] at this
    exact ⟨⟨_, _, rfl⟩, fun _ h => h.elim⟩
  | neg T =>
    cases T <;> simp [Ty.kind, Lit.ty] at hk
    have : _ ∈ arrNeg c := mem_filterMap_of hl' rfl
    rw [hn] at this; cases this

end Witness

/-! ## Fuel for the function kind -/

theorem bigOr_dt : ∀ {L : List Ty}, (∀ A ∈ L, A.dt = true) → (bigOr L).dt = true
  | [], _ => rfl
  | [A], h => h A List.mem_cons_self
  | A :: B :: L, h => by
    simp only [bigOr, Ty.dt, Bool.and_eq_true]
    exact ⟨h A List.mem_cons_self, bigOr_dt fun C hC => h C (List.mem_cons_of_mem _ hC)⟩

theorem bigAnd_dt : ∀ {L : List Ty}, (∀ A ∈ L, A.dt = true) → (bigAnd L).dt = true
  | [], _ => rfl
  | [A], h => h A List.mem_cons_self
  | A :: B :: L, h => by
    simp only [bigAnd, Ty.and, Ty.dt, Bool.and_eq_true]
    exact ⟨h A List.mem_cons_self, bigAnd_dt fun C hC => h C (List.mem_cons_of_mem _ hC)⟩

/-- `0 ∧ Y` is shown empty by the normal form alone. -/
theorem emp_empty_and {Y : Ty} (hY : Y.dt = true) (M : List Ty) : emp (Y.hgt + 4) M (.and .empty Y) = true := by
  obtain ⟨d, hd, -⟩ := dnf_total (Y.hgt) true Y hY (Nat.le_refl _)
  have hh : 1 ≤ Y.hgt := by cases Y <;> simp [Ty.hgt]
  obtain ⟨h, hh'⟩ : ∃ h, Y.hgt = h + 1 := ⟨Y.hgt - 1, by omega⟩
  rw [hh'] at hd ⊢
  have key : dnf (h + 4) true (.and .empty Y) = some [] := by
    have e : dnf (h + 4) true (.and .empty Y) =
        (do let a ← dnf (h + 2) false (.not .empty); let b ← dnf (h + 2) false (.not Y); pure (cross a b)) := rfl
    have e₁ : dnf (h + 2) false (.not .empty) = some [] := rfl
    have e₂ : dnf (h + 2) false (.not Y) = dnf (h + 1) true Y := rfl
    rw [e, e₁, e₂, hd]; rfl
  rw [show h + 1 + 4 = (h + 4) + 1 from rfl, emp, key]
  simp

theorem leaf_arr {A B : Ty} (h : (Ty.arr A B).kleaf = true) : A = .empty := by
  cases A <;> simp [Ty.kleaf] at h ⊢

/-- Every leaf arrow is `0 → 1`. -/
theorem arr_leaf {c : Clause} (hl : ∀ l ∈ c, l.ty.kleaf = true) {A B : Ty} :
    ((A, B) ∈ arrPos c ∨ (A, B) ∈ arrNeg c) → A = .empty := by
  rintro (h | h)
  all_goals
    simp only [arrPos, arrNeg, List.mem_filterMap] at h
    obtain ⟨l, hl', e⟩ := h
    have := hl l hl'
    cases l <;> rename_i T <;> cases T <;> simp at e
    obtain ⟨e1, -⟩ := e
    exact e1 ▸ leaf_arr this

theorem fn_fuel {c : Clause} (hl : ∀ l ∈ c, l.ty.kleaf = true) (hn : arrNeg c ≠ []) :
    ∃ f, emptyFun (fun A B => emp f [] (.and A (.not B))) c = true := by
  obtain ⟨⟨C, E⟩, hCE⟩ := List.exists_mem_of_ne_nil _ hn
  have hC : C = .empty := arr_leaf hl (.inr hCE)
  subst hC
  have domdt : ∀ L : List (Ty × Ty), (∀ x ∈ L, x ∈ arrPos c) → (Ty.not (bigOr (L.map Prod.fst))).dt = true := by
    intro L hL
    simp only [Ty.dt]
    refine bigOr_dt fun A hA => ?_
    obtain ⟨⟨A', B'⟩, hm, rfl⟩ := List.mem_map.1 hA
    rw [arr_leaf hl (.inl (hL _ hm))]; rfl
  obtain ⟨f₁, h₁⟩ : ∃ f, ∀ sr ∈ splits (arrPos c),
      emp f [] (.and .empty (.not (bigOr (sr.1.map Prod.fst)))) = true :=
    fuel_all (P := fun f sr => emp f [] (.and .empty (.not (bigOr (sr.1.map Prod.fst))))  = true)
      (fun f g _ h hfg => emp_mono' h hfg) _ fun sr hsr =>
        ⟨_, emp_empty_and (domdt _ fun x hx => (splits_sub hsr).1 x hx) []⟩
  let f₀ := (Ty.not (bigOr ((arrPos c).map Prod.fst))).hgt + 4
  refine ⟨max f₀ f₁, ?_⟩
  simp only [emptyFun, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true]
  refine .inr ⟨(.empty, E), hCE, emp_mono' (emp_empty_and (domdt _ fun x hx => hx) []) (Nat.le_max_left _ _),
    fun sr hsr => .inl (.inr (emp_mono' (h₁ sr hsr) (Nat.le_max_right _ _)))⟩

/-! ## Completeness -/

def pdL (L : List Ty) : Nat := L.foldr (fun A n => max A.pd n) 0

theorem pd_bigAnd : ∀ L : List Ty, (bigAnd L).pd ≤ pdL L
  | [] => by simp [bigAnd, Ty.any, Ty.pd, pdL]
  | [A] => by simp [bigAnd, pdL]
  | A :: B :: L => by
    have := pd_bigAnd (B :: L)
    simp only [bigAnd, Ty.and, Ty.pd, pdL, List.foldr_cons] at this ⊢
    omega

theorem pd_bigOr : ∀ L : List Ty, (bigOr L).pd ≤ pdL L
  | [] => by simp [bigOr, Ty.pd, pdL]
  | [A] => by simp [bigOr, pdL]
  | A :: B :: L => by
    have := pd_bigOr (B :: L)
    simp only [bigOr, Ty.pd, pdL, List.foldr_cons] at this ⊢
    omega

theorem pdL_lt {p : Nat} (hp : 0 < p) : ∀ {L : List Ty}, (∀ A ∈ L, A.pd < p) → pdL L < p
  | [], _ => hp
  | A :: L, h => by
    have := pdL_lt hp (L := L) fun B hB => h B (List.mem_cons_of_mem _ hB)
    have := h A List.mem_cons_self
    simp only [pdL, List.foldr_cons] at *
    omega

/-- Components of the pairs in a clause of leaves are data types, below the clause's depth. -/
theorem comp_facts {c : Clause} {P : Nat} (hlit : ∀ l ∈ c, l.ty.leaf = true ∧ l.ty.pd ≤ P)
    {A B : Ty} (h : (A, B) ∈ prodPos c ∨ (A, B) ∈ prodNeg c) :
    A.dt = true ∧ B.dt = true ∧ A.pd < P ∧ B.pd < P := by
  rcases h with h | h
  all_goals
    simp only [prodPos, prodNeg, List.mem_filterMap] at h
    obtain ⟨l, hl', e⟩ := h
    obtain ⟨h₁, h₂⟩ := hlit l hl'
    cases l <;> rename_i T <;> cases T <;> simp at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [Lit.ty, Ty.leaf, Ty.pd, Bool.and_eq_true] at h₁ h₂
    exact ⟨h₁.1, h₁.2, by omega, by omega⟩

theorem X_dt {P : Nat} {L₁ L₂ : List Ty} (h₁ : ∀ A ∈ L₁, A.dt = true ∧ A.pd < P) (h₂ : ∀ A ∈ L₂, A.dt = true ∧ A.pd < P) :
    (Ty.and (bigAnd L₁) (.not (bigOr L₂))).dt = true ∧
      (0 < P → (Ty.and (bigAnd L₁) (.not (bigOr L₂))).pd < P) := by
  refine ⟨?_, fun hp => ?_⟩
  · simp only [Ty.and, Ty.dt, Bool.and_eq_true]
    exact ⟨bigAnd_dt fun A hA => (h₁ A hA).1, bigOr_dt fun A hA => (h₂ A hA).1⟩
  · have a := pd_bigAnd L₁
    have b := pd_bigOr L₂
    have c₁ := pdL_lt hp fun A hA => (h₁ A hA).2
    have c₂ := pdL_lt hp fun A hA => (h₂ A hA).2
    simp only [Ty.and, Ty.pd]
    omega

theorem complete {ρ : Env} {η : TEnv} (hη : ∀ X, Closed (η X)) : ∀ (n : Nat) (T : Ty) (M : List Ty),
    T.dt = true → T.pd < n → (∀ v, ¬den T ρ η v) → ∃ f, emp f M T = true := by
  intro n
  induction n with
  | zero => intro T M _ h; omega
  | succ n ih =>
    intro T M hT hn hE
    obtain ⟨d, hd, hlits⟩ := dnf_total T.hgt true T hT (Nat.le_refl _)
    have hcE : ∀ c ∈ d, ∀ v, ¬Clause.den ρ η v c := fun c hc v hv =>
      hE v (by
        have := (dnf_sound _ _ _ _ hd ρ η hη v).1 ⟨c, hc, hv⟩
        simpa [polDen] using this)
    have hc : ∀ c ∈ d, ∃ f, clauseEmpty (emp f (T :: M)) (fun A B => emp f [] (.and A (.not B))) c = true := by
      intro c hcd
      have hlit := hlits c hcd
      have hl : ∀ l ∈ c, l.ty.kleaf = true := fun l hl => Ty.leaf_kleaf (hlit l hl).1
      have hE' := hcE c hcd
      have hA : emptyAtom c = true := Classical.byContradiction fun h => by
        obtain ⟨v, hv⟩ := atom_witness (ρ := ρ) (η := η) hl (by simpa using h); exact hE' v hv
      have hI : emptyInt c = true := Classical.byContradiction fun h => by
        obtain ⟨v, hv⟩ := int_witness (ρ := ρ) (η := η) hl (by simpa using h); exact hE' v hv
      have hS : emptySet c = true := Classical.byContradiction fun h => by
        obtain ⟨v, hv⟩ := set_witness (ρ := ρ) (η := η) hl (by simpa using h); exact hE' v hv
      obtain ⟨fp, hp⟩ : ∃ f, emptyProd (emp f (T :: M)) c = true := by
        by_cases hconf : conflict .prod c = true
        · exact ⟨0, by simp [emptyProd, hconf]⟩
        · have hconf' : conflict .prod c = false := by simpa using hconf
          have hsrs : ∀ sr ∈ splits (prodNeg c),
              ∃ f, emp f (T :: M) (X₁ c sr) = true ∨ emp f (T :: M) (X₂ c sr) = true := by
            intro sr hsr
            have hsub := splits_sub hsr
            have fst₁ : ∀ A ∈ dedupT ((prodPos c).map Prod.fst), A.dt = true ∧ A.pd < T.pd := by
              intro A hA; obtain ⟨⟨A', B'⟩, hm, rfl⟩ := List.mem_map.1 (mem_dedupT.1 hA)
              have := comp_facts hlit (.inl hm); exact ⟨this.1, this.2.2.1⟩
            have snd₁ : ∀ A ∈ dedupT ((prodPos c).map Prod.snd), A.dt = true ∧ A.pd < T.pd := by
              intro A hA; obtain ⟨⟨A', B'⟩, hm, rfl⟩ := List.mem_map.1 (mem_dedupT.1 hA)
              have := comp_facts hlit (.inl hm); exact ⟨this.2.1, this.2.2.2⟩
            have fst₂ : ∀ A ∈ dedupT (sr.1.map Prod.fst), A.dt = true ∧ A.pd < T.pd := by
              intro A hA; obtain ⟨⟨A', B'⟩, hm, rfl⟩ := List.mem_map.1 (mem_dedupT.1 hA)
              have := comp_facts hlit (.inr (hsub.1 _ hm)); exact ⟨this.1, this.2.2.1⟩
            have snd₂ : ∀ A ∈ dedupT (sr.2.map Prod.snd), A.dt = true ∧ A.pd < T.pd := by
              intro A hA; obtain ⟨⟨A', B'⟩, hm, rfl⟩ := List.mem_map.1 (mem_dedupT.1 hA)
              have := comp_facts hlit (.inr (hsub.2 _ hm)); exact ⟨this.2.1, this.2.2.2⟩
            obtain ⟨dt₁, pd₁⟩ := X_dt fst₁ fst₂
            obtain ⟨dt₂, pd₂⟩ := X_dt snd₁ snd₂
            -- One component is empty, or the pair of witnesses would satisfy the clause.
            by_cases e₁ : ∃ a, den (X₁ c sr) ρ η a
            · by_cases e₂ : ∃ b, den (X₂ c sr) ρ η b
              · obtain ⟨a, ha⟩ := e₁; obtain ⟨b, hb⟩ := e₂
                exact (hE' _ (prod_witness hl hconf' hsr ha hb)).elim
              · -- An empty component means some pair literal exists, so the depth is positive.
                have hp : 0 < T.pd := Classical.byContradiction fun h0 => e₂ ⟨.atom "a", by
                  have hP : prodPos c = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
                    by have := comp_facts hlit (.inl hx); omega
                  have hN : sr.2 = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
                    by have := comp_facts hlit (.inr (hsub.2 _ hx)); omega
                  simp [X₂, hP, hN, dedupT, bigAnd, bigOr, den_and, den]⟩
                obtain ⟨f, hf⟩ := ih (X₂ c sr) (T :: M) dt₂ (by have h' : (X₂ c sr).pd < T.pd := pd₂ hp; omega)
                  fun v hv => e₂ ⟨v, hv⟩
                exact ⟨f, .inr hf⟩
            · have hp : 0 < T.pd := Classical.byContradiction fun h0 => e₁ ⟨.atom "a", by
                have hP : prodPos c = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
                  by have := comp_facts hlit (.inl hx); omega
                have hN : sr.1 = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
                  by have := comp_facts hlit (.inr (hsub.1 _ hx)); omega
                simp [X₁, hP, hN, dedupT, bigAnd, bigOr, den_and, den]⟩
              obtain ⟨f, hf⟩ := ih (X₁ c sr) (T :: M) dt₁ (by have h' : (X₁ c sr).pd < T.pd := pd₁ hp; omega)
                fun v hv => e₁ ⟨v, hv⟩
              exact ⟨f, .inl hf⟩
          obtain ⟨f, hf⟩ := fuel_all
            (P := fun f sr => emp f (T :: M) (X₁ c sr) = true ∨ emp f (T :: M) (X₂ c sr) = true)
            (fun f g sr h hfg => h.elim (fun h => .inl (emp_mono' h hfg)) (fun h => .inr (emp_mono' h hfg)))
            (splits (prodNeg c)) hsrs
          refine ⟨f, ?_⟩
          simp only [emptyProd, Bool.or_eq_true, List.all_eq_true]
          exact .inr fun sr hsr => hf sr hsr
      obtain ⟨ff, hfn⟩ : ∃ f, emptyFun (fun A B => emp f [] (.and A (.not B))) c = true := by
        by_cases hconf : conflict .fn c = true
        · exact ⟨0, by simp [emptyFun, hconf]⟩
        · by_cases hn : arrNeg c = []
          · obtain ⟨v, hv⟩ := fn_witness (ρ := ρ) (η := η) hl (by simpa using hconf) hn
            exact (hE' v hv).elim
          · exact fn_fuel hl hn
      refine ⟨max fp ff, ?_⟩
      simp only [clauseEmpty, Bool.or_eq_true, Bool.and_eq_true]
      exact .inr ⟨⟨⟨⟨hA, hI⟩, emptyProd_mono (fun X h => emp_mono' h (Nat.le_max_left _ _)) hp⟩,
        emptyFun_mono (fun A B h => emp_mono' h (Nat.le_max_right _ _)) hfn⟩, hS⟩
    obtain ⟨F, hF⟩ := fuel_all
      (P := fun f c => clauseEmpty (emp f (T :: M)) (fun A B => emp f [] (.and A (.not B))) c = true)
      (fun f g c h hfg => clauseEmpty_mono (fun X h => emp_mono' h hfg) (fun A B h => emp_mono' h hfg) h)
      d hc
    refine ⟨max F T.hgt + 1, ?_⟩
    rw [emp, dnf_mono' hd (Nat.le_max_right _ _)]
    simp only [Bool.or_eq_true, List.all_eq_true]
    exact .inr fun c hcd => clauseEmpty_mono (fun X h => emp_mono' h (Nat.le_max_left _ _))
      (fun A B h => emp_mono' h (Nat.le_max_left _ _)) (hF c hcd)

end Complete

/-- **Completeness for data types.** If `A ⊆ B`, the algorithm says so, given enough fuel. -/
theorem subAlg_complete {A B : Ty} (hA : A.dt = true) (hB : B.dt = true) (ρ : Env)
    (h : ∀ v, den A ρ η₀ v → den B ρ η₀ v) : ∃ n, subAlgF n A B = true := by
  have hT : (Ty.and A (.not B)).dt = true := by simp [Ty.and, Ty.dt, hA, hB]
  exact Complete.complete η₀_closed _ (Ty.and A (.not B)) [] hT (Nat.lt_succ_self _) fun v hv => by
    rw [den_and] at hv; exact hv.2 (h v hv.1)

end STT
