module

public import Erlang.program
public import RecGroupUpdWidBW

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The semantics of `map_update_box/6` and `map_update_widen/3` for any constant update, from the maps of a type (the
phase-1 `wlg_sem` and `box_sem_iff` with their helpers), for lines over any class with the facts of `OptBase` instead
of `LEF`, so they apply to the lines of the static map types of a recursive group. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem wline_witnessPBW (ef : OptBase E V den K) {L : Term} (hL : MLine E L) {Ds : List String} (hA : "atom" ∉ Ds)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) {P : String → V → Prop} {w : MW V} (hw : WLineP den L Ds P w) (F : List MKey) :
    ∃ u, InMLine den L u ∧ (∀ s, w (.atom s) = u (.atom s)) ∧ (∀ k i, domKind k ∉ Ds → w (.dom k i) = u (.dom k i)) ∧
      ∀ k i, .dom k i ∈ F → domKind k ∈ Ds →
        (w (.dom k i) = none ∨ w (.dom k i) = u (.dom k i) ∨ ∃ x, w (.dom k i) = some x ∧ P (domKind k) x) := by
  classical
  obtain ⟨tag, l, negs, rfl, hwm, hkn⟩ := hw
  obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hL
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  -- What escapes a dropped negation.
  let Esc : Term → Fin 11 × V → Prop := fun N p => domKind p.1 ∈ Ds ∧ den (tagType tag (domKind p.1)) p.2 ∧
    ∀ (kN : Int) (nt : Term) (nl : List (Term × Term)), N = .tuple #[.integer kN, nt, fieldsTerm nl] →
      ¬den (tagType nt (domKind p.1)) p.2
  let pick : Term → Option (Fin 11 × V) := fun N => if h : ∃ p, Esc N p then some h.choose else none
  have exDrop : ∀ N ∈ negs, ¬KeptNeg den tag Ds N → ∃ p, Esc N p := by
    intro N mN nk
    obtain ⟨kN, nt, nl, rfl, -, -⟩ := lits N mN
    have : ¬∀ d ∈ Ds, SubAt den tag nt d := fun h => nk ⟨kN, nt, nl, rfl, h⟩
    obtain ⟨d, hd⟩ := Classical.not_forall.mp this
    obtain ⟨md, hd⟩ := Classical.not_imp.mp hd
    obtain ⟨y, hy⟩ := Classical.not_forall.mp hd
    obtain ⟨hy₁, hy₂⟩ := Classical.not_imp.mp hy
    have dA : d ≠ "atom" := fun h => hA (h ▸ md)
    obtain ⟨k, rfl⟩ := domKind_of (hD _ md) dA
    refine ⟨(k, y), md, hy₁, fun kN' nt' nl' e' => ?_⟩
    obtain ⟨-, rfl, -⟩ := tuple3_inj e'
    exact hy₂
  let J := freshIdx F
  let isOld : Fin 11 → Option V → Prop := fun k o => ∃ x, o = some x ∧ den (tagType tag (domKind k)) x
  let u : MW V := fun κ => match κ with
    | .atom s => w (.atom s)
    | .dom k i => if domKind k ∈ Ds then
        (if MKey.dom k i ∈ F then (if isOld k (w (.dom k i)) then w (.dom k i) else none)
         else if J ≤ i then (match negs[i - J]? with
             | some N => (match pick N with | some p => if p.1 = k then some p.2 else none | none => none)
             | none => none)
         else none)
      else w (.dom k i)
  have pickOk : ∀ N p, pick N = some p → Esc N p := by
    intro N p hp
    simp only [pick] at hp
    split at hp
    · rename_i h; cases hp; exact h.choose_spec
    · cases hp
  have uA : ∀ s, u (.atom s) = w (.atom s) := fun s => rfl
  have uN : ∀ k i, domKind k ∉ Ds → u (.dom k i) = w (.dom k i) := fun k i h => by simp [u, h]
  have uF : ∀ k i, MKey.dom k i ∈ F → domKind k ∈ Ds →
      u (.dom k i) = if isOld k (w (.dom k i)) then w (.dom k i) else none := fun k i m h => by simp [u, h, m]
  -- Every value of the witness at a domain key is allowed by the tag.
  have allowed : ∀ k i, TagSem den tag (domKind k) (u (.dom k i)) := by
    intro k i
    rw [tagSem_iffW ef g]
    by_cases dk : domKind k ∈ Ds
    · by_cases mF : MKey.dom k i ∈ F
      · rw [uF k i mF dk]
        split
        · rename_i h; obtain ⟨x, e, hx⟩ := h; exact Or.inr ⟨x, e, hx⟩
        · exact Or.inl rfl
      · simp only [u, dk, ↓reduceIte, mF]
        split
        · cases hN : negs[i - J]? with
          | none => exact Or.inl rfl
          | some N =>
            simp only
            cases hp : pick N with
            | none => exact Or.inl rfl
            | some p =>
              simp only
              by_cases e : p.1 = k
              · obtain ⟨-, hy, -⟩ := pickOk N p hp
                rw [e] at hy
                simp only [e, ↓reduceIte]
                exact Or.inr ⟨_, rfl, hy⟩
              · simp [e]
        · exact Or.inl rfl
    · rw [uN k i dk]
      rcases hwm.2 k i with h | ⟨x, e, h | ⟨h, -⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, e, h⟩
      · exact absurd h dk
  refine ⟨u, ⟨tag, l, negs, rfl, ⟨fun s => by rw [uA]; exact hwm.1 s, allowed⟩, fun N mN hN => ?_⟩, fun s => (uA s).symm,
    fun k i h => (uN k i h).symm, fun k i mF dk => ?_⟩
  · obtain ⟨kN, nt, nl, rfl, gN, slN⟩ := lits N mN
    obtain ⟨kN', nt', nl', e', hm⟩ := hN
    obtain ⟨-, rfl, e₃⟩ := tuple3_inj e'
    obtain rfl := fieldsTerm_inj e₃
    by_cases kept : KeptNeg den tag Ds (.tuple #[.integer kN, nt, fieldsTerm nl])
    · -- A kept negation already excludes the line's maps on their non-updated part.
      refine hkn _ mN kept ⟨kN, nt, nl, rfl, fun s => by rw [← uA]; exact hm.atoms s, fun k i => ?_⟩
      obtain ⟨kN'', nt'', nl'', e'', sub⟩ := kept
      obtain ⟨-, rfl, -⟩ := tuple3_inj e''
      by_cases dk : domKind k ∈ Ds
      · rcases hwm.2 k i with h | ⟨x, e, h | ⟨_, h⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, e, Or.inl (sub _ dk x h)⟩
        · exact Or.inr ⟨x, e, Or.inr ⟨dk, h⟩⟩
      · have := hm.doms k i
        rw [uN k i dk, tagSem_iffW ef gN] at this
        rcases this with h | ⟨x, e, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, e, Or.inl h⟩
    · -- A dropped negation misses the fresh key holding its escape value.
      obtain ⟨p, hp⟩ := exDrop _ mN kept
      have hpick : ∃ q, pick (.tuple #[.integer kN, nt, fieldsTerm nl]) = some q :=
        ⟨_, by simp only [pick, show ∃ p, Esc (.tuple #[.integer kN, nt, fieldsTerm nl]) p from ⟨p, hp⟩, ↓reduceDIte]; rfl⟩
      obtain ⟨q, hq⟩ := hpick
      obtain ⟨dq, -, nq⟩ := pickOk _ q hq
      obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp mN
      have fresh : MKey.dom q.1 (J + idx) ∉ F := freshIdx_not_mem (by omega)
      have uq : u (.dom q.1 (J + idx)) = some q.2 := by
        simp [u, dq, fresh, hidx, hq]
      have := hm.doms q.1 (J + idx)
      rw [uq, tagSem_iffW ef gN] at this
      rcases this with h | ⟨x, e, h⟩
      · cases h
      · cases e; exact nq kN nt nl rfl h
  · rw [uF k i mF dk]
    rcases hwm.2 k i with h | ⟨x, e, h | ⟨_, h⟩⟩
    · exact Or.inl h
    · right; left
      simp only [show isOld k (w (.dom k i)) from ⟨x, e, h⟩, ↓reduceIte]
    · exact Or.inr (Or.inr ⟨x, e, h⟩)


/-- A map agreeing, on every finite set of keys, with some map of a line is a map of the widened line. -/
theorem wline_of_agreePBW (ef : OptBase E V den K) {L : Term} (hL : MLine E L) {Ds : List String} {P : String → V → Prop} {w : MW V}
    (h : ∀ F, ∃ u, InMLine den L u ∧ AgreeP Ds P F w u) : WLineP den L Ds P w := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨u₀, hu₀, a₀⟩ := h []
  obtain ⟨m₀, n₀⟩ := inMLine_iff.mp hu₀
  refine ⟨tag, l, negs, rfl, ⟨fun s => by rw [a₀.1 s]; exact m₀.atoms s, fun k i => ?_⟩, fun N mN kept hN => ?_⟩
  · obtain ⟨u, hu, a⟩ := h [.dom k i]
    have t := (inMLine_iff.mp hu).1.doms k i
    rw [tagSem_iffW ef g] at t
    by_cases dk : domKind k ∈ Ds
    · rcases a.2.2 k i (List.mem_singleton_self _) dk with e | e | ⟨x, e, hx⟩
      · exact Or.inl e
      · rw [e]
        rcases t with t | ⟨x, t, hx⟩
        · exact Or.inl t
        · exact Or.inr ⟨x, t, Or.inl hx⟩
      · exact Or.inr ⟨x, e, Or.inr ⟨dk, hx⟩⟩
    · rw [a.2.1 k i dk]
      rcases t with t | ⟨x, t, hx⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, Or.inl hx⟩
  · -- `u₀` would be a map of the kept negation.
    obtain ⟨kN, nt, nl, rfl, sub⟩ := kept
    obtain ⟨kN', nt', nl', e', hw⟩ := hN
    obtain ⟨-, rfl, e₃⟩ := tuple3_inj e'
    obtain rfl := fieldsTerm_inj e₃
    obtain ⟨kN'', nt'', nl'', e'', gN, -⟩ := lits _ mN
    obtain ⟨-, rfl, -⟩ := tuple3_inj e''
    refine n₀ _ mN ⟨kN, nt, nl, rfl, fun s => by rw [← a₀.1 s]; exact hw.1 s, fun k i => ?_⟩
    rw [tagSem_iffW ef gN]
    by_cases dk : domKind k ∈ Ds
    · have t := m₀.doms k i
      rw [tagSem_iffW ef g] at t
      rcases t with t | ⟨x, t, hx⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, sub _ dk x hx⟩
    · rw [← a₀.2.1 k i dk]
      rcases hw.2 k i with t | ⟨x, t, hx | ⟨hd, _⟩⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, hx⟩
      · exact absurd hd dk



/-- A value of a map of a line at a key of a kind is a value of the line's tag there. -/
theorem inline_tagBW (ef : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u) {k : Fin 11}
    {i : Nat} {x : V} (e : u (.dom k i) = some x) : den (tagType tag (domKind k)) x := by
  have t := (inMLine_iff.mp hu).1.doms k i
  rw [tagSem_iffW ef g, e] at t
  rcases t with t | ⟨y, t, hy⟩
  · cases t
  · cases t; exact hy

theorem inline_hasKindBW (ef : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u) {d : String}
    (h : HasKind u d) : ∃ y, den (tagType tag d) y := by
  obtain ⟨k, i, rfl, ne⟩ := h
  cases e : u (.dom k i) with
  | none => exact absurd e ne
  | some x => exact ⟨x, inline_tagBW ef g hu e⟩

/-- A map of a line gives one holding a key of each kind the tag gives a value, agreeing elsewhere and on a finite
set of keys. -/
theorem line_extendBW (ef : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u)
    (SK : Fin 11 → Prop) (hS : ∀ k, SK k → ∃ y, den (tagType tag (domKind k)) y) (F : List MKey) :
    ∃ u', InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u' ∧ (∀ s, u' (.atom s) = u (.atom s)) ∧
      (∀ κ ∈ F, u' κ = u κ) ∧ (∀ k i, ¬SK k → u' (.dom k i) = u (.dom k i)) ∧ ∀ k, SK k → ∃ i, u' (.dom k i) ≠ none := by
  classical
  let J := freshIdx F
  let u' : MW V := fun κ => match κ with
    | .atom s => u (.atom s)
    | .dom k i => if h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J then some (hS k h.1).choose else u (.dom k i)
  have uD : ∀ k i, ¬(SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J) → u' (.dom k i) = u (.dom k i) := fun k i h => by
    simp only [u']; rw [dite_eq_right h]
  have uS : ∀ k i (h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J), u' (.dom k i) = some (hS k h.1).choose :=
    fun k i h => by simp only [u']; rw [dite_eq_left h]
  obtain ⟨m, nn⟩ := inMLine_iff.mp hu
  refine ⟨u', inMLine_iff.mpr ⟨⟨fun s => m.atoms s, fun k i => ?_⟩, fun N mN hN => ?_⟩, fun s => rfl,
    fun κ mκ => ?_, fun k i nk => uD k i (fun h => nk h.1), fun k sk => ?_⟩
  · by_cases h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J
    · rw [uS k i h, tagSem_iffW ef g]; exact Or.inr ⟨_, rfl, (hS k h.1).choose_spec⟩
    · rw [uD k i h]; exact m.doms k i
  · obtain ⟨kN, tN, lN, rfl, hm⟩ := hN
    refine nn _ mN ⟨kN, tN, lN, rfl, ⟨fun s => hm.atoms s, fun k i => ?_⟩⟩
    by_cases h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J
    · rw [h.2.1 i]; exact tagSem_none _ _
    · rw [← uD k i h]; exact hm.doms k i
  · cases κ with
    | atom s => rfl
    | dom k i => exact uD k i fun h => freshIdx_not_mem (k := k) (Nat.le_of_eq h.2.2.symm) mκ
  · by_cases ex : ∃ i, u (.dom k i) ≠ none
    · obtain ⟨i, hi⟩ := ex
      refine ⟨i, ?_⟩
      rw [uD k i fun h => hi (h.2.1 i)]; exact hi
    · have h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ J = J :=
        ⟨sk, fun i' => Classical.not_not.mp fun hh => ex ⟨i', hh⟩, rfl⟩
      exact ⟨J, by rw [uS k J h]; simp⟩

/-- The maps of a line are maps of the widened line. -/
theorem inline_wlineBW (ef : OptBase E V den K) {L : Term} (hL : MLine E L) {Ds : List String}
    {P : String → V → Prop} {u : MW V} (hu : InMLine den L u) : WLineP den L Ds P u :=
  wline_of_agreePBW ef hL fun _ => ⟨u, hu, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => Or.inr (Or.inl rfl)⟩

/-- A line whose tag gives no value at the widened kinds, widened by no value, is the line. -/
theorem wline_staticBW (ef : OptBase E V den K) {tag : Term} {l : List (Term × Term)} {negs : List Term}
    (hL : MLine E (.tuple #[tag, fieldsTerm l, Term.list negs])) {Ds : List String}
    (hT : ∀ d ∈ Ds, ∀ y, ¬den (tagType tag d) y) {P : String → V → Prop} (hP : ∀ d ∈ Ds, ∀ x, ¬P d x) {w : MW V}
    (hw : WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds P w) :
    InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w := by
  obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hL
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  obtain ⟨tag', l', negs', e, hm, hn⟩ := hw
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  refine inMLine_iff.mpr ⟨⟨hm.1, fun k i => ?_⟩, fun N mN hN => ?_⟩
  · rw [tagSem_iffW ef g]
    rcases hm.2 k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, hx⟩
    · exact absurd hx (hP _ dk x)
  · obtain ⟨kN, tN, lN, rfl, gN, -⟩ := lits N mN
    obtain ⟨kN', tN', lN', e', hm'⟩ := hN
    obtain ⟨-, rfl, e₃⟩ := tuple3_inj e'
    obtain rfl := fieldsTerm_inj e₃
    refine hn _ mN ⟨kN, tN, lN, rfl, fun d md y hy => absurd hy (hT d md y)⟩
      ⟨kN, tN, lN, rfl, fun s => hm'.atoms s, fun k i => ?_⟩
    have := hm'.doms k i
    rw [tagSem_iffW ef gN] at this
    rcases this with h | ⟨x, h, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, Or.inl hx⟩

/-- On finitely many lines, a property every finite set of keys meets on some line, antitone in the set, holds for
every finite set on one line. -/
theorem pigeon_linesBW {lines : List Term} {Q : Term → List MKey → Prop}
    (mono : ∀ L F G, Q L G → (∀ κ ∈ F, κ ∈ G) → Q L F) (h : ∀ F, ∃ L ∈ lines, Q L F) :
    ∃ L ∈ lines, ∀ F, Q L F := by
  classical
  let FL : Term → List MKey := fun L => if hr : ∃ F, ¬Q L F then hr.choose else []
  obtain ⟨L, mL, hq⟩ := h (lines.flatMap FL)
  refine ⟨L, mL, Classical.byContradiction fun nq => ?_⟩
  have hr : ∃ F, ¬Q L F := Classical.not_forall.mp nq
  have hF : FL L = hr.choose := by simp only [FL, hr, ↓reduceDIte]
  exact hr.choose_spec (mono L _ _ hq fun κ m => List.mem_flatMap.mpr ⟨L, mL, hF ▸ m⟩)




theorem updNE_iffBW {nt : Term} {nopt : Bool} (hne : nopt = Bool.true ∨ ∃ x, den nt x) {md : String} (hmd : Mode md)
    {tag : Term} {d : String} : UpdNE den nt nopt md tag d ↔ (md = "reject" → ∃ y, den (tagType tag d) y) := by
  unfold UpdNE
  rcases hmd with rfl | rfl | rfl
  · simp [hne]
  · simp
  · simp [hne]

/-- The widened lines of a type hold the maps `WRes` describes. -/
theorem wlg_semBW (ef : OptBase E V den K) {lines : List Term} (hl : ∀ L ∈ lines, MLine E L) {nt : Term} (nopt : Bool)
    (hne : nopt = Bool.true ∨ ∃ x, den nt x) {md : String} (hmd : Mode md) {Ds : List String} (hA : "atom" ∉ Ds)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) (w : MW V) :
    (∃ L ∈ lines, WLG den nt nopt md Ds L w) ↔ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) nt md Ds w := by
  classical
  constructor
  · rintro ⟨L, mL, tag, l, negs, rfl, Ds', mD, ne', hw, hp⟩
    obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hl _ mL
    obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
    obtain rfl := fieldsTerm_inj e₂
    obtain rfl := list_inj e₃
    have hD' : ∀ d ∈ Ds', d ∈ domainKinds := fun d m' => hD d ((mD d).mp m').1
    have hA' : "atom" ∉ Ds' := fun m' => hA ((mD _).mp m').1
    refine ⟨fun F => ?_, fun hnt => ⟨?_, ?_⟩⟩
    · obtain ⟨u, hu, a1, a2, a3⟩ := wline_witnessPBW ef (hl _ mL) hA' hD' hw F
      obtain ⟨u', hu', b1, bF, bS, bK⟩ := line_extendBW ef g hu
        (fun k => domKind k ∈ Ds' ∧ ∃ y, den (tagType tag (domKind k)) y) (fun _ h => h.2) F
      refine ⟨u', ⟨_, mL, hu'⟩, fun hr => ?_, fun s => (a1 s).trans (b1 s).symm, fun k i nk => ?_,
        fun k i mF dk => ?_⟩
      · obtain ⟨d, md'⟩ := List.exists_mem_of_ne_nil Ds' ne'
        obtain ⟨dD, up⟩ := (mD d).mp md'
        have tne := (updNE_iffBW hne hmd).mp up hr
        obtain ⟨k, rfl⟩ := domKind_of (hD _ dD) (fun h => hA (h ▸ dD))
        obtain ⟨i, hi⟩ := bK k ⟨md', tne⟩
        exact ⟨_, dD, k, i, rfl, hi⟩
      · have nk' : domKind k ∉ Ds' := fun m' => nk ((mD _).mp m').1
        rw [a2 k i nk', bS k i (fun h => nk' h.1)]
      · by_cases dk' : domKind k ∈ Ds'
        · rcases a3 k i mF dk' with h | h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (h.trans (bF _ mF).symm))
          · refine Or.inr (Or.inr ⟨x, h, hx.1, ?_⟩)
            rcases hx.2 with hf | tne
            · exact Or.inl hf
            · obtain ⟨i', hi'⟩ := bK k ⟨dk', tne⟩
              exact Or.inr ⟨k, i', rfl, hi'⟩
        · exact Or.inr (Or.inl ((a2 k i dk').trans (bF _ mF).symm))
    · rintro rfl rfl
      by_cases inL : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) wNone
      · exact ⟨_, mL, inL⟩
      obtain ⟨x, hx⟩ := hnt
      exact absurd rfl (hp ⟨fun _ => ⟨fun ⟨d, md', ⟨y, hy⟩, hn⟩ => hn ⟨x, hx, Or.inr ⟨y, hy⟩⟩, inL⟩,
        fun hk => absurd rfl hk⟩)
    · intro nk
      obtain ⟨d, md'⟩ := List.exists_mem_of_ne_nil Ds' ne'
      obtain ⟨x, hx⟩ := hnt
      refine hp ⟨fun hk => absurd hk nk, fun _ => ⟨d, md', x, hx, ?_⟩⟩
      rcases hmd with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl nk
      · exact Or.inr ((updNE_iffBW hne (Or.inr (Or.inr rfl))).mp ((mD d).mp md').2 rfl)
  · rintro ⟨hs, he⟩
    by_cases special : md = "keep" ∧ (∃ x, den nt x) ∧ w = wNone
    · obtain ⟨rfl, hnt, rfl⟩ := special
      obtain ⟨L, mL, hL⟩ := (he hnt).1 rfl rfl
      obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
      exact ⟨_, mL, tag, l, negs, rfl, Ds, fun d => ⟨fun m' => ⟨m', Or.inl rfl⟩, fun h => h.1⟩, neD,
        inline_wlineBW ef (hl _ mL) hL, fun p => absurd hL (p.1 rfl).2⟩
    obtain ⟨L, mL, hQ⟩ := pigeon_linesBW (lines := lines)
      (Q := fun L F => ∃ u, InMLine den L u ∧ (md = "reject" → ∃ d ∈ Ds, HasKind u d) ∧
        AgreeP Ds (NewU den nt md u) F w u)
      (fun L F G ⟨u, hu, hr, a⟩ sub => ⟨u, hu, hr, a.mono sub⟩)
      (fun F => by
        obtain ⟨u, ⟨L, mL, hu⟩, hr, a⟩ := hs F
        exact ⟨L, mL, u, hu, hr, a⟩)
    obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
    let Ds' := Ds.filter (fun d => decide (UpdNE den nt nopt md tag d))
    have mD : ∀ d, d ∈ Ds' ↔ d ∈ Ds ∧ UpdNE den nt nopt md tag d := fun d => by simp [Ds']
    have hk : ∀ d, d ∈ Ds → d ∉ Ds' → md = "reject" ∧ ∀ y, ¬den (tagType tag d) y := fun d dD nD => by
      have : ¬UpdNE den nt nopt md tag d := fun h => nD ((mD d).mpr ⟨dD, h⟩)
      rw [updNE_iffBW hne hmd] at this
      obtain ⟨hr, hy⟩ := Classical.not_imp.mp this
      exact ⟨hr, fun y h => hy ⟨y, h⟩⟩
    have noKey : ∀ k i, domKind k ∈ Ds → domKind k ∉ Ds' → w (.dom k i) = none ∧
        ∀ u, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u → u (.dom k i) = none := by
      intro k i dD nD
      obtain ⟨hr, hy⟩ := hk _ dD nD
      have uN : ∀ u, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u → u (.dom k i) = none := by
        intro u hu
        cases e : u (.dom k i) with
        | none => rfl
        | some x => exact absurd (inline_tagBW ef g hu e) (hy x)
      refine ⟨?_, uN⟩
      obtain ⟨u, hu, -, a⟩ := hQ [.dom k i]
      rcases a.2.2 k i (List.mem_singleton_self _) dD with h | h | ⟨x, h, hx⟩
      · exact h
      · exact h.trans (uN u hu)
      · rcases hx.2 with hf | hK
        · rw [hr] at hf; simp at hf
        · obtain ⟨y, hy'⟩ := inline_hasKindBW ef g hu hK
          exact absurd hy' (hy y)
    have ne' : Ds' ≠ [] := by
      by_cases hr : md = "reject"
      · obtain ⟨u, hu, hk', -⟩ := hQ []
        obtain ⟨d, dD, hK⟩ := hk' hr
        have := inline_hasKindBW ef g hu hK
        intro e
        have m' := (mD d).mpr ⟨dD, (updNE_iffBW hne hmd).mpr fun _ => this⟩
        rw [e] at m'; cases m'
      · obtain ⟨d, dD⟩ := List.exists_mem_of_ne_nil Ds neD
        intro e
        have m' := (mD d).mpr ⟨dD, (updNE_iffBW hne hmd).mpr fun h => absurd h hr⟩
        rw [e] at m'; cases m'
    have hw : WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w :=
      wline_of_agreePBW ef (hl _ mL) fun F => by
        obtain ⟨u, hu, -, a⟩ := hQ F
        refine ⟨u, hu, a.1, fun k i nD => ?_, fun k i mF dk => ?_⟩
        · by_cases dD : domKind k ∈ Ds
          · obtain ⟨hw, hu'⟩ := noKey k i dD nD
            rw [hw, hu' u hu]
          · exact a.2.1 k i dD
        · rcases a.2.2 k i mF ((mD _).mp dk).1 with h | h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr ⟨x, h, hx.1, ?_⟩)
            rcases hx.2 with hf | hK
            · exact Or.inl hf
            · exact Or.inr (inline_hasKindBW ef g hu hK)
    refine ⟨_, mL, tag, l, negs, rfl, Ds', mD, ne', hw, fun p => ?_⟩
    rintro rfl
    by_cases mk : md = "keep"
    · subst mk
      by_cases hnt : ∃ x, den nt x
      · exact special ⟨rfl, hnt, rfl⟩
      · -- Deleting: no kind gets a value, so every updated kind lacks values and the line is unchanged.
        have tE : ∀ d ∈ Ds', ∀ y, ¬den (tagType tag d) y := fun d md' y hy =>
          (p.1 rfl).1 ⟨d, md', ⟨y, hy⟩, fun ⟨x, hx⟩ => hnt ⟨x, hx.1⟩⟩
        exact (p.1 rfl).2 (wline_staticBW ef (hl _ mL) tE (fun d _ x hx => hnt ⟨x, hx.1⟩) hw)
    · obtain ⟨d, -, x, hx, -⟩ := p.2 mk
      exact (he ⟨x, hx⟩).2 mk rfl


end

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- The new field of a key some map lacks, holding a value. -/
theorem newF_someBW {nt : Term} {nopt : Bool} {md : String} {Old : Option V → Prop} (h0 : Old none) (x : V) :
    NewF den nt nopt md Old (some x) ↔ den nt x ∧ (md = "force" ∨ ∃ y, Old (some y)) := by
  unfold NewF
  constructor
  · rintro (⟨ho, (⟨h, -⟩ | ⟨z, h, hz⟩)⟩ | ⟨-, (⟨rfl, (⟨h, -⟩ | ⟨z, h, hz⟩)⟩ | ⟨-, h⟩)⟩)
    · cases h
    · cases h; exact ⟨hz, Or.inr ho⟩
    · cases h
    · cases h; exact ⟨hz, Or.inl rfl⟩
    · cases h
  · rintro ⟨hx, rfl | ho⟩
    · exact Or.inr ⟨h0, Or.inl ⟨rfl, Or.inr ⟨x, rfl, hx⟩⟩⟩
    · exact Or.inl ⟨ho, Or.inr ⟨x, rfl, hx⟩⟩

/-- Whether the new field of a key some map lacks is not empty. -/
theorem newF_exBW {nt : Term} {nopt : Bool} {md : String} {Old : Option V → Prop} (h0 : Old none) :
    (∃ o, NewF den nt nopt md Old o) ↔
      md = "keep" ∨ ((md = "force" ∨ ∃ y, Old (some y)) ∧ (nopt = Bool.true ∨ ∃ x, den nt x)) := by
  unfold NewF
  constructor
  · rintro ⟨o, (⟨ho, (⟨-, hn⟩ | ⟨z, -, hz⟩)⟩ | ⟨-, (⟨rfl, (⟨-, hn⟩ | ⟨z, -, hz⟩)⟩ | ⟨hk, -⟩)⟩)⟩
    · exact Or.inr ⟨Or.inr ho, Or.inl hn⟩
    · exact Or.inr ⟨Or.inr ho, Or.inr ⟨z, hz⟩⟩
    · exact Or.inr ⟨Or.inl rfl, Or.inl hn⟩
    · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨z, hz⟩⟩
    · exact Or.inl hk
  · rintro (hk | ⟨hf, hn⟩)
    · exact ⟨none, Or.inr ⟨h0, Or.inr ⟨hk, rfl⟩⟩⟩
    · have val : ∃ o, (o = none ∧ nopt = Bool.true) ∨ ∃ x, o = some x ∧ den nt x := by
        rcases hn with hn | ⟨x, hx⟩
        · exact ⟨none, Or.inl ⟨rfl, hn⟩⟩
        · exact ⟨some x, Or.inr ⟨x, rfl, hx⟩⟩
      obtain ⟨o, ho⟩ := val
      rcases hf with rfl | hy
      · exact ⟨o, Or.inr ⟨h0, Or.inl ⟨rfl, ho⟩⟩⟩
      · exact ⟨o, Or.inl ⟨hy, ho⟩⟩

section lines
variable (ef : OptBase E V den K) {lines : List Term} (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w)
include ef hl

/-- Atoms no line names hold absence or what the tags of the lines allow at atoms. -/
theorem unnamed_oldBW (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK)
    {s : String} (ns : s ∉ NK) (o : Option V) :
    Old (fun u => ∃ L ∈ lines, InMLine den L u) (.atom s) o ↔
      o = none ∨ ∃ x, o = some x ∧ ∃ L ∈ lines, LineTag den L "atom" x := by
  have notIn : ∀ L ∈ lines, ¬LineNames L s := fun L mL h => ns (lnNK L mL s h)
  constructor
  · rintro ⟨u, ⟨L, mL, hu⟩, rfl⟩
    cases ho : u (.atom s) with
    | none => exact Or.inl rfl
    | some x =>
      refine Or.inr ⟨x, rfl, L, mL, ?_⟩
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := (hl L mL).1
      have sl : s ∉ keyStrs l := fun m => notIn _ mL ⟨tag, l, negs, rfl, Or.inl m⟩
      have := (inMLine_iff.mp hu).1.atoms s
      simp only [FSem, lookup_fresh' sl, ho] at this
      exact ⟨tag, l, negs, rfl, (tagSem_someO ef g "atom" x).mp this⟩
  · intro h
    obtain ⟨L, mL, hx⟩ : ∃ L ∈ lines, (o = none ∨ ∃ x, o = some x ∧ LineTag den L "atom" x) := by
      rcases h with rfl | ⟨x, rfl, L, mL, hL⟩
      · obtain ⟨L, mL⟩ := List.exists_mem_of_ne_nil lines hne
        exact ⟨L, mL, Or.inl rfl⟩
      · exact ⟨L, mL, Or.inr ⟨x, rfl, hL⟩⟩
    obtain ⟨⟨tag, l, negs, rfl, g, -, lits⟩, w₀, h₀⟩ := hl L mL
    have sl : s ∉ keyStrs l := fun m => notIn _ mL ⟨tag, l, negs, rfl, Or.inl m⟩
    have sn : s ∉ negStrs negs := fun m => by
      obtain ⟨N, mN, ms⟩ := List.mem_flatMap.mp m
      obtain ⟨k, t, l', rfl, -, -⟩ := lits N mN
      simp only [litStrs, domFields_fieldsTerm] at ms
      exact notIn _ mL ⟨tag, l, negs, rfl, Or.inr ⟨_, mN, k, t, l', rfl, ms⟩⟩
    have ho : TagSem den tag "atom" o := by
      rcases hx with rfl | ⟨x, rfl, tag', l', negs', e, hx⟩
      · exact tagSem_none tag "atom"
      · obtain ⟨rfl, -, -⟩ := tuple3_inj e
        exact (tagSem_someO ef g "atom" x).mpr hx
    obtain ⟨u, hu, e⟩ := line_at h₀ lits sl sn ho
    exact ⟨u, ⟨_, mL, hu⟩, e⟩

/-- Keys of kinds other than atoms hold what the tags of the lines allow at their kind. -/
theorem dom_valBW (k : Fin 11) (x : V) :
    (∃ L ∈ lines, LineTag den L (domKind k) x) ↔ KindVal (fun u => ∃ L ∈ lines, InMLine den L u) (domKind k) x := by
  constructor
  · rintro ⟨L, mL, hx⟩
    obtain ⟨u, hu, κ, hκ, e⟩ := tag_witnessO ef (hl L mL).1 (hl L mL).2 (domKind_mem k) hx []
    rcases hκ with ⟨h, -⟩ | ⟨k', j, ek, rfl⟩
    · exact absurd h (domKind_ne_atom k)
    · exact ⟨u, k', j, ⟨L, mL, hu⟩, ek.symm, e⟩
  · rintro ⟨u, k', j, ⟨L, mL, hu⟩, ek, e⟩
    obtain rfl : k' = k := domKind_inj ek
    obtain ⟨tag, l, negs, rfl, g, -, -⟩ := (hl L mL).1
    have := (inMLine_iff.mp hu).1.doms k' j
    rw [e] at this
    exact ⟨_, mL, tag, l, negs, rfl, (tagSem_someO ef g _ x).mp this⟩

/-- The kinds other than atoms whose keys the maps hold are those some line's tag allows. -/
theorem kind_held_neBW {d : String} (hd : d ∈ domainKinds) (da : d ≠ "atom") :
    KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
  obtain ⟨k, rfl⟩ := domKind_of hd da
  constructor
  · intro h
    obtain ⟨u, hu, k', i, ek, hi⟩ := h.2 da
    cases e : u (.dom k' i) with
    | none => exact absurd e hi
    | some x =>
      obtain rfl : k' = k := domKind_inj ek
      obtain ⟨L, mL, hL⟩ := (dom_valBW ef hl k' x).mpr ⟨u, k', i, hu, rfl, e⟩
      exact ⟨L, mL, x, hL⟩
  · rintro ⟨L, mL, y, hy⟩
    obtain ⟨u, k', j, hu, ek, e⟩ := (dom_valBW ef hl k y).mp ⟨L, mL, hy⟩
    exact ⟨fun h => absurd h da, fun _ => ⟨u, hu, k', j, ek, by rw [e]; simp⟩⟩

/-- The maps hold atom keys outside every finite set when some line's tag allows atoms. -/
theorem atoms_infBW (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) :
    AtomsInf (fun u => ∃ L ∈ lines, InMLine den L u) ↔ ∃ L ∈ lines, ∃ x, LineTag den L "atom" x := by
  constructor
  · intro h
    obtain ⟨u, hu, s, ns, hs⟩ := h NK
    cases e : u (.atom s) with
    | none => exact absurd e hs
    | some x =>
      rcases (unnamed_oldBW ef hl hne lnNK ns (some x)).mp ⟨u, hu, e⟩ with h | ⟨y, h, L, mL, hy⟩
      · cases h
      · obtain rfl : x = y := Option.some.inj h
        exact ⟨L, mL, x, hy⟩
  · rintro ⟨L, mL, x, hx⟩ F
    obtain ⟨s, hs⟩ := fresh_str (F ++ NK)
    obtain ⟨u, hu, e⟩ := (unnamed_oldBW ef hl hne lnNK (fun m => hs (List.mem_append_right _ m)) (some x)).mpr
      (Or.inr ⟨x, rfl, L, mL, hx⟩)
    exact ⟨u, hu, s, fun m => hs (List.mem_append_left _ m), by rw [e]; simp⟩

/-- The kinds whose keys the maps hold are those some line's tag allows. -/
theorem kind_heldBW (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK)
    {d : String} (hd : d ∈ domainKinds) :
    KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
  by_cases da : d = "atom"
  · subst da
    rw [← atoms_infBW ef hl hne lnNK]
    exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h' => absurd rfl h'⟩⟩
  · obtain ⟨k, rfl⟩ := domKind_of hd da
    constructor
    · intro h
      obtain ⟨u, hu, k', i, ek, hi⟩ := h.2 da
      cases e : u (.dom k' i) with
      | none => exact absurd e hi
      | some x =>
        obtain rfl : k' = k := domKind_inj ek
        obtain ⟨L, mL, hL⟩ := (dom_valBW ef hl k' x).mpr ⟨u, k', i, hu, rfl, e⟩
        exact ⟨L, mL, x, hL⟩
    · rintro ⟨L, mL, y, hy⟩
      obtain ⟨u, k', j, hu, ek, e⟩ := (dom_valBW ef hl k y).mp ⟨L, mL, hy⟩
      exact ⟨fun h => absurd h da, fun _ => ⟨u, hu, k', j, ek, by rw [e]; simp⟩⟩

/-- `BoxRes` on the lines of a type is `BoxSem` on its maps. -/
theorem box_sem_iffBW (hne : lines ≠ []) {nt : Term} {nopt : Bool} {md : String}
    (S ks AK NK Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hks : ∀ s ∈ ks, s ∉ S)
    (hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ S) (akNK : ∀ s ∈ AK, s ∈ NK)
    (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) (orNK : ∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ S ∨ s ∈ ks)
    (hAt : "atom" ∈ Ds ∨ (md = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x))
    (hlen : Ds.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Ds)
    {R : String → Prop} (hR : ∀ s, R s ↔ md = "reject" ∧ (∀ d ∈ Ds, ¬DomNE den lines nt nopt md d) ∧
      KeyNE den lines ks NK nt nopt md s ∧ ∀ s', KeyNE den lines ks NK nt nopt md s' → s' = s) (w : MW V) :
    BoxRes den lines ks AK NK R nt nopt md Ds w ↔
      BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) S nt nopt md Ds w := by
  classical
  let M : MW V → Prop := fun u => ∃ L ∈ lines, InMLine den L u
  have named : ∀ s o, (∃ L ∈ lines, LongM den L s o) ↔ Old M (.atom s) o := fun s o =>
    ⟨fun ⟨L, mL, u, hu, e⟩ => ⟨u, ⟨L, mL, hu⟩, e⟩, fun ⟨u, ⟨L, mL, hu⟩, e⟩ => ⟨L, mL, u, hu, e⟩⟩
  have eOld : ∀ s, (fun o => ∃ L ∈ lines, LongM den L s o) = Old M (.atom s) := fun s =>
    funext fun o => propext (named s o)
  have eSome : ∀ s, (∃ x, ∃ L ∈ lines, LongM den L s (some x)) = ∃ x, Old M (.atom s) (some x) := fun s =>
    propext (exists_congr fun x => named s (some x))
  have ksS : ∀ s ∈ NK, (s ∈ ks ↔ s ∉ S) := fun s ms => ⟨hks s, fun nS => by
    rcases orNK s ms with h | ⟨L, mL, hL⟩
    · exact ((hAK s).mp h).resolve_right nS
    · exact (lnKS L mL s hL).resolve_left nS⟩
  have SNK : ∀ s ∈ S, s ∈ NK := fun s m => akNK s ((hAK s).mpr (Or.inr m))
  have kh : ∀ d ∈ domainKinds, KindHeld M d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y :=
    fun d hd => kind_heldBW ef hl hne lnNK hd
  have newDom : ∀ d ∈ domainKinds, ∀ x, NewDom den lines nt md d x ↔ NewDomS den M nt md d x := by
    intro d hd x; simp only [NewDom, NewDomS, kh d hd]
  have domNE : ∀ d ∈ domainKinds, DomNE den lines nt nopt md d ↔ DomNES den M nt nopt md d := by
    intro d hd; simp only [DomNE, DomNES, kh d hd]
  have atomK : "atom" ∈ domainKinds := by simp [domainKinds]
  -- Atoms no line names.
  have un0 : ∀ s, s ∉ NK → Old M (.atom s) none := fun s ns =>
    (unnamed_oldBW ef hl hne lnNK ns none).mpr (Or.inl rfl)
  have unNE : ∀ s, s ∉ NK → ((∃ x, Old M (.atom s) (some x)) ↔ ∃ L ∈ lines, ∃ x, LineTag den L "atom" x) := by
    intro s ns
    constructor
    · rintro ⟨x, h⟩
      rcases (unnamed_oldBW ef hl hne lnNK ns (some x)).mp h with h | ⟨y, h, L, mL, hy⟩
      · cases h
      · exact ⟨L, mL, y, hy⟩
    · rintro ⟨L, mL, x, hx⟩
      exact ⟨x, (unnamed_oldBW ef hl hne lnNK ns (some x)).mpr (Or.inr ⟨x, rfl, L, mL, hx⟩)⟩
  have unNew : ∀ s, s ∉ NK → ∀ x, NewF den nt nopt md (Old M (.atom s)) (some x) ↔ NewDom den lines nt md "atom" x := by
    intro s ns x
    rw [newF_someBW (un0 s ns), NewDom, unNE s ns]
  have unNewE : ∀ s, s ∉ NK → (∃ x, NewF den nt nopt md (Old M (.atom s)) (some x)) = ∃ x, NewDom den lines nt md "atom" x :=
    fun s ns => propext (exists_congr (unNew s ns))
  have unKey : ∀ s, s ∉ NK → (KeyNES den M S nt nopt md s ↔ "atom" ∈ Ds ∧ DomNE den lines nt nopt md "atom") := by
    intro s ns
    have nS : s ∉ S := fun m => ns (SNK s m)
    rw [KeyNES, newF_exBW (un0 s ns), unNE s ns]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨?_, h⟩
      rcases hAt with h' | ⟨hr, nt'⟩
      · exact h'
      · exfalso
        rcases h with h | ⟨h | ⟨L, mL, y, hy⟩, -⟩
        · rw [hr] at h; simp at h
        · rw [hr] at h; simp at h
        · exact nt' L mL y hy
    · rintro ⟨-, h⟩
      exact ⟨nS, h⟩
  have nameKey : ∀ s ∈ NK, (KeyNE den lines ks NK nt nopt md s ↔ KeyNES den M S nt nopt md s) := by
    intro s ms
    rw [KeyNE, KeyNES, eOld s, ksS s ms]
    simp [ms]
  have two : ∃ s₁ s₂, s₁ ∉ NK ∧ s₂ ∉ NK ∧ s₁ ≠ s₂ := by
    obtain ⟨s₁, h₁⟩ := fresh_str NK
    obtain ⟨s₂, h₂⟩ := fresh_str (s₁ :: NK)
    exact ⟨s₁, s₂, h₁, fun m => h₂ (List.mem_cons_of_mem _ m), fun e => h₂ (e ▸ List.mem_cons_self)⟩
  have swapE : (∃ x, ∃ L ∈ lines, LineTag den L "atom" x) = (∃ L ∈ lines, ∃ x, LineTag den L "atom" x) :=
    propext ⟨fun ⟨x, L, mL, h⟩ => ⟨L, mL, x, h⟩, fun ⟨L, mL, x, h⟩ => ⟨x, L, mL, h⟩⟩
  -- The updated keys and kinds.
  have updHas : ∀ A, UpdHas den lines ks NK nt nopt md Ds A ↔ UpdHasS den M S nt nopt md Ds A := by
    intro A
    constructor
    · rintro (⟨s, hk, h⟩ | ⟨d, md', hne', h⟩)
      · rw [eSome s, eOld s] at h
        exact Or.inl ⟨s, (nameKey s hk.1).mp hk, h⟩
      · by_cases da : d = "atom"
        · subst da
          obtain ⟨s, ns⟩ := fresh_str NK
          rw [swapE, ← propext (unNE s ns), ← unNewE s ns] at h
          exact Or.inl ⟨s, (unKey s ns).mpr ⟨md', hne'⟩, h⟩
        · obtain ⟨k, rfl⟩ := domKind_of (hD _ md') da
          rw [propext (exists_congr (dom_valBW ef hl k)), propext (exists_congr (newDom _ (domKind_mem k)))] at h
          exact Or.inr ⟨_, md', da, (domNE _ (domKind_mem k)).mp hne', h⟩
    · rintro (⟨s, hk, h⟩ | ⟨d, md', da, hne', h⟩)
      · by_cases ms : s ∈ NK
        · rw [← eSome s, ← eOld s] at h
          exact Or.inl ⟨s, (nameKey s ms).mpr hk, h⟩
        · obtain ⟨ha, hd⟩ := (unKey s ms).mp hk
          rw [propext (unNE s ms), unNewE s ms, ← swapE] at h
          exact Or.inr ⟨"atom", ha, hd, h⟩
      · obtain ⟨k, rfl⟩ := domKind_of (hD _ md') da
        rw [← propext (exists_congr (dom_valBW ef hl k)), ← propext (exists_congr (newDom _ (domKind_mem k)))] at h
        exact Or.inr ⟨_, md', (domNE _ (domKind_mem k)).mpr hne', h⟩
  -- Replacing.
  have noA : ∀ {s}, RS den M S nt nopt md Ds s → ¬("atom" ∈ Ds ∧ DomNE den lines nt nopt md "atom") := by
    rintro s ⟨-, -, -, uq⟩ h
    obtain ⟨s₁, s₂, n₁, n₂, ne⟩ := two
    exact ne ((uq s₁ ((unKey s₁ n₁).mpr h)).trans (uq s₂ ((unKey s₂ n₂).mpr h)).symm)
  have rIff : ∀ s, R s ↔ RS den M S nt nopt md Ds s := by
    intro s
    rw [hR]
    constructor
    · rintro ⟨hr, nd, hk, uq⟩
      refine ⟨hr, fun d md' _ h => nd d md' ((domNE d (hD d md')).mpr h), (nameKey s hk.1).mp hk, fun s' hk' => ?_⟩
      by_cases ms' : s' ∈ NK
      · exact uq s' ((nameKey s' ms').mpr hk')
      · obtain ⟨ha, hd⟩ := (unKey s' ms').mp hk'
        exact absurd hd (nd _ ha)
    · intro h
      have nA := noA h
      obtain ⟨hr, nd, hk, uq⟩ := h
      have ms : s ∈ NK := Classical.byContradiction fun ns => nA ((unKey s ns).mp hk)
      refine ⟨hr, fun d md' hd => ?_, (nameKey s ms).mpr hk, fun s' hk' => uq s' ((nameKey s' hk'.1).mp hk')⟩
      by_cases da : d = "atom"
      · subst da; exact nA ⟨md', hd⟩
      · exact nd d md' da ((domNE d (hD d md')).mp hd)
  have unR : ∀ s, s ∉ NK → ¬RS den M S nt nopt md Ds s := fun s ns h =>
    noA h ((unKey s ns).mp h.2.2.1)
  have atomIn : ∀ x, NewDom den lines nt md "atom" x → "atom" ∈ Ds := fun x hx => by
    rcases hAt with h | ⟨hr, nt'⟩
    · exact h
    · exfalso
      rcases hx.2 with h | ⟨L, mL, y, hy⟩
      · rw [hr] at h; simp at h
      · exact nt' L mL y hy
  -- The box.
  have syn : BoxSynG den lines ks NK R nt nopt md Ds w ↔ SynS den M S nt nopt md Ds w := by
    constructor
    · rintro ⟨hn, hu, hd⟩
      refine ⟨fun s => ?_, fun k i => ?_⟩
      · by_cases ms : s ∈ NK
        · by_cases sS : s ∈ S
          · refine Or.inl ⟨sS, ?_⟩
            rcases hn s ms with ⟨-, h⟩ | ⟨sk, -⟩
            · exact (named s _).mp h
            · exact absurd sS (hks s sk)
          · refine Or.inr ⟨sS, ?_⟩
            rcases hn s ms with ⟨nr, h⟩ | ⟨-, h⟩
            · exact Or.inl ⟨fun h' => nr ((rIff s).mpr h'), (named s _).mp h⟩
            · rw [eOld s] at h; exact Or.inr h
        · have sS : s ∉ S := fun m => ms (SNK s m)
          refine Or.inr ⟨sS, ?_⟩
          rcases hu s ms with h | ⟨x, h, hx | ⟨-, hx⟩⟩
          · exact Or.inl ⟨unR s ms, by rw [h]; exact un0 s ms⟩
          · exact Or.inl ⟨unR s ms, (unnamed_oldBW ef hl hne lnNK ms _).mpr (Or.inr ⟨x, h, hx⟩)⟩
          · rw [h]; exact Or.inr ((unNew s ms x).mpr hx)
      · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, Or.inl ((dom_valBW ef hl k x).mp hx)⟩
        · exact Or.inr ⟨x, h, Or.inr ⟨dk, (newDom _ (domKind_mem k) x).mp hx⟩⟩
    · rintro ⟨ha, hd⟩
      refine ⟨fun s ms => ?_, fun s ms => ?_, fun k i => ?_⟩
      · rcases ha s with ⟨sS, h⟩ | ⟨sS, ⟨nr, h⟩ | h⟩
        · refine Or.inl ⟨fun hr => ?_, (named s _).mpr h⟩
          obtain ⟨-, -, hk, -⟩ := (hR s).mp hr
          exact hks s hk.2.1 sS
        · exact Or.inl ⟨fun hr => nr ((rIff s).mp hr), (named s _).mpr h⟩
        · refine Or.inr ⟨(ksS s ms).mpr sS, ?_⟩
          rw [eOld s]; exact h
      · rcases ha s with ⟨sS, -⟩ | ⟨-, ⟨-, h⟩ | h⟩
        · exact absurd (SNK s sS) ms
        · rcases (unnamed_oldBW ef hl hne lnNK ms _).mp h with h' | ⟨x, h', hx⟩
          · exact Or.inl h'
          · exact Or.inr ⟨x, h', Or.inl hx⟩
        · cases e : w (.atom s) with
          | none => exact Or.inl rfl
          | some x =>
            rw [e] at h
            have hx := (unNew s ms x).mp h
            exact Or.inr ⟨x, rfl, Or.inr ⟨atomIn x hx, hx⟩⟩
      · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, Or.inl ((dom_valBW ef hl k x).mpr hx)⟩
        · exact Or.inr ⟨x, h, Or.inr ⟨dk, (newDom _ (domKind_mem k) x).mpr hx⟩⟩
  have unset : SynS den M S nt nopt md Ds w → (UnsetSemD den ks AK Ds nt w ↔ UnsetS den S Ds nt w) := by
    intro hs
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun s sS => ?_, h2⟩
      by_cases sk : s ∈ ks
      · exact h1 s (Or.inl sk)
      have sAK : s ∉ AK := fun m => ((hAK s).mp m).elim sk sS
      by_cases ha : "atom" ∈ Ds
      · exact h1 s (Or.inr ⟨ha, sk, sAK⟩)
      have ms : s ∉ NK := fun ms => sk ((ksS s ms).mpr sS)
      obtain ⟨hr, nt'⟩ := hAt.resolve_left ha
      rcases hs.1 s with ⟨sS', -⟩ | ⟨-, ⟨-, h⟩ | h⟩
      · exact absurd sS' sS
      · rcases (unnamed_oldBW ef hl hne lnNK ms _).mp h with h' | ⟨x, -, L, mL, hx⟩
        · exact Or.inl h'
        · exact absurd hx (nt' L mL x)
      · cases e : w (.atom s) with
        | none => exact Or.inl rfl
        | some x =>
          rw [e] at h
          exact absurd (atomIn x ((unNew s ms x).mp h)) ha
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs' => ?_, h2⟩
      rcases hs' with sk | ⟨-, -, sAK⟩
      · exact h1 s (hks s sk)
      · exact h1 s fun m => sAK ((hAK s).mpr (Or.inr m))
  have eM : (∀ L ∈ lines, ¬InMLine den L wNone) ↔ ¬M wNone :=
    ⟨fun h ⟨L, mL, hL⟩ => h L mL hL, fun h L mL hL => h ⟨L, mL, hL⟩⟩
  have present : BoxPresent den lines ks NK nt nopt md Ds ↔ PresentS den M S nt nopt md Ds := by
    unfold BoxPresent PresentS
    rw [updHas, updHas, eM]
  have same : BoxSame den lines ks NK nt nopt md Ds ↔ SameS den M S nt nopt md Ds := by
    unfold BoxSame SameS
    rw [updHas]
  have pre : ((∃ s, KeyNE den lines ks NK nt nopt md s) ∨ ∃ d ∈ Ds, DomNE den lines nt nopt md d) ↔
      UpdHasS den M S nt nopt md Ds (fun _ _ => True) := by
    rw [← updHas]
    simp [UpdHas]
  have hlen' : (Ds.length ≠ 12) ↔ ¬∀ d ∈ domainKinds, d ∈ Ds := not_congr hlen
  unfold BoxRes BoxSem
  rw [pre, same, present, hlen']
  constructor
  · rintro ⟨hp, hs, hn⟩
    refine ⟨hp, hs, fun ns => ?_⟩
    obtain ⟨hb, hq⟩ := hn ns
    have hb' := syn.mp hb
    exact ⟨hb', fun hpr => ⟨fun hc hu => (hq hpr).1 hc ((unset hb').mpr hu), (hq hpr).2⟩⟩
  · rintro ⟨hp, hs, hn⟩
    refine ⟨hp, hs, fun ns => ?_⟩
    obtain ⟨hb, hq⟩ := hn ns
    exact ⟨syn.mpr hb, fun hpr => ⟨fun hc hu => (hq hpr).1 hc ((unset hb).mp hu), (hq hpr).2⟩⟩

end lines

end

end Elixir.STTDescrProofsTest.Nest
