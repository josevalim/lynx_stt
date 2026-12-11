module

public import Erlang.program
public import RecGroupDPutA
public import RecGroupPutU

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_widen/3` (`MapPutDomain`) over the leveled classes of a recursive group: puts at domain kinds
other than atoms widen each line, the outputs of the lines are united, and the empty map is removed. The value and
the lines are over a class `B` below the levels; the per-line outputs lie two levels up, their union climbs one
level per line, and the removal of the empty map climbs `mapClimb` levels for a bound on the literals of the
union, which is tracked through the folds (`OField (· ∈ Us)`).

* `widen_runL`, `widen_run_emptyL`: `map_update_widen/3`, the maps of the widened lines, at level `wlev lines`.
* `mapsD_unionL`, `mapsD_casesL`: unions and cases of types holding only maps over a level.
* `wlines_domcW`, `wline_witnessW`, `wline_of_agreeW`, `msem_widenW`, `tagSem_iffW`: semantic lemmas over
  an `OptBase` of the semantic class. -/

section
variable {E Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- What a tag allows at a kind, from the values its type holds. -/
theorem tagSem_iffW (obT : OptBase Ty V den K) {tag : Term} (g : TagV Ty tag) (kind : String) (o : Option V) :
    TagSem den tag kind o ↔ o = none ∨ ∃ x, o = some x ∧ den (tagType tag kind) x := by
  cases o with
  | none => simp [tagSem_none]
  | some x => simp [tagSem_someO obT g]

/-- `map_new/2` makes a map field of the maps of a literal, a leaf. -/
theorem map_new_leafW (obT : OptBase Ty V den K) (subE : ∀ {a}, E a → Ty a) {tag : Term} (g : TagV E tag)
    {l : List (Term × Term)} (sl : FieldsV E l) :
    ∃ b, Elixir.Module.Types.Descr.«map_new/2» tag (fieldsTerm l) = .ok b ∧ MField E b ∧
      (∃ k : Int, b = .tuple #[.integer k, tag, fieldsTerm l]) ∧
      ∀ w, denMF Ty den b w = Bool.true ↔ MSem den tag l w := by
  obtain ⟨k, leaf, key⟩ := leaf_new_keyM g (l.map fun e => .tuple #[e.1, e.2])
  refine ⟨_, by simpa [Elixir.Module.Types.Descr.«map_new/2», fieldsTerm] using leaf, ?_, ⟨k, by simp [fieldsTerm]⟩,
    fun w => ?_⟩
  · by_cases top : tag = .atom "open" ∧ l = []
    · obtain ⟨rfl, rfl⟩ := top
      exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Bdd.leaf_iff.mpr ⟨⟨k, tag, l, rfl, g, sl⟩, fun ⟨_, e⟩ => leaf_not_top top e, key⟩)
  · have := denMF_leaf obT (k := k) (FieldsV.mono (fun _ h => subE h) sl) (TagV.mono (fun _ h => subE h) g) w
    simpa [fieldsTerm] using this

/-- A leaf is a BDD over itself. -/
theorem ofield_leaf {k : Int} {x y : Term} {Us : List Term} (h : Term.tuple #[.integer k, x, y] ∈ Us) :
    OField (· ∈ Us) (.tuple #[.integer k, x, y]) := Or.inr (Bdd.leaf_iff.mpr h)

/-- `map_difference/2` of map fields keeps the literals of its operands. -/
theorem map_diff_keepW {x y w : Term} (fx : MField E x) (fy : MField E y)
    (run : Elixir.Module.Types.Descr.«map_difference/2» x y = .ok w) (ok : Term → Prop) (ox : OField ok x)
    (oy : OField ok y) : OField ok w := by
  rcases fy with ⟨k, rfl⟩ | wy
  · have e : Elixir.Module.Types.Descr.«map_difference/2» x (.tuple #[.integer k, .atom "open", .nil]) =
        .ok (.atom "bdd_bot") := by unfold Elixir.Module.Types.Descr.«map_difference/2»; rfl
    rw [e] at run; cases run; exact Or.inr Bdd.bot
  have ny := not_top_of_ok wy mlit_not
  have oy' : Bdd ok y := oy.resolve_left fun ⟨k, e⟩ => ny _ e
  rcases fx with ⟨kt, rfl⟩ | wx
  · rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · have := run
      unfold Elixir.Module.Types.Descr.«map_difference/2» at this
      simp [diff_leaf_top] at this
      subst this; exact Or.inr Bdd.bot
    · have := run
      unfold Elixir.Module.Types.Descr.«map_difference/2» at this
      simp [diff_leaf_bot] at this
      subst this; exact Or.inl ⟨kt, rfl⟩
    all_goals
      obtain ⟨w', run', keep, -⟩ := neg_ok wy
      rw [map_difference_neg ny _ rfl, run'] at run
      cases run
      exact Or.inr (keep _ oy')
  · have ox' : Bdd ok x := ox.resolve_left fun ⟨k, e⟩ => not_top_of_ok wx mlit_not _ e
    obtain ⟨w', run', keep, -⟩ := diff_ok wx wy
    rw [map_difference_bdd (not_top_of_ok wx mlit_not) ny, run'] at run
    cases run
    exact Or.inr (keep _ ox' oy')

theorem emptyLeaf_semW (obT : OptBase Ty V den K) (w : MW V) : denMF Ty den emptyLeaf w = Bool.true ↔ w = wNone := by
  show denMF Ty den (.tuple #[.integer (-288230376038284242), .atom "closed", fieldsTerm []]) w = Bool.true ↔ _
  rw [denMF_leaf obT ⟨by simp, by simp⟩ (Or.inr (Or.inl rfl))]
  constructor
  · intro h
    funext κ
    cases κ with
    | atom s => have := h.atoms s; simp [FSem, mapLookup, tagSem_closed] at this; exact this
    | dom k i => have := h.doms k i; simp [tagSem_closed] at this; exact this
  · rintro rfl
    exact ⟨fun s => by simp [FSem, mapLookup, wNone, tagSem_closed], fun k i => by simp [wNone, tagSem_closed]⟩


theorem msem_widenW (obT : OptBase Ty V den K) {tag r : Term} (g : TagV Ty tag) (gr : TagV Ty r) {Ds : List String}
    (hA : "atom" ∉ Ds) {v : Term}
    (sr : ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
      if kind ∈ Ds then den (tagType tag kind) x ∨ den v x else den (tagType tag kind) x)
    (l : List (Term × Term)) (w : MW V) : MSem den r l w ↔ WMSem den tag l Ds v w := by
  have atomT : ∀ o, TagSem den r "atom" o ↔ TagSem den tag "atom" o := fun o => by
    rw [tagSem_iffW obT gr, tagSem_iffW obT g]
    have := sr "atom" (by simp [domainKinds])
    simp only [hA, ↓reduceIte] at this
    simp [this]
  have domT : ∀ k o, TagSem den r (domKind k) o ↔ WTag den tag Ds v (domKind k) o := fun k o => by
    rw [tagSem_iffW obT gr, WTag]
    have := sr (domKind k) (domKind_mem k)
    by_cases dk : domKind k ∈ Ds
    · simp only [dk, ↓reduceIte, true_and] at this ⊢; simp [this]
    · simp only [dk, ↓reduceIte, false_and, or_false] at this ⊢; simp [this]
  constructor
  · intro h
    refine ⟨fun s => ?_, fun k i => (domT k _).mp (h.doms k i)⟩
    have := h.atoms s
    unfold FSem at this ⊢
    split at this
    · exact this
    · exact (atomT _).mp this
  · rintro ⟨ha, hd⟩
    refine ⟨fun s => ?_, fun k i => (domT k _).mpr (hd k i)⟩
    have := ha s
    unfold FSem at this ⊢
    split at this
    · exact this
    · exact (atomT _).mpr this


theorem wline_witnessW (obT : OptBase Ty V den K) (subE : ∀ {a}, E a → Ty a) {L : Term} (hL : MLine E L) {Ds : List String} (hA : "atom" ∉ Ds)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) {v : Term} {w : MW V} (hw : WLine den L Ds v w) (F : List MKey) :
    ∃ u, InMLine den L u ∧ (∀ s, w (.atom s) = u (.atom s)) ∧ (∀ k i, domKind k ∉ Ds → w (.dom k i) = u (.dom k i)) ∧
      ∀ k i, .dom k i ∈ F → domKind k ∈ Ds →
        (w (.dom k i) = none ∨ w (.dom k i) = u (.dom k i) ∨ ∃ x, w (.dom k i) = some x ∧ den v x) := by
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
    rw [tagSem_iffW obT (TagV.mono (fun _ h => subE h) g)]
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
        rw [uN k i dk, tagSem_iffW obT (TagV.mono (fun _ h => subE h) gN)] at this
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
      rw [uq, tagSem_iffW obT (TagV.mono (fun _ h => subE h) gN)] at this
      rcases this with h | ⟨x, e, h⟩
      · cases h
      · cases e; exact nq kN nt nl rfl h
  · rw [uF k i mF dk]
    rcases hwm.2 k i with h | ⟨x, e, h | ⟨_, h⟩⟩
    · exact Or.inl h
    · right; left
      simp only [show isOld k (w (.dom k i)) from ⟨x, e, h⟩, ↓reduceIte]
    · exact Or.inr (Or.inr ⟨x, e, h⟩)


theorem wline_of_agreeW (obT : OptBase Ty V den K) (subE : ∀ {a}, E a → Ty a) {L : Term} (hL : MLine E L) {Ds : List String} {v : Term} {w : MW V}
    (h : ∀ F, ∃ u, InMLine den L u ∧ Agree den Ds v F w u) : WLine den L Ds v w := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨u₀, hu₀, a₀⟩ := h []
  obtain ⟨m₀, n₀⟩ := inMLine_iff.mp hu₀
  refine ⟨tag, l, negs, rfl, ⟨fun s => by rw [a₀.1 s]; exact m₀.atoms s, fun k i => ?_⟩, fun N mN kept hN => ?_⟩
  · obtain ⟨u, hu, a⟩ := h [.dom k i]
    have t := (inMLine_iff.mp hu).1.doms k i
    rw [tagSem_iffW obT (TagV.mono (fun _ h => subE h) g)] at t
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
    rw [tagSem_iffW obT (TagV.mono (fun _ h => subE h) gN)]
    by_cases dk : domKind k ∈ Ds
    · have t := m₀.doms k i
      rw [tagSem_iffW obT (TagV.mono (fun _ h => subE h) g)] at t
      rcases t with t | ⟨x, t, hx⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, sub _ dk x hx⟩
    · rw [← a₀.2.1 k i dk]
      rcases hw.2 k i with t | ⟨x, t, hx | ⟨hd, _⟩⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, hx⟩
      · exact absurd hd dk


theorem wlines_domcW (obT : OptBase Ty V den K) (subE : ∀ {a}, E a → Ty a) {lines : List Term} (hl : ∀ L ∈ lines, MLine E L) {Ds : List String}
    (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds) {v : Term} (w : MW V) :
    ((∃ L ∈ lines, WLine den L Ds v w) ∧ w ≠ wNone) ↔
      DomC den (fun u => ∃ L ∈ lines, InMLine den L u) Ds v w := by
  classical
  constructor
  · rintro ⟨⟨L, mL, hw⟩, ne⟩
    refine ⟨ne, fun F => ?_⟩
    obtain ⟨u, hu, a⟩ := wline_witnessW obT subE (hl L mL) hA hD hw F
    exact ⟨u, ⟨L, mL, hu⟩, a⟩
  · rintro ⟨ne, h⟩
    refine ⟨?_, ne⟩
    -- One refuting set of keys per line failing to hold `w`.
    let FL : Term → List MKey := fun L =>
      if hr : ∃ F, ∀ u, InMLine den L u → ¬Agree den Ds v F w u then hr.choose else []
    obtain ⟨u, ⟨L, mL, hu⟩, a⟩ := h (lines.flatMap FL)
    refine ⟨L, mL, Classical.byContradiction fun nw => ?_⟩
    have hr : ∃ F, ∀ u, InMLine den L u → ¬Agree den Ds v F w u := by
      refine Classical.byContradiction fun nr => nw (wline_of_agreeW obT subE (hl L mL) fun F => ?_)
      have : ¬∀ u, InMLine den L u → ¬Agree den Ds v F w u := fun hh => nr ⟨F, hh⟩
      obtain ⟨u', hu'⟩ := Classical.not_forall.mp this
      obtain ⟨i', a'⟩ := Classical.not_imp.mp hu'
      exact ⟨u', i', Classical.not_not.mp a'⟩
    have hF : FL L = hr.choose := by simp only [FL, hr, ↓reduceDIte]
    exact hr.choose_spec u hu (a.mono fun κ m => List.mem_flatMap.mpr ⟨L, mL, hF ▸ m⟩)


theorem mapsD_casesL {R : List (Term × Term)} {S : MW V → Prop} (h : MapsDL E Ty den R S) :
    (R = [] ∧ ∀ w, ¬S w) ∨ ∃ c, R ≠ [] ∧ mapLookup R (.atom "map") = some c ∧ MField E c ∧
      ∀ w, denMF Ty den c w = Bool.true ↔ S w := by
  cases R with
  | nil => exact Or.inl ⟨rfl, fun w hw => by obtain ⟨c, hc, -⟩ := (h.2.2 w).mpr hw; simp [mapLookup] at hc⟩
  | cons e R =>
    have he := h.1 e.1 (by simp [mapLookup, compareExact_self])
    obtain ⟨k, c⟩ := e
    simp only at he; subst he
    have lc : mapLookup ((Term.atom "map", c) :: R) (.atom "map") = some c := by simp [mapLookup, compareExact_self]
    exact Or.inr ⟨c, by simp, lc, h.2.1 c lc, fun w => ⟨fun hw => (h.2.2 w).mp ⟨c, lc, hw⟩,
      fun hw => by obtain ⟨c', hc', hw'⟩ := (h.2.2 w).mpr hw; rw [lc] at hc'; cases hc'; exact hw'⟩⟩

end

/-! Unions and differences of map fields over the levels, with bounds on literals. -/

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

omit mono sub fT fN ops obT in
theorem mergeOk_true : MergeOk Ty (fun _ => True) := fun _ _ _ _ _ _ _ _ _ _ => trivial

omit fT fN in
/-- `opt_union/4` of two map fields of a level, one level up. -/
theorem mfield_unionL {j : Nat} (hj : j < M) {x y : Term} (fx : MField (F j) x) (fy : MField (F j) y) :
    ∃ u, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map []) = .ok u) ∧
      MField (F (j + 1)) u ∧ ∀ w, denMF Ty den u w = (denMF Ty den x w || denMF Ty den y w) := by
  obtain ⟨r, run, fr, -, sem⟩ := munion_pairLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    mergeOk_true hj fx fy (OField.mono (fun _ _ => trivial) fx) (OField.mono (fun _ _ => trivial) fy)
  exact ⟨r, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m hm, fr, sem⟩

omit fT fN in
/-- `map_union_pairs/1` over a level, with the literals of the results among a list growing by one per union. -/
theorem munion_listLL {j : Nat} (hj : j < M) : ∀ (Bs : List Term) (T : Nat) (Us : List Term),
    (∀ b ∈ Bs, MField (F j) b) → Us.length + Bs.length ≤ T → (∀ b ∈ Bs, OField (· ∈ Us) b) →
      ∃ Cs : List Term, (∀ m, K + 2 ≤ m →
        Elixir.Module.Types.Descr.«map_union_pairs/1» (D m) (Term.list Bs) = .ok (Term.list Cs)) ∧
        Cs.length ≤ Bs.length ∧ (2 ≤ Bs.length → Cs.length < Bs.length) ∧ (∀ c ∈ Cs, MField (F (j + 1)) c) ∧
        (∃ Us' : List Term, Us'.length + Cs.length ≤ T ∧ (∀ t ∈ Us, t ∈ Us') ∧ ∀ c ∈ Cs, OField (· ∈ Us') c) ∧
        ∀ w : MW V, (∃ c ∈ Cs, denMF Ty den c w = Bool.true) ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | [], _, Us, _, hT, _ => ⟨[], fun m _ => by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list],
      by simp, by simp, by simp, ⟨Us, by simpa using hT, fun _ h => h, by simp⟩, fun w => by simp⟩
  | [b], _, Us, hB, hT, oB => ⟨[b], fun m _ => by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list],
      by simp, by simp, fun c mc => by
        rw [List.mem_singleton] at mc; subst mc
        exact mfield_lvl mono (Nat.le_succ j) (hB c (by simp)),
      ⟨Us, hT, fun _ h => h, oB⟩, fun w => Iff.rfl⟩
  | b₁ :: b₂ :: Bs, T, Us, hB, hT, oB => by
    have f₁ := hB b₁ (by simp)
    have f₂ := hB b₂ (by simp)
    obtain ⟨c, rc, fc, -, sc⟩ := munion_pairLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
      mergeOk_true hj f₁ f₂ (OField.mono (fun _ _ => trivial) f₁) (OField.mono (fun _ _ => trivial) f₂)
    have oeT : OptSeen (OptUAt (F j) (F j) Ty V den K) [] "map_union" (MLit (F j)) (MLit (F j)) :=
      fun _ _ S' _ _ _ => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S' j hj).opt_unionU ha hb; ⟨c, sub hc, run, sem⟩⟩
    obtain ⟨r', run', -, kr, -⟩ := opt_map_union_lits obT sub (m := K + 2) (Nat.le_refl _) f₁ f₂ [] oeT
    rw [rc (K + 2) (Nat.le_refl _)] at run'
    cases run'
    obtain ⟨Us₁, l₁, s₁, o₁⟩ : ∃ Us₁ : List Term, Us₁.length ≤ Us.length + 1 ∧ (∀ t ∈ Us, t ∈ Us₁) ∧
        OField (· ∈ Us₁) c := by
      rcases kr with k | ⟨k, tg, f, e⟩
      · exact ⟨Us, by omega, fun _ h => h, k _ (oB b₁ (by simp)) (oB b₂ (by simp))⟩
      · refine ⟨c :: Us, by simp, fun _ h => List.mem_cons_of_mem _ h, ?_⟩
        have mc : c ∈ c :: Us := List.mem_cons_self
        rw [e] at mc ⊢
        exact ofield_leaf mc
    have hT' : Us.length + (Bs.length + 2) ≤ T := by simp at hT; omega
    obtain ⟨Cs, rCs, len, -, hCs, ⟨Us', lU', sU', oU'⟩, sCs⟩ := munion_listLL hj Bs (T - 1) Us₁
      (fun b mb => hB b (by simp [mb])) (by omega)
      (fun b mb => OField.mono (fun t h => s₁ t h) (oB b (by simp [mb])))
    refine ⟨c :: Cs, fun m hm => ?_, by simp; omega, fun _ => by simp; omega, fun c' mc => ?_,
      ⟨Us', by simp; omega, fun t h => sU' t (s₁ t h), fun c' mc => ?_⟩, fun w => ?_⟩
    · rw [Elixir.Module.Types.Descr.«map_union_pairs/1».eq_def]
      simp [Term.list, rc m hm, rCs m hm]
    · rcases List.mem_cons.mp mc with rfl | mc
      · exact fc
      · exact hCs c' mc
    · rcases List.mem_cons.mp mc with rfl | mc
      · exact OField.mono (fun t h => sU' t h) o₁
      · exact oU' c' mc
    · simp only [List.mem_cons, exists_eq_or_imp] at sCs ⊢
      rw [sc, Bool.or_eq_true, sCs]
      exact or_assoc

omit fT fN in
/-- `map_union_all/1` over a level climbs at most as many levels as map fields it unites, and the literals of the
union are bounded by those of the fields and the number of unions. -/
theorem munion_allLL : ∀ (n j : Nat) (Bs : List Term), Bs.length ≤ n → j + n ≤ M → (∀ b ∈ Bs, MField (F j) b) →
    ∀ (T : Nat) (Us : List Term), Us.length + Bs.length ≤ T → (∀ b ∈ Bs, OField (· ∈ Us) b) →
      ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r) ∧
        MField (F (j + n)) r ∧ LitsLe (T + 1) r ∧
        ∀ w : MW V, denMF Ty den r w = Bool.true ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | n, j, [], _, _, _, T, _, _, _ => ⟨.atom "bdd_bot",
      fun m _ => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      Or.inr Bdd.bot, litsLe_bot.mono (Nat.zero_le _), fun w => by simp [denMF_bot]⟩
  | n, j, [b], _, _, hb, T, Us, hT, oB => ⟨b, fun m _ => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      mfield_lvl mono (Nat.le_add_right j n) (hb b (by simp)),
      (ofield_litsLe (oB b (by simp))).mono (by simp at hT; omega), fun w => by simp⟩
  | n + 1, j, b₁ :: b₂ :: Bs, len, hj, hB, T, Us, hT, oB => by
    obtain ⟨Cs, rCs, -, shorter, hCs, ⟨Us', lU', -, oU'⟩, sCs⟩ :=
      munion_listLL obT mono sub ops (j := j) (by omega) (b₁ :: b₂ :: Bs) T Us hB hT oB
    have := shorter (by simp)
    obtain ⟨r, rr, fr, lr, sr⟩ := munion_allLL n (j + 1) Cs (by simp at len this; omega) (by omega) hCs T Us' lU' oU'
    refine ⟨r, fun m hm => ?_, by rw [show j + (n + 1) = j + 1 + n by omega]; exact fr, lr,
      fun w => (sr w).trans (sCs w)⟩
    have rCs := rCs m hm
    rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]
    simp only [Term.list] at rCs ⊢
    simp [rCs, rr m hm]
  | 0, _, _ :: _ :: _, len, _, _, _, _, _, _ => by simp at len

/-- `opt_difference/2` of two types holding only maps over a level, `mapClimb` levels up for bounds on their
literals. -/
theorem map_opt_diff1W {J mx my : Nat} (hJ : J + mapClimb mx my ≤ M) {m : Nat} (hm : K + 1 ≤ m) {a b : Term}
    (fa : MField (F J) a) (fb : MField (F J) b) (la : LitsLe mx a) (lb : LitsLe my b) :
    ∃ r, Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2)) (.map [(.atom "map", a)]) (.map [(.atom "map", b)]) =
        .ok r ∧ ((r = .map [] ∧ ∀ w, (denMF Ty den a w && !denMF Ty den b w) = Bool.false) ∨
        ∃ c, r = .map [(.atom "map", c)] ∧ MField (F (J + mapClimb mx my)) c ∧
          ∀ w, denMF Ty den c w = (denMF Ty den a w && !denMF Ty den b w)) := by
  have oe : OptSeen (LevelOpsC (fun i => F (J + i)) V den K (mapClimb mx my)) [] "map_difference"
      (MField (F J)) (MField (F J)) := fun _ _ S' _ _ _ i hi =>
    ⟨(ops S' (J + i) (by omega)).toD, (ops S' (J + i) (by omega)).toI, (ops S' (J + i) (by omega)).toU⟩
  obtain ⟨r, run₀, -, k, d⟩ := opt_map_diff_climbU mx my obT (F := fun i => F (J + i)) sub mono (fun _ => fT _)
    (fun _ => fN _) fa fb la lb [] oe
  have run : Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom "map") a b (.map []) = .ok r := by
    obtain ⟨n, rfl, hn⟩ := succ_of_le hm
    simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run₀ n hn
  let g : Term → Term → Term → Term := fun _ _ _ => r
  have step := difference_step m
    (.function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-0-" 3 #[.map []]) g [(.atom "map", a)]
    (.atom "map") b (fun v₁ hv => by
      simp [mapLookup] at hv; subst hv
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simpa [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»] using run)
  have res : Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2)) (.map [(.atom "map", a)])
      (.map [(.atom "map", b)]) = .ok (.map (differenceStep g [(.atom "map", a)] (.atom "map", b))) := by
    unfold Elixir.Module.Types.Descr.«opt_difference/2» Elixir.Module.Types.Descr.«opt_difference/3»
    simp [Erlang.erlang.«==/2», unfold_map, Erlang.erlang.«is_map_key/2»]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», Erlang.maps.«fold/3», step]
  refine ⟨_, res, ?_⟩
  cases kr : kept (.atom "map", r)
  · refine Or.inl ⟨by simp [differenceStep, mapLookup, g, kr], d kr⟩
  · obtain ⟨fr, sr⟩ := k kr
    exact Or.inr ⟨r, by simp [differenceStep, mapLookup, g, kr], fr, sr⟩

omit fT fN in
theorem mapsD_unionL {j : Nat} (hj : j < M) {m : Nat} (hm : K + 2 ≤ m) {L R : List (Term × Term)}
    {S₁ S₂ : MW V → Prop} (hL : MapsDL (F j) Ty den L S₁) (hR : MapsDL (F j) Ty den R S₂) :
    ∃ U, Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) (.map L) (.map R) = .ok (.map U) ∧
      MapsDL (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) := by
  obtain ⟨U, run, look, keysU⟩ := opt_union_lookup m L R (.map []) (mapsDL_static hL) (mapsDL_static hR)
    fun q x y hx hy => by
      have := hL.1 q (by simp [hx]); subst this
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub ops hj (hL.2.1 x hx) (hR.2.1 y hy)
      exact ⟨u, ru m hm⟩
  refine ⟨U, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using run, fun q hq => ?_, ?_, fun w => ?_⟩
  · rcases keysU q hq with h | h
    · exact hL.1 q h
    · exact hR.1 q h
  · obtain ⟨l₁, l₂, l₃⟩ := look "map"
    intro c hc
    cases hx : mapLookup L (.atom "map") with
    | none =>
      cases hy : mapLookup R (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc
      | some y => rw [l₂ y hy hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hR.2.1 _ hy)
    | some x =>
      cases hy : mapLookup R (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hL.2.1 _ hx)
      | some y =>
        obtain ⟨u, ru, fu, -⟩ := mfield_unionL obT mono sub ops hj (hL.2.1 x hx) (hR.2.1 y hy)
        rw [l₃ x y u hx hy (ru m hm)] at hc; cases hc; exact fu
  · obtain ⟨l₁, l₂, l₃⟩ := look "map"
    show _ ↔ S₁ w ∨ S₂ w
    rw [← hL.2.2 w, ← hR.2.2 w]
    cases hx : mapLookup L (.atom "map") with
    | none =>
      cases hy : mapLookup R (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y => simp [l₂ y hy hx]
    | some x =>
      cases hy : mapLookup R (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y =>
        obtain ⟨u, ru, fu, su⟩ := mfield_unionL obT mono sub ops hj (hL.2.1 x hx) (hR.2.1 y hy)
        simp [l₃ x y u hx hy (ru m hm), su]

end

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- `map_update_domains_result/1` on map fields of level `j`: the updated maps other than the empty map, and the
unchanged maps, `nU + mapClimb (T + 1) 1 + 1` levels up, for at most `nU` fields of each kind and the literals of
the updated ones among `T` minus their number. -/
theorem domains_resultL {j nU T : Nat} (hM : j + nU + mapClimb (T + 1) 1 + 1 ≤ M) {m : Nat} (hm : K + 1 ≤ m)
    (Up Un : List Term) (fUp : ∀ b ∈ Up, MField (F j) b) (fUn : ∀ b ∈ Un, MField (F j) b)
    (lUp : Up.length ≤ nU) (lUn : Un.length ≤ nU) (Us : List Term) (hUs : Us.length + Up.length ≤ T)
    (oUp : ∀ b ∈ Up, OField (· ∈ Us) b) :
    ∃ R, Elixir.Module.Types.Descr.«map_update_domains_result/1» (D (m + 2)) (.tuple #[Term.list Up, Term.list Un]) =
        .ok (.map R) ∧ MapsDL (F (j + nU + mapClimb (T + 1) 1 + 1)) Ty den R
          (fun w => ((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨
            ∃ b ∈ Un, denMF Ty den b w = Bool.true) := by
  obtain ⟨u, ru, fu, lu, su⟩ := munion_allLL obT mono sub ops nU j Up lUp (by omega) fUp T Us hUs oUp
  have ru := ru (m + 2) (by omega)
  obtain ⟨c, rc, fc, -, sc⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    mergeOk_true nU j Un lUn (by omega) (fun b mb => ⟨fUn b mb, OField.mono (fun _ _ => trivial) (fUn b mb)⟩)
  have rc := rc (m + 2) (by omega)
  have semU : ∀ w, (denMF Ty den u w && !denMF Ty den emptyLeaf w) = Bool.true ↔
      (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone := fun w => by
    rw [Bool.and_eq_true, Bool.not_eq_true', su]
    constructor
    · rintro ⟨h, he⟩; exact ⟨h, fun e => by rw [(emptyLeaf_semW obT w).mpr e] at he; cases he⟩
    · rintro ⟨h, he⟩
      refine ⟨h, ?_⟩
      cases h' : denMF Ty den emptyLeaf w
      · rfl
      · exact absurd ((emptyLeaf_semW obT w).mp h') he
  -- The updated part, as a type of maps.
  have upd : u ≠ .atom "bdd_bot" → ∃ R4, Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2))
      (.map [(.atom "map", u)]) emptyMapT = .ok (.map R4) ∧
      MapsDL (F (j + nU + mapClimb (T + 1) 1)) Ty den R4
        (fun w => (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) := fun bot => by
    obtain ⟨r, rr, hr⟩ := map_opt_diff1W obT mono sub fT fN ops (J := j + nU) (mx := T + 1) (my := 1) (by omega)
      (m := m) hm fu emptyLeaf_field lu (litsLe_leaf _ _ _)
    rcases hr with ⟨rfl, emp⟩ | ⟨c', rfl, fc', sc'⟩
    · exact ⟨[], by simpa [emptyMapT] using rr,
        mapsDL_nil fun w h => by have := (semU w).mpr h; rw [emp w] at this; cases this⟩
    · refine ⟨[(.atom "map", c')], by simpa [emptyMapT] using rr, fun q hq => ?_, fun c hc => ?_,
        fun w => ?_⟩
      · by_cases e : q = .atom "map"
        · exact e
        · simp [mapLookup] at hq; exact hq
      · simp [mapLookup] at hc; subst hc; exact fc'
      · simp only [mapLookup, List.find?_cons, compareExact_self, decide_true, Option.map_some, Option.some.injEq,
          exists_eq_left', equalExact_eq_decide]
        rw [sc', semU]
  have noneU : u = .atom "bdd_bot" → ∀ w, ¬((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) := by
    rintro rfl w ⟨⟨b, mb, hb⟩, _⟩
    have := (su w).mpr ⟨b, mb, hb⟩; simp [denMF_bot] at this
  have mUn : MapsDL (F (j + nU + mapClimb (T + 1) 1)) Ty den [(.atom "map", c)]
      (fun w => ∃ b ∈ Un, denMF Ty den b w = Bool.true) :=
    (mapsDL_field fc sc).mono fun h => lvl_le mono (by omega) h
  have noneC : c = .atom "bdd_bot" → ∀ w, ¬∃ b ∈ Un, denMF Ty den b w = Bool.true := by
    rintro rfl w ⟨b, mb, hb⟩
    have := (sc w).mpr ⟨b, mb, hb⟩; simp [denMF_bot] at this
  have rEmpty : Elixir.Module.Types.Descr.«empty_map/0» = .ok emptyMapT := rfl
  by_cases bu : u = .atom "bdd_bot" <;> by_cases bc : c = .atom "bdd_bot"
  · refine ⟨[], ?_, mapsDL_nil fun w h => h.elim (noneU bu w) (noneC bc w)⟩
    subst bu bc
    simp [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc]
  · obtain ⟨U, rU, mU⟩ := mapsD_unionL obT mono sub ops (by omega) (m := m + 1) (by omega) mUn
      (mapsDL_nil (S := fun w => (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) (noneU bu))
    refine ⟨U, ?_, mU.1, mU.2.1, fun w => (mU.2.2 w).trans ⟨fun h => h.symm, fun h => h.symm⟩⟩
    subst bu
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simpa using rU
  · obtain ⟨R4, r4, m4⟩ := upd bu
    have m4 := m4.mono fun h => mono h
    refine ⟨R4, ?_, m4.1, m4.2.1, fun w => (m4.2.2 w).trans ⟨Or.inl, fun h => h.elim id fun h' => absurd h' (noneC bc w)⟩⟩
    subst bc
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simp [rEmpty, r4]
  · obtain ⟨R4, r4, m4⟩ := upd bu
    obtain ⟨U, rU, mU⟩ := mapsD_unionL obT mono sub ops (by omega) (m := m + 1) (by omega) mUn m4
    refine ⟨U, ?_, mU.1, mU.2.1, fun w => (mU.2.2 w).trans ⟨fun h => h.symm, fun h => h.symm⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simp [rEmpty, r4]
    simpa using rU

end

/-! `map_update_widen/3` over the levels. -/

/-- The level of the results of `map_update_widen/3` on lines: the per-line outputs two levels up, one level per line
for their union, the removal of the empty map, and the union with the unchanged maps. -/
noncomputable def wlev (lines : List Term) : Nat := 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (ob : OptBase B V den K)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include obT mono sub fT fN ops inB ob subcB

omit ob subcB in
theorem widen_updateL (h0 : 0 < M) {m : Nat} (hm : K ≤ m) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    {tag : Term} (g : TagV B tag) (d : String) :
    ∃ nt, Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3» (D m) (forceOp v) tag (.atom d) =
        .ok (Term.list [.tuple #[.atom d, tagType tag d, nt]]) ∧ F 1 nt ∧ ∀ x, den nt x ↔ den v x := by
  obtain ⟨Fv, rF, hF, sF⟩ := update_field_forceC (lcF obT mono sub fT fN ops (i := 0) h0) hm (inB hv) (old := .tuple #[tagType tag d, .atom "true"])
    ⟨_, Bool.true, rfl, tagType_valueP (fT 0) (fN 0) (TagV.mono (fun _ h => inB h) g) d⟩
  obtain ⟨nt, no, rfl, hnt⟩ := hF
  have hn : FieldSem den (.tuple #[tagType tag d, .atom "true"]) none := by
    rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
  have snt : ∀ x, den nt x ↔ den v x := fun x => by
    have := sF (some x)
    rw [fieldSem_mk] at this
    simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or] at this
    rw [this]
    exact ⟨fun h => h.1, fun h => ⟨h, none, hn⟩⟩
  obtain ⟨b, rb, sb⟩ := field_empty_valB (lbF obT sub fT fN 1) hm ⟨nt, no, rfl, hnt⟩
  have bf : b = Bool.false := by
    cases b
    · rfl
    · obtain ⟨x, hx⟩ := vne
      exact absurd ((sF (some x)).mpr ⟨⟨x, rfl, hx⟩, none, hn⟩) (sb.mp rfl _)
  subst bf
  refine ⟨nt, ?_, hnt, snt⟩
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · simp only [tagType, ↓reduceIte] at rF ⊢
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
    rw [rb]; simp [boolAtom, Term.list]
  · have tc : tagType (.atom "closed") d = .map [] := by simp [tagType]
    rw [tc] at rF ⊢
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
    rw [rb]; simp [boolAtom, Term.list]
  · have fd := find_dom d dv
    have ne := fieldsTerm_ne_atom dl
    have il := is_list_fieldsTerm dl
    have gt : Elixir.Module.Types.Descr.«fields_get/3» (fieldsTerm dl) (.atom d) (.map []) = .ok (tagType (fieldsTerm dl) d) := by
      rw [tagType_dom]
      simp [Elixir.Module.Types.Descr.«fields_get/3», fd]
      cases mapLookup dl (.atom d) <;> rfl
    generalize tagType (fieldsTerm dl) d = TT at gt rF ⊢
    generalize fieldsTerm dl = T at fd ne il gt
    rw [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3».eq_def]
    simp only
    split
    · exact absurd rfl (ne _)
    · exact absurd rfl (ne _)
    · simp [il, gt, rF]
      rw [rb]; simp [boolAtom, Term.list]


omit ob subcB in
theorem widen_updatesL (h0 : 0 < M) {m : Nat} (hm : K ≤ m) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    {tag : Term} (g : TagV B tag) :
    ∀ Ds : List String, ∃ U : List Term, Erlang.lists.«flatmap_1/2» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
        (Term.list (Ds.map Term.atom)) = .ok (Term.list U) ∧ U.length = Ds.length ∧
      ∀ p ∈ Ds.zip U, DomUpd (F 1) den tag v p.1 p.2
  | [] => ⟨[], by simp [Erlang.lists.«flatmap_1/2», Term.list], rfl, by simp⟩
  | d :: Ds => by
    obtain ⟨nt, rnt, hnt, snt⟩ := widen_updateL obT mono sub fT fN ops inB h0 hm hv vne g d
    obtain ⟨U, rU, lU, fU⟩ := widen_updatesL h0 hm hv vne g Ds
    refine ⟨.tuple #[.atom d, tagType tag d, nt] :: U, ?_, by simp [lU], fun p mp => ?_⟩
    rotate_left
    · rcases List.mem_cons.mp mp with rfl | mp
      · exact ⟨nt, rfl, hnt, snt⟩
      · exact fU p mp
    rw [Erlang.lists.«flatmap_1/2».eq_def]
    simp only [Term.list, List.map] at rU rnt ⊢
    simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure, rnt, rU]


theorem widen_stepL (h1 : 1 < M) {m : Nat} (hm : K ≤ m) {tag0 tagL acc : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) (gA : TagV (F 2) acc) {d : String} (hd : d ∈ domainKinds) {v nt : Term} (hnt : F 1 nt)
    (snt : ∀ x, den nt x ↔ den v x) (neg : Bool) :
    (neg = Bool.true ∧ ¬SubAt den tagL tag0 d ∧
      (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .error (.throw (.atom "discard"))) ∨
    ((neg = Bool.true → SubAt den tagL tag0 d) ∧ ∃ A, (D (m + 2)).pure
        (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .ok A ∧ TagV (F 2) A ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType A kind) x ↔
        if kind = d then den (tagType tag0 d) x ∨ den v x else den (tagType acc kind) x) := by
  have pureE : ∀ a, (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2
      #[tag0, boolAtom neg]) #[.tuple #[.atom d, tagType tagL d, nt], a] =
      Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4» (D (m + 1)) tag0 (boolAtom neg)
        (Term.tuple #[.atom d, tagType tagL d, nt]) a := fun a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_widen_domains/3-fun-0-/2».pure]
  obtain ⟨sb, rsb, hsb⟩ := ob.sub (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d)
  have sbI : sb = Bool.true ↔ SubAt den tagL tag0 d := ⟨hsb, fun h => by
    have := subcB (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d) h (m + 1) (by omega)
    rw [rsb (m + 1) (by omega)] at this; cases sb <;> simp_all [boolAtom]⟩
  obtain ⟨c, hc, rc, sc⟩ := (lcF obT mono sub fT fN ops (i := 1) h1).opt_union [] (mono (inB (tagType_value ob.mopsE g0 d))) hnt (m := m + 1) (by omega)
  obtain ⟨A, rA, gA', sA⟩ := replace_domain_anyB (lbF obT sub fT fN 2) gA hd hc m
  by_cases bad : neg = Bool.true ∧ sb = Bool.false
  · obtain ⟨rfl, rfl⟩ := bad
    refine Or.inl ⟨rfl, fun h => absurd (sbI.mpr h) (by simp), ?_⟩
    rw [pureE, widen_dom_eval g0]
    simp [Lynx.Except.andAlso, boolAtom, rsb (m + 1) (by omega), Erlang.erlang.«not/1», Lynx.Term.isMember]
  · refine Or.inr ⟨fun hn => sbI.mp (by cases sb <;> simp_all), A, ?_, gA', fun kind mk x => ?_⟩
    · rw [pureE]
      rw [widen_dom_eval g0]
      cases neg <;> cases sb <;> simp_all [Lynx.Except.andAlso, boolAtom, rsb (m + 1) (by omega), Erlang.erlang.«not/1»,
        Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2»]
    · rw [sA kind mk x]
      by_cases k : kind = d
      · subst k; simp [sc, snt]
      · simp [k]


theorem widen_foldL (h1 : 1 < M) {m : Nat} (hm : K ≤ m) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {v : Term} (neg : Bool) :
    ∀ (Ds : List String) (U : List Term) (done : List String) (acc : Term), U.length = Ds.length →
      (∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) → (∀ d ∈ Ds, d ∈ domainKinds) → TagV (F 2) acc →
      (∀ kind ∈ domainKinds, ∀ x, den (tagType acc kind) x ↔
        if kind ∈ done then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x) →
      ((neg = Bool.true ∧ ∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .error (.throw (.atom "discard"))) ∨
      ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ ∃ r, Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .ok r ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ done ++ Ds then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x)
  | [], U, done, acc, lU, _, _, gA, sA => by
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero (by simpa using lU)
    exact Or.inr ⟨by simp, acc, by simp [Erlang.lists.«foldl_1/3»], gA, by simpa using sA⟩
  | d :: Ds, [], _, _, lU, _, _, _, _ => by simp at lU
  | d :: Ds, u :: U, done, acc, lU, fU, hD, gA, sA => by
    obtain ⟨nt, eu, hnt, snt⟩ := fU (d, u) (by simp)
    simp only at eu
    subst eu
    have hd := hD d (by simp)
    have fU' : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2 := fun p mp => fU p (by simp [mp])
    have hD' : ∀ d ∈ Ds, d ∈ domainKinds := fun d' md => hD d' (by simp [md])
    rcases widen_stepL obT mono sub fT fN ops inB ob subcB h1 hm g0 gL gA hd hnt snt neg with ⟨hn, hs, run⟩ | ⟨hs, A, run, gA', sA'⟩
    · refine Or.inl ⟨⟨hn, d, by simp, hs⟩, ?_⟩
      rw [Erlang.lists.«foldl_1/3».eq_def]
      simp only at run ⊢
      simp [run]
    · have sA'' : ∀ kind ∈ domainKinds, ∀ x, den (tagType A kind) x ↔
          if kind ∈ done ++ [d] then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x := by
        intro kind mk x
        rw [sA' kind mk x]
        by_cases k : kind = d
        · subst k; simp
        · rw [sA kind mk x]; simp [k]
      rcases widen_foldL h1 hm g0 gL neg Ds U (done ++ [d]) A (by simpa using lU) fU' hD' gA' sA'' with
        ⟨⟨hn, d', md', hs'⟩, rr⟩ | ⟨hs', r, rr, gr, sr⟩
      · refine Or.inl ⟨⟨hn, d', by simp [md'], hs'⟩, ?_⟩
        rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only at run rr ⊢
        simp [run, rr]
      · refine Or.inr ⟨fun hn d' md' => ?_, r, ?_, gr, fun kind mk x => by simpa using sr kind mk x⟩
        · rcases List.mem_cons.mp md' with rfl | md'
          · exact hs hn
          · exact hs' hn d' md'
        · rw [Erlang.lists.«foldl_1/3».eq_def]
          simp only at run rr ⊢
          simp [run, rr]


theorem widen_tagL (h1 : 1 < M) {m : Nat} (hm : K ≤ m) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {v : Term} (neg : Bool) (Ds : List String) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∃ r, Elixir.Module.Types.Descr.«map_widen_domains/3» (D (m + 2)) tag0 (Term.list U) (boolAtom neg) = .ok r ∧
      ((neg = Bool.true ∧ (∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ r = .atom "discard") ∨
       ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ Ds then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x)) := by
  -- `lists:foldl/3` from `lists:foldl_1/3`.
  have toFoldl : ∀ res, Erlang.lists.«foldl_1/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res → Erlang.lists.«foldl/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res := fun res run => by
    cases U with
    | nil =>
      have e : res = .ok tag0 := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run.symm
      subst e
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
    | cons x xs =>
      rw [Erlang.lists.«foldl_1/3».eq_def] at run
      simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run
  rcases widen_foldL obT mono sub fT fN ops inB ob subcB h1 hm g0 gL neg Ds U [] tag0 lU fU hD
    (TagV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) g0) (fun kind _ x => by simp) with
    ⟨⟨hn, hs⟩, rr⟩ | ⟨hs, r, rr, gr, sr⟩
  · refine ⟨.atom "discard", ?_, Or.inl ⟨hn, hs, rfl⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl _ rr]
    simp [Lynx.Except.tryWith, Lynx.Exception.classTerm, Lynx.Exception.reason]
  · refine ⟨r, ?_, Or.inr ⟨hs, gr, fun kind mk x => by simpa using sr kind mk x⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl _ rr]
    simp


omit ob subcB in
theorem widen_update_emptyL (h0 : 0 < M) {m : Nat} (hm : K ≤ m) {v : Term} (hv : B v)
    (nv : ¬∃ x, den v x) {tag : Term} (g : TagV B tag) (d : String) :
    Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3» (D m) (forceOp v) tag (.atom d) = .ok .nil := by
  obtain ⟨Fv, rF, hF, sF⟩ := update_field_forceC (lcF obT mono sub fT fN ops (i := 0) h0) hm (inB hv) (old := .tuple #[tagType tag d, .atom "true"])
    ⟨_, Bool.true, rfl, tagType_valueP (fT 0) (fN 0) (TagV.mono (fun _ h => inB h) g) d⟩
  obtain ⟨nt, no, rfl, hnt⟩ := hF
  obtain ⟨b, rb, sb⟩ := field_empty_valB (lbF obT sub fT fN 1) hm ⟨nt, no, rfl, hnt⟩
  have bt : b = Bool.true := sb.mpr fun o h => nv (by
    obtain ⟨⟨x, -, hx⟩, -⟩ := (sF o).mp h; exact ⟨x, hx⟩)
  subst bt
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · simp only [tagType, ↓reduceIte] at rF ⊢
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
    rw [rb]; simp [boolAtom]
  · have tc : tagType (.atom "closed") d = .map [] := by simp [tagType]
    rw [tc] at rF
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
    rw [rb]; simp [boolAtom]
  · have fd := find_dom d dv
    have ne := fieldsTerm_ne_atom dl
    have il := is_list_fieldsTerm dl
    have gt : Elixir.Module.Types.Descr.«fields_get/3» (fieldsTerm dl) (.atom d) (.map []) = .ok (tagType (fieldsTerm dl) d) := by
      rw [tagType_dom]
      simp [Elixir.Module.Types.Descr.«fields_get/3», fd]
      cases mapLookup dl (.atom d) <;> rfl
    generalize tagType (fieldsTerm dl) d = TT at gt rF ⊢
    generalize fieldsTerm dl = T at fd ne il gt
    rw [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3».eq_def]
    simp only
    split
    · exact absurd rfl (ne _)
    · exact absurd rfl (ne _)
    · simp [il, gt, rF]
      rw [rb]; simp [boolAtom]


/-- The fold of `map_update_widen/3` over the negations of a line: kept negations, widened, are removed; the literals
of the output are those of the input and one per negation. -/
theorem widen_negsL (h1 : 1 < M) {n : Nat} (hn : K ≤ n) {tagL : Term} (gL : TagV B tagL) {v : Term}
    (Ds : List String) (hA : "atom" ∉ Ds) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∀ (negs : List Term), (∀ N ∈ negs, MapLitV B N) → ∀ (out : Term), MField (F 2) out → ∀ (Us : List Term),
      OField (· ∈ Us) out →
      ∃ out', Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2 #[Term.list U]) out (Term.list negs) =
          .ok out' ∧ MField (F 2) out' ∧ (∃ Us' : List Term, Us'.length ≤ Us.length + negs.length ∧ OField (· ∈ Us') out') ∧
        ∀ w, denMF Ty den out' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
          ∀ N ∈ negs, KeptNeg den tagL Ds N → ¬NWide den Ds v N w := by
  intro negs lits out fo Us oo
  obtain ⟨r, ⟨o', eo, fo', ⟨Us', lUs', oUs'⟩, so'⟩, run⟩ := foldl_rel_at (m := n + 3) "Elixir.Module.Types.Descr"
    "-map_update_widen/3-fun-1-" #[Term.list U]
    (fun pre a => ∃ o', a = o' ∧ MField (F 2) o' ∧
      (∃ Us' : List Term, Us'.length ≤ Us.length + pre.length ∧ OField (· ∈ Us') o') ∧
      ∀ w, denMF Ty den o' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
      ∀ N ∈ pre, KeptNeg den tagL Ds N → ¬NWide den Ds v N w) negs
    (fun pre N acc mN ⟨o', ea, fo', ⟨Us₁, lUs₁, oUs₁⟩, so'⟩ => by
      subst ea
      obtain ⟨k, nt, nl, rfl, gn, snl⟩ := lits _ mN
      obtain ⟨r, rr, hr⟩ := widen_tagL obT mono sub fT fN ops inB ob subcB h1 (m := n) hn gn gL Bool.true Ds U lU fU hD
      replace rr : Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 2)) nt (Term.list U) (.atom "true") = .ok r := rr
      have pureE : (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2
          #[Term.list U]) #[.tuple #[.integer k, nt, fieldsTerm nl], acc] =
          Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3» (D (n + 2)) (Term.list U)
            (.tuple #[.integer k, nt, fieldsTerm nl]) acc := by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-1-/2».pure]
      rcases hr with ⟨-, ⟨d, md, hs⟩, rfl⟩ | ⟨hs, gr, sr⟩
      · -- Discarded: unchanged.
        refine ⟨acc, ⟨acc, rfl, fo', ⟨Us₁, by simp; omega, oUs₁⟩, fun w => ?_⟩, ?_⟩
        · rw [so']
          constructor
          · rintro ⟨h, hn'⟩
            refine ⟨h, fun N mN kN => ?_⟩
            rcases List.mem_append.mp mN with mN | mN
            · exact hn' N mN kN
            · simp at mN; subst mN
              obtain ⟨k', nt', nl', e, ks⟩ := kN
              obtain ⟨-, rfl, -⟩ := tuple3_inj e
              exact absurd (ks d md) hs
          · rintro ⟨h, hn'⟩; exact ⟨h, fun N mN => hn' N (List.mem_append_left _ mN)⟩
        · rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr]
      · obtain ⟨nb, rnb, fnb, ⟨kb, enb⟩, snb⟩ := map_new_leafW obT (E := F 2) (fun h => sub h) gr
          (FieldsV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) snl)
        obtain ⟨d', rd, fd, -, -⟩ := map_diff_lh (den := den) fo' fnb
        obtain ⟨d'', rd', -, sd, -⟩ := map_diff_lh (den := den) (E := Ty)
          (OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) fo') (OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) fnb)
        rw [rd] at rd'
        cases rd'
        have od : OField (· ∈ nb :: Us₁) d' := map_diff_keepW fo' fnb rd _
          (OField.mono (fun t h => List.mem_cons_of_mem _ h) oUs₁)
          (by rw [enb]; exact ofield_leaf (by rw [← enb]; exact List.mem_cons_self))
        refine ⟨d', ⟨d', rfl, fd, ⟨nb :: Us₁, by simp; omega, od⟩, fun w => ?_⟩, ?_⟩
        · rw [sd, Bool.and_eq_true, so', Bool.not_eq_true']
          have nw : NWide den Ds v (.tuple #[.integer k, nt, fieldsTerm nl]) w ↔ denMF Ty den nb w = Bool.true := by
            rw [snb, msem_widenW obT (TagV.mono (fun _ h => sub (inB h)) gn) (TagV.mono (fun _ h => sub h) gr) hA sr]
            constructor
            · rintro ⟨k', nt', nl', e, h⟩
              obtain ⟨-, rfl, e₃⟩ := tuple3_inj e
              rw [fieldsTerm_inj e₃]; exact h
            · intro h; exact ⟨k, nt, nl, rfl, h⟩
          constructor
          · rintro ⟨⟨h, hn'⟩, hb⟩
            refine ⟨h, fun N mN kN hN => ?_⟩
            rcases List.mem_append.mp mN with mN | mN
            · exact hn' N mN kN hN
            · simp at mN; subst mN
              rw [nw, hb] at hN; cases hN
          · rintro ⟨h, hn'⟩
            refine ⟨⟨h, fun N mN => hn' N (List.mem_append_left _ mN)⟩, ?_⟩
            cases hb : denMF Ty den nb w
            · rfl
            · exact absurd ((nw).mpr hb) (hn' _ (by simp) ⟨k, nt, nl, rfl, hs rfl⟩)
        · rw [pureE]
          have ne : r ≠ .atom "discard" := by
            rcases gr with rfl | rfl | ⟨dl, rfl, -⟩
            · simp
            · simp
            · exact fieldsTerm_ne_atom dl "discard"
          simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr, Lynx.Except.ok_bind]
          simp [rnb, rd])
    out ⟨out, rfl, fo, ⟨Us, by simp, oo⟩, fun w => by simp⟩
  subst eo
  exact ⟨r, run, fo', ⟨Us', lUs', oUs'⟩, so'⟩

theorem widen_lineL (h1 : 1 < M) {n : Nat} (hn : K ≤ n) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) {L : Term}
    (hL : MLine B L) (Up Un : List Term) :
    ∃ out, MField (F 2) out ∧ (∃ Us : List Term, Us.length ≤ lineCost L ∧ OField (· ∈ Us) out) ∧
      (∀ w, denMF Ty den out w = Bool.true ↔ WLine den L Ds v w) ∧
      (((D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), forceOp v]) #[L, .tuple #[Term.list Up, Term.list Un]] =
          .ok (.tuple #[Term.list Up, Term.list (out :: Un)]) ∧
          ∃ tag l negs, L = .tuple #[tag, fieldsTerm l, Term.list negs] ∧ HasReq l) ∨
      ((D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), forceOp v]) #[L, .tuple #[Term.list Up, Term.list Un]] =
          .ok (.tuple #[Term.list (out :: Up), Term.list Un]))) := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨U, rU, lU, fU⟩ := widen_updatesL obT mono sub fT fN ops inB (by omega) (m := n + 3) (by omega) hv vne g Ds
  obtain ⟨T, rT, hT⟩ := widen_tagL obT mono sub fT fN ops inB ob subcB h1 (m := n + 2) (by omega) g g Bool.false Ds U lU fU hD
  rcases hT with ⟨h, -⟩ | ⟨-, gT, sT⟩
  · cases h
  replace rT : Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 4)) tag (Term.list U) (.atom "false") = .ok T := rT
  obtain ⟨b0, rb0, fb0, ⟨k0, eb0⟩, sb0⟩ := map_new_leafW obT (E := F 2) (fun h => sub h) gT
    (FieldsV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) sl)
  obtain ⟨out, rout, fout, ⟨Us, lUs, oUs⟩, sout⟩ := widen_negsL obT mono sub fT fN ops inB ob subcB h1 (n := n + 1) (by omega) g Ds hA U lU fU hD
    negs lits b0 fb0 [b0] (by rw [eb0]; exact ofield_leaf (by simp))
  have semOut : ∀ w, denMF Ty den out w = Bool.true ↔ WLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds v w := by
    intro w
    rw [sout, sb0, msem_widenW obT (TagV.mono (fun _ h => sub (inB h)) g) (TagV.mono (fun _ h => sub h) gT) hA sT]
    constructor
    · rintro ⟨h, hn'⟩; exact ⟨tag, l, negs, rfl, h, hn'⟩
    · rintro ⟨tag', l', negs', e, h, hn'⟩
      obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
      obtain rfl := fieldsTerm_inj e₂
      obtain rfl := list_inj e₃
      exact ⟨h, hn'⟩
  -- Some updated kind gets a value.
  have shapeU : ∀ u ∈ U, ∃ d nt, u = .tuple #[.atom d, tagType tag d, nt] ∧ F 1 nt ∧ ∀ x, den nt x ↔ den v x :=
    fun u mu => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mu
      obtain ⟨nt, eu, hnt, snt⟩ := fU (Ds[i]'(by omega), U[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      exact ⟨_, nt, eu, hnt, snt⟩
  have rWP := widenPair_eval (n + 4) U fun u mu => by
    obtain ⟨d, nt, e, -⟩ := shapeU u mu; exact ⟨_, _, _, e⟩
  obtain ⟨bp, rbp, sbp⟩ := present_anyB (lbF obT sub fT fN 1) (m := n + 3) (by omega)
    (.tuple #[.atom "constant", .tuple #[v, .atom "false"]]) "force" (Or.inl rfl)
    (Term.list [.tuple #[tag, fieldsTerm l, Term.list negs]]) (U.map domPair) fun p mp => by
      obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
      obtain ⟨d, nt, rfl, hnt, -⟩ := shapeU u mu
      exact ⟨tagType tag d, nt, by simp [domPair], hnt⟩
  have bpT : bp = Bool.true := by
    obtain ⟨u, mu⟩ : ∃ u, u ∈ U := by
      cases U with
      | nil => cases Ds with
        | nil => exact absurd rfl neD
        | cons _ _ => simp at lU
      | cons u _ => exact ⟨u, List.mem_cons_self⟩
    obtain ⟨d, nt, rfl, -, snt⟩ := shapeU u mu
    obtain ⟨x, hx⟩ := vne
    exact sbp.mpr ⟨_, List.mem_map_of_mem mu, tagType tag d, nt, by simp [domPair], x, (snt x).mpr hx⟩
  subst bpT
  have neU : Erlang.erlang.«==/2» (Term.list U) .nil = .ok (.atom "false") := by
    cases U with
    | nil =>
      cases Ds with
      | nil => exact absurd rfl neD
      | cons _ _ => simp at lU
    | cons u U' => simp [Term.list, eqq_val, boolAtom]
  have pureE : ∀ a, (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
      #[Term.list (Ds.map Term.atom), forceOp v]) #[.tuple #[tag, fieldsTerm l, Term.list negs], a] =
      Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4» (D (n + 4)) (Term.list (Ds.map Term.atom)) (forceOp v)
        (.tuple #[tag, fieldsTerm l, Term.list negs]) a := fun a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-3-/2».pure]
  have flat : Erlang.lists.«flatmap/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
      (Term.list (Ds.map Term.atom)) = .ok (Term.list U) := by
    simpa [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2»] using rU
  rcases domains_add (n + 3) out sl Up Un with ⟨ra, hr⟩ | ⟨ra, hr⟩
  · refine ⟨out, fout, ⟨Us, Nat.le_trans lUs (by rw [lineCost_eq]; have : [b0].length = 1 := rfl; have := Nat.zero_le (2 ^ negs.length); omega), oUs⟩, semOut, Or.inl ⟨?_, tag, l, negs, rfl, hr⟩⟩
    rw [pureE]
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, neU, rT, rb0, rout, rWP, rbp,
      Lynx.Term.isMember, ra, boolAtom]
  · refine ⟨out, fout, ⟨Us, Nat.le_trans lUs (by rw [lineCost_eq]; have : [b0].length = 1 := rfl; have := Nat.zero_le (2 ^ negs.length); omega), oUs⟩, semOut, Or.inr ?_⟩
    rw [pureE]
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, neU, rT, rb0, rout, rWP, rbp,
      Lynx.Term.isMember, ra, boolAtom]


/-- `map_update_widen/3` putting a non-empty static value at several kinds other than atoms, at level `wlev lines`. -/
theorem widen_runL {n : Nat} (hn : K ≤ n) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (hM : wlev lines ≤ M) :
    ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines) (Term.list (Ds.map Term.atom))
        (forceOp v) = .ok (.map R) ∧
      MapsDL (F (wlev lines)) Ty den R (fun w => (∃ L ∈ lines, WLine den L Ds v w) ∧ w ≠ wNone) := by
  have hM' : 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1 ≤ M := hM
  obtain ⟨r, ⟨Up, Un, rfl, fUp, fUn, lUpn, ⟨Us, lUs, oUs⟩, sU, nU⟩, run⟩ := foldl_rel_at (m := n + 5)
    "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" #[Term.list (Ds.map Term.atom), forceOp v]
    (fun pre a => ∃ Up Un, a = .tuple #[Term.list Up, Term.list Un] ∧ (∀ b ∈ Up, MField (F 2) b) ∧
      (∀ b ∈ Un, MField (F 2) b) ∧ Up.length + Un.length = pre.length ∧
      (∃ Us : List Term, Us.length ≤ fcost pre ∧ ∀ b ∈ Up, OField (· ∈ Us) b) ∧
      (∀ w, ((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∨ ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔
        ∃ L ∈ pre, WLine den L Ds v w) ∧
      ∀ b ∈ Un, ∀ w, denMF Ty den b w = Bool.true → w ≠ wNone) lines
    (fun pre L a mL ⟨Up, Un, ea, fUp, fUn, lUpn, ⟨Us, lUs, oUs⟩, sU, nU⟩ => by
      subst ea
      obtain ⟨out, fout, ⟨UsL, lUsL, oUsL⟩, sout, h⟩ := widen_lineL obT mono sub fT fN ops inB ob subcB
        (by unfold wlev at hM; omega) hn hv vne Ds hA hD neD (hl L mL) Up Un
      have fc : fcost (pre ++ [L]) = fcost pre + lineCost L := by simp [fcost]
      rcases h with ⟨run, tag, l, negs, rfl, hr⟩ | run
      · obtain ⟨tag', l', negs', e, -, sl, -⟩ := hl _ mL
        obtain ⟨-, e₂, -⟩ := tuple3_inj e
        obtain rfl := fieldsTerm_inj e₂
        refine ⟨_, ⟨Up, out :: Un, rfl, fUp, fun b mb => ?_, by simp; omega, ⟨Us, by omega, oUs⟩, fun w => ?_,
          fun b mb w hb => ?_⟩, run⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact fout
          · exact fUn b mb
        · constructor
          · rintro (⟨b, mb, hb⟩ | ⟨b, mb, hb⟩)
            · obtain ⟨L, mL, hL⟩ := (sU w).mp (Or.inl ⟨b, mb, hb⟩)
              exact ⟨L, List.mem_append_left _ mL, hL⟩
            · rcases List.mem_cons.mp mb with rfl | mb
              · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (sout w).mp hb⟩
              · obtain ⟨L, mL, hL⟩ := (sU w).mp (Or.inr ⟨b, mb, hb⟩)
                exact ⟨L, List.mem_append_left _ mL, hL⟩
          · rintro ⟨L, mL, hL⟩
            rcases List.mem_append.mp mL with mL | mL
            · rcases (sU w).mpr ⟨L, mL, hL⟩ with h | ⟨b, mb, hb⟩
              · exact Or.inl h
              · exact Or.inr ⟨b, List.mem_cons_of_mem _ mb, hb⟩
            · simp at mL; subst mL
              exact Or.inr ⟨out, List.mem_cons_self, (sout w).mpr hL⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · obtain ⟨tag', l', negs', e', hw, -⟩ := (sout w).mp hb
            obtain ⟨rfl, e₂, -⟩ := tuple3_inj e'
            obtain rfl := fieldsTerm_inj e₂
            exact wmsem_ne_none sl hr hw
          · exact nU b mb w hb
      · refine ⟨_, ⟨out :: Up, Un, rfl, fun b mb => ?_, fUn, by simp; omega,
          ⟨Us ++ UsL, by simp; omega, fun b mb => ?_⟩, fun w => ?_, nU⟩, run⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact fout
          · exact fUp b mb
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact OField.mono (fun t h => List.mem_append_right _ h) oUsL
          · exact OField.mono (fun t h => List.mem_append_left _ h) (oUs b mb)
        · constructor
          · rintro (⟨b, mb, hb⟩ | ⟨b, mb, hb⟩)
            · rcases List.mem_cons.mp mb with rfl | mb
              · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (sout w).mp hb⟩
              · obtain ⟨L', mL', hL⟩ := (sU w).mp (Or.inl ⟨b, mb, hb⟩)
                exact ⟨L', List.mem_append_left _ mL', hL⟩
            · obtain ⟨L', mL', hL⟩ := (sU w).mp (Or.inr ⟨b, mb, hb⟩)
              exact ⟨L', List.mem_append_left _ mL', hL⟩
          · rintro ⟨L', mL', hL⟩
            rcases List.mem_append.mp mL' with mL' | mL'
            · rcases (sU w).mpr ⟨L', mL', hL⟩ with ⟨b, mb, hb⟩ | h
              · exact Or.inl ⟨b, List.mem_cons_of_mem _ mb, hb⟩
              · exact Or.inr h
            · simp at mL'; subst mL'
              exact Or.inl ⟨out, List.mem_cons_self, (sout w).mpr hL⟩)
    (.tuple #[.nil, .nil]) ⟨[], [], rfl, by simp, by simp, rfl, ⟨[], by simp, by simp⟩, fun w => by simp, by simp⟩
  obtain ⟨R, rR, mR⟩ := domains_resultL obT mono sub fT fN ops (j := 2) (nU := lines.length)
    (T := fcost lines + lines.length) hM' (m := n + 3) (by omega) Up Un fUp fUn (by omega) (by omega) Us (by omega) oUs
  refine ⟨R, ?_, mR.1, mR.2.1, fun w => (mR.2.2 w).trans ?_⟩
  · simp [Elixir.Module.Types.Descr.«map_update_widen/3», run]
    simpa [Term.list] using rR
  · constructor
    · rintro (⟨h, hn'⟩ | ⟨b, mb, hb⟩)
      · exact ⟨(sU w).mp (Or.inl h), hn'⟩
      · exact ⟨(sU w).mp (Or.inr ⟨b, mb, hb⟩), nU b mb w hb⟩
    · rintro ⟨h, hn'⟩
      rcases (sU w).mpr h with h' | h'
      · exact Or.inl ⟨h', hn'⟩
      · exact Or.inr h'

omit ob subcB in
/-- `map_update_widen/3` with an empty value updates no line. -/
theorem widen_run_emptyL {n : Nat} (hn : K ≤ n) {v : Term} (hv : B v)
    (nv : ¬∃ x, den v x) (Ds : List String) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L)
    (hM : wlev lines ≤ M) :
    ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines) (Term.list (Ds.map Term.atom))
        (forceOp v) = .ok (.map R) ∧ MapsDL (F (wlev lines)) Ty den R (fun _ => False) := by
  have hM' : 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1 ≤ M := hM
  have flat : ∀ tag, TagV B tag → Erlang.lists.«flatmap/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
      (Term.list (Ds.map Term.atom)) = .ok .nil := fun tag g => by
    have : ∀ Ds : List String, Erlang.lists.«flatmap_1/2» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
        (Term.list (Ds.map Term.atom)) = .ok .nil := by
      intro Ds
      induction Ds with
      | nil => simp [Erlang.lists.«flatmap_1/2», Term.list]
      | cons d Ds ih =>
        rw [Erlang.lists.«flatmap_1/2».eq_def]
        simp only [List.map_cons, Term.list] at ih ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure,
          widen_update_emptyL obT mono sub fT fN ops inB (by omega) (m := n + 3) (by omega) hv nv g d, ih]
    simpa [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2»] using this Ds
  obtain ⟨r, rfl, run⟩ := foldl_rel_at (m := n + 5) "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-"
    #[Term.list (Ds.map Term.atom), forceOp v] (fun _ a => a = .tuple #[.nil, .nil]) lines
    (fun pre L a mL ha => by
      subst ha
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl L mL
      refine ⟨_, rfl, ?_⟩
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-3-/2».pure]
      simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat tag g, Erlang.erlang.«==/2»])
    _ rfl
  obtain ⟨R, rR, mR⟩ := domains_resultL obT mono sub fT fN ops (j := 2) (nU := lines.length)
    (T := fcost lines + lines.length) hM' (m := n + 3) (by omega) [] [] (by simp) (by simp) (by simp) (by simp) []
    (by simp) (by simp)
  refine ⟨R, ?_, mR.1, mR.2.1, fun w => (mR.2.2 w).trans (by simp)⟩
  simp [Elixir.Module.Types.Descr.«map_update_widen/3», run]
  simpa [Term.list] using rR

end

end Elixir.STTDescrProofsTest.Nest
