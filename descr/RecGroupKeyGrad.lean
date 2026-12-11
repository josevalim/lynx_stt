module

public import Erlang.program
public import RecGroupMapGetLaws
public import RecGroupGradTuple

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The split of a gradual key type of a group, the same at every call depth.

`map_split_keys_and_domains/1` reads the atom fields of the static and dynamic parts of a key type and the domain
keys of both (`to_domain_keys/1`), which check the emptiness of single fields: for the types of a group, exact and the
same at every call depth from a bound on (`dom_keysKG`, `dom_kindsKG`: the kinds of the values of a static key type).
Since the static part of a gradual key type holds values of its dynamic part only, the keys the split selects are
those of the split of its upper bound (`key_gsplitKG`). `map_get_static/2` reads a split of five lists as the static
split of the concatenated keys and domains (`mgs_flatKG`). -/

/-- The kind of keys of a value. -/
def gvKindKG : GVal → String
  | .bit i => bitKind i
  | .atm _ => "atom"
  | .tup _ => "tuple"
  | .lst _ _ => "list"
  | .mp _ => "map"
  | .fn _ _ => "fun"

/-- The field of a value. -/
def gvNameKG : GVal → String
  | .bit _ => "bitmap"
  | .atm _ => "atom"
  | .tup _ => "tuple"
  | .lst _ _ => "list"
  | .mp _ => "map"
  | .fn _ _ => "fun"

section
variable {E : Term → Prop} {Nd : List Term} {exp : Term → Term}

theorem gptW_nameKG (w : GW) : (gptW E Nd exp w).1.1 = gvNameKG w.1 := by
  obtain ⟨v, hv⟩ := w
  cases v <;> rfl

theorem gptW_bitKG {i : Nat} (h : GVal.WF (.bit i)) : (gptW E Nd exp ⟨.bit i, h⟩).1.2.1 = i := rfl

theorem gvKind_ne_bitKG {v : GVal} (h : gvNameKG v ≠ "bitmap") : gvKindKG v = gvNameKG v := by
  cases v <;> simp_all [gvKindKG, gvNameKG]

end

theorem wf_bitKG {i : Nat} (h : i < 8) : GVal.WF (.bit i) := by
  intro w hw
  cases hw with
  | refl => exact h
  | step _ c => exact c.elim

theorem wf_tup_nilKG : GVal.WF (.tup []) := by
  intro w hw
  cases hw with
  | refl => trivial
  | step _ c => exact (List.not_mem_nil c).elim

theorem wf_mp_nilKG : GVal.WF (.mp []) := by
  intro w hw
  cases hw with
  | refl => trivial
  | step _ c => obtain ⟨k, c⟩ := c; exact (List.not_mem_nil c).elim

theorem wf_fn_nilKG : GVal.WF (.fn 0 []) := by
  intro w hw
  cases hw with
  | refl => intro r mr; exact (List.not_mem_nil mr).elim
  | step _ c => obtain ⟨r, mr, -⟩ := c; exact (List.not_mem_nil mr).elim

/-- Every domain kind other than atoms is the kind of some value. -/
theorem kind_witKG (k : Fin 11) : ∃ w : GW, gvKindKG w.1 = domKind k := by
  match k with
  | 0 => exact ⟨⟨.bit 0, wf_bitKG (by omega)⟩, rfl⟩
  | 1 => exact ⟨⟨.bit 1, wf_bitKG (by omega)⟩, rfl⟩
  | 2 => exact ⟨⟨.bit 4, wf_bitKG (by omega)⟩, rfl⟩
  | 3 => exact ⟨⟨.fn 0 [], wf_fn_nilKG⟩, rfl⟩
  | 4 => exact ⟨⟨.bit 3, wf_bitKG (by omega)⟩, rfl⟩
  | 5 => exact ⟨⟨.bit 2, wf_bitKG (by omega)⟩, rfl⟩
  | 6 => exact ⟨⟨.mp [], wf_mp_nilKG⟩, rfl⟩
  | 7 => exact ⟨⟨.bit 5, wf_bitKG (by omega)⟩, rfl⟩
  | 8 => exact ⟨⟨.bit 6, wf_bitKG (by omega)⟩, rfl⟩
  | 9 => exact ⟨⟨.bit 7, wf_bitKG (by omega)⟩, rfl⟩
  | 10 => exact ⟨⟨.tup [], wf_tup_nilKG⟩, rfl⟩

/-! Domain keys of the static key types of a group. -/

/-- A static key type holds a value of a field. -/
def ExKG (Nd L : List Term) (N d : Nat) (Y : List (Term × Term)) (name : String) : Prop :=
  ∃ w, (gptW (TDA Nd L N d) Nd nodeExp w).1.1 = name ∧ GDen Nd L N d (.map Y) w

/-- The kinds of keys that a field of a key type contributes to its domain keys. -/
def ContribKG (Nd L : List Term) (N d : Nat) (Y : List (Term × Term)) (name : String) (x : Term) (s : String) :
    Prop :=
  (name = "bitmap" ∧ ∃ b : Nat, x = .integer b ∧ ∃ i < 8, b.testBit i = Bool.true ∧ bitKind i = s) ∨
  (name = "atom" ∧ s = "atom" ∧ ∃ S, x = .tuple #[.atom "negation", .map S]) ∨
  (name ≠ "bitmap" ∧ name ≠ "atom" ∧ s = name ∧ ¬(name = "list" ∧ ListSkip Y) ∧ ExKG Nd L N d Y name)

theorem hashD_singleKG {N : Nat} {Lf : Term → Prop} {X : List (Term × Term)} (h : HashD N Lf (.map X)) {q b : Term}
    (hb : mapLookup X q = some b) (hq : ∃ s, q = .atom s) : HashD N Lf (.map [(q, b)]) := by
  obtain ⟨s, rfl⟩ := hq
  exact .map _ (fun e me => by simp at me; subst me; exact .atom _)
    (fun e me => by simp at me; subst me; exact hashD_of_lookup h hb)
    (fun e me i hi => by simp at me; subst me; cases hi)

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- A field of a static map type of a group, as a map type of its own. -/
theorem single_tdaKG {Y : List (Term × Term)} (hY : TDA Nd L N (d + 1) (.map Y)) {name : String} {x : Term}
    (hx : mapLookup Y (.atom name) = some x) :
    TDA Nd L N (d + 1) (.map [(.atom name, x)]) ∧
      ∀ w, GDen Nd L N (d + 1) (.map [(.atom name, x)]) w ↔
        (gptW (TDA Nd L N (d + 1)) Nd nodeExp w).1.1 = name ∧ GDen Nd L N (d + 1) (.map Y) w := by
  have sY := tda_succ_fields pk.gc.shape hY
  obtain ⟨name', mn, e⟩ := sY.keys (.atom name) (by rw [hx]; rfl)
  obtain rfl : name = name' := Term.atom.inj e
  refine ⟨tda_map ⟨fun q h => ?_, fun name' w h => ?_⟩ (hashD_singleKG (tda_hashD hY) hx ⟨_, rfl⟩), fun w => ?_⟩
  · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
    by_cases e : compareExact (fuel q (.atom name)) q (.atom name) = .eq
    · rw [(compareExact_eq_atom _ _).mp e]
      exact ⟨name, mn, rfl⟩
    · simp [e] at h
  · rw [lookup_cons_atom] at h
    by_cases e : name = name'
    · subst e
      simp at h
      subst h
      exact sY.fields _ _ hx
    · simp [e, mapLookup] at h
  · rw [GDen, single_gdw pk.gc w, show GDen Nd L N (d + 1) (.map Y) w ↔ _ from gdw_map_iff pk.gc w]
    constructor
    · rintro ⟨hn, h⟩
      rw [hn, hx]
      exact ⟨rfl, h⟩
    · rintro ⟨hn, h⟩
      rw [hn, hx] at h
      exact ⟨hn, h⟩

/-- The domain keys step of a field of a key type, the same at every call depth. -/
theorem dom_stepKG {Y : List (Term × Term)} (hY : TDA Nd L N (d + 1) (.map Y)) {name : String} {x : Term}
    (hx : mapLookup Y (.atom name) = some x) (acc : List Term) :
    ∃ pre, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4» (D m) (.map Y) (.atom name) x
        (Term.list acc) = .ok (Term.list (pre ++ acc))) ∧ (∀ d ∈ pre, ∃ s ∈ domainKinds, d = .atom s) ∧
      ∀ s, .atom s ∈ pre ↔ ContribKG Nd L N (d + 1) Y name x s := by
  have sY := tda_succ_fields pk.gc.shape hY
  obtain ⟨name', mn, e⟩ := sY.keys (.atom name) (by rw [hx]; rfl)
  obtain rfl : name = name' := Term.atom.inj e
  have fx := sY.fields name x hx
  obtain ⟨tF, sF⟩ := single_tdaKG pk hY hx
  have emp := fun m (hm : K ≤ m) => g_empty1 pk tF hm
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at mn
  have eb : bp (∀ w, ¬GDen Nd L N (d + 1) (.map [(.atom name, x)]) w) = !bp (ExKG Nd L N (d + 1) Y name) := by
    by_cases h : ExKG Nd L N (d + 1) Y name
    · obtain ⟨w, hw⟩ := h
      rw [bp_false.mpr fun h' => h' w ((sF w).mpr hw), bp_true.mpr ⟨w, hw⟩]; rfl
    · rw [bp_true.mpr fun w hw => h ⟨w, (sF w).mp hw⟩, bp_false.mpr h]; rfl
  simp only [eb] at emp
  rcases mn with rfl | rfl | rfl | rfl | rfl | rfl
  · -- bitmap
    obtain ⟨b, rfl, -, -⟩ := fieldC_bitmap fx
    obtain ⟨pre, run, mem⟩ := bitmap_keys b acc
    refine ⟨pre, fun m hm => ?_, fun d md => ?_, fun s => ?_⟩
    · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso, run]
    · obtain ⟨i, hi, -, rfl⟩ := (mem d).mp md
      refine ⟨_, ?_, rfl⟩
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [bitKind, domainKinds]
    · rw [mem]
      simp only [ContribKG, Term.atom.injEq, true_and]
      constructor
      · rintro ⟨i, hi, hb, rfl⟩
        exact Or.inl ⟨b, rfl, i, hi, hb, rfl⟩
      · rintro (⟨b', e, i, hi, hb, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · obtain rfl : b = b' := by have := Term.integer.inj e; omega
          exact ⟨i, hi, hb, rfl⟩
        · simp at h
        · exact absurd rfl h
  · -- atom
    obtain ⟨⟨pos, S, rfl, -⟩, q, hq⟩ := fieldC_atom fx
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx emp
    · have ne : bp (ExKG Nd L N (d + 1) Y "atom") = Bool.true := by
        refine bp_true.mpr ⟨⟨.atm q, wf_atm q⟩, rfl, ?_⟩
        rw [GDen, gdw_map_iff pk.gc]
        show dn "atom" (mapLookup Y (.atom "atom")) (0, q, fun _ => Bool.false) = Bool.true
        rw [hx, dn_atom]
        exact hq
      simp only [ne, Bool.not_true] at emp
      refine ⟨[.atom "atom"], fun m hm => ?_, fun d md => ⟨"atom", by simp [domainKinds], by simpa using md⟩,
        fun s => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom, Term.list]
      · simp [ContribKG]
    · refine ⟨[], fun m hm => ?_, by simp, fun s => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso]
      · simp [ContribKG]
  · -- fun
    by_cases ne : ExKG Nd L N (d + 1) Y "fun"
    · simp only [bp_true.mpr ne, Bool.not_true] at emp
      refine ⟨[.atom "fun"], fun m hm => ?_, fun d md => ⟨"fun", by simp [domainKinds], by simpa using md⟩,
        fun s => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom, Term.list]
      · simp [ContribKG, ne]
    · simp only [bp_false.mpr ne, Bool.not_false] at emp
      refine ⟨[], fun m hm => ?_, by simp, fun s => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom]
      · simp [ContribKG, ne]
  · -- list
    cases hb : mapLookup Y (.atom "bitmap") with
    | none =>
      have nsk : ¬ListSkip Y := fun ⟨b, h, _⟩ => by rw [hb] at h; cases h
      by_cases ne : ExKG Nd L N (d + 1) Y "list"
      · simp only [bp_true.mpr ne, Bool.not_true] at emp
        refine ⟨[.atom "list"], fun m hm => ?_, fun d md => ⟨"list", by simp [domainKinds], by simpa using md⟩,
          fun s => ?_⟩
        · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
            emp m hm, boolAtom, Term.list, getMapKeys_single, hb]
        · simp [ContribKG, ne, nsk]
      · simp only [bp_false.mpr ne, Bool.not_false] at emp
        refine ⟨[], fun m hm => ?_, by simp, fun s => ?_⟩
        · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
            emp m hm, boolAtom, getMapKeys_single, hb]
        · simp [ContribKG, ne]
    | some x' =>
      obtain ⟨b, rfl, -, -⟩ := fieldC_bitmap (sY.fields _ _ hb)
      have a2 : Erlang.erlang.«band/2» (.integer (b : Int)) (.integer 4) = .ok (.integer (Int.ofNat (b &&& 2 ^ 2))) :=
        band_nat b 4
      have n2 := ne_bit b 2
      have i2 : (if b &&& 4 = 0 then Term.atom "false" else Term.atom "true") = boolAtom (b.testBit 2) := by
        have := testBit_and_pow b 2
        cases h : b.testBit 2 <;> simp_all [boolAtom]
      cases tb : b.testBit 2
      · have nsk : ¬ListSkip Y := fun ⟨b', h, t'⟩ => by
          rw [hb] at h
          obtain rfl : b = b' := by have := Term.integer.inj (Option.some.inj h); omega
          rw [tb] at t'; cases t'
        by_cases ne : ExKG Nd L N (d + 1) Y "list"
        · simp only [bp_true.mpr ne, Bool.not_true] at emp
          refine ⟨[.atom "list"], fun m hm => ?_, fun d md => ⟨"list", by simp [domainKinds], by simpa using md⟩,
            fun s => ?_⟩
          · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
              emp m hm, boolAtom, Term.list, getMapKeys_single, hb, a2, i2, tb]
          · simp [ContribKG, ne, nsk]
        · simp only [bp_false.mpr ne, Bool.not_false] at emp
          refine ⟨[], fun m hm => ?_, by simp, fun s => ?_⟩
          · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
              emp m hm, boolAtom, getMapKeys_single, hb, a2, i2, tb]
          · simp [ContribKG, ne]
      · refine ⟨[], fun m hm => ?_, by simp, fun s => ?_⟩
        · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
            getMapKeys_single, hb, a2, i2, tb, boolAtom]
        · have sk : ListSkip Y := ⟨b, hb, tb⟩
          simp [ContribKG, sk]
  · -- tuple
    by_cases ne : ExKG Nd L N (d + 1) Y "tuple"
    · simp only [bp_true.mpr ne, Bool.not_true] at emp
      refine ⟨[.atom "tuple"], fun m hm => ?_, fun d md => ⟨"tuple", by simp [domainKinds], by simpa using md⟩,
        fun s => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom, Term.list]
      · simp [ContribKG, ne]
    · simp only [bp_false.mpr ne, Bool.not_false] at emp
      refine ⟨[], fun m hm => ?_, by simp, fun s => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom]
      · simp [ContribKG, ne]
  · -- map
    by_cases ne : ExKG Nd L N (d + 1) Y "map"
    · simp only [bp_true.mpr ne, Bool.not_true] at emp
      refine ⟨[.atom "map"], fun m hm => ?_, fun d md => ⟨"map", by simp [domainKinds], by simpa using md⟩,
        fun s => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom, Term.list]
      · simp [ContribKG, ne]
    · simp only [bp_false.mpr ne, Bool.not_false] at emp
      refine ⟨[], fun m hm => ?_, by simp, fun s => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom]
      · simp [ContribKG, ne]

/-- `maps:fold/3` of the domain keys step over fields of a key type, the same at every call depth. -/
theorem dom_foldKG {Y : List (Term × Term)} (hY : TDA Nd L N (d + 1) (.map Y)) :
    ∀ (es : List (Term × Term)), (∀ e ∈ es, mapLookup Y e.1 = some e.2) → ∀ acc : List Term,
      ∃ out, (∀ m, K ≤ m → es.foldlM (fun acc e => Lynx.Dispatcher.pure (D (m + 1))
          (.function false "Elixir.Module.Types.Descr" "-to_domain_keys/1-fun-0-" 3 #[.map Y]) #[e.1, e.2, acc])
          (Term.list acc) = .ok (Term.list (out ++ acc))) ∧ (∀ d ∈ out, ∃ s ∈ domainKinds, d = .atom s) ∧
        ∀ s, .atom s ∈ out ↔ ∃ e ∈ es, ∃ name, e.1 = .atom name ∧ ContribKG Nd L N (d + 1) Y name e.2 s
  | [], _, acc => ⟨[], fun _ _ => rfl, by simp, by simp⟩
  | (k, x) :: es, hes, acc => by
    have hk := hes _ List.mem_cons_self
    obtain ⟨name, -, rfl⟩ := (tda_succ_fields pk.gc.shape hY).keys k (by rw [hk]; rfl)
    obtain ⟨pre, run, hpre, spre⟩ := dom_stepKG pk hY hk acc
    obtain ⟨out, run', hout, sout⟩ := dom_foldKG hY es (fun e me => hes e (List.mem_cons_of_mem _ me)) (pre ++ acc)
    refine ⟨out ++ pre, fun m hm => ?_, fun d md => ?_, fun s => ?_⟩
    · simp only [List.foldlM_cons]
      rw [Erlang.program.«Elixir.Module.Types.Descr:-to_domain_keys/1-fun-0-/3».pure, run m (by omega)]
      simpa using run' m hm
    · rcases List.mem_append.mp md with h | h
      · exact hout d h
      · exact hpre d h
    · rw [List.mem_append, sout, spre]
      constructor
      · rintro (⟨e, me, h⟩ | h)
        · exact ⟨e, List.mem_cons_of_mem _ me, h⟩
        · exact ⟨_, List.mem_cons_self, name, rfl, h⟩
      · rintro ⟨e, me, name', e₁, h⟩
        rcases List.mem_cons.mp me with rfl | me
        · obtain rfl : name = name' := Term.atom.inj e₁
          exact Or.inr h
        · exact Or.inl ⟨e, me, name', e₁, h⟩

/-- `to_domain_keys/1` on a static key type of a group: the kinds its fields contribute, the same at every call
depth. -/
theorem dom_keysKG {Y : List (Term × Term)} (hY : TDA Nd L N (d + 1) (.map Y))
    (sD : mapLookup Y (.atom "dynamic") = none) :
    ∃ ds, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«to_domain_keys/1» (D (m + 1)) (.map Y) = .ok (Term.list ds)) ∧
      (∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) ∧
      ∀ s, .atom s ∈ ds ↔ ∃ name x, mapLookup Y (.atom name) = some x ∧ ContribKG Nd L N (d + 1) Y name x s := by
  obtain ⟨out, run, hout, sout⟩ := dom_foldKG pk hY (mapEntries Y)
    (fun e me => mapLookup_of_mem_mapEntries me) []
  refine ⟨out, fun m hm => ?_, hout, fun s => ?_⟩
  · rw [Elixir.Module.Types.Descr.«to_domain_keys/1».eq_def]
    simp only [getMapKeys_single, sD, Option.toList_none]
    simpa [Erlang.maps.«fold/3», Term.list] using run m hm
  · rw [sout]
    constructor
    · rintro ⟨e, me, name, e₁, h⟩
      exact ⟨name, e.2, by rw [← e₁]; exact mapLookup_of_mem_mapEntries me, h⟩
    · rintro ⟨name, x, hx, h⟩
      obtain ⟨e, me, ec, rfl⟩ := entry_of_lookup_entries hx
      exact ⟨e, me, name, ((compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm ec)), h⟩

/-- Kinds of keys of the static key types of a group: the atom kind for negated atoms, and the other kinds of their
values. -/
theorem dom_kindsKG {Y : List (Term × Term)} (hY : TDA Nd L N (d + 1) (.map Y))
    (sD : mapLookup Y (.atom "dynamic") = none) :
    ∃ ds, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«to_domain_keys/1» (D (m + 1)) (.map Y) = .ok (Term.list ds)) ∧
      (∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) ∧
      (.atom "atom" ∈ ds ↔ ∃ S, mapLookup Y (.atom "atom") = some (.tuple #[.atom "negation", .map S])) ∧
      ∀ s, s ≠ "atom" → (.atom s ∈ ds ↔ ∃ w, GDen Nd L N (d + 1) (.map Y) w ∧ gvKindKG w.1 = s) := by
  obtain ⟨ds, run, hds, sds⟩ := dom_keysKG pk hY sD
  have sY := tda_succ_fields pk.gc.shape hY
  refine ⟨ds, run, hds, ?_, fun s ns => ?_⟩
  · rw [sds]
    constructor
    · rintro ⟨name, x, hx, (⟨rfl, b, -, i, hi, -, e⟩ | ⟨rfl, -, S, rfl⟩ | ⟨-, na, e, -⟩)⟩
      · match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [bitKind] at e
      · exact ⟨S, hx⟩
      · exact absurd e.symm na
    · rintro ⟨S, hS⟩
      exact ⟨"atom", _, hS, Or.inr (Or.inl ⟨rfl, rfl, S, rfl⟩)⟩
  · rw [sds]
    constructor
    · rintro ⟨name, x, hx, (⟨rfl, b, rfl, i, hi, hb, rfl⟩ | ⟨-, e, -⟩ | ⟨nb, -, rfl, -, w, hn, hw⟩)⟩
      · refine ⟨⟨.bit i, wf_bitKG hi⟩, ?_, rfl⟩
        rw [GDen, gdw_map_iff pk.gc]
        show dn "bitmap" (mapLookup Y (.atom "bitmap")) (i, .nil, fun _ => Bool.false) = Bool.true
        rw [hx, dn_bitmap]
        simpa [bitOf] using hb
      · exact absurd e ns
      · refine ⟨w, hw, ?_⟩
        rw [gptW_nameKG] at hn
        rw [gvKind_ne_bitKG (by rw [hn]; exact nb), hn]
    · rintro ⟨w, hw, rfl⟩
      have hd := hw
      rw [GDen, gdw_map_iff pk.gc] at hd
      cases hx : mapLookup Y (.atom (gptW (TDA Nd L N (d + 1)) Nd nodeExp w).1.1) with
      | none => rw [hx, dn_none] at hd; cases hd
      | some x =>
        rw [hx] at hd
        by_cases hb : gvNameKG w.1 = "bitmap"
        · obtain ⟨⟨v, wv⟩, rfl⟩ : ∃ w' : GW, w = w' := ⟨w, rfl⟩
          cases v with
          | bit i =>
            have hi : i < 8 := wv.local
            rw [gptW_nameKG] at hx
            simp only [gvNameKG] at hx
            obtain ⟨b, rfl, -, -⟩ := fieldC_bitmap (sY.fields _ _ hx)
            refine ⟨"bitmap", _, hx, Or.inl ⟨rfl, b, rfl, i, hi, ?_, rfl⟩⟩
            rw [show (gptW (TDA Nd L N (d + 1)) Nd nodeExp ⟨.bit i, wv⟩).1.1 = "bitmap" from rfl, dn_bitmap] at hd
            simpa [bitOf, gptW_bitKG] using hd
          | _ => simp [gvNameKG] at hb
        · have kn : gvKindKG w.1 = (gptW (TDA Nd L N (d + 1)) Nd nodeExp w).1.1 := by
            rw [gptW_nameKG]; exact gvKind_ne_bitKG hb
          rw [kn] at ns ⊢
          by_cases sk : (gptW (TDA Nd L N (d + 1)) Nd nodeExp w).1.1 = "list" ∧ ListSkip Y
          · obtain ⟨e, b, hb', tb⟩ := sk
            exact ⟨"bitmap", _, hb', Or.inl ⟨rfl, b, rfl, 2, by omega, tb, by rw [e]; rfl⟩⟩
          · exact ⟨_, x, hx, Or.inr (Or.inr ⟨by rw [gptW_nameKG]; exact hb, ns, rfl, sk, w, rfl, hw⟩)⟩

/-- Atoms belong to a map type as its atom field holds them. -/
theorem gden_atmKG {Z : List (Term × Term)} (q : Term) :
    GDen Nd L N (d + 1) (.map Z) ⟨.atm q, wf_atm q⟩ ↔ amemV (mapLookup Z (.atom "atom")) q = Bool.true := by
  rw [GDen, gdw_map_iff pk.gc]
  show dn "atom" (mapLookup Z (.atom "atom")) (0, q, fun _ => Bool.false) = Bool.true ↔ _
  cases mapLookup Z (.atom "atom") <;> simp [dn_none, dn_atom, amemV]

end

/-- The keys a static key type of a group selects: its atoms, and the kinds of its values. -/
def KPuKG (Nd L : List Term) (N d : Nat) (Y : List (Term × Term)) : MKey → Prop
  | .atom s => amemV (mapLookup Y (.atom "atom")) (.atom s) = Bool.true
  | .dom k _ => ∃ w, GDen Nd L N d (.map Y) w ∧ gvKindKG w.1 = domKind k

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- `map_split_keys_and_domains/1` on a static key type of a group, whose unions of atoms hold atoms: its atoms, and
the kinds of its values, the same at every call depth. -/
theorem split_mapKG {Y : List (Term × Term)} (hY : TDA Nd L N (d + 1) (.map Y))
    (sD : mapLookup Y (.atom "dynamic") = none)
    (hU : ∀ S, mapLookup Y (.atom "atom") = some (.tuple #[.atom "union", .map S]) →
      ∀ q, (mapLookup S q).isSome → ∃ s, q = .atom s) :
    ∃ rs neg ds, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.map Y) =
        .ok (splitT rs neg ds)) ∧ SplitOk rs neg ds ∧ (∀ N, neg = .map N → rs = []) ∧
      (∀ N, neg = .map N → mapLookup Y (.atom "atom") = some (.tuple #[.atom "negation", .map N])) ∧
      ∀ κ, SplitKey rs neg ds κ ↔ KPuKG Nd L N (d + 1) Y κ := by
  obtain ⟨ds, rd, hds, hat, hk⟩ := dom_kindsKG pk hY sD
  have dom : ∀ rs neg k i, SplitKey rs neg ds (.dom k i) ↔ KPuKG Nd L N (d + 1) Y (.dom k i) :=
    fun rs neg k i => hk _ (domKind_ne_atom k)
  have sY := tda_succ_fields pk.gc.shape hY
  cases ha : mapLookup Y (.atom "atom") with
  | none =>
    refine ⟨[], .atom "nil", ds, fun m hm => ?_, ⟨by simp, Or.inl rfl, hds, ?_⟩, fun _ _ => rfl,
      (fun N (e : Term.atom "nil" = .map N) => nomatch e), fun κ => ?_⟩
    · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      simp [getMapKeys_single, sD, ha, rd m hm, splitT, Term.list]
    · rw [hat, ha]; simp
    · cases κ with
      | atom s => simp [SplitKey, KPuKG, ha, amemV]
      | dom k i => exact dom _ _ k i
  | some x =>
    obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom (sY.fields _ _ ha)
    cases pos
    · refine ⟨[], .map S, ds, fun m hm => ?_, ⟨by simp, Or.inr ⟨S, rfl⟩, hds, ?_⟩, fun _ _ => rfl,
        fun N e => by cases e; simp, fun κ => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        simp [getMapKeys_single, sD, ha, rd m hm, splitT, Term.list]
      · rw [hat, ha]; simp
      · cases κ with
        | atom s => simp [SplitKey, KPuKG, ha, amemV]
        | dom k i => exact dom _ _ k i
    · have hU' := hU S (by simpa using ha)
      refine ⟨(mapEntries S).map Prod.fst, .atom "nil", ds, fun m hm => ?_, ⟨fun r mr => ?_, Or.inl rfl, hds, ?_⟩,
        (fun N (e : Term.atom "nil" = .map N) => nomatch e), (fun N (e : Term.atom "nil" = .map N) => nomatch e),
        fun κ => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        simp [getMapKeys_single, sD, ha, rd m hm, splitT, Erlang.sets.«to_list/1», Erlang.maps.«keys/1»]
      · obtain ⟨e, me, rfl⟩ := List.mem_map.mp mr
        exact hU' e.1 (by rw [mapLookup_of_mem_mapEntries me]; rfl)
      · rw [hat, ha]; simp
      · cases κ with
        | dom k i => exact dom _ _ k i
        | atom s =>
          simp only [SplitKey, KPuKG, ha, ↓reduceIte, amemV]
          constructor
          · rintro (m | ⟨N, e, -⟩)
            · obtain ⟨e, me, he⟩ := List.mem_map.mp m
              rw [← he, mapLookup_of_mem_mapEntries me]; rfl
            · cases e
          · intro h
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
            obtain ⟨e, me, ec, -⟩ := entry_of_lookup_entries hv
            exact Or.inl (List.mem_map.mpr ⟨e, me, ((compareExact_eq_atom _ _).mp
              (Lynx.Term.compareExact_eq_symm ec))⟩)

/-- `map_split_keys_and_domains/1` on the top type: the split of the unfolded top type, the same at every call
depth. -/
theorem split_termKG :
    ∃ T rs neg ds, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.atom "term") =
        .ok (splitT rs neg ds)) ∧ SplitOk rs neg ds ∧ (∀ N, neg = .map N → rs = []) ∧
      (∀ N, neg = .map N → mapLookup T (.atom "atom") = some (.tuple #[.atom "negation", .map N])) ∧
      ∀ κ, SplitKey rs neg ds κ ↔ KPuKG Nd L N (d + 1) T κ := by
  obtain ⟨T, term, -, tA, -, sD⟩ := unfolded_term_fields
  obtain ⟨rs, neg, ds, run, ok, nr, nn, sk⟩ := split_mapKG pk (pk.tyT T term) sD
    (fun S h => by rw [tA] at h; simp at h)
  refine ⟨T, rs, neg, ds, term, fun m hm => ?_, ok, nr, nn, sk⟩
  rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
  simpa [term] using run m hm

end

theorem gvKind_memKG (v : GVal) : gvKindKG v ∈ domainKinds := by
  cases v with
  | bit i =>
    simp only [gvKindKG]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => simp [bitKind, domainKinds]
  | _ => simp [gvKindKG, domainKinds]

theorem to_list_indepKG (d d' : Dispatcher) (S : List (Term × Term)) :
    Erlang.sets.«to_list/1» d (.map S) = Erlang.sets.«to_list/1» d' (.map S) := by
  simp [Erlang.sets.«to_list/1»]

/-- Sets of atoms as lists, the same at every dispatcher. -/
theorem aset_listKG {S : List (Term × Term)} (h : ASet S) :
    ∃ A : List String, (∀ d, Erlang.sets.«to_list/1» d (.map S) = .ok (Term.list (A.map Term.atom))) ∧
      ∀ s, s ∈ A ↔ (mapLookup S (.atom s)).isSome := by
  obtain ⟨A, r, m⟩ := aset_list h (D 0)
  exact ⟨A, fun d => (to_list_indepKG d (D 0) S).trans r, m⟩

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- The dynamic part of a gradual key type of a group: the top type or a static map type, its domain keys, and the
kinds of its values. -/
theorem dyn_infoKG {Dy : Term} (tD : TDA Nd L N (d + 1) Dy) (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B)
    (aD : ∀ Y, Dy = .map Y → ∀ tag S, mapLookup Y (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) :
    ∃ Yd dds, (Dy = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map Yd) ∨ Dy = .map Yd) ∧
      TDA Nd L N (d + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      (∀ w, GDen Nd L N (d + 1) Dy w ↔ GDen Nd L N (d + 1) (.map Yd) w) ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«to_domain_keys/1» (D (m + 1)) Dy = .ok (Term.list dds)) ∧
      (∀ d ∈ dds, ∃ s ∈ domainKinds, d = .atom s) ∧
      (.atom "atom" ∈ dds ↔ ∃ S, mapLookup Yd (.atom "atom") = some (.tuple #[.atom "negation", .map S])) ∧
      (∀ s, s ≠ "atom" → (.atom s ∈ dds ↔ ∃ w, GDen Nd L N (d + 1) (.map Yd) w ∧ gvKindKG w.1 = s)) ∧
      ∀ tag S, mapLookup Yd (.atom "atom") = some (.tuple #[.atom tag, .map S]) → (tag = "union" ∨ tag = "negation") →
        ASet S := by
  rcases shD with rfl | ⟨Y, rfl⟩
  · obtain ⟨T, term, -, tA, -, sT⟩ := unfolded_term_fields
    have all : ∀ w, GDen Nd L N (d + 1) (.map T) w := fun w => (gdw_unfolded_term pk.gc term w).1
    refine ⟨T, domainKinds.map Term.atom, Or.inl ⟨rfl, term⟩, pk.tyT T term, sT,
      fun w => ⟨fun _ => all w, fun _ => (tyBase pk.gc).den_term w⟩, fun m _ => ?_, fun d md => ?_,
      ⟨fun _ => ⟨[], tA⟩, fun _ => List.mem_map_of_mem (by simp [domainKinds])⟩, fun s ns => ?_,
      fun tag S h _ => ?_⟩
    · rw [Elixir.Module.Types.Descr.«to_domain_keys/1».eq_def]
      simp [domainKinds, Term.list]
    · obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, ms, rfl⟩
    · constructor
      · intro ms
        obtain ⟨s', ms', e⟩ := List.mem_map.mp ms
        injection e with e
        subst e
        obtain ⟨k, rfl⟩ := domKind_of ms' ns
        obtain ⟨w, hw⟩ := kind_witKG k
        exact ⟨w, all w, hw⟩
      · rintro ⟨w, -, rfl⟩
        exact List.mem_map_of_mem (gvKind_memKG w.1)
    · rw [tA] at h
      injection h with h
      simp only [Term.tuple.injEq] at h
      obtain ⟨⟨-, rfl⟩, -⟩ := h
      intro e me
      simp at me
  · have sY := (g_descr pk tD).static
    obtain ⟨ds, rd, hds, hat, hk⟩ := dom_kindsKG pk tD sY
    exact ⟨Y, ds, Or.inr rfl, tD, sY, fun w => Iff.rfl, rd, hds, hat, hk, aD Y rfl⟩

/-- `map_split_keys_and_domains/1` on a gradual key type of a group, the same at every call depth: required and
optional atoms, a negated set, and required and optional domains, which read as a static split of all of them, and
select the keys of the dynamic part. -/
theorem gsplitKG {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (tS : TDA Nd L N (d + 1) (.map (rmDyn X))) (tD : TDA Nd L N (d + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B) (incl : GSub Nd L N (d + 1) (.map (rmDyn X)) Dy)
    (aS : ∀ tag S, mapLookup X (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S)
    (aD : ∀ Y, Dy = .map Y → ∀ tag S, mapLookup Y (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) :
    ∃ Yd Rs Os neg Ds Ds', (Dy = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map Yd) ∨
        Dy = .map Yd) ∧ TDA Nd L N (d + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.map X) =
        .ok (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds'])) ∧
      (neg = .atom "nil" ∨ ∃ Nn, neg = .map Nn ∧ Os = [] ∧ ASet Nn ∧
        ∀ r ∈ Rs, ∃ a, r = .atom a ∧ mapLookup Nn (.atom a) ≠ none) ∧
      SplitOk (Rs ++ Os) neg (Ds ++ Ds') ∧ ∀ κ, SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ ↔ KPuKG Nd L N (d + 1) Yd κ := by
  obtain ⟨Yd, dds, unf, tYd, sYd, semY, rdd, hdds, hdat, hdk, aY⟩ := dyn_infoKG pk tD shD aD
  have sS := (g_descr pk tS).static
  obtain ⟨rds, rrd, hrds, hrat, hrk⟩ := dom_kindsKG pk tS sS
  have lX : mapLookup (rmDyn X) (.atom "atom") = mapLookup X (.atom "atom") := lookup_rmDyn_name X (by decide)
  obtain ⟨odds, rod, sod, ind⟩ := diff_atoms dds rds fun x mx => let ⟨s, _, e⟩ := hdds x mx; ⟨s, e⟩
  have rem : Erlang.maps.«remove/2» (.atom "dynamic") (.map X) = .ok (.map (rmDyn X)) := by
    simp [Erlang.maps.«remove/2», rmDyn]
  -- Atoms and kinds of the static part are those of the dynamic part.
  have inclA : ∀ s, amemV (mapLookup X (.atom "atom")) (.atom s) = Bool.true →
      amemV (mapLookup Yd (.atom "atom")) (.atom s) = Bool.true := fun s h =>
    (gden_atmKG pk (Z := Yd) _).mp ((semY _).mp (incl _ ((gden_atmKG pk (Z := rmDyn X) _).mpr (by rw [lX]; exact h))))
  have inclK : ∀ k, Term.atom (domKind k) ∈ rds → Term.atom (domKind k) ∈ dds := fun k h => by
    obtain ⟨w, hw, pw⟩ := (hrk _ (domKind_ne_atom k)).mp h
    exact (hdk _ (domKind_ne_atom k)).mpr ⟨w, (semY w).mp (incl w hw), pw⟩
  have dsK : ∀ k i, Term.atom (domKind k) ∈ rds ++ odds ↔ KPuKG Nd L N (d + 1) Yd (.dom k i) := fun k i => by
    have : KPuKG Nd L N (d + 1) Yd (.dom k i) ↔ Term.atom (domKind k) ∈ dds := (hdk _ (domKind_ne_atom k)).symm
    rw [this, List.mem_append]
    constructor
    · rintro (h | h)
      · exact inclK k h
      · exact sod _ h
    · intro h
      by_cases r : Term.atom (domKind k) ∈ rds
      · exact Or.inl r
      · exact Or.inr (ind _ h r)
  have hds : ∀ d ∈ rds ++ odds, ∃ s ∈ domainKinds, d = .atom s := fun d md =>
    (List.mem_append.mp md).elim (hrds d) fun h => hdds d (sod d h)
  have datom : Term.atom "atom" ∈ rds ++ odds ↔ Term.atom "atom" ∈ rds ∨ Term.atom "atom" ∈ dds := by
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (sod _ h)
    · rintro (h | h)
      · exact Or.inl h
      · by_cases r : Term.atom "atom" ∈ rds
        · exact Or.inl r
        · exact Or.inr (ind _ h r)
  -- Splits with the domains of the dynamic part.
  have single : ∀ rs neg, (∀ s, SplitKey rs neg (rds ++ odds) (.atom s) ↔
      amemV (mapLookup Yd (.atom "atom")) (.atom s) = Bool.true) →
      ∀ κ, SplitKey rs neg (rds ++ odds) κ ↔ KPuKG Nd L N (d + 1) Yd κ := by
    intro rs neg h κ
    cases κ with
    | atom s => exact h s
    | dom k i => exact dsK k i
  -- The shapes of the atoms.
  have shapeX : mapLookup X (.atom "atom") = none ∨ ∃ (pos : Bool) (S : List (Term × Term)), ASet S ∧
      mapLookup X (.atom "atom") = some (.tuple #[.atom (if pos then "union" else "negation"), .map S]) := by
    cases h : mapLookup X (.atom "atom") with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom ((tda_succ_fields pk.gc.shape tS).fields _ _ (lX.trans h))
      exact Or.inr ⟨pos, S, aS _ S h (by cases pos <;> simp), rfl⟩
  have shapeY : mapLookup Yd (.atom "atom") = none ∨ ∃ (pos : Bool) (S : List (Term × Term)), ASet S ∧
      mapLookup Yd (.atom "atom") = some (.tuple #[.atom (if pos then "union" else "negation"), .map S]) := by
    cases h : mapLookup Yd (.atom "atom") with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom ((tda_succ_fields pk.gc.shape tYd).fields _ _ h)
      exact Or.inr ⟨pos, S, aY _ S h (by cases pos <;> simp), rfl⟩
  have noRat : mapLookup X (.atom "atom") = none ∨ (∃ S, mapLookup X (.atom "atom") =
      some (.tuple #[.atom "union", .map S])) → Term.atom "atom" ∉ rds := by
    rintro (h | ⟨S, h⟩) m
    · obtain ⟨S', h'⟩ := hrat.mp m; rw [lX, h] at h'; simp at h'
    · obtain ⟨S', h'⟩ := hrat.mp m; rw [lX, h] at h'; simp at h'
  have noDat : mapLookup Yd (.atom "atom") = none ∨ (∃ S, mapLookup Yd (.atom "atom") =
      some (.tuple #[.atom "union", .map S])) → Term.atom "atom" ∉ dds := by
    rintro (h | ⟨S, h⟩) m
    · obtain ⟨S', h'⟩ := hdat.mp m; rw [h] at h'; simp at h'
    · obtain ⟨S', h'⟩ := hdat.mp m; rw [h] at h'; simp at h'
  -- Splits without a negated set, or with one, and their domains.
  have okNil : ∀ rs : List Term, (∀ r ∈ rs, ∃ s, r = .atom s) → Term.atom "atom" ∉ rds ++ odds →
      SplitOk rs (.atom "nil") (rds ++ odds) := fun rs hrs na =>
    ⟨hrs, Or.inl rfl, hds, ⟨fun h => absurd h na, fun ⟨N, e⟩ => nomatch e⟩⟩
  have okNeg : ∀ rs : List Term, (∀ r ∈ rs, ∃ s, r = .atom s) → ∀ N, Term.atom "atom" ∈ rds ++ odds →
      SplitOk rs (.map N) (rds ++ odds) := fun rs hrs N ha =>
    ⟨hrs, Or.inr ⟨N, rfl⟩, hds, ⟨fun _ => ⟨N, rfl⟩, fun _ => ha⟩⟩
  have atomsOf : ∀ A : List String, ∀ r ∈ A.map Term.atom, ∃ s, r = .atom s := fun A r mr => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp mr; exact ⟨s, rfl⟩
  have memA : ∀ (A : List String) (s : String), Term.atom s ∈ A.map Term.atom ↔ s ∈ A := fun A s => by simp
  refine ⟨Yd, ?_⟩
  rcases shapeX with hx | ⟨px, S, aSS, hx⟩ <;> rcases shapeY with hy | ⟨py, Dn, aDD, hy⟩
  · -- No atoms.
    have na : Term.atom "atom" ∉ rds ++ odds := fun m => (datom.mp m).elim (noRat (Or.inl hx)) (noDat (Or.inl hy))
    refine ⟨[], [], .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inl rfl, okNil _ (by simp) na,
      single _ _ fun s => by simp [SplitKey, hy, amemV]⟩
    rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
    rcases unf with ⟨rfl, ut⟩ | rfl
    · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod]
    · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod]
  · cases py <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy
    · -- Atoms outside a dynamic negated set.
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨[], [], .map Dn, rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inr ⟨Dn, rfl, rfl, aDD, by simp⟩, okNeg _ (by simp) Dn ha,
        single _ _ fun s => by simp [SplitKey, hy, amemV]⟩
      rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      rcases unf with ⟨rfl, ut⟩ | rfl
      · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod]
      · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod]
    · -- Dynamic atoms, optional.
      obtain ⟨Dl, rDl, mDl⟩ := aset_listKG aDD
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inl hx)) (noDat (Or.inr ⟨Dn, hy⟩))
      refine ⟨[], Dl.map Term.atom, .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ (by simp) na, single _ _ fun s => by simp [SplitKey, hy, amemV, mDl]⟩
      rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      rcases unf with ⟨rfl, ut⟩ | rfl
      · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rDl]
      · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rDl]
  · cases px <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx
    · -- A static negated set without dynamic atoms: impossible, as some atom outside it would be dynamic.
      exfalso
      obtain ⟨c, hc⟩ := fresh_str (keyStrs S)
      have := inclA c (by simp [hx, amemV, lookup_fresh' hc])
      simp [hy, amemV] at this
    · -- Static atoms without dynamic atoms: none, as they would be dynamic.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inr ⟨S, hx⟩)) (noDat (Or.inl hy))
      refine ⟨Sl.map Term.atom, [], .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ (by simp) na, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl]
      · simp only [SplitKey, List.append_nil, memA, mSl, hy, amemV]
        constructor
        · rintro (h | ⟨N, e, -⟩)
          · have := inclA s (by simpa [hx, amemV] using h)
            simp [hy, amemV] at this
          · cases e
        · intro h; cases h
  · cases px <;> cases py <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
    · -- Both negated: the atoms outside both sets.
      obtain ⟨R, rR, aR, mR⟩ := aset_inter aDD aSS
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨[], [], .map R, rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inr ⟨R, rfl, rfl, aR, by simp⟩, okNeg _ (by simp) R ha,
        single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rR]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rR]
      · have i := inclA s
        simp only [hx, hy, amemV, Bool.not_eq_true'] at i
        simp only [SplitKey, List.append_nil, List.not_mem_nil, false_or, hy, amemV, Bool.not_eq_true']
        constructor
        · rintro ⟨N, e, h⟩
          cases e
          have := mR (.atom s)
          rw [h] at this
          cases hd : (mapLookup Dn (.atom s)).isSome
          · rfl
          · cases hs : (mapLookup S (.atom s)).isSome
            · have := i (by simpa using hs); simp [hd] at this
            · simp [hd, hs] at this
        · intro h
          refine ⟨R, rfl, ?_⟩
          have := mR (.atom s)
          cases hR : mapLookup R (.atom s)
          · rfl
          · rw [hR] at this; simp [h] at this
    · -- A static negated set with dynamic atoms: impossible, as some atom outside both would be dynamic.
      exfalso
      obtain ⟨c, hc⟩ := fresh_str (keyStrs S ++ keyStrs Dn)
      have := inclA c (by simp [hx, amemV, lookup_fresh' (fun m => hc (List.mem_append_left _ m))])
      simp [hy, amemV, lookup_fresh' (fun m => hc (List.mem_append_right _ m))] at this
    · -- Static atoms and a dynamic negated set: the static atoms, and the atoms outside both.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      obtain ⟨R, rR, aR, mR⟩ := aset_union aDD aSS
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨Sl.map Term.atom, [], .map R, rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inr ⟨R, rfl, rfl, aR, fun r mr => by
          obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mr
          refine ⟨a, rfl, ?_⟩
          have := mR (.atom a)
          rw [(mSl a).mp ma, Bool.or_true] at this
          exact Option.isSome_iff_ne_none.mp this⟩,
        okNeg _ (by simp) R ha, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR]
      · have i := inclA s
        simp only [hx, hy, amemV, Bool.not_eq_true'] at i
        simp only [SplitKey, List.append_nil, memA, mSl, hy, amemV, Bool.not_eq_true']
        constructor
        · rintro (h | ⟨N, e, h⟩)
          · exact i h
          · cases e
            have := mR (.atom s)
            rw [h] at this
            cases hd : (mapLookup Dn (.atom s)).isSome
            · rfl
            · simp [hd] at this
        · intro h
          by_cases hs : (mapLookup S (.atom s)).isSome = Bool.true
          · exact Or.inl hs
          · refine Or.inr ⟨R, rfl, ?_⟩
            have := mR (.atom s)
            simp only [h, Bool.false_or] at this
            simp only [Bool.not_eq_true] at hs
            rw [hs] at this
            cases hR : mapLookup R (.atom s)
            · rfl
            · rw [hR] at this; cases this
    · -- Static and dynamic atoms: the static ones, and the dynamic ones they miss.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      obtain ⟨R, rR, aR, mR⟩ := aset_sub aDD aSS
      obtain ⟨Rl, rRl, mRl⟩ := aset_listKG aR
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inr ⟨S, hx⟩)) (noDat (Or.inr ⟨Dn, hy⟩))
      have hrs : ∀ r ∈ Sl.map Term.atom ++ Rl.map Term.atom, ∃ s, r = .atom s := fun r mr =>
        (List.mem_append.mp mr).elim (atomsOf Sl r) (atomsOf Rl r)
      refine ⟨Sl.map Term.atom, Rl.map Term.atom, .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ hrs na, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR, rRl]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR, rRl]
      · have i := inclA s
        simp only [hx, hy, amemV] at i
        simp only [SplitKey, List.mem_append, memA, mSl, mRl, mR, hy, amemV]
        constructor
        · rintro ((h | h) | ⟨N, e, -⟩)
          · exact i h
          · exact (Bool.and_eq_true_iff.mp h).1
          · cases e
        · intro h
          by_cases hs : (mapLookup S (.atom s)).isSome = Bool.true
          · exact Or.inl (Or.inl hs)
          · exact Or.inl (Or.inr (by simp [h, hs]))

end

/-! `map_get_static/2` reads a split as the static split of all its keys and domains. -/

theorem foldl1_eqKG (d : Dispatcher) (f : Term) : ∀ (l : List Term) (acc : Term),
    Erlang.lists.«foldl_1/3» d f acc (Term.list l) = l.foldlM (fun a x => d.pure f #[x, a]) acc
  | [], acc => by simp [Erlang.lists.«foldl_1/3»]
  | x :: xs, acc => by
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only [List.foldlM_cons]
    congr 1
    funext r
    exact foldl1_eqKG d f xs r

theorem foldl_eqKG (d : Dispatcher) (mo nm : String) (caps : Array Term) (acc : Term) (l : List Term) :
    Erlang.lists.«foldl/3» d (.function false mo nm 2 caps) acc (Term.list l) =
      l.foldlM (fun a x => d.pure (.function false mo nm 2 caps) #[x, a]) acc := by
  cases l with
  | nil => simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    have := foldl1_eqKG d (.function false mo nm 2 caps) xs
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», List.foldlM_cons]
    congr 1
    funext r
    simpa [Term.list] using this r

theorem foldl_nilKG (d : Dispatcher) (mo nm : String) (caps : Array Term) (acc : Term) :
    Erlang.lists.«foldl/3» d (.function false mo nm 2 caps) acc .nil = .ok acc := by
  simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]

theorem foldl_list_nilKG (d : Dispatcher) (mo nm : String) (caps : Array Term) (acc : Term) :
    Erlang.lists.«foldl/3» d (.function false mo nm 2 caps) acc (Term.list []) = .ok acc :=
  foldl_nilKG d mo nm caps acc

theorem except_bind_okKG {ε α : Type} (x : Except ε α) : (x >>= fun a => Except.ok a) = x := by
  cases x <;> rfl

theorem dnf_flatKG (m : Nat) (b l : Term) (Rs Os : List Term) (neg : Term) (Ds Ds' : List Term) :
    Elixir.Module.Types.Descr.«map_get_static_dnf/3» (D (m + 1)) b l
        (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) =
      Elixir.Module.Types.Descr.«map_get_static_dnf/3» (D (m + 1)) b l (splitT (Rs ++ Os) neg (Ds ++ Ds')) := by
  have f10 : ∀ a x, (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_get_static_dnf/3-fun-1-" 2
      #[l]) #[x, a] = (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_get_static_dnf/3-fun-0-" 2
      #[l]) #[x, a] := fun a x => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get_static_dnf/3-fun-1-/2».pure,
      Erlang.program.«Elixir.Module.Types.Descr:-map_get_static_dnf/3-fun-0-/2».pure]
    rfl
  have nilL : Term.nil = Term.list [] := rfl
  simp only [Elixir.Module.Types.Descr.«map_get_static_dnf/3», splitT, Elixir.Module.Types.Descr.«map_get_keys/3»,
    nilL, foldl_eqKG, List.foldlM_append, bind_assoc, pure_bind, f10]
  simp [Elixir.Module.Types.Descr.«-map_get_static_dnf/3-fun-0-/3»,
    foldl_nilKG, except_bind_okKG]

/-- `map_get_static/2` on the top type or a map type reads a split of five lists as the static split of the
concatenated keys and domains. -/
theorem mgs_flatKG (m : Nat) {Y : Term} (hY : Y = .atom "term" ∨ ∃ X, Y = .map X) (Rs Os : List Term) (neg : Term)
    (Ds Ds' : List Term) :
    Elixir.Module.Types.Descr.«map_get_static/2» (D (m + 1)) Y
        (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) =
      Elixir.Module.Types.Descr.«map_get_static/2» (D (m + 1)) Y (splitT (Rs ++ Os) neg (Ds ++ Ds')) := by
  have mp : ∀ X, Elixir.Module.Types.Descr.«map_get_static/2» (D (m + 1)) (.map X)
        (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) =
      Elixir.Module.Types.Descr.«map_get_static/2» (D (m + 1)) (.map X) (splitT (Rs ++ Os) neg (Ds ++ Ds')) := by
    intro X
    rw [Elixir.Module.Types.Descr.«map_get_static/2».eq_def, Elixir.Module.Types.Descr.«map_get_static/2».eq_def]
    cases hg : getMapKeys [Term.atom "map"] (Term.map X) with
    | nil => simp [hg]
    | cons x rest =>
      cases rest with
      | cons => simp [hg]
      | nil => simp only [hg]; split <;> simp [dnf_flatKG]
  rcases hY with rfl | ⟨X, rfl⟩
  · rw [Elixir.Module.Types.Descr.«map_get_static/2».eq_def, Elixir.Module.Types.Descr.«map_get_static/2».eq_def]
    simp only [getMapKeys]
    exact mp _
  · exact mp X

/-! The split of a gradual key type of a group, and of its upper bound. -/

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- `map_split_keys_and_domains/1` on a gradual key type of a group whose atom sets hold atoms, the same at every
call depth: a split of five lists, which `map_get_static/2` reads as a static split, selecting the keys of the split
of its upper bound. -/
theorem key_splitKG {key : Term} (gk : GG Nd L N (d + 1) key)
    (hA : ∀ Z, (key = .map Z ∨ ∃ X, key = .map X ∧ mapLookup X (.atom "dynamic") = some (.map Z)) →
      ∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) → (tag = "union" ∨ tag = "negation") →
        ASet S) :
    ∃ Rs Os neg Ds Ds' rs' neg' ds', (∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) key =
          .ok (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper key) =
          .ok (splitT rs' neg' ds')) ∧
      SplitOk (Rs ++ Os) neg (Ds ++ Ds') ∧ SplitOk rs' neg' ds' ∧
      ∀ κ, SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ ↔ SplitKey rs' neg' ds' κ := by
  have nilL : Term.nil = Term.list [] := rfl
  -- A static key type: its split, which is its upper bound's.
  have stat : ∀ {a : Term} {rs : List Term} {neg : Term} {ds : List Term}, upper a = a →
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok (splitT rs neg ds)) →
      SplitOk rs neg ds → ∃ Rs Os neg Ds Ds' rs' neg' ds', (∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a =
          .ok (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper a) =
          .ok (splitT rs' neg' ds')) ∧
      SplitOk (Rs ++ Os) neg (Ds ++ Ds') ∧ SplitOk rs' neg' ds' ∧
      ∀ κ, SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ ↔ SplitKey rs' neg' ds' κ := by
    intro a rs neg ds ua run ok
    refine ⟨rs, [], neg, ds, [], rs, neg, ds, fun m hm => ⟨?_, ?_⟩, by simpa using ok, ok, fun κ => by simp⟩
    · rw [run m hm]; simp [splitT, nilL]
    · rw [ua, run m hm]
  rcases gk with ⟨tk, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, tS, tD, incl, -, shD⟩
  · obtain ⟨T, rs, neg, ds, -, run, ok, -, -, -⟩ := split_termKG pk
    exact stat rfl run ok
  · obtain ⟨rs, neg, ds, run, ok, -, -, -⟩ := split_mapKG pk tk sA
      (fun S h q hq => aset_atom (hA A (Or.inl rfl) "union" S h (Or.inl rfl)) hq)
    exact stat (upper_static sA) run ok
  · obtain ⟨Yd, Rs, Os, neg, Ds, Ds', unf, tYd, sYd, run, -, ok, sk⟩ := gsplitKG pk hD tS tD shD incl
      (fun tag S h ht => hA X (Or.inl rfl) tag S h ht)
      (fun Y e tag S h ht => hA Y (Or.inr ⟨X, rfl, by rw [hD, e]⟩) tag S h ht)
    rw [upper_dyn hD]
    rcases unf with ⟨rfl, ut⟩ | rfl
    · obtain ⟨T, rs, neg', ds, ut', run', ok', -, -, sk'⟩ := split_termKG pk
      rw [ut] at ut'
      cases ut'
      exact ⟨Rs, Os, neg, Ds, Ds', rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩, ok, ok',
        fun κ => (sk κ).trans (sk' κ).symm⟩
    · obtain ⟨rs, neg', ds, run', ok', -, -, sk'⟩ := split_mapKG pk tYd sYd
        (fun S h q hq => aset_atom (hA Yd (Or.inr ⟨X, rfl, hD⟩) "union" S h (Or.inl rfl)) hq)
      exact ⟨Rs, Os, neg, Ds, Ds', rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩, ok, ok',
        fun κ => (sk κ).trans (sk' κ).symm⟩

end

end Elixir.STTDescrProofsTest.Nest
