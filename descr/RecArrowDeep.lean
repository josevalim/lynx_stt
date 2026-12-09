module

public import Erlang.program
public import RecArrowKind

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Maps decide their checks field by field: given fields of a predicate closed under the field operations whose
emptiness checks decide whether they hold values, and whose lazy disjointness checks decide whether they share one,
the emptiness, inclusion and disjointness checks of maps of such fields decide what values they hold. -/

/-- The fields of the semantic class of the types with arrows of depth `d`. -/
abbrev FieldT (Nd L : List Term) (N d : Nat) (name : String) (x : Term) : Prop :=
  FieldC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) name x

/-- Maps of the semantic class of the types with arrows of depth `d`. -/
abbrev DescrT (Nd L : List Term) (N d : Nat) (A : List (Term × Term)) : Prop :=
  DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) A

section
variable {Nd L : List Term} {N KA : Nat} {exp : Term → Term} {d' : Nat}
  (gcA : GClass (FunA (TDA Nd L N d')) Nd (TDA Nd L N d') exp KA) {FP : String → Term → Prop}
  (up : ∀ {name x}, FP name x → FieldT Nd L N d' name x) {S : List (Term × Term)} {K₀ : Nat}
  (fe : ∀ {name x}, FP name x → ∃ b : Bool, (∀ m, K₀ ≤ m →
      Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w))
include gcA up fe

/-- Emptiness of maps of such fields. -/
theorem emptyG {M : List (Term × Term)} (sM : DescrT Nd L N d' M)
    (fM : ∀ name x, mapLookup M (.atom name) = some x → FP name x) {m : Nat} (hm : K₀ ≤ m) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map M) w) := by
  by_cases ne : M = []
  · subst ne
    exact ⟨Bool.true, by rw [empty_none_seen]; rfl, ⟨fun _ w => gdw_none gcA w, fun _ => rfl⟩⟩
  have keys : ∀ name x, mapLookup M (.atom name) = some x → name ∈ names :=
    fun name x hx => fieldC_names (sM.fields name x hx)
  let FE : String → Term → Prop := fun name x => ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w
  obtain ⟨bM, r, s⟩ := descr_empty_fields sM.static ne keys FE (fun name x => bp (FE name x))
    (fun name x hx _ => by
      obtain ⟨b, rb, sb⟩ := fe (fM name x hx)
      rw [← bool_bp sb]; exact rb m hm)
    (fun name x hx hn h => by
      obtain ⟨b, rb, sb⟩ := fe (fM name x hx)
      have e : Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom Bool.false) := by
        rcases hn with rfl | rfl <;> (rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl)
      have e' := (rb m hm).symm.trans e
      have := sb.mpr h
      subst this
      simp [boolAtom] at e')
    (fun name x _ => bp_true) (S := .map S) (m := m)
  exact ⟨bM, r, s.trans (map_empty_fields gcA).symm⟩

/-- Inclusion of maps of such fields, when the fields are closed under differences. -/
theorem subG
    (fpDiff : ∀ {name x y w m}, FP name x → FP name y → 3 ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w)
    {A B : List (Term × Term)} (sA : DescrT Nd L N d' A) (fA : ∀ name x, mapLookup A (.atom name) = some x → FP name x)
    (fB : ∀ name x, mapLookup B (.atom name) = some x → FP name x) {m : Nat} (hm : K₀ + 3 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) (.map A) (.map B) (.map S) =
      .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp (.map A) w → gdw (TDA Nd L N d') Nd exp (.map B) w := by
  rw [edsub_walk _ A B _ sA.static] at run
  obtain ⟨b', rb, sb⟩ := iterator_sub_exact m B (.map S)
    (fun e => ∀ w, gdw (TDA Nd L N d') Nd exp (.map [e]) w → gdw (TDA Nd L N d') Nd exp (.map B) w) (mapEntries A)
    (fun e me y hy => by
      obtain ⟨k, x⟩ := e
      have hx : mapLookup A k = some x := mapLookup_of_mem_mapEntries me
      obtain ⟨name, -, rfl⟩ := sA.keys k (by simp [hx])
      simp only at hy ⊢
      have fx := fA name x hx
      have fy := fB name y hy
      obtain ⟨r, run1, -, sem⟩ := fieldC_diff (FV := FVal (TDA Nd L N d') (gdw (TDA Nd L N d') Nd exp))
        (groupOps gcA 1) gcA.fn.ops (m := m) (by omega) (up fx) (up fy)
      have semW : ∀ w, (gptW (TDA Nd L N d') Nd exp w).1.1 = name →
          dn name (keptO name r) (gptW (TDA Nd L N d') Nd exp w).1.2 =
            (dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2 &&
              !dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2) :=
        fun w hn => sem _ (by rw [← hn]; exact (gptW _ _ _ w).2.2)
      have inB : ∀ w, (gptW (TDA Nd L N d') Nd exp w).1.1 = name →
          (gdw (TDA Nd L N d') Nd exp (.map B) w ↔
            dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.true) :=
        fun w hn => by rw [gdw_map_iff gcA, hn, hy]
      refine ⟨r, run1, fun kf w hw => ?_, fun kt => ?_⟩
      · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
        have hs := semW w hn
        rw [keptO_false kf, dn_none, hd] at hs
        rw [inB w hn]
        cases h : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
        · rw [h] at hs; simp at hs
        · rfl
      · obtain ⟨bb, rbb, sbb⟩ := fe (fpDiff fx fy (by omega) run1 kt)
        refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h w hw => ?_, fun h w hw => ?_⟩⟩
        · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
          rw [inB w hn]
          cases hyv : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
          · exfalso
            apply h w
            rw [single_gdw gcA]
            refine ⟨hn, ?_⟩
            have hs := semW w hn
            rw [keptO_true kt] at hs
            rw [hs, hd, hyv]
            rfl
          · rfl
        · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
          have hs := semW w hn
          rw [keptO_true kt, hd] at hs
          have dx : dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.true := by
            cases h₁ : dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2
            · rw [h₁] at hs; simp at hs
            · rfl
          have dy : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.false := by
            cases h₁ : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
            · rfl
            · rw [h₁] at hs; simp at hs
          have := (inB w hn).mp (h w ((single_gdw gcA w).mpr ⟨hn, dx⟩))
          rw [dy] at this
          cases this)
    (fun e me hnone => by
      obtain ⟨k, x⟩ := e
      have hx : mapLookup A k = some x := mapLookup_of_mem_mapEntries me
      obtain ⟨name, -, rfl⟩ := sA.keys k (by simp [hx])
      simp only at hnone ⊢
      obtain ⟨bb, rbb, sbb⟩ := fe (fA name x hx)
      refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h w hw => absurd hw (h w), fun h w hw => ?_⟩⟩
      have := h w hw
      obtain ⟨hn, -⟩ := (single_gdw gcA w).mp hw
      rw [gdw_map_iff gcA, hn, hnone, dn_none] at this
      cases this)
  rw [rb] at run
  have es : s = b' := by
    cases s <;> cases b' <;> simp_all [boolAtom]
  subst es
  rw [sb, entries_sub_iff gcA sA.keys]

/-- The intersection of two such fields is dropped or decides its emptiness exactly as whether the fields, as maps with
that field only, are disjoint, when the fields are closed under intersections. -/
theorem field_interG
    (fpInter : ∀ {name x y w m}, FP name x → FP name y → 2 ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w)
    {name : String} {x y : Term} (fx : FP name x) (fy : FP name y) {m : Nat} (hm : K₀ + 2 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w ∧
      (kept (.atom name, w) = Bool.false → ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) ∧
      (kept (.atom name, w) = Bool.true → ∃ bb : Bool,
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) w (.map S) = .ok (boolAtom bb) ∧
        (bb = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
          gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False)) := by
  obtain ⟨w, run1, -, sem⟩ := fieldC_inter (FV := FVal (TDA Nd L N d') (gdw (TDA Nd L N d') Nd exp))
    (groupOps gcA 1) gcA.fn.ops (m := m) (by omega) (up fx) (up fy)
  have semW : ∀ v, (gptW (TDA Nd L N d') Nd exp v).1.1 = name →
      dn name (keptO name w) (gptW (TDA Nd L N d') Nd exp v).1.2 =
        (dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2 &&
          dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2) :=
    fun v hn => sem _ (by rw [← hn]; exact (gptW _ _ _ v).2.2)
  refine ⟨w, run1, fun kf v hvx hvy => ?_, fun kt => ?_⟩
  · obtain ⟨hn, dx⟩ := (single_gdw gcA v).mp hvx
    obtain ⟨-, dy⟩ := (single_gdw gcA v).mp hvy
    have hs := semW v hn
    rw [keptO_false kf, dn_none, dx, dy] at hs
    cases hs
  · obtain ⟨bb, rbb, sbb⟩ := fe (fpInter fx fy (by omega) run1 kt)
    refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h v hvx hvy => ?_, fun h v hv => ?_⟩⟩
    · obtain ⟨hn, dx⟩ := (single_gdw gcA v).mp hvx
      obtain ⟨-, dy⟩ := (single_gdw gcA v).mp hvy
      have hs := semW v hn
      rw [keptO_true kt, dx, dy] at hs
      exact h v ((single_gdw gcA v).mpr ⟨hn, hs⟩)
    · obtain ⟨hn, dw⟩ := (single_gdw gcA v).mp hv
      have hs := semW v hn
      rw [keptO_true kt, dw] at hs
      have dx : dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      have dy : dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      exact h v ((single_gdw gcA v).mpr ⟨hn, dx⟩) ((single_gdw gcA v).mpr ⟨hn, dy⟩)

/-- Disjointness of maps of such fields, when the fields are closed under intersections and their lazy disjointness
checks decide whether they share values. -/
theorem disjG
    (fpInter : ∀ {name x y w m}, FP name x → FP name y → 2 ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w)
    (ld : ∀ {name x y}, LazyKey (.atom name) → FP name x → FP name y → ∃ b : Bool, (∀ m, K₀ ≤ m →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False))
    {A B : List (Term × Term)} (sA : DescrT Nd L N d' A) (fA : ∀ name x, mapLookup A (.atom name) = some x → FP name x)
    (sB : DescrT Nd L N d' B) (fB : ∀ name x, mapLookup B (.atom name) = some x → FP name x)
    {m : Nat} (hm : K₀ + 10 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) (.map A) (.map B) (.map S) = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map A) v → gdw (TDA Nd L N d') Nd exp (.map B) v → False := by
  let Q : Term → Term → Term → Prop := fun k x y => ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(k, x)]) v →
    gdw (TDA Nd L N d') Nd exp (.map [(k, y)]) v → False
  have calls : ∀ {X Y : List (Term × Term)}, DescrT Nd L N d' X →
      (∀ name x, mapLookup X (.atom name) = some x → FP name x) →
      (∀ name x, mapLookup Y (.atom name) = some x → FP name x) → ∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y →
      DisjTot (K₀ + 2) (.map S) e.1 e.2 y ∧ (DisjOut (K₀ + 2) (.map S) e.1 e.2 y → Q e.1 e.2 y) ∧
        (Q e.1 e.2 y → ∀ d'', K₀ + 2 ≤ d'' → DisjAll d'' (.map S) e.1 e.2 y) := by
    intro X Y sX fX fY e me y hy
    obtain ⟨k, x⟩ := e
    have hx : mapLookup X k = some x := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, rfl⟩ := sX.keys k (by simp [hx])
    simp only at hy ⊢
    have fx := fX name x hx
    have fy := fY name y hy
    by_cases lz : LazyKey (.atom name)
    · obtain ⟨b, rb, sb⟩ := ld lz fx fy
      refine ⟨⟨fun _ => ⟨b, fun d'' hd => rb d'' (by omega)⟩, fun nl => absurd lz nl⟩, fun o => ?_,
        fun q d'' hd => ⟨fun _ => ?_, fun nl => absurd lz nl⟩⟩
      · obtain ⟨d'', hd, r⟩ := o.1 lz
        have r' : Except.ok (boolAtom b) = Except.ok (Term.atom "true") := (rb d'' (by omega)).symm.trans r
        have : b = Bool.true := by cases b <;> simp_all [boolAtom]
        exact sb.mp this
      · have := rb d'' (by omega)
        rw [sb.mpr q] at this
        exact this
    · refine ⟨⟨fun l => absurd l lz, fun _ d'' hd => ?_⟩, fun o => ?_,
        fun q d'' hd => ⟨fun l => absurd l lz, fun _ => ?_⟩⟩
      · obtain ⟨w, rw, -, kt⟩ := field_interG gcA up fe fpInter fx fy (m := d'') (by omega)
        exact ⟨w, rw, fun k => let ⟨bb, r, _⟩ := kt k; ⟨bb, r⟩⟩
      · obtain ⟨d'', hd, w, r, o'⟩ := o.2 lz
        obtain ⟨w', r', kf, kt⟩ := field_interG gcA up fe fpInter fx fy (m := d'') (by omega)
        rw [r] at r'; cases r'
        cases kw : kept (.atom name, w)
        · exact kf kw
        · obtain ⟨bb, rbb, sbb⟩ := kt kw
          rcases o' with o' | o'
          · rw [kw] at o'; cases o'
          · rw [rbb] at o'
            exact sbb.mp (by cases bb <;> simp_all [boolAtom])
      · obtain ⟨w, r, kf, kt⟩ := field_interG gcA up fe fpInter fx fy (m := d'') (by omega)
        refine ⟨w, r, ?_⟩
        cases kw : kept (.atom name, w)
        · exact Or.inl rfl
        · obtain ⟨bb, rbb, sbb⟩ := kt kw
          rw [sbb.mpr q] at rbb
          exact Or.inr rbb
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  have flip : ∀ (s : Bool), (!s) = Bool.false ↔ s = Bool.true := fun s => by cases s <;> simp
  by_cases gt : sa > sb
  · rw [disj_seen_walk_gt _ _ sA.static sB.static hsa hsb gt] at run
    have walk := not_bool_run run
    have ex' := walk_disj_exact (K₀ + 2) A (.map S) Q (mapEntries B) (descrC_keys sB)
      (fun e me y hy => (calls sB fB fA e me y hy).1) (fun e me y hy => (calls sB fB fA e me y hy).2.1)
      (fun e me y hy => (calls sB fB fA e me y hy).2.2) (m := m) (by have := descrC_six sB; omega) walk
    rw [← flip, ex']
    exact (entries_disj_iff gcA sB.keys).trans
      ⟨fun h v va vb => h v vb va, fun h v vb va => h v va vb⟩
  · rw [disj_seen_walk_le _ _ sA.static sB.static hsa hsb gt] at run
    have walk := not_bool_run run
    have ex' := walk_disj_exact (K₀ + 2) B (.map S) Q (mapEntries A) (descrC_keys sA)
      (fun e me y hy => (calls sA fA fB e me y hy).1) (fun e me y hy => (calls sA fA fB e me y hy).2.1)
      (fun e me y hy => (calls sA fA fB e me y hy).2.2) (m := m) (by have := descrC_six sA; omega) walk
    rw [← flip, ex']
    exact entries_disj_iff gcA sA.keys

end

end Elixir.STTDescrProofsTest.Nest
