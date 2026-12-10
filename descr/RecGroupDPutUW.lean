module

public import Erlang.program
public import RecGroupDPutUB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_widen/3` over the leveled classes of a group (`RecGroupDPutW`) with results fixed at every call depth
from a bound on. The maps the unions of `opt_union/2` give are only known through their lookups, so the types holding
only maps are tracked by their map field, which is the same at every depth. -/

theorem mapsDL_nonePK {V : Type} {E Ty : Term → Prop} {den : Term → V → Prop} {R : List (Term × Term)}
    {S : MW V → Prop} (h : MapsDL E Ty den R S) (e : mapLookup R (.atom "map") = none) : R = [] := by
  cases R with
  | nil => rfl
  | cons p R =>
    have := h.1 p.1 (by simp [mapLookup, compareExact_self])
    obtain ⟨k, c⟩ := p
    simp only at this; subst this
    simp [mapLookup, compareExact_self] at e

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- `mapsD_unionL`, with the map field of the union. -/
theorem mapsD_union_lookPK {j : Nat} (hj : j < M) {m : Nat} (hm : K + 2 ≤ m) {L R : List (Term × Term)}
    {S₁ S₂ : MW V → Prop} (hL : MapsDL (F j) Ty den L S₁) (hR : MapsDL (F j) Ty den R S₂) :
    ∃ U, Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) (.map L) (.map R) = .ok (.map U) ∧
      MapsDL (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) ∧
      (mapLookup R (.atom "map") = none → mapLookup U (.atom "map") = mapLookup L (.atom "map")) ∧
      (∀ y, mapLookup R (.atom "map") = some y → mapLookup L (.atom "map") = none →
        mapLookup U (.atom "map") = some y) ∧
      (∀ x y u, mapLookup L (.atom "map") = some x → mapLookup R (.atom "map") = some y →
        Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map []) = .ok u →
        mapLookup U (.atom "map") = some u) := by
  obtain ⟨U, run, look, keysU⟩ := opt_union_lookup m L R (.map []) (mapsDL_static hL) (mapsDL_static hR)
    fun q x y hx hy => by
      have := hL.1 q (by simp [hx]); subst this
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hL.2.1 x hx) (hR.2.1 y hy)
      exact ⟨u, ru m hm⟩
  refine ⟨U, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using run, ⟨fun q hq => ?_, ?_, fun w => ?_⟩,
    (look "map").1, (look "map").2.1, (look "map").2.2⟩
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
        obtain ⟨u, ru, fu, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hL.2.1 x hx) (hR.2.1 y hy)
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
        obtain ⟨u, ru, fu, su⟩ := mfield_unionL obT mono sub fT fN ops hj (hL.2.1 x hx) (hR.2.1 y hy)
        simp [l₃ x y u hx hy (ru m hm), su]

/-- Unions of types holding only maps with given map fields have a map field fixed at every call depth from
`K + 2`. -/
theorem mapsD_unionPK {j : Nat} (hj : j < M) (oL oR : Option Term) (hoL : ∀ x, oL = some x → MField (F j) x)
    (hoR : ∀ y, oR = some y → MField (F j) y) :
    ∃ oU : Option Term, ∀ m, K + 2 ≤ m → ∀ {L R : List (Term × Term)} {S₁ S₂ : MW V → Prop},
      MapsDL (F j) Ty den L S₁ → MapsDL (F j) Ty den R S₂ →
      mapLookup L (.atom "map") = oL → mapLookup R (.atom "map") = oR →
      ∃ U, Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) (.map L) (.map R) = .ok (.map U) ∧
        MapsDL (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) ∧ mapLookup U (.atom "map") = oU := by
  cases oL with
  | none =>
    refine ⟨oR, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
    obtain ⟨U, run, mU, l₁, l₂, -⟩ := mapsD_union_lookPK obT mono sub fT fN ops hj hm hL hR
    refine ⟨U, run, mU, ?_⟩
    cases h : oR with
    | none => rw [l₁ (eR.trans h), eL]
    | some y => exact l₂ y (eR.trans h) eL
  | some x =>
    cases oR with
    | none =>
      refine ⟨some x, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
      obtain ⟨U, run, mU, l₁, -, -⟩ := mapsD_union_lookPK obT mono sub fT fN ops hj hm hL hR
      exact ⟨U, run, mU, by rw [l₁ eR, eL]⟩
    | some y =>
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hoL x rfl) (hoR y rfl)
      refine ⟨some u, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
      obtain ⟨U, run, mU, -, -, l₃⟩ := mapsD_union_lookPK obT mono sub fT fN ops hj hm hL hR
      exact ⟨U, run, mU, l₃ x y u eL eR (ru m hm)⟩

/-- `domains_resultL`, with a map field fixed at every call depth from `K + 1`. -/
theorem domains_resultPK {j nU T : Nat} (hM : j + nU + mapClimb (T + 1) 1 + 1 ≤ M)
    (Up Un : List Term) (fUp : ∀ b ∈ Up, MField (F j) b) (fUn : ∀ b ∈ Un, MField (F j) b)
    (lUp : Up.length ≤ nU) (lUn : Un.length ≤ nU) (Us : List Term) (hUs : Us.length + Up.length ≤ T)
    (oUp : ∀ b ∈ Up, OField (· ∈ Us) b) :
    ∃ oR : Option Term, ∀ m, K + 1 ≤ m → ∃ R, Elixir.Module.Types.Descr.«map_update_domains_result/1» (D (m + 2))
        (.tuple #[Term.list Up, Term.list Un]) = .ok (.map R) ∧ MapsDL (F (j + nU + mapClimb (T + 1) 1 + 1)) Ty den R
          (fun w => ((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨
            ∃ b ∈ Un, denMF Ty den b w = Bool.true) ∧ mapLookup R (.atom "map") = oR := by
  obtain ⟨u, ru, fu, lu, su⟩ := munion_allLL obT mono sub fT fN ops nU j Up lUp (by omega) fUp T Us hUs oUp
  obtain ⟨c, rc, fc, -, sc⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    (mergeOk_true obT) nU j Un lUn (by omega) (fun b mb => ⟨fUn b mb, OField.mono (fun _ _ => trivial) (fUn b mb)⟩)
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
  have upd : u ≠ .atom "bdd_bot" → ∃ R4, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2))
      (.map [(.atom "map", u)]) emptyMapT = .ok (.map R4)) ∧
      MapsDL (F (j + nU + mapClimb (T + 1) 1)) Ty den R4
        (fun w => (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) := fun bot => by
    obtain ⟨r, rr, hr⟩ := map_opt_diff1PK obT mono sub fT fN ops (J := j + nU) (mx := T + 1) (my := 1) (by omega)
      fu emptyLeaf_field lu (litsLe_leaf _ _ _)
    rcases hr with ⟨rfl, emp⟩ | ⟨c', rfl, fc', sc'⟩
    · exact ⟨[], fun m hm => by simpa [emptyMapT] using rr m hm,
        mapsDL_nil fun w h => by have := (semU w).mpr h; rw [emp w] at this; cases this⟩
    · refine ⟨[(.atom "map", c')], fun m hm => by simpa [emptyMapT] using rr m hm, fun q hq => ?_, fun c hc => ?_,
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
  have lUn : mapLookup [(Term.atom "map", c)] (.atom "map") = some c := by simp [mapLookup, compareExact_self]
  have noneC : c = .atom "bdd_bot" → ∀ w, ¬∃ b ∈ Un, denMF Ty den b w = Bool.true := by
    rintro rfl w ⟨b, mb, hb⟩
    have := (sc w).mpr ⟨b, mb, hb⟩; simp [denMF_bot] at this
  have rEmpty : Elixir.Module.Types.Descr.«empty_map/0» = .ok emptyMapT := rfl
  by_cases bu : u = .atom "bdd_bot" <;> by_cases bc : c = .atom "bdd_bot"
  · refine ⟨none, fun m hm => ⟨[], ?_, mapsDL_nil fun w h => h.elim (noneU bu w) (noneC bc w), rfl⟩⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bu bc
    simp [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc]
  · obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := j + nU + mapClimb (T + 1) 1) (by omega) (some c) none
      (fun x e => by cases e; exact mUn.2.1 c lUn) (by simp)
    refine ⟨oU, fun m hm => ?_⟩
    obtain ⟨U, rU, mU, lU⟩ := hU (m + 1) (by omega) mUn
      (mapsDL_nil (S := fun w => (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) (noneU bu)) lUn
      (by simp [mapLookup])
    refine ⟨U, ?_, ⟨mU.1, mU.2.1, fun w => (mU.2.2 w).trans ⟨fun h => h.symm, fun h => h.symm⟩⟩, lU⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bu
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simpa using rU
  · obtain ⟨R4, r4, m4⟩ := upd bu
    have m4 := m4.mono fun h => mono h
    refine ⟨mapLookup R4 (.atom "map"), fun m hm => ⟨R4, ?_, ⟨m4.1, m4.2.1, fun w => (m4.2.2 w).trans
      ⟨Or.inl, fun h => h.elim id fun h' => absurd h' (noneC bc w)⟩⟩, rfl⟩⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bc
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simp [rEmpty, r4 m hm]
  · obtain ⟨R4, r4, m4⟩ := upd bu
    obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := j + nU + mapClimb (T + 1) 1) (by omega) (some c)
      (mapLookup R4 (.atom "map")) (fun x e => by cases e; exact mUn.2.1 c lUn) (fun y e => m4.2.1 y e)
    refine ⟨oU, fun m hm => ?_⟩
    obtain ⟨U, rU, mU, lU⟩ := hU (m + 1) (by omega) mUn m4 lUn rfl
    refine ⟨U, ?_, ⟨mU.1, mU.2.1, fun w => (mU.2.2 w).trans ⟨fun h => h.symm, fun h => h.symm⟩⟩, lU⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simp [rEmpty, r4 m hm]
    simpa using rU

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (ob : OptBase B V den K)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include obT mono sub fT fN ops inB ob subcB

theorem widen_updatePK (h0 : 0 < M) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    {tag : Term} (g : TagV B tag) (d : String) :
    ∃ nt, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3» (D m) (forceOp v) tag (.atom d) =
        .ok (Term.list [.tuple #[.atom d, tagType tag d, nt]])) ∧ F 1 nt ∧ ∀ x, den nt x ↔ den v x := by
  obtain ⟨Fv, rF, hF, sF⟩ := update_field_forcePK (lcF obT mono sub fT fN ops (i := 0) h0) (inB hv) (old := .tuple #[tagType tag d, .atom "true"])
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
  obtain ⟨b, rb, sb⟩ := field_empty_valPK (lbF obT sub fT fN 1) ⟨nt, no, rfl, hnt⟩
  have bf : b = Bool.false := by
    cases b
    · rfl
    · obtain ⟨x, hx⟩ := vne
      exact absurd ((sF (some x)).mpr ⟨⟨x, rfl, hx⟩, none, hn⟩) (sb.mp rfl _)
  subst bf
  refine ⟨nt, fun m hm => ?_, hnt, snt⟩
  have rF := rF m hm
  have rb := rb m hm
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




theorem widen_updatesPK (h0 : 0 < M) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    {tag : Term} (g : TagV B tag) :
    ∀ Ds : List String, ∃ U : List Term, (∀ m, K ≤ m → Erlang.lists.«flatmap_1/2» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
        (Term.list (Ds.map Term.atom)) = .ok (Term.list U)) ∧ U.length = Ds.length ∧
      ∀ p ∈ Ds.zip U, DomUpd (F 1) den tag v p.1 p.2
  | [] => ⟨[], fun m _ => by simp [Erlang.lists.«flatmap_1/2», Term.list], rfl, by simp⟩
  | d :: Ds => by
    obtain ⟨nt, rnt, hnt, snt⟩ := widen_updatePK obT mono sub fT fN ops inB ob subcB h0 hv vne g d
    obtain ⟨U, rU, lU, fU⟩ := widen_updatesPK h0 hv vne g Ds
    refine ⟨.tuple #[.atom d, tagType tag d, nt] :: U, fun m hm => ?_, by simp [lU], fun p mp => ?_⟩
    rotate_left
    · rcases List.mem_cons.mp mp with rfl | mp
      · exact ⟨nt, rfl, hnt, snt⟩
      · exact fU p mp
    have rU := rU m hm
    have rnt := rnt m hm
    rw [Erlang.lists.«flatmap_1/2».eq_def]
    simp only [Term.list, List.map] at rU rnt ⊢
    simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure, rnt, rU]




theorem widen_stepPK (h1 : 1 < M) {tag0 tagL acc : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) (gA : TagV (F 2) acc) {d : String} (hd : d ∈ domainKinds) {v nt : Term} (hnt : F 1 nt)
    (snt : ∀ x, den nt x ↔ den v x) (neg : Bool) :
    (neg = Bool.true ∧ ¬SubAt den tagL tag0 d ∧ ∀ m, K ≤ m →
      (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .error (.throw (.atom "discard"))) ∨
    ((neg = Bool.true → SubAt den tagL tag0 d) ∧ ∃ A, (∀ m, K ≤ m → (D (m + 2)).pure
        (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .ok A) ∧ TagV (F 2) A ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType A kind) x ↔
        if kind = d then den (tagType tag0 d) x ∨ den v x else den (tagType acc kind) x) := by
  have pureE : ∀ m a, (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2
      #[tag0, boolAtom neg]) #[.tuple #[.atom d, tagType tagL d, nt], a] =
      Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4» (D (m + 1)) tag0 (boolAtom neg)
        (Term.tuple #[.atom d, tagType tagL d, nt]) a := fun m a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_widen_domains/3-fun-0-/2».pure]
  obtain ⟨sb, rsb, hsb⟩ := ob.sub (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d)
  have sbI : sb = Bool.true ↔ SubAt den tagL tag0 d := ⟨hsb, fun h => by
    have := subcB (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d) h (K + 1) (by omega)
    rw [rsb (K + 1) (by omega)] at this; cases sb <;> simp_all [boolAtom]⟩
  obtain ⟨c, hc, rc, sc⟩ := ((lcF obT mono sub fT fN ops (i := 1) h1).optAt []).opt_unionU (mono (inB (tagType_value ob.mopsE g0 d))) hnt
  obtain ⟨A, rA, gA', sA⟩ := replace_domain_anyPK (lbF obT sub fT fN 2) gA hd hc
  by_cases bad : neg = Bool.true ∧ sb = Bool.false
  · obtain ⟨rfl, rfl⟩ := bad
    refine Or.inl ⟨rfl, fun h => absurd (sbI.mpr h) (by simp), fun m hm => ?_⟩
    rw [pureE, widen_dom_eval g0]
    simp [Lynx.Except.andAlso, boolAtom, rsb (m + 1) (by omega), Erlang.erlang.«not/1», Lynx.Term.isMember]
  · refine Or.inr ⟨fun hn => sbI.mp (by cases sb <;> simp_all), A, fun m hm => ?_, gA', fun kind mk x => ?_⟩
    · have rc' := rc (m + 1) (by omega)
      have rA' := rA m
      have rsb' := rsb (m + 1) (by omega)
      clear rc rA rsb sbI hsb
      rw [pureE]
      rw [widen_dom_eval g0]
      cases neg <;> cases sb <;> simp_all [Lynx.Except.andAlso, boolAtom, Erlang.erlang.«not/1»,
        Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2»]
    · rw [sA kind mk x]
      by_cases k : kind = d
      · subst k; simp [sc, snt]
      · simp [k]




theorem widen_foldPK (h1 : 1 < M) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {v : Term} (neg : Bool) :
    ∀ (Ds : List String) (U : List Term) (done : List String) (acc : Term), U.length = Ds.length →
      (∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) → (∀ d ∈ Ds, d ∈ domainKinds) → TagV (F 2) acc →
      (∀ kind ∈ domainKinds, ∀ x, den (tagType acc kind) x ↔
        if kind ∈ done then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x) →
      ((neg = Bool.true ∧ ∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ ∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .error (.throw (.atom "discard"))) ∨
      ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ ∃ r, (∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .ok r) ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ done ++ Ds then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x)
  | [], U, done, acc, lU, _, _, gA, sA => by
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero (by simpa using lU)
    exact Or.inr ⟨by simp, acc, fun m _ => by simp [Erlang.lists.«foldl_1/3»], gA, by simpa using sA⟩
  | d :: Ds, [], _, _, lU, _, _, _, _ => by simp at lU
  | d :: Ds, u :: U, done, acc, lU, fU, hD, gA, sA => by
    obtain ⟨nt, eu, hnt, snt⟩ := fU (d, u) (by simp)
    simp only at eu
    subst eu
    have hd := hD d (by simp)
    have fU' : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2 := fun p mp => fU p (by simp [mp])
    have hD' : ∀ d ∈ Ds, d ∈ domainKinds := fun d' md => hD d' (by simp [md])
    rcases widen_stepPK obT mono sub fT fN ops inB ob subcB h1 g0 gL gA hd hnt snt neg with ⟨hn, hs, run⟩ | ⟨hs, A, run, gA', sA'⟩
    · refine Or.inl ⟨⟨hn, d, by simp, hs⟩, fun m hm => ?_⟩
      have run := run m hm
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
      rcases widen_foldPK h1 g0 gL neg Ds U (done ++ [d]) A (by simpa using lU) fU' hD' gA' sA'' with
        ⟨⟨hn, d', md', hs'⟩, rr⟩ | ⟨hs', r, rr, gr, sr⟩
      · refine Or.inl ⟨⟨hn, d', by simp [md'], hs'⟩, fun m hm => ?_⟩
        have run := run m hm
        have rr := rr m hm
        rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only at run rr ⊢
        simp [run, rr]
      · refine Or.inr ⟨fun hn d' md' => ?_, r, fun m hm => ?_, gr, fun kind mk x => by simpa using sr kind mk x⟩
        · rcases List.mem_cons.mp md' with rfl | md'
          · exact hs hn
          · exact hs' hn d' md'
        · have run := run m hm
          have rr := rr m hm
          rw [Erlang.lists.«foldl_1/3».eq_def]
          simp only at run rr ⊢
          simp [run, rr]




theorem widen_tagPK (h1 : 1 < M) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {v : Term} (neg : Bool) (Ds : List String) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∃ r, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_widen_domains/3» (D (m + 2)) tag0 (Term.list U) (boolAtom neg) = .ok r) ∧
      ((neg = Bool.true ∧ (∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ r = .atom "discard") ∨
       ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ Ds then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x)) := by
  -- `lists:foldl/3` from `lists:foldl_1/3`.
  have toFoldl : ∀ m res, Erlang.lists.«foldl_1/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res → Erlang.lists.«foldl/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res := fun m res run => by
    cases U with
    | nil =>
      have e : res = .ok tag0 := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run.symm
      subst e
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
    | cons x xs =>
      rw [Erlang.lists.«foldl_1/3».eq_def] at run
      simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run
  rcases widen_foldPK obT mono sub fT fN ops inB ob subcB h1 g0 gL neg Ds U [] tag0 lU fU hD
    (TagV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) g0) (fun kind _ x => by simp) with
    ⟨⟨hn, hs⟩, rr⟩ | ⟨hs, r, rr, gr, sr⟩
  · refine ⟨.atom "discard", fun m hm => ?_, Or.inl ⟨hn, hs, rfl⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl m _ (rr m hm)]
    simp [Lynx.Except.tryWith, Lynx.Exception.classTerm, Lynx.Exception.reason]
  · refine ⟨r, fun m hm => ?_, Or.inr ⟨hs, gr, fun kind mk x => by simpa using sr kind mk x⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl m _ (rr m hm)]
    simp




/-- The fold of `map_update_widen/3` over the negations of a line: kept negations, widened, are removed; the literals
of the output are those of the input and one per negation. -/
theorem widen_negsPK (h1 : 1 < M) {tagL : Term} (gL : TagV B tagL) {v : Term}
    (Ds : List String) (hA : "atom" ∉ Ds) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∀ (negs : List Term), (∀ N ∈ negs, MapLitV B N) → ∀ (out : Term), MField (F 2) out → ∀ (Us : List Term),
      OField (· ∈ Us) out →
      ∃ out', (∀ n, K ≤ n → Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2 #[Term.list U]) out (Term.list negs) =
          .ok out') ∧ MField (F 2) out' ∧ (∃ Us' : List Term, Us'.length ≤ Us.length + negs.length ∧ OField (· ∈ Us') out') ∧
        ∀ w, denMF Ty den out' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
          ∀ N ∈ negs, KeptNeg den tagL Ds N → ¬NWide den Ds v N w := by
  intro negs lits out fo Us oo
  obtain ⟨r, ⟨o', eo, fo', ⟨Us', lUs', oUs'⟩, so'⟩, run⟩ := foldl_rel_atU (K := K + 3) "Elixir.Module.Types.Descr"
    "-map_update_widen/3-fun-1-" #[Term.list U]
    (fun pre a => ∃ o', a = o' ∧ MField (F 2) o' ∧
      (∃ Us' : List Term, Us'.length ≤ Us.length + pre.length ∧ OField (· ∈ Us') o') ∧
      ∀ w, denMF Ty den o' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
      ∀ N ∈ pre, KeptNeg den tagL Ds N → ¬NWide den Ds v N w) negs
    (fun pre N acc mN ⟨o', ea, fo', ⟨Us₁, lUs₁, oUs₁⟩, so'⟩ => by
      subst ea
      obtain ⟨k, nt, nl, rfl, gn, snl⟩ := lits _ mN
      obtain ⟨r, rr, hr⟩ := widen_tagPK obT mono sub fT fN ops inB ob subcB h1 gn gL Bool.true Ds U lU fU hD
      have rr : ∀ n, K ≤ n → Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 2)) nt (Term.list U) (.atom "true") = .ok r := rr
      have pureE : ∀ n, (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2
          #[Term.list U]) #[.tuple #[.integer k, nt, fieldsTerm nl], acc] =
          Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3» (D (n + 2)) (Term.list U)
            (.tuple #[.integer k, nt, fieldsTerm nl]) acc := fun n => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-1-/2».pure]
      rcases hr with ⟨-, ⟨d, md, hs⟩, rfl⟩ | ⟨hs, gr, sr⟩
      · -- Discarded: unchanged.
        refine ⟨acc, ⟨acc, rfl, fo', ⟨Us₁, by simp; omega, oUs₁⟩, fun w => ?_⟩, fun m hm => ?_⟩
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
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr n (by omega)]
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
        refine ⟨d', ⟨d', rfl, fd, ⟨nb :: Us₁, by simp; omega, od⟩, fun w => ?_⟩, fun m hm => ?_⟩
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
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
          rw [pureE]
          have ne : r ≠ .atom "discard" := by
            rcases gr with rfl | rfl | ⟨dl, rfl, -⟩
            · simp
            · simp
            · exact fieldsTerm_ne_atom dl "discard"
          simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr n (by omega), Lynx.Except.ok_bind]
          simp [rnb, rd])
    out ⟨out, rfl, fo, ⟨Us, by simp, oo⟩, fun w => by simp⟩
  subst eo
  exact ⟨r, fun n hn => run (n + 3) (by omega), fo', ⟨Us', lUs', oUs'⟩, so'⟩



theorem widen_linePK (h1 : 1 < M) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) {L : Term}
    (hL : MLine B L) (Up Un : List Term) :
    ∃ out, MField (F 2) out ∧ (∃ Us : List Term, Us.length ≤ lineCost L ∧ OField (· ∈ Us) out) ∧
      (∀ w, denMF Ty den out w = Bool.true ↔ WLine den L Ds v w) ∧
      (((∀ n, K ≤ n → (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), forceOp v]) #[L, .tuple #[Term.list Up, Term.list Un]] =
          .ok (.tuple #[Term.list Up, Term.list (out :: Un)])) ∧
          ∃ tag l negs, L = .tuple #[tag, fieldsTerm l, Term.list negs] ∧ HasReq l) ∨
      (∀ n, K ≤ n → (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), forceOp v]) #[L, .tuple #[Term.list Up, Term.list Un]] =
          .ok (.tuple #[Term.list (out :: Up), Term.list Un]))) := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨U, rU, lU, fU⟩ := widen_updatesPK obT mono sub fT fN ops inB ob subcB (by omega) hv vne g Ds
  obtain ⟨T, rT, hT⟩ := widen_tagPK obT mono sub fT fN ops inB ob subcB h1 g g Bool.false Ds U lU fU hD
  rcases hT with ⟨h, -⟩ | ⟨-, gT, sT⟩
  · cases h
  have rT : ∀ n, K ≤ n → Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 4)) tag (Term.list U) (.atom "false") = .ok T :=
    fun n hn => rT (n + 2) (by omega)
  obtain ⟨b0, rb0, fb0, ⟨k0, eb0⟩, sb0⟩ := map_new_leafW obT (E := F 2) (fun h => sub h) gT
    (FieldsV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) sl)
  obtain ⟨out, rout, fout, ⟨Us, lUs, oUs⟩, sout⟩ := widen_negsPK obT mono sub fT fN ops inB ob subcB h1 g Ds hA U lU fU hD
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
  have neU : Erlang.erlang.«==/2» (Term.list U) .nil = .ok (.atom "false") := by
    cases U with
    | nil =>
      cases Ds with
      | nil => exact absurd rfl neD
      | cons _ _ => simp at lU
    | cons u U' => simp [Term.list, eqq_val, boolAtom]
  have pureE : ∀ n a, (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
      #[Term.list (Ds.map Term.atom), forceOp v]) #[.tuple #[tag, fieldsTerm l, Term.list negs], a] =
      Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4» (D (n + 4)) (Term.list (Ds.map Term.atom)) (forceOp v)
        (.tuple #[tag, fieldsTerm l, Term.list negs]) a := fun n a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-3-/2».pure]
  have flat : ∀ n, K ≤ n → Erlang.lists.«flatmap/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
      (Term.list (Ds.map Term.atom)) = .ok (Term.list U) := fun n hn => by
    simpa [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2»] using rU (n + 3) (by omega)
  have runAt : ∀ n, K ≤ n → ∀ res, Elixir.Module.Types.Descr.«map_update_domains_add/3» (D (n + 4)) out (fieldsTerm l)
      (.tuple #[Term.list Up, Term.list Un]) = .ok res →
      (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
        #[Term.list (Ds.map Term.atom), forceOp v]) #[.tuple #[tag, fieldsTerm l, Term.list negs],
          .tuple #[Term.list Up, Term.list Un]] = .ok res := by
    intro n hn res ra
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
    rw [pureE]
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat n hn, neU, rT n hn, rb0, rout (n + 1) (by omega),
      rWP, rbp, Lynx.Term.isMember, ra, boolAtom]
  have cost : Us.length ≤ lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) :=
    Nat.le_trans lUs (by rw [lineCost_eq]; have : [b0].length = 1 := rfl; have := Nat.zero_le (2 ^ negs.length); omega)
  by_cases hr : HasReq l
  · refine ⟨out, fout, ⟨Us, cost, oUs⟩, semOut, Or.inl ⟨fun n hn => runAt n hn _ ?_, tag, l, negs, rfl, hr⟩⟩
    rcases domains_add (n + 3) out sl Up Un with ⟨ra, -⟩ | ⟨-, hr'⟩
    · exact ra
    · exact absurd hr hr'
  · refine ⟨out, fout, ⟨Us, cost, oUs⟩, semOut, Or.inr fun n hn => runAt n hn _ ?_⟩
    rcases domains_add (n + 3) out sl Up Un with ⟨-, hr'⟩ | ⟨ra, -⟩
    · exact absurd hr' hr
    · exact ra

/-- `map_update_widen/3` putting a non-empty static value at several kinds other than atoms, at level `wlev lines`. -/
theorem widen_runPK {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (hM : wlev lines ≤ M) :
    ∃ oR : Option Term, ∀ n, K ≤ n → ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines)
        (Term.list (Ds.map Term.atom)) (forceOp v) = .ok (.map R) ∧
      MapsDL (F (wlev lines)) Ty den R (fun w => (∃ L ∈ lines, WLine den L Ds v w) ∧ w ≠ wNone) ∧
      mapLookup R (.atom "map") = oR := by
  have hM' : 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1 ≤ M := hM
  obtain ⟨r, ⟨Up, Un, rfl, fUp, fUn, lUpn, ⟨Us, lUs, oUs⟩, sU, nU⟩, run⟩ := foldl_rel_atU (K := K + 5)
    "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" #[Term.list (Ds.map Term.atom), forceOp v]
    (fun pre a => ∃ Up Un, a = .tuple #[Term.list Up, Term.list Un] ∧ (∀ b ∈ Up, MField (F 2) b) ∧
      (∀ b ∈ Un, MField (F 2) b) ∧ Up.length + Un.length = pre.length ∧
      (∃ Us : List Term, Us.length ≤ fcost pre ∧ ∀ b ∈ Up, OField (· ∈ Us) b) ∧
      (∀ w, ((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∨ ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔
        ∃ L ∈ pre, WLine den L Ds v w) ∧
      ∀ b ∈ Un, ∀ w, denMF Ty den b w = Bool.true → w ≠ wNone) lines
    (fun pre L a mL ⟨Up, Un, ea, fUp, fUn, lUpn, ⟨Us, lUs, oUs⟩, sU, nU⟩ => by
      subst ea
      obtain ⟨out, fout, ⟨UsL, lUsL, oUsL⟩, sout, h⟩ := widen_linePK obT mono sub fT fN ops inB ob subcB
        (by unfold wlev at hM; omega) hv vne Ds hA hD neD (hl L mL) Up Un
      have fc : fcost (pre ++ [L]) = fcost pre + lineCost L := by simp [fcost]
      rcases h with ⟨run, tag, l, negs, rfl, hr⟩ | run
      · obtain ⟨tag', l', negs', e, -, sl, -⟩ := hl _ mL
        obtain ⟨-, e₂, -⟩ := tuple3_inj e
        obtain rfl := fieldsTerm_inj e₂
        refine ⟨_, ⟨Up, out :: Un, rfl, fUp, fun b mb => ?_, by simp; omega, ⟨Us, by omega, oUs⟩, fun w => ?_,
          fun b mb w hb => ?_⟩, fun m hm => ?_⟩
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
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
          exact run k (by omega)
      · refine ⟨_, ⟨out :: Up, Un, rfl, fun b mb => ?_, fUn, by simp; omega,
          ⟨Us ++ UsL, by simp; omega, fun b mb => ?_⟩, fun w => ?_, nU⟩, fun m hm => ?_⟩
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
              exact Or.inl ⟨out, List.mem_cons_self, (sout w).mpr hL⟩
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
          exact run k (by omega))
    (.tuple #[.nil, .nil]) ⟨[], [], rfl, by simp, by simp, rfl, ⟨[], by simp, by simp⟩, fun w => by simp, by simp⟩
  obtain ⟨oR, hR⟩ := domains_resultPK obT mono sub fT fN ops (j := 2) (nU := lines.length)
    (T := fcost lines + lines.length) hM' Up Un fUp fUn (by omega) (by omega) Us (by omega) oUs
  refine ⟨oR, fun n hn => ?_⟩
  obtain ⟨R, rR, mR, lR⟩ := hR (n + 3) (by omega)
  refine ⟨R, ?_, ⟨mR.1, mR.2.1, fun w => (mR.2.2 w).trans ?_⟩, lR⟩
  · simp [Elixir.Module.Types.Descr.«map_update_widen/3», run (n + 5) (by omega)]
    simpa [Term.list] using rR
  · constructor
    · rintro (⟨h, hn'⟩ | ⟨b, mb, hb⟩)
      · exact ⟨(sU w).mp (Or.inl h), hn'⟩
      · exact ⟨(sU w).mp (Or.inr ⟨b, mb, hb⟩), nU b mb w hb⟩
    · rintro ⟨h, hn'⟩
      rcases (sU w).mpr h with h' | h'
      · exact Or.inl ⟨h', hn'⟩
      · exact Or.inr h'



/-- `map_update_widen/3` with an empty value updates no line. -/
theorem widen_run_emptyPK {v : Term} (hv : B v)
    (nv : ¬∃ x, den v x) (Ds : List String) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L)
    (hM : wlev lines ≤ M) :
    ∃ oR : Option Term, ∀ n, K ≤ n → ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines)
        (Term.list (Ds.map Term.atom)) (forceOp v) = .ok (.map R) ∧ MapsDL (F (wlev lines)) Ty den R (fun _ => False) ∧
      mapLookup R (.atom "map") = oR := by
  have hM' : 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1 ≤ M := hM
  have flat : ∀ n, K ≤ n → ∀ tag, TagV B tag → Erlang.lists.«flatmap/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
      (Term.list (Ds.map Term.atom)) = .ok .nil := fun n hn tag g => by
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
          widen_update_emptyL obT mono sub fT fN ops inB ob subcB (by omega) (m := n + 3) (by omega) hv nv g d, ih]
    simpa [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2»] using this Ds
  obtain ⟨r, rfl, run⟩ := foldl_rel_atU (K := K + 5) "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-"
    #[Term.list (Ds.map Term.atom), forceOp v] (fun _ a => a = .tuple #[.nil, .nil]) lines
    (fun pre L a mL ha => by
      subst ha
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl L mL
      refine ⟨_, rfl, fun m hm => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 5 := ⟨m - 5, by omega⟩
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-3-/2».pure]
      simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat n (by omega) tag g, Erlang.erlang.«==/2»])
    _ rfl
  obtain ⟨oR, hR⟩ := domains_resultPK obT mono sub fT fN ops (j := 2) (nU := lines.length)
    (T := fcost lines + lines.length) hM' [] [] (by simp) (by simp) (by simp) (by simp) []
    (by simp) (by simp)
  refine ⟨oR, fun n hn => ?_⟩
  obtain ⟨R, rR, mR, lR⟩ := hR (n + 3) (by omega)
  refine ⟨R, ?_, ⟨mR.1, mR.2.1, fun w => (mR.2.2 w).trans (by simp)⟩, lR⟩
  simp [Elixir.Module.Types.Descr.«map_update_widen/3», run (n + 5) (by omega)]
  simpa [Term.list] using rR



end

end Elixir.STTDescrProofsTest.Nest
