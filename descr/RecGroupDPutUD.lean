module

public import Erlang.program
public import RecGroupDPutUP

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static_dnf/6` forcing a static value at a split of static keys over the leveled classes of a group
(`RecGroupDPutD`), with results fixed at every call depth from a bound on. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include ob mz obT mono sub fT fN ops inB

/-- `map_update_box/6` putting a non-empty static value at the named keys of a type and every domain. -/
theorem box_runAllPK (lines : List Term) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (ks AK Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hA : "atom" ∈ Ds) (hL : Ds.length = 12) (hM : boxLvl lines + 1 + mapClimb 3 1 + 1 ≤ M) :
    ∃ (NK : List String) (oR : Option Term), (∀ n, K + 4 ≤ n → ∃ R, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4))
        bdd (Term.list lines) (Term.list (ks.map Term.atom)) (Term.list (Ds.map Term.atom)) (forceOp v)
        (Term.list (AK.map Term.atom)) = .ok (.map R) ∧
      MapsDL (F (boxLvl lines + 1 + mapClimb 3 1 + 1)) Ty den R (fun w => BoxSynD den lines ks NK Ds v w ∧ w ≠ wNone) ∧
      mapLookup R (.atom "map") = oR) ∧ (∀ s ∈ AK, s ∈ NK) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧ (∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s) := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  obtain ⟨NK, ndNK, saNK, akNK, lnNK, orNK, rXN⟩ := box_namedPK (E := B) lines hl' AK
  obtain ⟨P, Q, rPQ, hP, fP, uQ, cQ, nQ, kQ⟩ := box_fieldsPK ob mz obT mono sub fT fN ops inB lines hl hv ks NK ndNK
    (by unfold boxLvl at hM; omega)
  obtain ⟨Q', rQ', subQ', supQ', -⟩ := box_filterPK (lbF obT sub fT fN (fcost lines + 1)) Q uQ
  obtain ⟨T, U, rTU, lowT, semT, duU, neU⟩ := box_domainsPK obT mono sub fT fN ops inB lines hl' hv Ds hD
    (by unfold boxLvl at hM; omega)
  have sP : FieldsV (F (fcost lines + 1)) P := by
    refine ⟨fun e me => ?_, ?_⟩
    · obtain ⟨s, e₁, fe, -⟩ := fP e me; exact ⟨⟨s, e₁⟩, fe⟩
    · have := saNK; rw [← hP] at this; exact List.pairwise_map.mp this
  -- The field of a named key over the lines.
  have lookP : ∀ s ∈ NK, ∃ f, mapLookup P (.atom s) = some f ∧ FieldValue (F (fcost lines + 1)) f ∧
      ∀ o, FieldSem den f o ↔ ∃ L ∈ lines, LongM den L s o := fun s ms => by
    have : Term.atom s ∈ P.map Prod.fst := by rw [hP]; exact List.mem_map_of_mem ms
    obtain ⟨e, me, e₁⟩ := List.mem_map.mp this
    obtain ⟨s', e₁', fe, se⟩ := fP e me
    rw [e₁] at e₁'; cases e₁'
    exact ⟨e.2, lookup_of_mem sP me e₁, fe, se⟩
  obtain ⟨P2, rP2, sP2, keysP2, lookP2⟩ := box_storePK (lcF obT mono sub fT fN ops (i := fcost lines + 1) (by unfold boxLvl at hM; omega))
    sP Q' (fun q mq => by
      obtain ⟨s, -, old, new, rfl, hold, sold, hnew, -⟩ := uQ q (subQ'.subset mq)
      have ms : s ∈ NK := by
        have := kQ _ (subQ'.subset mq); simp only [updKey] at this; simpa using this
      obtain ⟨f, lf, -, sf⟩ := lookP s ms
      exact ⟨s, old, new, rfl, hold, hnew, f, lf, fun o => (sold o).trans (sf o).symm⟩)
    ((subQ'.map updKey).nodup nQ)
  -- The tag, open when every kind holds `term()`.
  have gT := lowTag_tagV lowT
  classical
  let T2 := if Term.compare (Term.fuel T allTerm) T allTerm = .eq then Term.atom "open" else T
  have gT2 : TagV (F (boxLvl lines)) T2 := by
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte]; exact Or.inl rfl
    · simp only [T2, e, ↓reduceIte]; exact TagV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) gT
  have semT2 : ∀ kind ∈ domainKinds, ∀ x, den (tagType T2 kind) x ↔ BoxTagD den lines v Ds kind x := by
    intro kind mk x
    rw [← semT kind mk x]
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte, tagType]
      exact ⟨fun _ => allTerm_fullB (lbF obT sub fT fN (lines.length + 2)) gT e kind mk x, fun _ => obT.den_term x⟩
    · simp only [T2, e, ↓reduceIte]
  obtain ⟨bo, rbo, fbo, -, sbo⟩ := map_new_leafB (lbF obT sub fT fN (boxLvl lines)) gT2
    (FieldsV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) sP2)
  have obo : OField (· ∈ [bo]) bo := by
    obtain ⟨kb, ebo⟩ := map_new_shape gT2 rbo
    rw [ebo]; exact Or.inr (Bdd.leaf_iff.mpr (List.mem_singleton_self _))
  -- The box joins the updated maps, without the empty map unless some key is required.
  obtain ⟨Up, Un, ra, fUp, fUn, lUp, lUn, oUp, sU⟩ : ∃ Up Un, (∀ n, Elixir.Module.Types.Descr.«map_update_domains_add/3»
      (D (n + 4)) bo (fieldsTerm P2) (.tuple #[.nil, .nil]) = .ok (.tuple #[Term.list Up, Term.list Un])) ∧
      (∀ b ∈ Up, MField (F (boxLvl lines)) b) ∧ (∀ b ∈ Un, MField (F (boxLvl lines)) b) ∧ Up.length ≤ 1 ∧ Un.length ≤ 1 ∧
      (∀ b ∈ Up, OField (· ∈ [bo]) b) ∧
      ∀ w, (((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨ ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔
        denMF Ty den bo w = Bool.true ∧ w ≠ wNone := by
    by_cases hreq : HasReq P2
    · refine ⟨[], [bo], fun n => ?_, by simp, by simpa using fbo, by simp, by simp, by simp, fun w => ?_⟩
      · rcases domains_add (n + 3) bo sP2 [] [] with ⟨ra, -⟩ | ⟨-, h⟩
        · simpa [Term.list] using ra
        · exact absurd hreq h
      simp only [List.not_mem_nil, false_and, exists_false, false_or, List.mem_singleton, exists_eq_left]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      have := (sbo w).mp h
      exact msem_req_ne_none sP2 hreq this
    · refine ⟨[bo], [], fun n => ?_, by simpa using fbo, by simp, by simp, by simp,
        fun b mb => by simp at mb; subst mb; exact obo, fun w => ?_⟩
      · rcases domains_add (n + 3) bo sP2 [] [] with ⟨-, h⟩ | ⟨ra, -⟩
        · exact absurd h hreq
        · simpa [Term.list] using ra
      simp
  obtain ⟨oR, hRU⟩ := domains_resultPK obT mono sub fT fN ops (j := boxLvl lines) (nU := 1) (T := 2) hM
    Up Un fUp fUn lUp lUn [bo] (by simp; omega) oUp
  -- The output holds the maps of the box.
  have noneP : ∀ s, s ∉ NK → mapLookup P (.atom s) = none := fun s ns => by
    cases h : mapLookup P (.atom s) with
    | none => rfl
    | some f =>
      obtain ⟨e, me, e₁, -⟩ := lookup_some_mem h
      have : Term.atom s ∈ NK.map Term.atom := by rw [← hP]; exact List.mem_map.mpr ⟨e, me, e₁⟩
      exact absurd (by simpa using this) ns
  -- Each key and line has a value or absence.
  have someOld : ∀ s, ∃ o, ∃ L ∈ lines, LongM den L s o := fun s => by
    obtain ⟨L, mL⟩ := List.exists_mem_of_ne_nil lines hne
    obtain ⟨w, hw⟩ := (hl L mL).2
    exact ⟨_, L, mL, w, hw, rfl⟩
  have semNew : ∀ s ∈ NK, ∀ o, (∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) ↔
      s ∈ ks ∧ ∃ x, o = some x ∧ den v x := fun s ms o => by
    constructor
    · rintro ⟨q, mq, old, new, rfl, hq⟩
      obtain ⟨s', ks', old', new', e', -, sold', -, snew'⟩ := uQ _ (subQ'.subset mq)
      obtain ⟨e₁, rfl, rfl⟩ := tuple3_inj e'
      cases Term.atom.inj e₁
      exact ⟨ks', ((snew' o).mp hq).1⟩
    · rintro ⟨sk, x, rfl, hx⟩
      obtain ⟨q, mq, old, new, rfl, hold, sold, hnew, snew⟩ := cQ s ms sk
      obtain ⟨o', L, mL, hL⟩ := someOld s
      have hn : FieldSem den new (some x) := (snew _).mpr ⟨⟨x, rfl, hx⟩, o', (sold o').mpr ⟨L, mL, hL⟩⟩
      exact ⟨_, supQ' _ mq ⟨_, hn⟩, old, new, rfl, hn⟩
  have semBo : ∀ w, MSem den T2 P2 w ↔ BoxSynD den lines ks NK Ds v w := fun w => by
    rw [msem_keys]
    constructor
    · intro h
      refine ⟨fun s ms => ?_, fun s ns => ?_, fun k i => ?_⟩
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        obtain ⟨f, lf, -, sf⟩ := lookP s ms
        cases l2 : mapLookup P2 (.atom s) with
        | none => exact absurd ((keysP2 s).mp l2) (by simp [lf])
        | some f2 =>
          rw [l2] at this
          rcases (lookP2 s _).mp ⟨f2, l2, this⟩ with ⟨f', lf', h'⟩ | h'
          · rw [lf] at lf'; cases lf'; exact Or.inl ((sf _).mp h')
          · exact Or.inr ((semNew s ms _).mp h')
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        rw [(keysP2 s).mpr (noneP s ns)] at this
        rcases (tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2 _ _).mp this with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 "atom" (by simp [domainKinds]) x).mp hx⟩
      · have := h (.dom k i)
        simp only [KeyAllow] at this
        rcases (tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2 _ _).mp this with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 _ (domKind_mem k) x).mp hx⟩
    · rintro ⟨hn, hu, hd⟩ q
      cases q with
      | atom s =>
        simp only [KeyAllow, FSem]
        by_cases ms : s ∈ NK
        · obtain ⟨f, lf, -, sf⟩ := lookP s ms
          have hf : (∃ f', mapLookup P (.atom s) = some f' ∧ FieldSem den f' (w (.atom s))) ∨
              ∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new (w (.atom s)) := by
            rcases hn s ms with h' | h'
            · exact Or.inl ⟨f, lf, (sf _).mpr h'⟩
            · exact Or.inr ((semNew s ms _).mpr h')
          obtain ⟨f2, l2, h2⟩ := (lookP2 s _).mpr hf
          rw [l2]; exact h2
        · rw [(keysP2 s).mpr (noneP s ms)]
          simp only
          rw [tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2]
          rcases hu s ms with h' | ⟨x, h', hx⟩
          · exact Or.inl h'
          · exact Or.inr ⟨x, h', (semT2 "atom" (by simp [domainKinds]) x).mpr hx⟩
      | dom k i =>
        simp only [KeyAllow]
        rw [tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2]
        rcases hd k i with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 _ (domKind_mem k) x).mpr hx⟩
  refine ⟨NK, oR, fun n hn => ?_, akNK, lnNK, orNK⟩
  obtain ⟨R, rR, mR, lR⟩ := hRU (n + 2) (by omega)
  refine ⟨R, ?_, ⟨mR.1, mR.2.1, fun w => (mR.2.2 w).trans ((sU w).trans (by rw [sbo, semBo]))⟩, lR⟩
  · obtain ⟨X, rX, rNK⟩ := rXN (n + 1)
    have rPQ := rPQ n hn
    have rQ' := rQ' (n + 3) (by omega)
    have rTU := rTU (n + 3) (by omega)
    have rP2 := rP2 (n + 3) (by omega)
    have ra := ra n
    unfold Elixir.Module.Types.Descr.«map_update_box/6»
    have rTU' := rTU
    simp only [domainKinds, List.map] at rTU'
    have hU : U ≠ [] := neU.mpr ⟨List.ne_nil_of_mem hA, vne⟩
    have eqU : Erlang.erlang.«==/2» (Term.list U) .nil = .ok (.atom "false") := by
      cases U with
      | nil => exact absurd rfl hU
      | cons u us => simp [Term.list, eqq_val, boolAtom]
    -- The pairs of old and new types of the updates, and whether some new type holds a value.
    have rKP := keyPair_eval (n + 4) Q' fun q mq => by
      obtain ⟨s, -, old, new, rfl, ⟨t, o, rfl, -⟩, -, ⟨t', o', rfl, -⟩, -⟩ := uQ q (subQ'.subset mq)
      exact ⟨_, _, _, _, _, rfl⟩
    have rDP := domPair_eval (n + 4) U fun u mu => by
      obtain ⟨d, o, nt, rfl, -⟩ := duU u mu; exact ⟨d, o, nt, rfl⟩
    have rAp := append_list (Q'.map keyPair) (U.map domPair)
    obtain ⟨bp, rbp, sbp⟩ := present_anyB (lbF obT sub fT fN (boxLvl lines)) (m := n + 3) (by omega)
      (.tuple #[.atom "constant", .tuple #[v, .atom "false"]]) "force" (Or.inl rfl)
      (Term.list lines) (Q'.map keyPair ++ U.map domPair) fun p mp => by
        rcases List.mem_append.mp mp with mp | mp
        · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
          obtain ⟨s, -, old, new, rfl, ⟨t, o, rfl, -⟩, -, ⟨t', o', rfl, ht'⟩, -⟩ := uQ q (subQ'.subset mq)
          exact ⟨t, t', by simp [keyPair], lvl_le mono (by unfold boxLvl; omega) ht'⟩
        · obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
          obtain ⟨d, o, nt, rfl, hnt, -⟩ := duU u mu
          exact ⟨o, nt, by simp [domPair], lvl_le mono (by unfold boxLvl; omega) hnt⟩
    have bpT : bp = Bool.true := by
      obtain ⟨u, us, rfl⟩ : ∃ u us, U = u :: us := by cases U with | nil => exact absurd rfl hU | cons u us => exact ⟨u, us, rfl⟩
      obtain ⟨d, o, nt, rfl, -, x, hx⟩ := duU _ List.mem_cons_self
      exact sbp.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, o, nt, by simp [domPair], x, hx⟩
    subst bpT
    have neL : Term.list (Q'.map keyPair ++ U.map domPair) ≠ .nil := by
      cases U with
      | nil => exact absurd rfl hU
      | cons u us => cases Q' <;> simp [Term.list]
    have rAll : Erlang.lists.«map/2» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-anonymous-0-" 1 #[])
        (Term.list (domainKinds.map Term.atom)) = .ok allTerm := by
      have := all_term_run _ (Or.inl rfl) (n + 3)
      rwa [usort_sorted _ kinds_sa, Lynx.Except.ok_bind] at this
    have uK := usort_sorted _ kinds_sa
    simp only [domainKinds, List.map] at rAll uK
    have rT2 : Erlang.erlang.«==/2» T allTerm = .ok (boolAtom (Term.compare (Term.fuel T allTerm) T allTerm == .eq)) :=
      eqq_val T allTerm
    simp [rX, rNK, rPQ, rQ', rTU', rKP, rDP, rAp, Lynx.Except.andAlso, Erlang.erlang.«element/2», rP2, uK, rAll,
      Erlang.erlang.«==/2»]
    have eQ := eqq_val (Term.list Q') .nil
    have lenD : Erlang.erlang.«length/1» (Term.list (Ds.map Term.atom)) = .ok (.integer (Ds.length : Int)) := by
      simpa using length_list (Ds.map Term.atom)
    have hL' : ((Ds.length : Int) = 12) := by omega
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
      simp only [T2, e, ↓reduceIte] at rbo <;>
      simp [e, boolAtom, rbo, Erlang.erlang.«/=/2», rbp, Erlang.erlang.«=:=/2», neL]
    all_goals by_cases q : Term.list Q' = .nil <;> simp [lenD, hL', ra, rR]



omit ob mz obT mono fT fN ops inB in
/-- The result type of a put whose maps a family of map types gives through a map field fixed at every call depth:
`none()` or the single map field, the same for every member of the family. -/
theorem finYPK {j : Nat} {S : MW V → Prop} (oc : Option Term)
    (h₀ : ∃ R, MapsDL (F j) Ty den R S ∧ mapLookup R (.atom "map") = oc) :
    ∃ Y : Term, ((Y = .map [] ∧ ∀ w, ¬S w) ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧
        ∀ w, denMF Ty den r w = Bool.true ↔ S w) ∧
      ∀ R, MapsDL (F j) Ty den R S → mapLookup R (.atom "map") = oc →
        ((R = [] ∧ Y = .map []) ∨ ∃ c, R ≠ [] ∧ mapLookup R (.atom "map") = some c ∧
          ((c = .atom "bdd_bot" ∧ Y = .map []) ∨ (c ≠ .atom "bdd_bot" ∧ Y = .map [(.atom "map", c)]))) := by
  have fty : ∀ {j : Nat} {c : Term}, MField (F j) c → MField Ty c := fun h =>
    OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) h
  obtain ⟨R₀, m₀, l₀⟩ := h₀
  rcases mapsD_casesL m₀ with ⟨rfl, emp⟩ | ⟨c, ne, lc, fc, sc⟩
  · refine ⟨.map [], Or.inl ⟨rfl, emp⟩, fun R mR lR => Or.inl ⟨mapsDL_nonePK mR (by rw [lR, ← l₀]; rfl), rfl⟩⟩
  · have tail : ∀ Y : Term, (c = .atom "bdd_bot" → Y = .map []) → (c ≠ .atom "bdd_bot" → Y = .map [(.atom "map", c)]) →
        ∀ R, MapsDL (F j) Ty den R S → mapLookup R (.atom "map") = oc →
        ((R = [] ∧ Y = .map []) ∨ ∃ c, R ≠ [] ∧ mapLookup R (.atom "map") = some c ∧
          ((c = .atom "bdd_bot" ∧ Y = .map []) ∨ (c ≠ .atom "bdd_bot" ∧ Y = .map [(.atom "map", c)]))) := by
      intro Y h1 h2 R mR lR
      rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', ne', lc', -, -⟩
      · rw [← l₀, lc] at lR; simp [mapLookup] at lR
      · have e : c' = c := by rw [lR, ← l₀, lc] at lc'; exact (Option.some.inj lc').symm
        subst e
        refine Or.inr ⟨c', ne', lc', ?_⟩
        by_cases bot : c' = .atom "bdd_bot"
        · exact Or.inl ⟨bot, h1 bot⟩
        · exact Or.inr ⟨bot, h2 bot⟩
    by_cases bot : c = .atom "bdd_bot"
    · subst bot
      refine ⟨.map [], Or.inl ⟨rfl, fun w h => ?_⟩, tail _ (fun _ => rfl) (fun h => absurd rfl h)⟩
      have := (sc w).mpr h; simp [denMF_bot] at this
    · exact ⟨.map [(.atom "map", c)], Or.inr ⟨c, rfl, fty fc, sc⟩, tail _ (fun h => absurd h bot) (fun _ => rfl)⟩

variable (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include subcB cv

/-- `neg_static_dnfL`, the same at every call depth from a bound on. -/
theorem neg_static_dnfPK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (N : List (Term × Term))
    (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hat : .atom "atom" ∈ ds) (hM : negLvl lines ≤ M) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT [] (.map N) ds) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      ((Y = .map [] ∧ ∀ w, ¬NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) := by
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  have hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ setStrs N := fun s => by
    have := mR' (.atom s); simp at this; exact this
  obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort ds hds
  have appNil : ∀ a : List Term, Erlang.erlang.«++/2» (Term.list a) .nil = .ok (Term.list a) := fun a => by
    simpa using append_list a []
  have dsNe : Erlang.erlang.«/=/2» (Term.list ds) .nil = .ok (.atom "true") := by
    cases ds with
    | nil => simp at hat
    | cons d ds => simp [Term.list, Erlang.erlang.«/=/2»]
  have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
    cases ds with
    | nil => simp at hat
    | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
  have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
    simpa using length_list (Ks.map Term.atom)
  have aK : "atom" ∈ Ks := (mKs _).mpr hat
  have none0 : ∀ n acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) acc
      (Term.list lines) (Term.list []) (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
      .ok acc := fun n acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»,
      Lynx.Except.orElse]
  have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
  have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
    (lnKS L mL s h).imp setStrs_mem.mpr id
  by_cases full : FullDs ds
  · have hL : Ks.length = 12 := lenKs.mpr full
    have hL' : ((Ks.length : Int) = 12) := by omega
    obtain ⟨NK, oR, hRb, akNK, lnNK, orNK⟩ := box_runAllPK ob mz obT mono sub fT fN ops inB lines bdd hl hne hv vne ks AK Ks
      subKs aK hL (by unfold negLvl at hM; omega)
    have bridge : ∀ w, (BoxSynD den lines ks NK Ks v w ∧ w ≠ wNone) ↔
        NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
      rw [boxSynD_iffO ob lines hl hne v (setStrs N) ks AK NK Ks aK hks' hAK akNK lnNK orNK lnKS' w]
      have eq : (fun d => d ∈ Ks) = (fun d => Term.atom d ∈ ds) := funext fun d => propext (mKs d)
      simp only [NegSem, full, true_and, not_true_eq_false, false_and, or_false, eq]
    obtain ⟨Y, hY, tail⟩ := finYPK (F := F) sub oR (let ⟨R, _, mR, lR⟩ := hRb (K + 4) (Nat.le_refl _); ⟨R, mR, lR⟩)
    refine ⟨Y, fun n hn => ?_, ?_⟩
    · obtain ⟨R, rR, mR, lR⟩ := hRb (n + 2) (by omega)
      have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
        Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
        Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', rR, Erlang.erlang.«element/2»]
      rcases tail R mR lR with ⟨rfl, rfl⟩ | ⟨c, ne, lc, ⟨rfl, rfl⟩ | ⟨bot, rfl⟩⟩
      · simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
      · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
      · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list, bot]
    · rcases hY with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, fun w h => emp w ((bridge w).mpr h)⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (bridge w)⟩
  · have hL : Ks.length ≠ 12 := fun h => full (lenKs.mp h)
    have hL' : ¬((Ks.length : Int) = 12) := by omega
    let Ws := Ks.filter (· ≠ "atom")
    have mWs : ∀ s, s ∈ Ws ↔ s ∈ Ks ∧ s ≠ "atom" := fun s => by simp [Ws]
    obtain ⟨NK, res, rres, akNK, lnNK, orNK, hres⟩ := box_runDPK ob mz obT mono sub fT fN ops inB lines bdd hl hne hv sv vne ks AK
      ["atom"] (by simp [domainKinds]) (by simp) (by simp) (by unfold negLvl at hM; omega)
    obtain ⟨R₁, rfl, m₁⟩ := mapsD_boxL hres
    -- The box at atoms is the box updating no other kind.
    have semBox : ∀ w, (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ↔
        BoxP den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (fun _ => False) v w := fun w => by
      rw [boxSynD_iffO ob lines hl hne v (setStrs N) ks AK NK ["atom"] (by simp) hks' hAK akNK lnNK orNK lnKS' w,
        unsetSemD_iff den v (setStrs N) ks AK ["atom"] (by simp) hks' hAK w]
      have nk : ∀ k : Fin 11, (domKind k ∈ ["atom"]) ↔ False := fun k => by simp [domKind_ne_atom k]
      simp only [BoxP, BoxD, UnsetD, nk]
    have kindsWs : ∀ k : Fin 11, domKind k ∈ Ws ↔ domKind k ∈ dsStrs ds := fun k => by
      rw [mWs, mKs, dsStrs_mem]; simp [domKind_ne_atom k]
    by_cases wn : Ws = []
    · have noK : ¬∃ k, .atom (domKind k) ∈ ds := fun ⟨k, hk⟩ => by
        have := (kindsWs k).mpr (dsStrs_mem.mpr hk); rw [wn] at this; simp at this
      have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by
        have := wn; simp only [Ws] at this; simpa using this
      have bridge : ∀ w, (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ↔
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
        rw [semBox w]; simp [NegSem, full, noK]
      obtain ⟨Y, hY, tail⟩ := finYPK (F := F) sub (mapLookup R₁ (.atom "map")) ⟨R₁, m₁, rfl⟩
      refine ⟨Y, fun n hn => ?_, ?_⟩
      · have rres := rres (n + 2) (by omega)
        simp only [List.map, Term.list] at rres
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs aK] at part
        have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
          Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
          Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rres, wn', Erlang.erlang.«element/2»]
        rcases tail R₁ m₁ rfl with ⟨rfl, rfl⟩ | ⟨c, ne, lc, ⟨rfl, rfl⟩ | ⟨bot, rfl⟩⟩
        · simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list, bot]
      · rcases hY with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
        · exact Or.inl ⟨rfl, fun w h => emp w ((bridge w).mpr h)⟩
        · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (bridge w)⟩
    · have hD' : ∀ d ∈ Ws, d ∈ domainKinds := fun d md => subKs d ((mWs d).mp md).1
      have hA' : "atom" ∉ Ws := fun m => ((mWs _).mp m).2 rfl
      obtain ⟨oW, hW⟩ := widen_runPK obT mono sub fT fN ops inB ob subcB hv vne Ws hA' hD' wn lines
        (fun L mL => (hl L mL).1) (by unfold negLvl at hM; omega)
      have j₁ : ∀ x, mapLookup R₁ (.atom "map") = some x →
          MField (F (boxLvl lines + mapClimb 1 1 + wlev lines)) x := fun x e =>
        (m₁.mono fun h => lvl_le mono (by omega) h).2.1 x e
      have j₂ : ∀ y, oW = some y → MField (F (boxLvl lines + mapClimb 1 1 + wlev lines)) y := fun y e => by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        exact (mR.mono fun h => lvl_le mono (by omega) h).2.1 y (lR.trans e)
      obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := boxLvl lines + mapClimb 1 1 + wlev lines)
        (by unfold negLvl at hM; omega) _ oW j₁ j₂
      have wsCmp : Term.compare ((Term.list (Ws.map Term.atom)).fuel .nil) (Term.list (Ws.map Term.atom)) .nil ≠ .eq := by
        cases h : Ws with
        | nil => exact absurd h wn
        | cons d ds => rw [Lynx.Term.compare_step]; simp [Term.list, Lynx.Term.Compare.compareStep]
      have someK : ∃ k, .atom (domKind k) ∈ ds := by
        obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil _ wn
        obtain ⟨k, rfl⟩ := domKind_of (hD' d md) ((mWs d).mp md).2
        exact ⟨k, dsStrs_mem.mp ((kindsWs k).mp md)⟩
      have bridge : ∀ w, ((BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ∨
          ((∃ L ∈ lines, WLine den L Ws v w) ∧ w ≠ wNone)) ↔
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
        rw [semBox w, wlines_domcW obT (fun h => sub (inB h)) (fun L mL => (hl L mL).1) hA' hD' w]
        simp only [NegSem, full, false_and, false_or, not_false_eq_true, true_and, someK]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (domC_mono_k (fun u h => h) (fun k m => (kindsWs k).mp m) (fun x h => h) h)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (domC_mono_k (fun u h => h) (fun k m => (kindsWs k).mpr m) (fun x h => h) h)
      have atN : ∀ n, K + 4 ≤ n → ∃ R₂ U, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 6))
          (Term.list lines) (Term.list (Ws.map Term.atom)) (forceOp v) = .ok (.map R₂) ∧
          Elixir.Module.Types.Descr.«opt_union/2» (D (n + 6)) (.map R₁) (.map R₂) = .ok (.map U) ∧
          MapsDL (F (boxLvl lines + mapClimb 1 1 + wlev lines + 1)) Ty den U
            (fun w => (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ∨
              ((∃ L ∈ lines, WLine den L Ws v w) ∧ w ≠ wNone)) ∧ mapLookup U (.atom "map") = oU := by
        intro n hn
        obtain ⟨R₂, rW, m₂, l₂⟩ := hW (n + 1) (by omega)
        obtain ⟨U, rU, MM, lU⟩ := hU (n + 5) (by omega) (m₁.mono fun h => lvl_le mono (by omega) h)
          (m₂.mono fun h => lvl_le mono (by omega) h) rfl l₂
        exact ⟨R₂, U, rW, rU, MM, lU⟩
      obtain ⟨Y, hY, tail⟩ := finYPK (F := F) sub oU
        (let ⟨_, U, _, _, MM, lU⟩ := atN (K + 4) (Nat.le_refl _); ⟨U, MM, lU⟩)
      refine ⟨Y, fun n hn => ?_, ?_⟩
      · obtain ⟨R₂, U, rW, rU, MM, lU⟩ := atN n hn
        have rres := rres (n + 2) (by omega)
        simp only [List.map, Term.list] at rres
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs aK] at part
        have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
        have wsCmp := wsCmp
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
          Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
          Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rres, Erlang.erlang.«element/2»]
        simp [Ws] at wsCmp rW
        simp [wsCmp, rW, rU]
        rcases tail U MM lU with ⟨rfl, rfl⟩ | ⟨c, ne, lc, ⟨rfl, rfl⟩ | ⟨bot, rfl⟩⟩
        · simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list, bot]
      · rcases hY with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
        · exact Or.inl ⟨rfl, fun w h => emp w ((bridge w).mpr h)⟩
        · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (bridge w)⟩


/-- `neg_static_dnf_emptyL`, the same at every call depth from a bound on. -/
theorem neg_static_dnf_emptyPK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {v : Term} (hv : B v) (nv : ¬∃ x, den v x)
    (N : List (Term × Term)) (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hat : .atom "atom" ∈ ds) (hM : negLvl lines ≤ M) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT [] (.map N) ds) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      (Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.false) := by
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort ds hds
  have appNil : ∀ a : List Term, Erlang.erlang.«++/2» (Term.list a) .nil = .ok (Term.list a) := fun a => by
    simpa using append_list a []
  have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
    cases ds with
    | nil => simp at hat
    | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
  have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
    simpa using length_list (Ks.map Term.atom)
  have none0 : ∀ n acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) acc
      (Term.list lines) (Term.list []) (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
      .ok acc := fun n acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»,
      Lynx.Except.orElse]
  have box := fun n (hn : K + 4 ≤ n) Ds hD => box_run_emptyL ob mz obT mono sub fT fN ops inB (n := n + 2) (by omega)
    lines bdd hl hv nv ks AK Ds hD (by unfold negLvl at hM; omega)
  by_cases full : FullDs ds
  · have hL' : ((Ks.length : Int) = 12) := by have := lenKs.mpr full; omega
    refine ⟨.map [], fun n hn => ?_, Or.inl rfl⟩
    have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
    unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
    simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
      Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
    simp [dsCmp, lenK]
    simp [hL', box n hn Ks subKs, Erlang.erlang.«element/2»]
    simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
  · have hL' : ¬((Ks.length : Int) = 12) := by
      intro h; exact full (lenKs.mp (by omega))
    let Ws := Ks.filter (· ≠ "atom")
    by_cases wn : Ws = []
    · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by
        have := wn; simp only [Ws] at this; simpa using this
      refine ⟨.map [], fun n hn => ?_, Or.inl rfl⟩
      have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
      have part := partition_atom (n + 5) Ks
      rw [filter_eq_single ndKs ((mKs _).mpr hat)] at part
      have rb := box n hn ["atom"] (by simp [domainKinds])
      simp only [List.map, Term.list] at rb
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
        Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
        Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', part, rb, wn', Erlang.erlang.«element/2»]
      simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
    · obtain ⟨oW, hW⟩ := widen_run_emptyPK obT mono sub fT fN ops inB ob subcB hv nv Ws lines
        (fun L mL => (hl L mL).1) (by unfold negLvl at hM; omega)
      obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := wlev lines) (by unfold negLvl at hM; omega) none oW
        (fun x e => by cases e) (fun y e => by
          obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
          exact mR.2.1 y (lR.trans e))
      have atN : ∀ n, K + 4 ≤ n → ∃ R₂ U, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 6))
          (Term.list lines) (Term.list (Ws.map Term.atom)) (forceOp v) = .ok (.map R₂) ∧
          Elixir.Module.Types.Descr.«opt_union/2» (D (n + 6)) (.map []) (.map R₂) = .ok (.map U) ∧
          MapsDL (F (wlev lines + 1)) Ty den U (fun w => False ∨ False) ∧ mapLookup U (.atom "map") = oU := by
        intro n hn
        obtain ⟨R₂, rW, m₂, l₂⟩ := hW (n + 1) (by omega)
        obtain ⟨U, rU, MM, lU⟩ := hU (n + 5) (by omega) (mapsDL_nil (S := fun _ => False) fun _ h => h) m₂
          (by simp [mapLookup]) l₂
        exact ⟨R₂, U, rW, rU, MM, lU⟩
      obtain ⟨Y, hY, tail⟩ := finYPK (F := F) sub oU
        (let ⟨_, U, _, _, MM, lU⟩ := atN (K + 4) (Nat.le_refl _); ⟨U, MM, lU⟩)
      have wsCmp : Term.compare ((Term.list (Ws.map Term.atom)).fuel .nil) (Term.list (Ws.map Term.atom)) .nil ≠ .eq := by
        cases h : Ws with
        | nil => exact absurd h wn
        | cons d ds => rw [Lynx.Term.compare_step]; simp [Term.list, Lynx.Term.Compare.compareStep]
      refine ⟨Y, fun n hn => ?_, ?_⟩
      · obtain ⟨R₂, U, rW, rU, MM, lU⟩ := atN n hn
        have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs ((mKs _).mpr hat)] at part
        have rb := box n hn ["atom"] (by simp [domainKinds])
        simp only [List.map, Term.list] at rb
        have wsCmp := wsCmp
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
          Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
          Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rb, Erlang.erlang.«element/2»]
        simp [Ws] at wsCmp rW
        simp [wsCmp, rW, rU]
        rcases tail U MM lU with ⟨rfl, rfl⟩ | ⟨c, ne, lc, ⟨rfl, rfl⟩ | ⟨bot, rfl⟩⟩
        · simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list, bot]
      · rcases hY with ⟨rfl, -⟩ | ⟨r, rfl, fr, sr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨r, rfl, fr, fun w => Bool.eq_false_iff.mpr fun h => by simpa using (sr w).mp h⟩

/-- `fin_static_dnfL`, the same at every call depth from a bound on. -/
theorem fin_static_dnfPK {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (A : List String) (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hna : .atom "atom" ∉ ds)
    (hM : finLvl lines A ≤ M) :
    ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, f])) ∧
      (f = .atom "true" ∨ ∀ w, ¬FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w) ∧
      ((Y = .map [] ∧ ∀ w, ¬FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w) := by
  have fty : ∀ {j : Nat} {c : Term}, MField (F j) c → MField Ty c := fun h =>
    OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) h
  have nk₂ : ∀ n acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) acc (Term.list lines) .nil
      (forceOp v) (.atom "false") (.atom "true") (.atom "false") (.atom "true") = .ok acc := fun n acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have appNil0 : Erlang.erlang.«++/2» Term.nil Term.nil = .ok .nil := by simp [Erlang.erlang.«++/2»]
  have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have nil' : Term.list ([] : List Term) = .nil := rfl
  have M : ∀ (bs : List Term), bs.length ≤ A.length + 1 → (∀ b ∈ bs, MField (F (fcost lines + wlev lines)) b) →
      ∃ r, (∀ n, Elixir.Module.Types.Descr.«map_union_all/1» (D (n + K + 6))
      (Term.list bs) = .ok r) ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ ∃ b ∈ bs, denMF Ty den b w = Bool.true :=
    fun bs lb fb => by
      obtain ⟨r, rr, fr, -, sr⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
        (mergeOk_true obT) (A.length + 1) (fcost lines + wlev lines) bs lb (by unfold finLvl at hM; omega)
        (fun b mb => ⟨fb b mb, OField.mono (fun _ _ => trivial) (fb b mb)⟩)
      exact ⟨r, fun n => rr (n + K + 6) (by omega), fty fr, sr⟩
  -- The puts at the atoms.
  have unionSem : ∀ w, (∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w)) ↔
      UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => .atom a ∈ A.map Term.atom) v w := fun w => by
    simp only [UnionS, List.mem_map, Term.atom.injEq, exists_eq_right]
    constructor
    · rintro ⟨a, ma, p, L, mL, o, h⟩; exact ⟨a, ma, p, o, L, mL, h⟩
    · rintro ⟨a, ma, p, o, L, mL, h⟩; exact ⟨a, ma, p, L, mL, o, h⟩
  have appDs : Erlang.erlang.«++/2» (Term.list ds) .nil = .ok (Term.list ds) := by simpa using append_list ds []
  have UN := union_namedPK ob mz obT mono inB (fun h => sub (inB h)) sub (fun S i hi => (ops S i hi).toU) cv
    hv lines hl (by unfold finLvl at hM; omega) A
  by_cases dn : ds = []
  · subst dn
    obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [] Bool.false
    simp only [List.append_nil] at rbs
    obtain ⟨r, rr, fr, sr⟩ := M bs (by omega) (fun b mb => mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb))
    have sem : ∀ w, denMF Ty den r w = Bool.true ↔ FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A [] v w :=
      fun w => by rw [sr, sbs, unionSem]; simp [FinSem]
    have fF : boolAtom (!A.isEmpty) = .atom "true" ∨
        ∀ w, ¬FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A [] v w := by
      cases A with
      | nil =>
        right; intro w h
        rcases h with ⟨a, ha, -⟩ | ⟨⟨k, hk⟩, -⟩
        · simp at ha
        · simp at hk
      | cons a A => left; rfl
    have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
        Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") []) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, boolAtom (!A.isEmpty)]) := by
      intro n hn Y hY₁ hY₂
      have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil,
          .atom "false"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
          (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list bs, .nil, boolAtom (!A.isEmpty)]) := by
        simpa [Term.list, boolAtom] using rbs (n + 2) (by omega)
      have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list bs) = .ok r := by
        have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
        Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
      simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
      simp [appDs, Term.list, rbs', nk₂, rr]
      by_cases bot : r = .atom "bdd_bot"
      · obtain rfl := hY₁ bot; subst bot; rfl
      · obtain rfl := hY₂ bot
        split
        · exact absurd rfl bot
        · rfl
    by_cases bot : r = .atom "bdd_bot"
    · refine ⟨.map [], _, fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), fF, Or.inl ⟨rfl, fun w h => ?_⟩⟩
      have := (sem w).mpr h; rw [bot] at this; simp [denMF_bot] at this
    · exact ⟨.map [(.atom "map", r)], _, fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl), fF, Or.inr ⟨r, rfl, fr, sem⟩⟩
  · obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort ds hds
    have hA : "atom" ∉ Ks := fun m => hna ((mKs _).mp m)
    have neK : Ks ≠ [] := by
      obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil _ dn
      obtain ⟨s, -, rfl⟩ := hds d md
      exact List.ne_nil_of_mem ((mKs s).mpr md)
    have someK : ∃ k, Term.atom (domKind k) ∈ ds := by
      obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil _ dn
      obtain ⟨s, ms, rfl⟩ := hds d md
      obtain ⟨k, rfl⟩ := domKind_of ms fun e => hna (e ▸ md)
      exact ⟨k, md⟩
    have kindsK : ∀ k : Fin 11, domKind k ∈ Ks ↔ domKind k ∈ dsStrs ds := fun k => by rw [mKs, dsStrs_mem]
    obtain ⟨oW, hW⟩ := widen_runPK obT mono sub fT fN ops inB ob subcB hv vne Ks hA subKs neK lines
      (fun L mL => (hl L mL).1) (by unfold finLvl at hM; omega)
    have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
      cases ds with
      | nil => exact absurd rfl dn
      | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
    have domSem : ∀ w, ((∃ L ∈ lines, WLine den L Ks v w) ∧ w ≠ wNone) ↔
        DomC den (fun u => ∃ L ∈ lines, InMLine den L u) (dsStrs ds) v w := fun w => by
      rw [wlines_domcW obT (fun h => sub (inB h)) (fun L mL => (hl L mL).1) hA subKs w]
      exact ⟨domC_mono_k (fun u h => h) (fun k m => (kindsK k).mp m) (fun x h => h),
        domC_mono_k (fun u h => h) (fun k m => (kindsK k).mpr m) (fun x h => h)⟩
    rcases hoW : oW with _ | c
    · obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [] Bool.true
      simp only [List.append_nil] at rbs
      obtain ⟨r, rr, fr, sr⟩ := M bs (by omega) (fun b mb => mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb))
      have emp : ∀ w, ¬((∃ L ∈ lines, WLine den L Ks v w) ∧ w ≠ wNone) := fun w h => by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        obtain rfl := mapsDL_nonePK mR (lR.trans hoW)
        obtain ⟨c, hc, -⟩ := (mR.2.2 w).mpr h
        simp [mapLookup] at hc
      have sem : ∀ w, denMF Ty den r w = Bool.true ↔ FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w :=
        fun w => by
          rw [sr, sbs, unionSem]
          simp only [FinSem, someK, true_and]
          exact ⟨Or.inl, fun h => h.elim id fun h' => absurd ((domSem w).mpr h') (emp w)⟩
      have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := by
        intro n hn Y hY₁ hY₂
        obtain ⟨R, rW, mR, lR⟩ := hW (n + 1) (by omega)
        obtain rfl := mapsDL_nonePK mR (lR.trans hoW)
        have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil,
            .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
            (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list bs, .nil, .atom "true"]) := by
          simpa [Term.list, boolAtom] using rbs (n + 2) (by omega)
        have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list bs) = .ok r := by
          have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
          Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
        simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
        simp [appDs, dsCmp, rKs, rW]
        simp [rbs', nk₂, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      by_cases bot : r = .atom "bdd_bot"
      · refine ⟨.map [], .atom "true", fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl, Or.inl ⟨rfl, fun w h => ?_⟩⟩
        have := (sem w).mpr h; rw [bot] at this; simp [denMF_bot] at this
      · exact ⟨.map [(.atom "map", r)], .atom "true", fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl), Or.inl rfl,
          Or.inr ⟨r, rfl, fr, sem⟩⟩
    · -- The widened maps hold a map field.
      obtain ⟨fc, sc⟩ : MField (F (wlev lines)) c ∧ ∀ w, denMF Ty den c w = Bool.true ↔
          (∃ L ∈ lines, WLine den L Ks v w) ∧ w ≠ wNone := by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', -, lc, fc, sc⟩
        · rw [hoW] at lR; simp [mapLookup] at lR
        · rw [lR, hoW] at lc; cases lc; exact ⟨fc, sc⟩
      obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [c] Bool.true
      obtain ⟨r, rr, fr, sr⟩ := M (bs ++ [c]) (by simp; omega) fun b mb => by
        rcases List.mem_append.mp mb with mb | mb
        · exact mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb)
        · simp at mb; subst mb; exact mfield_lvl mono (Nat.le_add_left _ _) fc
      have sem : ∀ w, denMF Ty den r w = Bool.true ↔ FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w :=
        fun w => by
          rw [sr]
          simp only [FinSem, someK, true_and, List.mem_append, List.mem_singleton]
          rw [← unionSem, ← sbs, ← domSem, ← sc]
          constructor
          · rintro ⟨b, mb | rfl, hb⟩
            · exact Or.inl ⟨b, mb, hb⟩
            · exact Or.inr hb
          · rintro (⟨b, mb, hb⟩ | hb)
            · exact ⟨b, Or.inl mb, hb⟩
            · exact ⟨c, Or.inr rfl, hb⟩
      have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := by
        intro n hn Y hY₁ hY₂
        obtain ⟨R, rW, mR, lR⟩ := hW (n + 1) (by omega)
        obtain ⟨c', ne, lc, -, -⟩ : ∃ c', R ≠ [] ∧ mapLookup R (.atom "map") = some c' ∧ True ∧ True := by
          rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', ne, lc, -, -⟩
          · rw [hoW] at lR; simp [mapLookup] at lR
          · exact ⟨c', ne, lc, trivial, trivial⟩
        have e : c' = c := by rw [lR, hoW] at lc; exact (Option.some.inj lc).symm
        subst e
        have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], Term.list [c'],
            .nil, .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
            (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list (bs ++ [c']), .nil, .atom "true"]) := by
          simpa [boolAtom] using rbs (n + 2) (by omega)
        have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ [c'])) = .ok r := by
          have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
        have ne' : Term.compare ((Term.map R).fuel (.map [])) (.map R) (.map []) ≠ .eq := by
          rw [ne_eq, Lynx.Term.compare_map_empty]; simpa using ne
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
          Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
        simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
        simp [appDs, dsCmp, rKs, rW]
        simp [ne, getMapKeys_single, lc, rbs', nk₂, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      by_cases bot : r = .atom "bdd_bot"
      · refine ⟨.map [], .atom "true", fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl, Or.inl ⟨rfl, fun w h => ?_⟩⟩
        have := (sem w).mpr h; rw [bot] at this; simp [denMF_bot] at this
      · exact ⟨.map [(.atom "map", r)], .atom "true", fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl), Or.inl rfl,
          Or.inr ⟨r, rfl, fr, sem⟩⟩

/-- `fin_static_dnf_emptyL`, the same at every call depth from a bound on. -/
theorem fin_static_dnf_emptyPK {v : Term} (hv : B v)
    (nv : ¬∃ x, den v x) (A : List String) (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hM : finLvl lines A ≤ M) :
    ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, f])) ∧
      (Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.false) := by
  have fty : ∀ {j : Nat} {c : Term}, MField (F j) c → MField Ty c := fun h =>
    OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) h
  have nk₂ : ∀ n acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) acc (Term.list lines) .nil
      (forceOp v) (.atom "false") (.atom "true") (.atom "false") (.atom "true") = .ok acc := fun n acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have appNil0 : Erlang.erlang.«++/2» Term.nil Term.nil = .ok .nil := by simp [Erlang.erlang.«++/2»]
  have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have nil' : Term.list ([] : List Term) = .nil := rfl
  have M : ∀ (bs : List Term), bs.length ≤ A.length + 1 → (∀ b ∈ bs, MField (F (fcost lines + wlev lines)) b) →
      ∃ r, (∀ n, Elixir.Module.Types.Descr.«map_union_all/1» (D (n + K + 6))
      (Term.list bs) = .ok r) ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ ∃ b ∈ bs, denMF Ty den b w = Bool.true :=
    fun bs lb fb => by
      obtain ⟨r, rr, fr, -, sr⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
        (mergeOk_true obT) (A.length + 1) (fcost lines + wlev lines) bs lb (by unfold finLvl at hM; omega)
        (fun b mb => ⟨fb b mb, OField.mono (fun _ _ => trivial) (fb b mb)⟩)
      exact ⟨r, fun n => rr (n + K + 6) (by omega), fty fr, sr⟩
  have appDs : Erlang.erlang.«++/2» (Term.list ds) .nil = .ok (Term.list ds) := by simpa using append_list ds []
  have UN := union_namedPK ob mz obT mono inB (fun h => sub (inB h)) sub (fun S i hi => (ops S i hi).toU) cv
    hv lines hl (by unfold finLvl at hM; omega) A
  have noPut : ∀ w, ¬∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) :=
    fun w h => by obtain ⟨a, -, ⟨x, -, hx⟩, -⟩ := h; exact nv ⟨x, hx⟩
  by_cases dn : ds = []
  · subst dn
    obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [] Bool.false
    simp only [List.append_nil] at rbs
    obtain ⟨r, rr, fr, sr⟩ := M bs (by omega) (fun b mb => mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb))
    have emp : ∀ w, denMF Ty den r w = Bool.false := fun w =>
      Bool.eq_false_iff.mpr fun h => noPut w ((sbs w).mp ((sr w).mp h))
    have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) →
        (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
        Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") []) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, boolAtom (!A.isEmpty)]) := by
      intro n hn Y hY₁ hY₂
      have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil,
          .atom "false"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
          (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list bs, .nil, boolAtom (!A.isEmpty)]) := by
        simpa [Term.list, boolAtom] using rbs (n + 2) (by omega)
      have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list bs) = .ok r := by
        have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
        Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
      simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
      simp [appDs, Term.list, rbs', nk₂, rr]
      by_cases bot : r = .atom "bdd_bot"
      · obtain rfl := hY₁ bot; subst bot; rfl
      · obtain rfl := hY₂ bot
        split
        · exact absurd rfl bot
        · rfl
    by_cases bot : r = .atom "bdd_bot"
    · exact ⟨.map [], _, fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl⟩
    · exact ⟨.map [(.atom "map", r)], _, fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl),
        Or.inr ⟨r, rfl, fr, emp⟩⟩
  · obtain ⟨Ks, rKs, -, -, -, -⟩ := kinds_usort ds hds
    obtain ⟨oW, hW⟩ := widen_run_emptyPK obT mono sub fT fN ops inB ob subcB hv nv Ks lines
      (fun L mL => (hl L mL).1) (by unfold finLvl at hM; omega)
    have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
      cases ds with
      | nil => exact absurd rfl dn
      | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
    rcases hoW : oW with _ | c
    · obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [] Bool.true
      simp only [List.append_nil] at rbs
      obtain ⟨r, rr, fr, sr⟩ := M bs (by omega) (fun b mb => mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb))
      have emp : ∀ w, denMF Ty den r w = Bool.false := fun w =>
        Bool.eq_false_iff.mpr fun h => noPut w ((sbs w).mp ((sr w).mp h))
      have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) →
          (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := by
        intro n hn Y hY₁ hY₂
        obtain ⟨R, rW, mR, lR⟩ := hW (n + 1) (by omega)
        obtain rfl := mapsDL_nonePK mR (lR.trans hoW)
        have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil,
            .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
            (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list bs, .nil, .atom "true"]) := by
          simpa [Term.list, boolAtom] using rbs (n + 2) (by omega)
        have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list bs) = .ok r := by
          have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
          Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
        simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
        simp [appDs, dsCmp, rKs, rW]
        simp [rbs', nk₂, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      by_cases bot : r = .atom "bdd_bot"
      · exact ⟨.map [], .atom "true", fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl⟩
      · exact ⟨.map [(.atom "map", r)], .atom "true", fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl),
          Or.inr ⟨r, rfl, fr, emp⟩⟩
    · obtain ⟨fc, sc⟩ : MField (F (wlev lines)) c ∧ ∀ w, denMF Ty den c w = Bool.true ↔ False := by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', -, lc, fc, sc⟩
        · rw [hoW] at lR; simp [mapLookup] at lR
        · rw [lR, hoW] at lc; cases lc; exact ⟨fc, sc⟩
      obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [c] Bool.true
      obtain ⟨r, rr, fr, sr⟩ := M (bs ++ [c]) (by simp; omega) fun b mb => by
        rcases List.mem_append.mp mb with mb | mb
        · exact mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb)
        · simp at mb; subst mb; exact mfield_lvl mono (Nat.le_add_left _ _) fc
      have emp : ∀ w, denMF Ty den r w = Bool.false := fun w => Bool.eq_false_iff.mpr fun h => by
        obtain ⟨b, mb, hb⟩ := (sr w).mp h
        rcases List.mem_append.mp mb with mb | mb
        · exact noPut w ((sbs w).mp ⟨b, mb, hb⟩)
        · simp at mb; subst mb; exact (sc w).mp hb
      have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) →
          (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := by
        intro n hn Y hY₁ hY₂
        obtain ⟨R, rW, mR, lR⟩ := hW (n + 1) (by omega)
        obtain ⟨c', ne, lc, -, -⟩ : ∃ c', R ≠ [] ∧ mapLookup R (.atom "map") = some c' ∧ True ∧ True := by
          rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', ne, lc, -, -⟩
          · rw [hoW] at lR; simp [mapLookup] at lR
          · exact ⟨c', ne, lc, trivial, trivial⟩
        have e : c' = c := by rw [lR, hoW] at lc; exact (Option.some.inj lc).symm
        subst e
        have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], Term.list [c'],
            .nil, .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
            (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list (bs ++ [c']), .nil, .atom "true"]) := by
          simpa [boolAtom] using rbs (n + 2) (by omega)
        have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ [c'])) = .ok r := by
          have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
          Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
        simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
        simp [appDs, dsCmp, rKs, rW]
        simp [ne, getMapKeys_single, lc, rbs', nk₂, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      by_cases bot : r = .atom "bdd_bot"
      · exact ⟨.map [], .atom "true", fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl⟩
      · exact ⟨.map [(.atom "map", r)], .atom "true", fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl),
          Or.inr ⟨r, rfl, fr, emp⟩⟩

/-- `map_update_static_dnf/6` putting a static value at a split of keys, on non-empty lines over the levels. -/
theorem dnf_putPK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) {rs : List Term} {neg : Term} {ds : List Term}
    (ok : SplitOk rs neg ds) (nr : ∀ N, neg = .map N → rs = [])
    (hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
      (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
        .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) (hM : dputLvl lines rs ≤ M) :
    ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT rs neg ds) (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
      (f = .atom "true" ∨ ∀ w, ¬PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) rs neg ds v w) ∧
      ((Y = .map [] ∧ ∀ w, ¬PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) rs neg ds v w) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) rs neg ds v w) := by
  rcases ok.hneg with rfl | ⟨N, rfl⟩
  · obtain ⟨A, rfl⟩ : ∃ A : List String, rs = A.map Term.atom := by
      have := ok.hrs
      clear ok nr hneg hM
      induction rs with
      | nil => exact ⟨[], rfl⟩
      | cons r rs ih =>
        obtain ⟨s, rfl⟩ := this r List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun x mx => this x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, rfl⟩
    have hna : .atom "atom" ∉ ds := fun m => by obtain ⟨N, e⟩ := ok.hatom.mp m; cases e
    by_cases vne : ∃ x, den v x
    · obtain ⟨Y, f, run, hf, h⟩ := fin_static_dnfPK ob mz obT mono sub fT fN ops inB subcB cv hv vne A bdd lines hl ds ok.hds hna
        (by unfold dputLvl negLvl at hM; unfold finLvl; simp at hM; omega)
      refine ⟨Y, f, run, hf.imp id fun e w h => e w ((putSem_fin vne w).mp h), ?_⟩
      rcases h with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, fun w h => emp w ((putSem_fin vne w).mp h)⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (putSem_fin vne w).symm⟩
    · obtain ⟨Y, f, run, h⟩ := fin_static_dnf_emptyPK ob mz obT mono sub fT fN ops inB subcB cv hv vne A bdd lines hl ds ok.hds
        (by unfold dputLvl negLvl at hM; unfold finLvl; simp at hM; omega)
      refine ⟨Y, f, run, Or.inr (putSem_empty vne), ?_⟩
      rcases h with rfl | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, putSem_empty vne⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => by rw [sr w]; simp [putSem_empty vne w]⟩
  · obtain rfl := nr N rfl
    have hat : .atom "atom" ∈ ds := ok.hatom.mpr ⟨N, rfl⟩
    obtain ⟨hNa, ks, hR, hks, lnKS⟩ := hneg N rfl
    by_cases vne : ∃ x, den v x
    · obtain ⟨Y, run, h⟩ := neg_static_dnfPK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv vne N hNa ks hR hks lnKS ds
        ok.hds hat (by unfold dputLvl at hM; omega)
      refine ⟨Y, _, run, Or.inl rfl, ?_⟩
      rcases h with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, fun w h => emp w ((putSem_neg vne w).mp h)⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (putSem_neg vne w).symm⟩
    · obtain ⟨Y, run, h⟩ := neg_static_dnf_emptyPK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hv vne N hNa ks hR ds ok.hds
        hat (by unfold dputLvl at hM; omega)
      refine ⟨Y, _, run, Or.inl rfl, ?_⟩
      rcases h with rfl | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, putSem_empty vne⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => by rw [sr w]; simp [putSem_empty vne w]⟩




end

end Elixir.STTDescrProofsTest.Nest
