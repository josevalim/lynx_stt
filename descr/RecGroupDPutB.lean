module

public import Erlang.program
public import RecGroupDPutA

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_box/6` (the puts at the atoms outside a negated set, and the kinds of keys) over the leveled classes
of a recursive group (`MapPutDomain` box chain). The named keys climb above the fields of the lines
(`box_fieldsL`, `box_storeC`), the kinds above the lines (`box_domainsL`), and the box removes the unset maps with an
optimized difference of two literals (`map_opt_diff1L`), so the box lies `mapClimb 1 1` levels above `boxLvl`. -/

/-- The level of the literal of a box over lines. -/
def boxLvl (lines : List Term) : Nat := fcost lines + lines.length + 2

section
variable {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `map_new/2` makes a map field of the maps of a literal. -/
theorem map_new_leafB (ef : LB E Ty V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    (sl : FieldsV E l) :
    ∃ b, Elixir.Module.Types.Descr.«map_new/2» tag (fieldsTerm l) = .ok b ∧ MField E b ∧ LitsLe 1 b ∧
      ∀ w, denMF Ty den b w = Bool.true ↔ MSem den tag l w := by
  obtain ⟨k, leaf, key⟩ := leaf_new_keyM g (l.map fun e => .tuple #[e.1, e.2])
  refine ⟨.tuple #[.integer k, tag, fieldsTerm l], by simpa [Elixir.Module.Types.Descr.«map_new/2», fieldsTerm] using leaf,
    ?_, litsLe_leaf _ _ _,
    fun w => denMF_leaf ef.ob (FieldsV.mono (fun _ h => ef.up h) sl) (TagV.mono (fun _ h => ef.up h) g) w⟩
  by_cases top : tag = .atom "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Bdd.leaf_iff.mpr ⟨⟨k, tag, l, rfl, g, sl⟩, fun ⟨_, e⟩ => leaf_not_top top e, key⟩)

/-- `opt_negation/1` of `term()` or a static type of maps. -/
theorem opt_neg_valC (ef : LC E E' Ty V den K) {m : Nat} (hm : K ≤ m) {v : Term} (hv : E v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) :
    ∃ c, Elixir.Module.Types.Descr.«opt_negation/1» (D m) v = .ok c ∧ E' c ∧ ∀ x, den c x ↔ ¬den v x := by
  rcases sv with rfl | ⟨Z, rfl⟩
  · refine ⟨.map [], ?_, ef.lb'.none, fun x => ⟨fun h => absurd h (ef.den_none x), fun h => absurd (ef.den_term x) h⟩⟩
    rw [Elixir.Module.Types.Descr.«opt_negation/1».eq_def]; simp
  · obtain ⟨c, hc, run, sem⟩ := ef.opt_diff [] ef.term hv hm
    refine ⟨c, ?_, hc, fun x => by rw [sem]; simp [ef.den_term x]⟩
    rw [Elixir.Module.Types.Descr.«opt_negation/1».eq_def]
    simpa [Elixir.Module.Types.Descr.«opt_difference/2», Elixir.Module.Types.Descr.«term/0», unfold_map] using run

/-- A tag that compares equal to every kind with `term()` allows any value at every kind. -/
theorem allTerm_fullB (ef : LB E Ty V den K) {T : Term} (g : TagV E T)
    (e : Term.compare (Term.fuel T allTerm) T allTerm = .eq) : ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x := by
  intro kind mk x
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · simp [tagType, ef.den_term x]
  · exfalso
    simp only [allTerm, domainKinds, List.map, fieldsTerm, Term.list] at e
    rw [Lynx.Term.compare_step] at e; simp [Lynx.Term.Compare.compareStep] at e
  · obtain ⟨t', lt', ct⟩ := fields_cmp_lookup dl _ (fun e me => ⟨_, (dv.1 e me).1.choose_spec.1⟩) e kind
      (.atom "term") (lookup_term_map mk)
    rw [tagType_dom, lt']
    obtain ⟨e', me', rfl⟩ := lookup_mem lt'
    exact ef.resp (dv.1 e' me').2 ef.term ct (ef.den_term x)

theorem box_filterB (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) {lines : List Term} {v : Term} {ks : List String}
    (Q : List Term) (uQ : ∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpd E den lines v s q) :
    ∃ Q', Erlang.lists.«filter/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-5-" 1 #[])
        (Term.list Q) = .ok (Term.list Q') ∧ Q'.Sublist Q ∧
      (∀ q ∈ Q, (∃ o, FieldSem den (updNew q) o) → q ∈ Q') ∧ ∀ q ∈ Q', ∃ o, FieldSem den (updNew q) o := by
  classical
  let res : Term → Bool := fun q => decide (∃ o, FieldSem den (updNew q) o)
  refine ⟨Q.filter res, filter_list _ _ _ _ res Q fun q mq => ?_, List.filter_sublist,
    fun q mq h => List.mem_filter.mpr ⟨mq, by simp [res, h]⟩, fun q mq => by
      have := (List.mem_filter.mp mq).2; simpa [res] using this⟩
  obtain ⟨s, -, old, new, rfl, -, -, hnew, -⟩ := uQ q mq
  obtain ⟨b, rb, sb⟩ := field_empty_valB ef hm hnew
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-5-/1».pure]
  simp only [Elixir.Module.Types.Descr.«-map_update_box/6-fun-5-/1», rb, Lynx.Except.ok_bind]
  cases b
  · have : ∃ o, FieldSem den new o := Classical.byContradiction fun h => by
      have := sb.mpr fun o ho => h ⟨o, ho⟩; cases this
    simp [Erlang.erlang.«not/1», boolAtom, res, updNew, this]
  · have : ¬∃ o, FieldSem den new o := fun ⟨o, ho⟩ => sb.mp rfl o ho
    simp [Erlang.erlang.«not/1», boolAtom, res, updNew, this]


/-- The fold of `map_update_box/6` storing each update, when not replacing: the old field, the field of the key,
united with the new one. -/

theorem box_storeC (ef : LC E E' Ty V den K) {m : Nat} (hm : K ≤ m) {P : List (Term × Term)} (sP : FieldsV E P)
    (Q : List Term) (uQ : ∀ q ∈ Q, ∃ (s : String) (old new : Term), q = .tuple #[.atom s, old, new] ∧
      FieldValue E old ∧ FieldValue E new ∧ ∃ f, mapLookup P (.atom s) = some f ∧ ∀ o, FieldSem den old o ↔ FieldSem den f o)
    (nQ : (Q.map updKey).Nodup) :
    ∃ P2, Erlang.lists.«foldl/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-11-" 2
        #[.atom "false"]) (fieldsTerm P) (Term.list Q) = .ok (fieldsTerm P2) ∧ FieldsV E' P2 ∧
      (∀ s, mapLookup P2 (.atom s) = none ↔ mapLookup P (.atom s) = none) ∧
      ∀ s o, (∃ f, mapLookup P2 (.atom s) = some f ∧ FieldSem den f o) ↔
        (∃ f, mapLookup P (.atom s) = some f ∧ FieldSem den f o) ∨
        ∃ q ∈ Q, ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o := by
  obtain ⟨r, ⟨P2, rfl, sP2, keys, look⟩, run⟩ := foldl_prefix_at (m := m + 1) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-11-" #[.atom "false"]
    (fun pre a => ∃ P2, a = fieldsTerm P2 ∧ FieldsV E' P2 ∧
      (∀ s, mapLookup P2 (.atom s) = none ↔ mapLookup P (.atom s) = none) ∧ ∀ s o,
      (∃ f, mapLookup P2 (.atom s) = some f ∧ FieldSem den f o) ↔
        (∃ f, mapLookup P (.atom s) = some f ∧ FieldSem den f o) ∨
        ∃ q ∈ pre, ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) Q
    (fun pre q rest a e ⟨P2, ha, sP2, keys, look⟩ => by
      subst ha
      have mq : q ∈ Q := by rw [← e]; simp
      obtain ⟨s, old, new, rfl, ⟨t₁, o₁, rfl, h₁⟩, ⟨t₂, o₂, rfl, h₂⟩, f₀, lf₀, sf₀⟩ := uQ _ mq
      -- No update before has the key.
      have fresh : ∀ q' ∈ pre, updKey q' ≠ .atom s := by
        have := nQ; rw [← e, List.map_append, List.map_cons] at this
        intro q' mq' eq
        exact (List.nodup_append.mp this).2.2 _ (List.mem_map_of_mem mq') _ List.mem_cons_self
          (eq.trans (by simp [updKey]))
      obtain ⟨t, ht, rt, st⟩ := field_opt_union_val (den := den) (oa := ef.optAt _) (m := m) hm rfl rfl h₁ h₂ []
      obtain ⟨P3, rP3, sP3, -, look3⟩ := store_val s ⟨t, _, rfl, ht⟩ sP2
      refine ⟨_, ⟨P3, rfl, sP3, fun s' => ?_, fun s' o => ?_⟩, ?_⟩
      · rw [look3 s']
        by_cases es : s = s'
        · subst es; simp [lf₀]
        · simp only [es, ↓reduceIte]; exact keys s'
      · rw [look3 s']
        by_cases es : s = s'
        · subst es
          simp only [↓reduceIte, Option.some.injEq, exists_eq_left']
          rw [st, sf₀]
          constructor
          · rintro (h | h)
            · exact Or.inl ⟨f₀, lf₀, h⟩
            · exact Or.inr ⟨.tuple #[.atom s, .tuple #[t₁, boolAtom o₁], .tuple #[t₂, boolAtom o₂]], by simp, _, _, rfl, h⟩
          · rintro (⟨f, lf, h⟩ | ⟨q', mq', old', new', e', h⟩)
            · rw [lf₀] at lf; cases lf; exact Or.inl h
            · rcases List.mem_append.mp mq' with mq' | mq'
              · exact absurd (by rw [e']; simp [updKey]) (fresh q' mq')
              · simp at mq'; subst mq'
                obtain ⟨-, -, e₃⟩ := tuple3_inj e'
                rw [e₃]; exact Or.inr h
        · simp only [es, ↓reduceIte]
          rw [look s' o]
          constructor
          · rintro (h | ⟨q', mq', old', new', e', h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q', by simp [mq'], old', new', e', h⟩
          · rintro (h | ⟨q', mq', old', new', e', h⟩)
            · exact Or.inl h
            · rcases List.mem_append.mp mq' with mq' | mq'
              · exact Or.inr ⟨q', mq', old', new', e', h⟩
              · simp at mq'; subst mq'
                obtain ⟨e₁, -, -⟩ := tuple3_inj e'
                exact absurd (Term.atom.inj e₁) es
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-11-/2».pure]
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-11-/3», Lynx.Term.isMember, rt, rP3])
    (fieldsTerm P) ⟨P, rfl, FieldsV.mono (fun _ h => ef.inc h) sP, fun s => Iff.rfl, fun s o => by simp⟩
  exact ⟨P2, run, sP2, keys, look⟩


/-- `opt_difference/2` of two types holding only maps: the maps of the first outside the second. -/

theorem unset_fieldsB (ef : LB E Ty V den K) (m : Nat) (ks : List String) {nt : Term} (hnt : E nt) (R : List Term)
    (hR : ∀ r ∈ R, ∃ s, r = .atom s) :
    ∃ l, Erlang.lists.«foldl/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box_unset/4-fun-1-" 2
        #[Term.list (ks.map Term.atom), nt]) .nil (Term.list R) = .ok (fieldsTerm l) ∧ FieldsV E l ∧
      ∀ s, (.atom s ∈ R → mapLookup l (.atom s) = some (unsetField ks nt s)) ∧
        (.atom s ∉ R → mapLookup l (.atom s) = none) := by
  obtain ⟨r, ⟨l, rfl, sl, look⟩, run⟩ := foldl_rel_at (m := m + 1) "Elixir.Module.Types.Descr"
    "-map_update_box_unset/4-fun-1-" #[Term.list (ks.map Term.atom), nt]
    (fun pre a => ∃ l, a = fieldsTerm l ∧ FieldsV E l ∧ ∀ s, (.atom s ∈ pre → mapLookup l (.atom s) = some (unsetField ks nt s)) ∧
        (.atom s ∉ pre → mapLookup l (.atom s) = none)) R
    (fun pre x a mx ⟨l, ha, sl, look⟩ => by
      subst ha
      obtain ⟨s, rfl⟩ := hR x mx
      have hf : FieldValue E (unsetField ks nt s) := by
        unfold unsetField; split
        · exact ⟨nt, Bool.true, rfl, hnt⟩
        · exact ⟨_, Bool.true, rfl, ef.term⟩
      obtain ⟨l', rl', sl', -, look'⟩ := store_val s hf sl
      refine ⟨_, ⟨l', rfl, sl', fun s' => ⟨fun m' => ?_, fun m' => ?_⟩⟩, ?_⟩
      · rw [look' s']
        by_cases e : s = s'
        · subst e; simp
        · rw [ite_eq_right e]
          exact (look s').1 (by
            rcases List.mem_append.mp m' with m' | m'
            · exact m'
            · simp at m'; exact absurd m'.symm e)
      · rw [look' s']
        have e : s ≠ s' := fun h => m' (by simp [h])
        rw [ite_eq_right e]
        exact (look s').2 (fun h => m' (List.mem_append_left _ h))
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box_unset/4-fun-1-/2».pure]
        have mem := member_atoms s ks
        by_cases sk : s ∈ ks
        · simp [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-1-/4», mem, sk, Term.true]
          simpa [unsetField, sk] using rl'
        · simp [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-1-/4», mem, sk, Term.false]
          simpa [unsetField, sk] using rl')
    (fieldsTerm []) ⟨[], rfl, ⟨by simp, by simp⟩, fun s => ⟨by simp, fun _ => by simp [mapLookup]⟩⟩
  exact ⟨l, by simpa [fieldsTerm, Term.list] using run, sl, look⟩



/-- What a tag allows at a kind, from the values its type holds. -/
theorem tagSem_iffB (ef : LB E Ty V den K) {tag : Term} (g : TagV E tag) (kind : String) (o : Option V) :
    TagSem den tag kind o ↔ o = none ∨ ∃ x, o = some x ∧ den (tagType tag kind) x := by
  cases o with
  | none => simp [tagSem_none]
  | some x => simp [tagSem_someO ef.ob (TagV.mono (fun _ h => ef.up h) g)]


/-- The tag of `map_update_box_unset/4`: the type at the given domains, anything elsewhere. -/
theorem unset_tagB (ef : LB E Ty V den K) (m : Nat) {nt : Term} (hnt : E nt) (Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∃ T, Erlang.lists.«foldl/3» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box_unset/4-fun-0-" 2 #[nt]) (.atom "open")
        (Term.list (Ds.map Term.atom)) = .ok T ∧ TagV E T ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ (kind ∈ Ds → den nt x) := by
  obtain ⟨T, ⟨gT, sT⟩, run⟩ := foldl_rel_at (m := m + 2) "Elixir.Module.Types.Descr"
    "-map_update_box_unset/4-fun-0-" #[nt]
    (fun pre a => TagV E a ∧ ∀ kind ∈ domainKinds, ∀ x, den (tagType a kind) x ↔ (.atom kind ∈ pre → den nt x))
    (Ds.map Term.atom)
    (fun pre x a mx ⟨g, sa⟩ => by
      obtain ⟨d, md, rfl⟩ := List.mem_map.mp mx
      obtain ⟨T', rT', gT', sT'⟩ := replace_domain_anyB ef g (hD d md) hnt m
      refine ⟨T', ⟨gT', fun kind mk x => ?_⟩, ?_⟩
      · rw [sT' kind mk x]
        by_cases e : kind = d
        · subst e; simp
        · simp only [e, ↓reduceIte]
          rw [sa kind mk x]
          simp [e]
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box_unset/4-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-0-/3»] using rT')
    (.atom "open") ⟨Or.inl rfl, fun kind _ x => by simp [tagType, ef.den_term x]⟩
  exact ⟨T, run, gT, fun kind mk x => by rw [sT kind mk x]; simp⟩


/-- `map_update_box_unset/4` on the updated keys, the updated domains, and the named atoms. -/
theorem box_unsetC (ef : LC E E' Ty V den K) {m : Nat} (hm : K + 2 ≤ m) (ks AK Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) {v : Term} (hv : E v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) :
    ∃ b, Elixir.Module.Types.Descr.«map_update_box_unset/4» (D (m + 2)) (Term.list (ks.map Term.atom))
        (Term.list (Ds.map Term.atom)) (Term.list (AK.map Term.atom)) v = .ok b ∧ MField E' b ∧ LitsLe 1 b ∧
      ∀ w, denMF Ty den b w = Bool.true ↔ UnsetSemD den ks AK Ds v w := by
  obtain ⟨nt, rnt, hnt, snt⟩ := opt_neg_valC ef (m := m + 2) (by omega) hv sv
  obtain ⟨T, rT, gT, sT⟩ := unset_tagB ef.lb' m hnt Ds hD
  obtain ⟨R, rR, -, mR⟩ := usort_atoms (ks.map Term.atom ++ AK.map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨l, rl, sl, look⟩ := unset_fieldsB ef.lb' (m + 1) ks hnt R (fun r mr => by
    have := (mR r).mp mr
    rcases List.mem_append.mp this with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨b, rb, fb, lb, sb⟩ := map_new_leafB ef.lb' gT sl
  refine ⟨b, ?_, fb, lb, fun w => (sb w).trans ?_⟩
  · simp [Elixir.Module.Types.Descr.«map_update_box_unset/4», rnt, rT, append_list, rR, rl, rb]
  · have inR : ∀ s, .atom s ∈ R ↔ s ∈ ks ∨ s ∈ AK := fun s => by
      rw [mR]; simp
    rw [msem_keys]
    constructor
    · intro h
      refine ⟨fun s hs => ?_, fun k i dk => ?_⟩
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        by_cases r : .atom s ∈ R
        · rw [(look s).1 r] at this
          have sk : s ∈ ks := by
            rcases hs with hs | ⟨-, hs, ha⟩
            · exact hs
            · exact absurd ((inR s).mp r) (by simp [hs, ha])
          simp only [unsetField, sk, ↓reduceIte] at this
          rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk] at this
          rcases this with ⟨h, -⟩ | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, h, (snt x).mp hx⟩
        · rw [(look s).2 r] at this
          simp only at this
          have ua : "atom" ∈ Ds := by
            rcases hs with hs | ⟨hu, -⟩
            · exact absurd ((inR s).mpr (Or.inl hs)) r
            · exact hu
          rcases (tagSem_iffB ef.lb' gT "atom" _).mp this with h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, h, (snt x).mp ((sT "atom" (by simp [domainKinds]) x).mp hx ua)⟩
      · have := h (.dom k i)
        simp only [KeyAllow] at this
        rcases (tagSem_iffB ef.lb' gT _ _).mp this with h | ⟨x, h, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, (snt x).mp ((sT _ (domKind_mem k) x).mp hx dk)⟩
    · intro ⟨h, hd⟩ q
      cases q with
      | atom s =>
        simp only [KeyAllow, FSem]
        by_cases r : .atom s ∈ R
        · rw [(look s).1 r]
          simp only
          unfold unsetField
          by_cases sk : s ∈ ks
          · simp only [sk, ↓reduceIte]
            rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
            rcases h s (Or.inl sk) with h | ⟨x, h, hx⟩
            · exact Or.inl ⟨h, rfl⟩
            · exact Or.inr ⟨x, h, (snt x).mpr hx⟩
          · simp only [sk, ↓reduceIte]
            rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
            cases w (.atom s) with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some x => exact Or.inr ⟨x, rfl, ef.den_term x⟩
        · rw [(look s).2 r]
          simp only
          rw [tagSem_iffB ef.lb' gT]
          cases o : w (.atom s) with
          | none => exact Or.inl rfl
          | some x =>
            refine Or.inr ⟨x, rfl, (sT "atom" (by simp [domainKinds]) x).mpr fun hu => ?_⟩
            have nk : s ∉ ks ∧ s ∉ AK := by
              constructor <;> intro m' <;> exact r ((inR s).mpr (by simp [m']))
            rcases h s (Or.inr ⟨hu, nk⟩) with h | ⟨y, h, hy⟩
            · rw [o] at h; cases h
            · rw [o] at h; cases h; exact (snt x).mpr hy
      | dom k i =>
        simp only [KeyAllow]
        rw [tagSem_iffB ef.lb' gT]
        cases o : w (.dom k i) with
        | none => exact Or.inl rfl
        | some x =>
          refine Or.inr ⟨x, rfl, (sT _ (domKind_mem k) x).mpr fun dk => ?_⟩
          rcases hd k i dk with h | ⟨y, h, hy⟩
          · rw [o] at h; cases h
          · rw [o] at h; cases h; exact (snt x).mpr hy

end

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- `opt_difference/2` of two types holding only maps: the maps of the first outside the second, `mapClimb` levels
up. -/
theorem map_opt_diff1L {J mx my : Nat} (hJ : J + mapClimb mx my ≤ M) {a b : Term} (fa : MField (F J) a)
    (fb : MField (F J) b) (la : LitsLe mx a) (lb : LitsLe my b) {m : Nat} (hm : K + 1 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2)) (.map [(.atom "map", a)]) (.map [(.atom "map", b)]) =
        .ok r ∧ ((r = .map [] ∧ ∀ w, (denMF Ty den a w && !denMF Ty den b w) = Bool.false) ∨
        ∃ c, r = .map [(.atom "map", c)] ∧ MField (F (J + mapClimb mx my)) c ∧
          ∀ w, denMF Ty den c w = (denMF Ty den a w && !denMF Ty den b w)) := by
  have oe : OptSeen (LevelOpsC (fun i => F (J + i)) V den K (mapClimb mx my)) [] "map_difference"
      (MField (F (J + 0))) (MField (F (J + 0))) := fun _ _ S' _ _ _ i hi =>
    ⟨(ops S' (J + i) (by omega)).toD, (ops S' (J + i) (by omega)).toI, (ops S' (J + i) (by omega)).toU⟩
  obtain ⟨r, run0, -, k, d⟩ := opt_map_diff_climbU mx my obT (F := fun i => F (J + i)) (fun h => sub h)
    (fun h => mono h) (fun _ => fT _) (fun _ => fN _) fa fb la lb [] oe
  have run : Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom "map") a b (.map []) = .ok r := by
    obtain ⟨n, rfl, hn⟩ := succ_of_le hm
    simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run0 n hn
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

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include ob mz obT mono sub fT fN ops inB

/-- The fold of `map_update_box/6` over the named keys: their fields over the lines, and the updates of those
among the updated keys, one level above the fields of the lines. -/
theorem box_fieldsL {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {v : Term} (hv : B v) (ks NK : List String)
    (nd : NK.Nodup) (hM : fcost lines + 1 ≤ M) :
    ∃ P Q, Erlang.lists.«foldr/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-4-" 2
          #[Term.list lines, Term.list (ks.map Term.atom), forceOp v])
        (.tuple #[.nil, .nil]) (Term.list (NK.map Term.atom)) = .ok (.tuple #[fieldsTerm P, Term.list Q]) ∧
      P.map Prod.fst = NK.map Term.atom ∧
      (∀ e ∈ P, ∃ s, e.1 = .atom s ∧ FieldValue (F (fcost lines + 1)) e.2 ∧ ∀ o, FieldSem den e.2 o ↔ ∃ L ∈ lines, LongM den L s o) ∧
      (∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpd (F (fcost lines + 1)) den lines v s q) ∧
      (∀ s ∈ NK, s ∈ ks → ∃ q ∈ Q, KeyUpd (F (fcost lines + 1)) den lines v s q) ∧ (Q.map updKey).Nodup ∧
      ∀ q ∈ Q, updKey q ∈ NK.map Term.atom := by
  obtain ⟨r, ⟨P, Q, rfl, hP, fP, uQ, cQ, kQ, nQ⟩, run⟩ := foldr_rel_at (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-4-" #[Term.list lines, Term.list (ks.map Term.atom), forceOp v]
    (fun suf a => ∃ P Q, a = .tuple #[fieldsTerm P, Term.list Q] ∧ P.map Prod.fst = suf ∧
      (∀ e ∈ P, ∃ s, e.1 = .atom s ∧ FieldValue (F (fcost lines + 1)) e.2 ∧ ∀ o, FieldSem den e.2 o ↔ ∃ L ∈ lines, LongM den L s o) ∧
      (∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpd (F (fcost lines + 1)) den lines v s q) ∧
      (∀ s, .atom s ∈ suf → s ∈ ks → ∃ q ∈ Q, KeyUpd (F (fcost lines + 1)) den lines v s q) ∧ (∀ q ∈ Q, updKey q ∈ suf) ∧
      (Q.map updKey).Nodup) (NK.map Term.atom)
    (fun pre x suf a e ⟨P, Q, ha, hP, fP, uQ, cQ, kQ, nQ⟩ => by
      subst ha
      have mx : x ∈ NK.map Term.atom := by rw [← e]; simp
      have xs : x ∉ suf := by
        have : (NK.map Term.atom).Nodup := List.pairwise_map.mpr (nd.imp fun h e => h (Term.atom.inj e))
        rw [← e] at this
        exact (List.nodup_cons.mp (List.nodup_append.mp this).2.1).1
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨old, rold, hold0, sold⟩ := mdnf_fetchL ob mz mono inB (fun i hi => (ops [] i hi).toU)
        (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn s lines hl (by omega)
      have hold := fv_lvl mono (Nat.le_succ _) hold0
      have pureE : ∀ a, (D (n + 4)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-4-" 2
          #[Term.list lines, Term.list (ks.map Term.atom), forceOp v]) #[.atom s, a] =
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5» (D (n + 3)) (Term.list lines)
            (Term.list (ks.map Term.atom)) (forceOp v) (.atom s) a := fun a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-4-/2».pure]
      have mem := member_atoms s ks
      by_cases sk : s ∈ ks
      · obtain ⟨F, rF, hF, sF⟩ := update_field_forceC (lcF obT mono sub fT fN ops (i := fcost lines) (by omega)) (m := n + 3) (by omega)
          (lvl_le mono (Nat.zero_le _) (inB hv)) hold0
        obtain ⟨ft, fo, rfl, hft⟩ := hF
        refine ⟨_, ⟨(.atom s, old) :: P, .tuple #[.atom s, old, .tuple #[ft, boolAtom fo]] :: Q, rfl, by simp [hP],
          fun e me => ?_, fun q mq => ?_, fun s' ms' hs' => ?_, fun q mq => ?_, ?_⟩, ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨s, rfl, hold, sold⟩
          · exact fP e me
        · rcases List.mem_cons.mp mq with rfl | mq
          · exact ⟨s, sk, old, _, rfl, hold, sold, ⟨ft, fo, rfl, hft⟩, sF⟩
          · exact uQ q mq
        · rcases List.mem_cons.mp ms' with e | ms'
          · cases e; exact ⟨_, List.mem_cons_self, old, _, rfl, hold, sold, ⟨ft, fo, rfl, hft⟩, sF⟩
          · obtain ⟨q, mq, hq⟩ := cQ s' ms' hs'
            exact ⟨q, List.mem_cons_of_mem _ mq, hq⟩
        · rcases List.mem_cons.mp mq with rfl | mq
          · simp [updKey]
          · exact List.mem_cons_of_mem _ (kQ q mq)
        · refine List.nodup_cons.mpr ⟨fun m => ?_, nQ⟩
          obtain ⟨q, mq, eq⟩ := List.mem_map.mp m
          obtain ⟨s', -, old', new', rfl, -⟩ := uQ q mq
          have := kQ _ mq
          simp only [updKey] at eq this
          rw [eq] at this
          exact xs this
        · rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5», rold, mem, sk, rF, Term.true, fieldsTerm_cons]
      · refine ⟨_, ⟨(.atom s, old) :: P, Q, rfl, by simp [hP], fun e me => ?_, uQ, fun s' ms' hs' => ?_,
          fun q mq => List.mem_cons_of_mem _ (kQ q mq), nQ⟩, ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨s, rfl, hold, sold⟩
          · exact fP e me
        · rcases List.mem_cons.mp ms' with e | ms'
          · cases e; exact absurd hs' sk
          · exact cQ s' ms' hs'
        · rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5», rold, mem, sk, Term.false, fieldsTerm_cons])
    (.tuple #[.nil, .nil]) ⟨[], [], by simp [fieldsTerm, Term.list], rfl, by simp, by simp, by simp, by simp, by simp⟩
  exact ⟨P, Q, run, hP, fP, uQ, fun s ms hs => cQ s (List.mem_map_of_mem ms) hs, nQ, kQ⟩


/-- `map_update_box/6` putting a non-empty static value at the named keys of a type and the domains `Ds`, with atoms. -/
theorem box_runDL {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (ks AK Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hA : "atom" ∈ Ds) (hL : Ds.length ≠ 12) (hM : boxLvl lines + mapClimb 1 1 ≤ M) :
    ∃ NK res, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines) (Term.list (ks.map Term.atom))
        (Term.list (Ds.map Term.atom)) (forceOp v) (Term.list (AK.map Term.atom)) = .ok res ∧ (∀ s ∈ AK, s ∈ NK) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧ (∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s) ∧
      ((res = .map [] ∧ ∀ w, ¬(BoxSynD den lines ks NK Ds v w ∧ ¬UnsetSemD den ks AK Ds v w)) ∨
        ∃ c, res = .map [(.atom "map", c)] ∧ MField (F (boxLvl lines + mapClimb 1 1)) c ∧
          ∀ w, denMF Ty den c w = Bool.true ↔ BoxSynD den lines ks NK Ds v w ∧ ¬UnsetSemD den ks AK Ds v w) := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  obtain ⟨X, NK, rX, rNK, ndNK, saNK, akNK, lnNK, orNK⟩ := box_named (E := B) (n + 1) lines hl' AK
  obtain ⟨P, Q, rPQ, hP, fP, uQ, cQ, nQ, kQ⟩ := box_fieldsL ob mz obT mono sub fT fN ops inB hn lines hl hv ks NK ndNK
    (by unfold boxLvl at hM; omega)
  obtain ⟨Q', rQ', subQ', supQ', -⟩ := box_filterB (lbF obT sub fT fN (fcost lines + 1)) (m := n + 3) (by omega) Q uQ
  obtain ⟨T, U, rTU, lowT, semT, duU, neU⟩ := box_domainsL obT mono sub fT fN ops inB (n := n + 3) (by omega) lines hl' hv Ds hD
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
  obtain ⟨P2, rP2, sP2, keysP2, lookP2⟩ := box_storeC (lcF obT mono sub fT fN ops (i := fcost lines + 1) (by unfold boxLvl at hM; omega)) (m := n + 3)
    (by omega) sP Q' (fun q mq => by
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
  obtain ⟨bo, rbo, fbo, lbo, sbo⟩ := map_new_leafB (lbF obT sub fT fN (boxLvl lines)) gT2
    (FieldsV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) sP2)
  obtain ⟨bu, rbu, fbu, lbu, sbu⟩ := box_unsetC (lcF obT mono sub fT fN ops (i := 0) (by unfold boxLvl at hM; omega)) (m := n + 2) (by omega)
    ks AK Ds hD (inB hv) sv
  obtain ⟨r, rr, hr⟩ := map_opt_diff1L obT mono sub fT fN ops (J := boxLvl lines) hM fbo
    (OField.mono (fun _ h => MLit.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) h) fbu) lbo lbu (m := n + 2) (by omega)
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
  refine ⟨NK, r, ?_, akNK, lnNK, orNK, ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_update_box/6»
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
    have eqUps : Erlang.erlang.«==/2» (Term.list (Q'.map keyPair ++ U.map domPair)) .nil = .ok (.atom "false") := by
      cases U with
      | nil => exact absurd rfl hU
      | cons u us => cases Q' <;> simp [Term.list, eqq_val, boolAtom]
    obtain ⟨bp, rbp, sbp⟩ := present_anyB (lbF obT sub fT fN (boxLvl lines)) (m := n + 3) (by omega) (.tuple #[.atom "constant", .tuple #[v, .atom "false"]]) "force" (Or.inl rfl)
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
    have cmpD : Term.compare (Term.fuel (Term.integer (Ds.length : Int)) (.integer 12)) (.integer (Ds.length : Int))
        (.integer 12) ≠ .eq := by
      rw [Lynx.Term.compare_integers]
      intro h
      have := Std.LawfulEqCmp.eq_of_compare h
      omega
    have hL' : ¬((Ds.length : Int) = 12) := by omega
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
      simp only [T2, e, ↓reduceIte] at rbo <;>
      simp [e, boolAtom, rbo, Erlang.erlang.«/=/2», rbp, Erlang.erlang.«=:=/2», rbu, rr]
    all_goals by_cases q : Term.list Q' = .nil <;> simp [lenD, hL', neL]
  · rcases hr with ⟨rfl, emp⟩ | ⟨c, rfl, fc, sc⟩
    · refine Or.inl ⟨rfl, fun w ⟨hb, hu⟩ => ?_⟩
      have := emp w
      rw [(sbo w).mpr ((semBo w).mpr hb)] at this
      cases h : denMF Ty den bu w
      · rw [h] at this; cases this
      · exact hu ((sbu w).mp h)
    · refine Or.inr ⟨c, rfl, fc, fun w => ?_⟩
      rw [sc, Bool.and_eq_true, Bool.not_eq_true', sbo, semBo]
      constructor
      · rintro ⟨hb, hu⟩; exact ⟨hb, fun h => by rw [(sbu w).mpr h] at hu; cases hu⟩
      · rintro ⟨hb, hu⟩
        refine ⟨hb, ?_⟩
        cases h : denMF Ty den bu w
        · rfl
        · exact absurd ((sbu w).mp h) hu

/-- `map_update_box/6` putting an empty value updates nothing. -/
theorem box_run_emptyL {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {v : Term} (hv : B v) (nv : ¬∃ x, den v x)
    (ks AK Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hM : boxLvl lines ≤ M) :
    Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines) (Term.list (ks.map Term.atom))
      (Term.list (Ds.map Term.atom)) (forceOp v) (Term.list (AK.map Term.atom)) = .ok (.map []) := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  obtain ⟨X, NK, rX, rNK, ndNK, -, -, -, -⟩ := box_named (E := B) (n + 1) lines hl' AK
  obtain ⟨P, Q, rPQ, -, -, uQ, -, -, -⟩ := box_fieldsL ob mz obT mono sub fT fN ops inB hn lines hl hv ks NK ndNK
    (by unfold boxLvl at hM; omega)
  obtain ⟨Q', rQ', subQ', -, newQ'⟩ := box_filterB (lbF obT sub fT fN (fcost lines + 1)) (m := n + 3) (by omega) Q uQ
  obtain ⟨T, U, rTU, -, -, -, neU⟩ := box_domainsL obT mono sub fT fN ops inB (n := n + 3) (by omega) lines hl' hv Ds hD
    (by unfold boxLvl at hM; omega)
  have q0 : Q' = [] := by
    cases Q' with
    | nil => rfl
    | cons q _ =>
      exfalso
      obtain ⟨o, ho⟩ := newQ' q List.mem_cons_self
      obtain ⟨s, -, old, new, rfl, -, -, -, snew⟩ := uQ q (subQ'.subset List.mem_cons_self)
      obtain ⟨⟨x, -, hx⟩, -⟩ := (snew o).mp (by simpa [updNew] using ho)
      exact nv ⟨x, hx⟩
  have u0 : U = [] := Classical.byContradiction fun h => nv (neU.mp h).2
  subst q0 u0
  unfold Elixir.Module.Types.Descr.«map_update_box/6»
  have rTU' := rTU
  simp only [domainKinds, List.map] at rTU'
  have m9 := keyPair_eval (n + 4) [] (by simp)
  have m8 := domPair_eval (n + 4) [] (by simp)
  simp only [List.map_nil] at m9 m8
  simp [rX, rNK, rPQ, rQ', rTU', m9, m8, Erlang.erlang.«++/2», Term.list, Erlang.erlang.«==/2»]

end

end Elixir.STTDescrProofsTest.Nest
