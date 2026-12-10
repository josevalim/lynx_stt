module

public import Erlang.program
public import RecGroupGPutG

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static_dnf/6` forcing a static value at required atoms inside a negated set and at the atoms outside
it (the split a gradual key type with static atoms and dynamic negated atoms gives), over the leveled classes of a
group, with results fixed at every call depth from a bound on (the phase-1 `negreq_static_dnf` and its empty-value
form): the box of the negated set, then the puts at the required atoms, all united. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB subcB cv

/-- The puts at required atoms after the box of a negated set, whose map field is `oc`: the union of the map fields
of the puts at the atoms with the box. -/
theorem negreq_finGK {v : Term} (hv : B v) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (A : List String) (j : Nat) (hM : j + fcost lines + A.length + 1 ≤ M) (oc : Option Term)
    (foc : ∀ c, oc = some c → MField (F j) c) (S : MW V → Prop)
    (soc : ∀ w, (∃ c, oc = some c ∧ denMF Ty den c w = Bool.true) ↔ S w) (bdd s : Term)
    (hrun : ∀ n, K + 4 ≤ n → ∀ (Y : Term) (bs : List Term) (r : Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[.map [], Term.list oc.toList, .nil, .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom))
        (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Term.list (bs ++ oc.toList), .nil, .atom "true"]) →
      Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ oc.toList)) = .ok r →
      (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines) s (forceOp v)
        (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines) s
        (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      ((Y = .map [] ∧ ∀ w, ¬(UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨ S w)) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨ S w) := by
  have fty : ∀ {j : Nat} {c : Term}, MField (F j) c → MField Ty c := fun h =>
    OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) h
  obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := union_namedPK ob mz obT mono inB (fun h => sub (inB h)) sub
    (fun S i hi => (ops S i hi).toU) cv hv lines hl (by omega) A oc.toList Bool.true
  have lo : (bs ++ oc.toList).length ≤ A.length + 1 := by
    cases oc <;> simp <;> omega
  obtain ⟨r, rr, fr, -, sr⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    (mergeOk_true obT) (A.length + 1) (j + fcost lines) (bs ++ oc.toList) lo (by omega)
    (fun b mb => by
      have fb : MField (F (j + fcost lines)) b := by
        rcases List.mem_append.mp mb with mb | mb
        · exact mfield_lvl mono (Nat.le_add_left _ _) (fbs b mb)
        · cases oc with
          | none => simp at mb
          | some c => simp at mb; subst mb; exact mfield_lvl mono (Nat.le_add_right _ _) (foc _ rfl)
      exact ⟨fb, OField.mono (fun _ _ => trivial) fb⟩)
  have unionSem : ∀ w, (∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w)) ↔
      UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w := fun w => by
    simp only [UnionS]
    constructor
    · rintro ⟨a, ma, p, L, mL, o, h⟩; exact ⟨a, ma, p, o, L, mL, h⟩
    · rintro ⟨a, ma, p, o, L, mL, h⟩; exact ⟨a, ma, p, L, mL, o, h⟩
  have sem : ∀ w, denMF Ty den r w = Bool.true ↔
      UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨ S w := fun w => by
    rw [sr, ← unionSem, ← sbs, ← soc]
    simp only [List.mem_append]
    constructor
    · rintro ⟨b, mb | mb, hb⟩
      · exact Or.inl ⟨b, mb, hb⟩
      · cases oc with
        | none => simp at mb
        | some c => simp at mb; subst mb; exact Or.inr ⟨_, rfl, hb⟩
    · rintro (⟨b, mb, hb⟩ | ⟨c, rfl, hc⟩)
      · exact ⟨b, Or.inl mb, hb⟩
      · exact ⟨c, Or.inr (by simp), hc⟩
  have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) →
      (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines) s (forceOp v)
        (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := fun n hn Y h₁ h₂ =>
    hrun n hn Y bs r (by simpa [boolAtom] using rbs (n + 2) (by omega)) (rr (n + 6) (by omega)) h₁ h₂
  by_cases bot : r = .atom "bdd_bot"
  · refine ⟨.map [], fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl ⟨rfl, fun w h => ?_⟩⟩
    have := (sem w).mpr h; rw [bot] at this; simp [denMF_bot] at this
  · exact ⟨.map [(.atom "map", r)], fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl),
      Or.inr ⟨r, rfl, fty fr, sem⟩⟩

/-- `map_update_static_dnf/6` putting a non-empty static value at required atoms inside a negated set, at the atoms
outside it and at the domains, the same at every call depth from a bound on. -/
theorem negreq_static_dnfGK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (N : List (Term × Term))
    (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hat : .atom "atom" ∈ ds)
    (A : List String) (hA : ∀ a ∈ A, mapLookup N (.atom a) ≠ none) (hM : dputLvl lines (A.map Term.atom) ≤ M) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
        (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      ((Y = .map [] ∧ ∀ w, ¬(UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w)) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) := by
  have hM' : negLvl lines + fcost lines + A.length + 1 ≤ M := by unfold dputLvl at hM; simpa using hM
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
  have kdA' : List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      (ks.map Term.atom) (A.map Term.atom) = ks.map Term.atom := by
    have : ∀ B : List String, (∀ a ∈ B, a ∈ A) → List.foldl (fun acc y => List.eraseP
        (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc) (ks.map Term.atom) (B.map Term.atom) =
          ks.map Term.atom := by
      intro B
      induction B with
      | nil => intro _; rfl
      | cons b B ih =>
        intro hB
        simp only [List.map_cons, List.foldl_cons]
        rw [List.eraseP_of_forall_not]
        · exact ih fun a m => hB a (List.mem_cons_of_mem _ m)
        · intro x mx
          obtain ⟨k, mk, rfl⟩ := List.mem_map.mp mx
          simp only [decide_eq_true_eq, compareExact_eq_atom]
          intro e
          injection e with e
          subst e
          exact hA k (hB k List.mem_cons_self) (hks k mk)
    exact this A fun a m => m
  have kdA : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) (Term.list (A.map Term.atom)) =
      .ok (Term.list (ks.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», kdA']
  have kd0 : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) .nil = .ok (Term.list (ks.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
    cases ds with
    | nil => simp at hat
    | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
  have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
    simpa using length_list (Ks.map Term.atom)
  have aK : "atom" ∈ Ks := (mKs _).mpr hat
  have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
  have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
    (lnKS L mL s h).imp setStrs_mem.mpr id
  have runs := fun n => named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
  -- The puts at the required atoms after the box, with map field `oc`, from its maps.
  have finish : ∀ (j : Nat) (oc : Option Term) (S : MW V → Prop), j ≤ negLvl lines →
      (∃ R₀, MapsDL (F j) Ty den R₀ S ∧ mapLookup R₀ (.atom "map") = oc) →
      (∀ w, S w ↔ NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) →
      (∀ n, K + 4 ≤ n → ∀ (Y : Term) (bs : List Term) (r : Term),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[.map [], Term.list oc.toList, .nil, .atom "true"]) (Term.list lines)
          (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Term.list (bs ++ oc.toList), .nil, .atom "true"]) →
        Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ oc.toList)) = .ok r →
        (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
        Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
          (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) →
      ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
          (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
        ((Y = .map [] ∧ ∀ w, ¬(UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
            NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w)) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
            UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
            NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) := by
    intro j oc S hj ⟨R₀, m₀, l₀⟩ hS hrun
    refine negreq_finGK ob mz obT mono sub fT fN ops inB subcB cv hv lines hl A (negLvl lines) hM' oc
      (fun c e => mfield_lvl mono hj (m₀.2.1 c (l₀.trans e))) _ (fun w => ?_) bdd _ hrun
    rw [← hS w, ← m₀.2.2 w, l₀]
  by_cases full : FullDs ds
  · have hL : Ks.length = 12 := lenKs.mpr full
    have hL' : ((Ks.length : Int) = 12) := by omega
    obtain ⟨NK, oR, hRb, akNK, lnNK, orNK⟩ := box_runAllPK ob mz obT mono sub fT fN ops inB lines bdd hl hne hv vne ks
      AK Ks subKs aK hL (by unfold negLvl at hM'; omega)
    have bridge : ∀ w, (BoxSynD den lines ks NK Ks v w ∧ w ≠ wNone) ↔
        NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
      rw [boxSynD_iffO ob lines hl hne v (setStrs N) ks AK NK Ks aK hks' hAK akNK lnNK orNK lnKS' w]
      have eq : (fun d => d ∈ Ks) = (fun d => Term.atom d ∈ ds) := funext fun d => propext (mKs d)
      simp only [NegSem, full, true_and, not_true_eq_false, false_and, or_false, eq]
    refine finish _ oR _ (by unfold negLvl; omega)
      (let ⟨R, _, mR, lR⟩ := hRb (K + 4) (Nat.le_refl _); ⟨R, mR, lR⟩) bridge (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
    · obtain ⟨U, rR, MM, lU⟩ := hRb (n + 2) (by omega)
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
        Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', rR, Erlang.erlang.«element/2»]
      cases oR with
      | none =>
        obtain rfl := mapsDL_nonePK MM lU
        simp only [Option.toList, List.append_nil] at rbs rr
        simp [Term.list] at rbs rr ⊢
        simp [rbs, runs, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      | some c =>
        obtain ⟨ne, lc⟩ : U ≠ [] ∧ mapLookup U (.atom "map") = some c :=
          ⟨fun e => by subst e; simp [mapLookup] at lU, lU⟩
        simp only [Option.toList] at rbs rr
        simp [ne, getMapKeys_single, lc, Term.list, rbs, runs, rr] at rbs rr ⊢
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
  · have hL : Ks.length ≠ 12 := fun h => full (lenKs.mp h)
    have hL' : ¬((Ks.length : Int) = 12) := by omega
    let Ws := Ks.filter (· ≠ "atom")
    have mWs : ∀ s, s ∈ Ws ↔ s ∈ Ks ∧ s ≠ "atom" := fun s => by simp [Ws]
    obtain ⟨NK, res, rres, akNK, lnNK, orNK, hres⟩ := box_runDPK ob mz obT mono sub fT fN ops inB lines bdd hl hne hv sv
      vne ks AK ["atom"] (by simp [domainKinds]) (by simp) (by simp) (by unfold negLvl at hM'; omega)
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
      refine finish _ (mapLookup R₁ (.atom "map")) _ (by unfold negLvl; omega) ⟨R₁, m₁, rfl⟩ bridge
        (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
      · have rres := rres (n + 2) (by omega)
        simp only [List.map, Term.list] at rres
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs aK] at part
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
          Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rres, wn', Erlang.erlang.«element/2»]
        generalize hoc : mapLookup R₁ (.atom "map") = oc at rbs rr
        cases oc with
        | none =>
          obtain rfl := mapsDL_nonePK m₁ hoc
          simp only [Option.toList, List.append_nil] at rbs rr
          simp [Term.list] at rbs rr ⊢
          simp [rbs, runs, rr]
          by_cases bot : r = .atom "bdd_bot"
          · obtain rfl := hY₁ bot; subst bot; rfl
          · obtain rfl := hY₂ bot
            split
            · exact absurd rfl bot
            · rfl
        | some c =>
          obtain ⟨ne, lc⟩ : R₁ ≠ [] ∧ mapLookup R₁ (.atom "map") = some c :=
            ⟨fun e => by subst e; simp [mapLookup] at hoc, hoc⟩
          simp only [Option.toList] at rbs rr
          simp [ne, getMapKeys_single, lc, Term.list, rbs, runs, rr] at rbs rr ⊢
          by_cases bot : r = .atom "bdd_bot"
          · obtain rfl := hY₁ bot; subst bot; rfl
          · obtain rfl := hY₂ bot
            split
            · exact absurd rfl bot
            · rfl
    · have hD' : ∀ d ∈ Ws, d ∈ domainKinds := fun d md => subKs d ((mWs d).mp md).1
      have hA' : "atom" ∉ Ws := fun m => ((mWs _).mp m).2 rfl
      obtain ⟨oW, hW⟩ := widen_runPK obT mono sub fT fN ops inB ob subcB hv vne Ws hA' hD' wn lines
        (fun L mL => (hl L mL).1) (by unfold negLvl at hM'; omega)
      have j₁ : ∀ x, mapLookup R₁ (.atom "map") = some x →
          MField (F (boxLvl lines + mapClimb 1 1 + wlev lines)) x := fun x e =>
        (m₁.mono fun h => lvl_le mono (by omega) h).2.1 x e
      have j₂ : ∀ y, oW = some y → MField (F (boxLvl lines + mapClimb 1 1 + wlev lines)) y := fun y e => by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        exact (mR.mono fun h => lvl_le mono (by omega) h).2.1 y (lR.trans e)
      obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := boxLvl lines + mapClimb 1 1 + wlev lines)
        (by unfold negLvl at hM'; omega) _ oW j₁ j₂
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
      refine finish _ oU _ (by unfold negLvl; omega)
        (let ⟨_, U, _, _, MM, lU⟩ := atN (K + 4) (Nat.le_refl _); ⟨U, MM, lU⟩) bridge
        (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
      · obtain ⟨R₂, U, rW, rU, MM, lU⟩ := atN n hn
        have rres := rres (n + 2) (by omega)
        simp only [List.map, Term.list] at rres
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs aK] at part
        have wsCmp := wsCmp
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
          Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rres, Erlang.erlang.«element/2»]
        simp [Ws] at wsCmp rW
        simp [wsCmp, rW, rU]
        cases oU with
        | none =>
          obtain rfl := mapsDL_nonePK MM lU
          simp only [Option.toList, List.append_nil] at rbs rr
          simp [Term.list] at rbs rr ⊢
          simp [rbs, runs, rr]
          by_cases bot : r = .atom "bdd_bot"
          · obtain rfl := hY₁ bot; subst bot; rfl
          · obtain rfl := hY₂ bot
            split
            · exact absurd rfl bot
            · rfl
        | some c =>
          obtain ⟨ne, lc⟩ : U ≠ [] ∧ mapLookup U (.atom "map") = some c :=
            ⟨fun e => by subst e; simp [mapLookup] at lU, lU⟩
          simp only [Option.toList] at rbs rr
          simp [ne, getMapKeys_single, lc, Term.list, rbs, runs, rr] at rbs rr ⊢
          by_cases bot : r = .atom "bdd_bot"
          · obtain rfl := hY₁ bot; subst bot; rfl
          · obtain rfl := hY₂ bot
            split
            · exact absurd rfl bot
            · rfl
/-- `negreq_static_dnfGK` for an empty value: the result holds no map. -/
theorem negreq_static_dnf_emptyGK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {v : Term} (hv : B v) (nv : ¬∃ x, den v x)
    (N : List (Term × Term)) (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hat : .atom "atom" ∈ ds)
    (A : List String) (hA : ∀ a ∈ A, mapLookup N (.atom a) ≠ none) (hM : dputLvl lines (A.map Term.atom) ≤ M) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
        (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      (Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.false) := by
  have hM' : negLvl lines + fcost lines + A.length + 1 ≤ M := by unfold dputLvl at hM; simpa using hM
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
  have kdA' : List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      (ks.map Term.atom) (A.map Term.atom) = ks.map Term.atom := by
    have : ∀ B : List String, (∀ a ∈ B, a ∈ A) → List.foldl (fun acc y => List.eraseP
        (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc) (ks.map Term.atom) (B.map Term.atom) =
          ks.map Term.atom := by
      intro B
      induction B with
      | nil => intro _; rfl
      | cons b B ih =>
        intro hB
        simp only [List.map_cons, List.foldl_cons]
        rw [List.eraseP_of_forall_not]
        · exact ih fun a m => hB a (List.mem_cons_of_mem _ m)
        · intro x mx
          obtain ⟨k, mk, rfl⟩ := List.mem_map.mp mx
          simp only [decide_eq_true_eq, compareExact_eq_atom]
          intro e
          injection e with e
          subst e
          exact hA k (hB k List.mem_cons_self) (hks k mk)
    exact this A fun a m => m
  have kdA : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) (Term.list (A.map Term.atom)) =
      .ok (Term.list (ks.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», kdA']
  have kd0 : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) .nil = .ok (Term.list (ks.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
    cases ds with
    | nil => simp at hat
    | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
  have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
    simpa using length_list (Ks.map Term.atom)
  have runs := fun n => named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
  have box := fun n (hn : K + 4 ≤ n) Ds hD => box_run_emptyL ob mz obT mono sub fT fN ops inB (n := n + 2) (by omega)
    lines bdd hl hv nv ks AK Ds hD (by unfold negLvl at hM'; omega)
  -- The puts at the required atoms after the box, with map field `oc`, from its maps.
  have finish : ∀ (j : Nat) (oc : Option Term), j ≤ negLvl lines →
      (∃ R₀, MapsDL (F j) Ty den R₀ (fun _ => False) ∧ mapLookup R₀ (.atom "map") = oc) →
      (∀ n, K + 4 ≤ n → ∀ (Y : Term) (bs : List Term) (r : Term),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[.map [], Term.list oc.toList, .nil, .atom "true"]) (Term.list lines)
          (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Term.list (bs ++ oc.toList), .nil, .atom "true"]) →
        Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ oc.toList)) = .ok r →
        (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
        Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
          (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) →
      ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
          (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
        (Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.false) := by
    intro j oc hj ⟨R₀, m₀, l₀⟩ hrun
    obtain ⟨Y, run, h⟩ := negreq_finGK ob mz obT mono sub fT fN ops inB subcB cv hv lines hl A (negLvl lines) hM' oc
      (fun c e => mfield_lvl mono hj (m₀.2.1 c (l₀.trans e))) (fun _ => False)
      (fun w => by rw [← l₀]; exact m₀.2.2 w) bdd _ hrun
    refine ⟨Y, run, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨r, rfl, fr, sr⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨r, rfl, fr, fun w => Bool.eq_false_iff.mpr fun h => ?_⟩
      rcases (sr w).mp h with ⟨a, -, ⟨x, -, hx⟩, -⟩ | f
      · exact nv ⟨x, hx⟩
      · exact f
  have none₀ : ∃ R₀, MapsDL (F 0) Ty den R₀ (fun _ => False) ∧ mapLookup R₀ (.atom "map") = none :=
    ⟨[], mapsDL_nil (S := fun _ => False) fun _ h => h, rfl⟩
  by_cases full : FullDs ds
  · have hL' : ((Ks.length : Int) = 12) := by have := lenKs.mpr full; omega
    refine finish 0 none (Nat.zero_le _) none₀ (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
    unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
    simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
      Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
    simp [dsCmp, lenK]
    simp [hL', box n hn Ks subKs, Erlang.erlang.«element/2»]
    simp only [Option.toList, List.append_nil] at rbs rr
    simp [Term.list] at rbs rr ⊢
    simp [rbs, runs, rr]
    by_cases bot : r = .atom "bdd_bot"
    · obtain rfl := hY₁ bot; subst bot; rfl
    · obtain rfl := hY₂ bot
      split
      · exact absurd rfl bot
      · rfl
  · have hL' : ¬((Ks.length : Int) = 12) := by
      intro h; exact full (lenKs.mp (by omega))
    let Ws := Ks.filter (· ≠ "atom")
    by_cases wn : Ws = []
    · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by
        have := wn; simp only [Ws] at this; simpa using this
      refine finish 0 none (Nat.zero_le _) none₀ (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
      have part := partition_atom (n + 5) Ks
      rw [filter_eq_single ndKs ((mKs _).mpr hat)] at part
      have rb := box n hn ["atom"] (by simp [domainKinds])
      simp only [List.map, Term.list] at rb
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
        Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', part, rb, wn', Erlang.erlang.«element/2»]
      simp only [Option.toList, List.append_nil] at rbs rr
      simp [Term.list] at rbs rr ⊢
      simp [rbs, runs, rr]
      by_cases bot : r = .atom "bdd_bot"
      · obtain rfl := hY₁ bot; subst bot; rfl
      · obtain rfl := hY₂ bot
        split
        · exact absurd rfl bot
        · rfl
    · obtain ⟨oW, hW⟩ := widen_run_emptyPK obT mono sub fT fN ops inB ob subcB hv nv Ws lines
        (fun L mL => (hl L mL).1) (by unfold negLvl at hM'; omega)
      obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := wlev lines) (by unfold negLvl at hM'; omega) none oW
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
      have wsCmp : Term.compare ((Term.list (Ws.map Term.atom)).fuel .nil) (Term.list (Ws.map Term.atom)) .nil ≠ .eq := by
        cases h : Ws with
        | nil => exact absurd h wn
        | cons d ds => rw [Lynx.Term.compare_step]; simp [Term.list, Lynx.Term.Compare.compareStep]
      refine finish (wlev lines + 1) oU (by unfold negLvl; omega)
        (let ⟨_, U, _, _, MM, lU⟩ := atN (K + 4) (Nat.le_refl _);
          ⟨U, ⟨MM.1, MM.2.1, fun w => (MM.2.2 w).trans (or_self_iff)⟩, lU⟩) (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
      obtain ⟨R₂, U, rW, rU, MM, lU⟩ := atN n hn
      have part := partition_atom (n + 5) Ks
      rw [filter_eq_single ndKs ((mKs _).mpr hat)] at part
      have rb := box n hn ["atom"] (by simp [domainKinds])
      simp only [List.map, Term.list] at rb
      have wsCmp := wsCmp
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
        Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', part, rb, Erlang.erlang.«element/2»]
      simp [Ws] at wsCmp rW
      simp [wsCmp, rW, rU]
      cases oU with
      | none =>
        obtain rfl := mapsDL_nonePK MM lU
        simp only [Option.toList, List.append_nil] at rbs rr
        simp [Term.list] at rbs rr ⊢
        simp [rbs, runs, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      | some c =>
        obtain ⟨ne, lc⟩ : U ≠ [] ∧ mapLookup U (.atom "map") = some c :=
          ⟨fun e => by subst e; simp [mapLookup] at lU, lU⟩
        simp only [Option.toList] at rbs rr
        simp [ne, getMapKeys_single, lc, Term.list, rbs, runs, rr] at rbs rr ⊢
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl

end

end Elixir.STTDescrProofsTest.Nest
