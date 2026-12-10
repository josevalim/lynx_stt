module

public import Erlang.program
public import RecGroupUpdKeep
public import RecGroupDPutLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The old values of `map_update/5` deleting a key at any static key type, on the static map types of a recursive
group (the port of `MapUpdateDelete` to leveled classes): when the update succeeds, its old values are the values
`map_get/2` selects. Every optimized union climbs one class of a family `F`; the fields fetched at a key climb at most
`fcost` levels, the domains one level per line and kind, and the accumulated old values one level per key. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp

omit ob mz obT subB sub ops cv resp in
theorem dg_fvB {f : Term} (j : Nat) (h : FieldValue B f) : FieldValue (F j) f := by
  obtain ⟨t, o, e, ht⟩ := h
  exact ⟨t, o, e, lvl_le mono (Nat.zero_le j) (inB ht)⟩

omit ob mz obT inB subB sub ops cv resp in
theorem dg_fv_le {i j : Nat} {f : Term} (le : i ≤ j) (h : FieldValue (F i) f) : FieldValue (F j) f := by
  obtain ⟨t, o, e, ht⟩ := h
  exact ⟨t, o, e, lvl_le mono le ht⟩

/-- The line fold of the general clause of `map_update_named_key/5` accumulates the old field, whatever the pairs,
climbing the cost of the lines. -/
theorem dg_old_fold1 {n : Nat} (hn : K + 4 ≤ n) (a : String) (op : Term) :
    ∀ (lines : List Term), (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → ∀ (pr Fa q : Term) (j : Nat),
      FieldValue (F j) Fa → j + fcost lines ≤ M →
      Erlang.lists.«foldl_1/3» (D (n + 3)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-0-" 2
        #[.atom a, op]) (.tuple #[pr, Fa]) (Term.list lines) = .ok q →
      ∃ pr' F', q = .tuple #[pr', F'] ∧ FieldValue (F (j + fcost lines)) F' ∧
        ∀ o, FieldSem den F' o ↔ FieldSem den Fa o ∨ ∃ L ∈ lines, LongM den L a o
  | [], _, pr, Fa, q, j, hF, _, h => by
    simp [Erlang.lists.«foldl_1/3»] at h
    subst h
    exact ⟨pr, Fa, rfl, by simpa [fcost] using hF, fun o => by simp⟩
  | L :: lines, hl, pr, Fa, q, j, hF, hj, h => by
    obtain ⟨⟨tag, l, negs, rfl, g, sl, lits⟩, ne⟩ := hl _ List.mem_cons_self
    rw [fcost_cons] at hj ⊢
    obtain ⟨k, P, acc', run, hacc, -, sacc, -⟩ := updk_split_line ob mz obT mono inB subB sub ops cv resp hn a g sl lits
      ne hF (by omega)
    rw [Erlang.lists.«foldl_1/3».eq_def] at h
    simp only at h
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_key/5-fun-0-/2».pure] at h
    obtain ⟨s, hs, h⟩ := bind_ok h
    simp only [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-0-/4», run, Lynx.Except.ok_bind] at hs
    obtain ⟨np, -, hs⟩ := bind_ok hs
    obtain ⟨rv, -, hs⟩ := bind_ok hs
    cases hs
    obtain ⟨pr', F', rfl, hF', sF'⟩ := dg_old_fold1 hn a op lines (fun L' mL => hl L' (List.mem_cons_of_mem _ mL))
      rv acc' q _ hacc (by omega) h
    refine ⟨pr', F', rfl, by simpa [Nat.add_assoc] using hF', fun o => ?_⟩
    rw [sF', sacc]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨L', mL, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, Or.inl rfl, h⟩
      · exact Or.inr ⟨L', Or.inr mL, h⟩
    · rintro (h | ⟨L', rfl | mL, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨L', mL, h⟩

/-- The general clause of `map_update_named_key/5` for a constant with `:keep` or `:reject`: whatever the updated
maps, the old field holds the values at the key of the maps of the lines. -/
theorem dg_general_old {n : Nat} (hn : K + 4 ≤ n) (a : String) (c : Term) (md : String)
    (hmd : md = "keep" ∨ md = "reject")
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) (ow r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
      (.tuple #[.tuple #[.atom "constant", c], .atom md]) (.atom "true") ow = .ok r) :
    ∃ bdds Fo, r = .tuple #[bdds, Fo] ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o := by
  unfold Elixir.Module.Types.Descr.«map_update_named_key/5» at h
  rcases hmd with e | e <;> simp [e] at h
  all_goals
    obtain ⟨p, hp, h⟩ := bind_ok h
    have hr : ∃ b, r = .tuple #[b, p.2] := by
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      cases h; exact ⟨_, rfl⟩
    obtain ⟨b, rfl⟩ := hr
    refine ⟨b, p.2, rfl, ?_⟩
    split at hp
    · rename_i fs heq
      obtain ⟨L, rfl⟩ : ∃ L, lines = [L] := by
        rcases lines with _ | ⟨L, _ | ⟨L', rest⟩⟩
        · simp [Term.list] at heq
        · exact ⟨L, rfl⟩
        · simp [Term.list] at heq
      simp only [Term.list, Term.cons.injEq, and_true] at heq
      subst heq
      obtain ⟨⟨tag, l, negs, eL, g, sl, -⟩, ⟨w₀, hw₀⟩⟩ := hl _ List.mem_cons_self
      obtain ⟨rfl, rfl, en⟩ := tuple3_inj eL
      obtain rfl : negs = [] := by cases negs with | nil => rfl | cons x xs => simp [Term.list] at en
      obtain ⟨k, rpop, -, -, -⟩ := pop_pairO (den := den) ob g sl a
      rw [rpop] at hp
      simp only [Lynx.Except.ok_bind] at hp
      obtain ⟨_, _, hp⟩ := bind_ok hp
      cases hp
      have h₀ := (inMLine_iff (negs := []) .. |>.mp hw₀).1
      refine ⟨dg_fvB mono inB _ (fieldAt_okO ob g sl a), fun o => ?_⟩
      rw [lit_valuesO ob g a h₀ o]
      simp only [List.mem_singleton, exists_eq_left, LongM]
      exact ⟨fun ⟨w, hw, wa⟩ => ⟨w, (inMLine_iff (negs := [])).mpr ⟨hw, by simp⟩, wa⟩,
        fun ⟨w, hw, wa⟩ => ⟨w, ((inMLine_iff (negs := [])).mp hw).1, wa⟩⟩
    · obtain ⟨q, hq, hp⟩ := bind_ok hp
      have hq' : Erlang.lists.«foldl_1/3» (D (n + 3)) (.function false "Elixir.Module.Types.Descr"
          "-map_update_named_key/5-fun-0-" 2 #[.atom a, .tuple #[.tuple #[.atom "constant", c], .atom md]])
          (.tuple #[.nil, .tuple #[.map [], .atom "false"]]) (Term.list lines) = .ok q := by
        rcases lines with _ | ⟨L, rest⟩ <;>
          simp_all [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Term.list, Erlang.lists.«foldl_1/3»]
      obtain ⟨pr', F', rfl, hF', sF'⟩ := dg_old_fold1 ob mz obT mono inB subB sub ops cv resp hn a _ lines hl .nil _ q 0
        (dg_fvB mono inB 0 (none_fieldO (den := den) ob).1) (by omega) hq'
      obtain ⟨_, _, hp⟩ := bind_ok hp
      cases hp
      refine ⟨by simpa using hF', fun o => ?_⟩
      rw [sF']
      simp [(none_fieldO (den := den) ob).2 o]

/-- `map_update_named_key/5` deleting a key, building or not, asking for the old field. -/
theorem dg_del_key {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject") (bd : Bool) (a : String) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
      (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (boolAtom bd) (.atom "true") =
      .ok r) :
    ∃ bdds Fo, r = .tuple #[bdds, Fo] ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o := by
  obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB (fun i hi => ops [] i hi) resp hn a lines hl hc
  cases bd
  · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember, rF] at h
    exact ⟨_, Fo, h.symm, hF, sF⟩
  · rcases hmd with rfl | hmd
    · obtain ⟨ba, rba, -, -⟩ := put_linesL ob mz obT mono inB subB sub ops cv hn a (leafPut_delO obT a) lines hl hc
      have := rba Bool.true Fo fun _ => rF
      simp only [boolAtom, ite_true] at this h
      rw [this] at h
      cases h
      exact ⟨_, Fo, rfl, hF, sF⟩
    · exact dg_general_old ob mz obT mono inB subB sub ops cv resp hn a _ md hmd lines hl hc _ r
        (by simpa [boolAtom] using h)

omit subB cv in
/-- `map_update_any_named_key?/2` on the non-empty lines of a map type. -/
theorem dg_any_named_ok {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) (ks : List String) :
    ∃ c : Bool, Elixir.Module.Types.Descr.«map_update_any_named_key?/2» (D (n + 4)) (Term.list lines)
      (Term.list (ks.map Term.atom)) = .ok (boolAtom c) := by
  simp only [Elixir.Module.Types.Descr.«map_update_any_named_key?/2»]
  exact any_ok _ _ _ _ _ fun x mx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp mx
    obtain ⟨Fo, rF, hF, -⟩ := mdnf_fetchL ob mz mono inB (fun i hi => ops [] i hi) resp hn a lines hl hc
    obtain ⟨ty, o, rfl, hty⟩ := hF
    obtain ⟨b, rb, -⟩ := obT.empty1 (m := n + 3) (by omega) (sub hty)
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_any_named_key?/2-fun-0-/1».pure]
    exact ⟨!b, by cases b <;> simp [Elixir.Module.Types.Descr.«-map_update_any_named_key?/2-fun-0-/2», rF, rb,
      Erlang.erlang.«not/1», boolAtom]⟩

omit mz obT subB sub cv resp in
/-- `map_get_domain/3` from no type unites the types the tags of the lines give a kind, one level per line. -/
theorem dg_get_domain1 {n : Nat} (hn : K + 3 ≤ n) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L)
    (hM : lines.length ≤ M) (s : String) :
    ∃ c, Elixir.Module.Types.Descr.«map_get_domain/3» (D n) (Term.list lines) (.atom s) (.map []) = .ok c ∧
      F lines.length c ∧ ∀ x, den c x ↔ ∃ L ∈ lines, LineTag den L s x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have nn : ∀ x, ¬den (.map []) x := fun x h => ob.den_none x h
  obtain ⟨c, ⟨hc, sc⟩, rc⟩ := foldl_prefix_at (m := k + 1) "Elixir.Module.Types.Descr" "-map_get_domain/3-fun-0-"
    #[.atom s] (fun pre a => F pre.length a ∧ ∀ x, den a x ↔ ∃ L ∈ pre, LineTag den L s x) lines
    (fun pre L rest b e ⟨hb, sb⟩ => by
      have mL : L ∈ lines := by rw [← e]; simp
      have hlt : pre.length < M := by
        have := congrArg List.length e; simp at this; omega
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl L mL
      have hty : F pre.length (tagType tag s) := lvl_le mono (Nat.zero_le _) (inB (tagType_value ob.mopsE g s))
      obtain ⟨c, hc, rc, sc⟩ := (ops [] pre.length hlt).opt_unionU hty hb
      refine ⟨c, ⟨by simpa using hc, fun x => ?_⟩, ?_⟩
      · rw [sc, sb]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨L', m', h⟩)
          · exact ⟨_, Or.inr rfl, tag, l, negs, rfl, h⟩
          · exact ⟨L', Or.inl m', h⟩
        · rintro ⟨L', m' | e, h⟩
          · exact Or.inr ⟨L', m', h⟩
          · subst e
            obtain ⟨tag', l', negs', e', h'⟩ := h
            obtain ⟨rfl, -, -⟩ := tuple3_inj e'
            exact Or.inl h'
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get_domain/3-fun-0-/2».pure,
          tag_type_run g s, Elixir.Module.Types.Descr.«opt_union/2», rc k (by omega)])
    (.map []) ⟨inB ob.none, fun x => by simp [nn x]⟩
  exact ⟨c, by simpa [Elixir.Module.Types.Descr.«map_get_domain/3»] using rc, hc, sc⟩

omit mz subB cv resp in
/-- `map_update_get_domains/5` asking for the type: the values the lines' tags give the domains, whether some domain
was found, and the missing domains among them, one level per domain above the lines. -/
theorem dg_upd_domains {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (cb : Term) (hcb : ∃ c : Bool, (D (n + 3)).pure cb #[] = .ok (boolAtom c))
    (Ds : List String) {acc : Term} {j : Nat} (ha : F j acc) (hlj : lines.length ≤ j) (hj : j + Ds.length ≤ M) :
    ∃ (f : Bool) (val mis : List Term) (T : Term),
      Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 4)) (Term.list lines) (Term.list (Ds.map Term.atom))
        acc (.atom "true") cb = .ok (.tuple #[boolAtom f, Term.list val, Term.list mis, T]) ∧ F (j + Ds.length) T ∧
      (∀ x, den T x ↔ den acc x ∨ ∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∧ (Ds = [] → f = Bool.false) ∧
      ∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s := by
  obtain ⟨c, hc⟩ := hcb
  obtain ⟨r, ⟨f, val, mis, T, rfl, hT, sT, fD, mD⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_get_domains/5-fun-0-" #[Term.list lines, .atom "true", cb]
    (fun pre a => ∃ (f : Bool) (val mis : List Term) (T : Term), a = .tuple #[boolAtom f, Term.list val, Term.list mis, T] ∧
      F (j + pre.length) T ∧ (∀ x, den T x ↔ den acc x ∨ ∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, LineTag den L s x) ∧
      (pre = [] → f = Bool.false) ∧ ∀ d ∈ mis, d ∈ pre)
    (Ds.map Term.atom) (fun pre x a ⟨rst, ex⟩ ⟨f, val, mis, T, ea, hT, sT, fD, mD⟩ => by
      subst ea
      have mx : x ∈ Ds.map Term.atom := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Ds.length := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨g, rg, hg, sg⟩ := dg_get_domain1 ob mono inB ops (n := n + 3) (by omega) lines hl (by omega) s
      obtain ⟨b, rb, sb⟩ := obT.empty1 (m := n + 3) (by omega) (sub hg)
      obtain ⟨u, hu, ru, su⟩ := (ops [] (j + pre.length) (by omega)).opt_unionU hT (lvl_le mono (by omega) hg)
      have ru := ru (n + 3) (by omega)
      have hu' : F (j + (pre ++ [Term.atom s]).length) u := by simpa [Nat.add_assoc] using hu
      have hT' : F (j + (pre ++ [Term.atom s]).length) T := by
        simpa [Nat.add_assoc] using mono hT
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure]
      simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5», rg, rb, Lynx.Except.ok_bind,
        Elixir.Module.Types.Descr.«opt_union/2», ru, Erlang.erlang.«==/2», equal_eq_decide]
      have semU : ∀ x, den u x ↔ den acc x ∨ ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ ∃ L ∈ lines, LineTag den L s' x :=
        fun x => by
          rw [su, sT, sg]
          simp only [List.mem_append, List.mem_singleton, Term.atom.injEq]
          constructor
          · rintro ((h | ⟨s', m', h⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨s', Or.inl m', h⟩
            · exact Or.inr ⟨s, Or.inr rfl, h⟩
          · rintro (h | ⟨s', m' | rfl, h⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨s', m', h⟩)
            · exact Or.inr h
      have semT : b = Bool.true → ∀ x, den T x ↔ den acc x ∨ ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ ∃ L ∈ lines, LineTag den L s' x :=
        fun eb x => by
          rw [sT]
          simp only [List.mem_append, List.mem_singleton, Term.atom.injEq]
          constructor
          · rintro (h | ⟨s', m', h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨s', Or.inl m', h⟩
          · rintro (h | ⟨s', m' | rfl, h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨s', m', h⟩
            · exact absurd ((sg x).mpr h) (sb.mp eb x)
      by_cases sa : s = "atom"
      · subst sa
        cases b
        · refine ⟨_, ⟨Bool.true, .atom "atom" :: val, mis, u, rfl, hu', semU, by simp, fun d md => by simp [mD d md]⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list]
        · have mis' : ∀ d ∈ Term.atom "atom" :: mis, d ∈ pre ++ [.atom "atom"] := fun d md => by
            rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          cases c
          · refine ⟨_, ⟨f, val, .atom "atom" :: mis, T, rfl, hT', semT rfl, by simp, mis'⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
          · refine ⟨_, ⟨Bool.true, val, .atom "atom" :: mis, T, rfl, hT', semT rfl, by simp, mis'⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
      · have ne : Term.compare (Term.fuel (.atom s) (.atom "atom")) (.atom s) (.atom "atom") ≠ .eq := by
          rw [atoms_cmp]; exact fun e => sa (Std.compare_eq_iff_eq.mp e)
        cases b
        · refine ⟨_, ⟨Bool.true, .atom s :: val, mis, u, rfl, hu', semU, by simp, fun d md => by simp [mD d md]⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list, ne]
        · refine ⟨_, ⟨f, val, .atom s :: mis, T, rfl, hT', semT rfl, by simp, fun d md => ?_⟩, ?_⟩
          · rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          · simp [boolAtom, Term.list, ne])
    (.tuple #[.atom "false", .nil, .nil, acc]) ⟨Bool.false, [], [], acc, rfl, by simpa using ha, fun x => by simp,
      fun _ => rfl, by simp⟩
  refine ⟨f, val, mis, T, ?_, by simpa using hT, fun x => by rw [sT]; simp, fun e => fD (by simp [e]), fun d md => ?_⟩
  · simpa [Elixir.Module.Types.Descr.«map_update_get_domains/5», boolAtom, Term.list] using run
  · obtain ⟨s, ms, rfl⟩ := List.mem_map.mp (mD d md); exact ⟨s, ms, rfl⟩

omit ob inB mz subB cv resp in
/-- `map_update_named_keys/8` for a constant, asking for the old values: when it succeeds, the old values united with
those at the keys, one level per key above the fields fetched. -/
theorem dg_named_val {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (c : Term) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject") (req st bd : Term) {cl : Nat}
    (hk : ∀ a r, Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
      (.tuple #[.tuple #[.atom "constant", c], .atom md]) bd (.atom "true") = .ok r →
      ∃ bdds Fo, r = .tuple #[bdds, Fo] ∧ FieldValue (F cl) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) :
    ∀ (ks : List String) (T Bs Er Fl r : Term) (j : Nat), F j T → cl ≤ j → j + ks.length ≤ M →
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T, Bs, Er, Fl]) (Term.list lines)
        (Term.list (ks.map Term.atom)) (.tuple #[.tuple #[.atom "constant", c], .atom md]) req st (.atom "true") bd =
        .ok r →
      ∃ T' B' Er' F', r = .tuple #[T', B', Er', F'] ∧ F (j + ks.length) T' ∧
        ∀ x, den T' x ↔ den T x ∨ ∃ a ∈ ks, ∃ L ∈ lines, LongM den L a (some x) := by
  have loop : ∀ (fc : Term), (fc = .atom "true" ∨ fc = .atom "false") →
      (fc = .atom "true" ↔ md = "force") → ∀ (ks : List String) (T Bs Er Fl r : Term) (j : Nat), F j T → cl ≤ j →
      j + ks.length ≤ M →
      Erlang.lists.«foldl_1/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
          #[Term.list lines, .tuple #[.tuple #[.atom "constant", c], .atom md], req, st, bd, .atom "true", fc])
        (.tuple #[T, Bs, Er, Fl]) (Term.list (ks.map Term.atom)) = .ok r →
      ∃ T' B' Er' F', r = .tuple #[T', B', Er', F'] ∧ F (j + ks.length) T' ∧
        ∀ x, den T' x ↔ den T x ∨ ∃ a ∈ ks, ∃ L ∈ lines, LongM den L a (some x) := by
    intro fc hfc efc ks
    induction ks with
    | nil =>
      intro T Bs Er Fl r j hT _ _ h
      simp [Erlang.lists.«foldl_1/3», Term.list] at h
      subst h
      exact ⟨T, Bs, Er, Fl, rfl, by simpa using hT, by simp⟩
    | cons a rest ih =>
      intro T Bs Er Fl r j hT hcj hj h
      simp only [List.length_cons] at hj
      rw [Erlang.lists.«foldl_1/3».eq_def] at h
      simp only [Term.list, List.map] at h
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure] at h
      obtain ⟨acc, hs, h⟩ := bind_ok h
      simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»] at hs
      obtain ⟨r₀, h₀, hs⟩ := bind_ok hs
      obtain ⟨bdds, Fa, rfl, hFa, sFa⟩ := hk a r₀ h₀
      obtain ⟨t, o, rfl, ht⟩ := hFa
      obtain ⟨e, re, se⟩ := obT.empty1 (m := n + 3) (by omega) (sub ht)
      obtain ⟨u, hu, ru, su⟩ := (ops [] j (by omega)).opt_unionU (lvl_le mono hcj ht) hT
      have ru := ru (n + 3) (by omega)
      have step : ∃ T'' x y z, acc = .tuple #[T'', x, y, z] ∧ F (j + 1) T'' ∧
          ∀ x, den T'' x ↔ den T x ∨ ∃ L ∈ lines, LongM den L a (some x) := by
        have someE : ∀ x, den t x ↔ ∃ L ∈ lines, LongM den L a (some x) := fun x => by
          rw [← sFa, fieldSem_mk]; simp
        have sU : ∀ x, den u x ↔ den T x ∨ ∃ L ∈ lines, LongM den L a (some x) := fun x => by
          rw [su, someE]; exact or_comm
        have sT0 : e = Bool.true → ∀ x, den T x ↔ den T x ∨ ∃ L ∈ lines, LongM den L a (some x) := fun he x =>
          ⟨Or.inl, fun h => h.elim id fun h' => absurd ((someE x).mpr h') (se.mp he x)⟩
        have hT1 : F (j + 1) T := mono hT
        obtain ⟨B', -, hs⟩ := bind_ok hs
        rcases hfc with rfl | rfl
        · simp [Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2», ru] at hs
          repeat' (first | (obtain ⟨_, -, hs⟩ := bind_ok hs) | split at hs)
          all_goals first | (cases hs; exact ⟨u, _, _, _, rfl, hu, sU⟩) | (cases hs) | skip
        · cases e
          · simp [re, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2», ru, boolAtom] at hs
            repeat' (first | (obtain ⟨_, -, hs⟩ := bind_ok hs) | split at hs)
            all_goals first | (cases hs; exact ⟨u, _, _, _, rfl, hu, sU⟩) | (cases hs) | skip
          · simp [re, Lynx.Term.isMember, boolAtom] at hs
            repeat' (first | (obtain ⟨_, -, hs⟩ := bind_ok hs) | split at hs)
            all_goals first | (cases hs; exact ⟨T, _, _, _, rfl, hT1, sT0 rfl⟩) | (cases hs) | skip
      obtain ⟨T'', x, y, z, rfl, hT'', sT''⟩ := step
      obtain ⟨T', B', Er', F', rfl, hT', sT'⟩ := ih T'' x y z r (j + 1) hT'' (by omega) (by omega) h
      refine ⟨T', B', Er', F', rfl, by simpa [Nat.add_assoc, Nat.add_comm 1] using hT', fun x => ?_⟩
      rw [sT', sT'']
      simp only [List.mem_cons]
      constructor
      · rintro ((hh | hh) | ⟨a', ma, hh⟩)
        · exact Or.inl hh
        · exact Or.inr ⟨a, Or.inl rfl, hh⟩
        · exact Or.inr ⟨a', Or.inr ma, hh⟩
      · rintro (hh | ⟨a', rfl | ma, hh⟩)
        · exact Or.inl (Or.inl hh)
        · exact Or.inl (Or.inr hh)
        · exact Or.inr ⟨a', ma, hh⟩
  intro ks T Bs Er Fl r j hT hcj hj h
  have fcE : ∃ fc, (fc = Term.atom "true" ∨ fc = .atom "false") ∧ (fc = .atom "true" ↔ md = "force") ∧
      Erlang.erlang.«==/2» (.atom md) (.atom "force") = .ok fc := by
    rcases hmd with rfl | rfl | rfl <;> simp [Erlang.erlang.«==/2»]
  obtain ⟨fc, hfc, efc, rfc⟩ := fcE
  simp only [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2»] at h
  simp [Lynx.Except.orElse, Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», rfc] at h
  rcases ks with _ | ⟨k, t⟩
  · simp [Term.list] at h
    subst h
    exact ⟨T, Bs, Er, Fl, rfl, by simpa using hT, by simp⟩
  · apply loop fc hfc efc (k :: t) T Bs Er Fl r j hT hcj hj
    simp only [Term.list, List.map] at h ⊢
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simpa using h

omit subB cv in
/-- `map_update_static_dnf/6` for a constant, asking for the old values: when it succeeds, the old values are the
values at the keys. -/
theorem dg_dnf_val {n : Nat} (hn : K + 4 ≤ n) (fld : Term) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject") (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {cl : Nat} (hc : fcost lines ≤ cl)
    (hlc : lines.length ≤ cl) (rk : List String)
    (neg : Term) (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (R : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hRk : R = [] ∨ rk = []) (hM : cl + Ds.length + rk.length + R.length ≤ M)
    (hk : ∀ (bd : Bool) a r, Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5)) (Term.list lines) (.atom a)
      (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") = .ok r →
      ∃ bdds Fo, r = .tuple #[bdds, Fo] ∧ FieldValue (F cl) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
      (.atom "true") (.atom "true") = .ok r) :
    ∃ T Y er f, r = .tuple #[T, Y, er, f] ∧ F M T ∧
      ∀ x, den T x ↔ (∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∨
        ∃ a, (a ∈ rk ∨ a ∈ R) ∧ ∃ L ∈ lines, LongM den L a (some x) := by
  classical
  have m₀ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have m₁ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) (Term.list (rk.map Term.atom)) =
      .ok (Term.list (R.map Term.atom)) := by
    rcases hRk with rfl | rfl
    · have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
          ([] : List Term) L = [] := fun L => by induction L <;> simp_all
      simp [Erlang.erlang.«--/2», e0, Term.properList?, Term.list]
    · simp [Erlang.erlang.«--/2», Term.properList?, Term.list]
  have m₂ : Erlang.erlang.«++/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simpa using append_list (R.map Term.atom) []
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  obtain ⟨c, hc'⟩ := dg_any_named_ok ob mz obT mono inB sub ops resp (n := n) (by omega) lines hl (by omega) (rk ++ R)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc'
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁⟩ := dg_upd_domains ob obT mono inB sub ops (n := n + 2) (by omega)
    lines (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (lvl_le mono (Nat.zero_le cl) (inB ob.none)) hlc (by omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  have sem : ∀ T' T'' : Term, (∀ x, den T' x ↔ den T₁ x ∨ ∃ a ∈ rk, ∃ L ∈ lines, LongM den L a (some x)) →
      (∀ x, den T'' x ↔ den T' x ∨ ∃ a ∈ R, ∃ L ∈ lines, LongM den L a (some x)) →
      ∀ x, den T'' x ↔ (∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∨
        ∃ a, (a ∈ rk ∨ a ∈ R) ∧ ∃ L ∈ lines, LongM den L a (some x) := fun T' T'' s' s'' x => by
    rw [s'', s', sT₁]
    simp only [ob.den_none x, false_or]
    constructor
    · rintro ((hy | ⟨a, ma, hh⟩) | ⟨a, ma, hh⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨a, Or.inl ma, hh⟩
      · exact Or.inr ⟨a, Or.inr ma, hh⟩
    · rintro (hy | ⟨a, ma | ma, hh⟩)
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
      · exact Or.inr ⟨a, ma, hh⟩
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h
  simp only [splitT] at h
  rcases hmd with rfl | rfl | rfl <;>
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂, m₃, mv,
      r₁', r₂', rE', Lynx.Except.andAlso] at h
  all_goals
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨X, hX, h⟩ := bind_ok h
    have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
      clear h
      simp only [bind, Except.bind, Except.tryWith] at hX
      repeat' split at hX
      all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
      all_goals done
    obtain ⟨B96, -, h⟩ := bind_ok h
    obtain ⟨r97, h97, h⟩ := bind_ok h
    obtain ⟨T', B', Er', F', rfl, hT', sT'⟩ := dg_named_val obT mono sub ops (n := n + 2) (by omega) lines fld _
      (by simp) _ _ _ (hk Bool.true) rk _ _ _ _ _ _ hT₁ (by omega) (by omega) h97
    obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
      rcases hb with hb | hb
      · exact ⟨Bool.false, hb⟩
      · exact ⟨Bool.true, hb⟩
    rw [ebd] at h
    obtain ⟨r5, h5, h⟩ := bind_ok h
    obtain ⟨T'', B'', Er'', F'', rfl, hT'', sT''⟩ := dg_named_val obT mono sub ops (n := n + 2) (by omega) lines
      fld _ (by simp) _ _ _ (hk bd) R _ _ _ _ _ _ hT' (by omega) (by omega) h5
    obtain ⟨u, -, h⟩ := bind_ok h
    have hTM : F M T'' := lvl_le mono (by omega) hT''
    split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, hTM, sem T' T'' sT' sT''⟩)

/-- `dg_dnf_val` deleting a key on the lines of a map field: the old values are the values `map_get/2` selects. -/
theorem dg_dnf_val_sem {n : Nat} (hn : K + 4 ≤ n) (md : String) (hmd : md = "force" ∨ md = "keep" ∨ md = "reject")
    {b : Term} (fb : MField B b) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String}
    {neg : Term} (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {cl : Nat} (hc : fcost lines ≤ cl) (hlc : lines.length ≤ cl)
    (hM : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      cl + Ds.length + rk.length + R.length ≤ M) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
      (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md])
      (.atom "true") (.atom "true") = .ok r) :
    ∃ T Y er f, r = .tuple #[T, Y, er, f] ∧ F M T ∧
      ∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧
        w κ = some x := by
  obtain ⟨R, rR, hR, swR⟩ := neg_keys_splitU (den := den) ob fb ok
  have hMR := hM R rR
  obtain ⟨R', rfl⟩ := atoms_of fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩
  have hRk : R' = [] ∨ rk = [] := by
    cases R' with
    | nil => exact Or.inl rfl
    | cons r rs =>
      obtain ⟨s, -, N, eN, -⟩ := hR _ List.mem_cons_self
      exact Or.inr (nr N eN)
  simp only [List.length_map] at hMR
  obtain ⟨T, Y, er, f, rfl, hT, sT⟩ := dg_dnf_val ob mz obT mono inB sub ops resp hn _ md hmd b lines hl hc hlc rk neg Ds
    (fun s ms => by obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms') R' (rR (n + 5)) hRk
    hMR (fun bd a r h => by
      obtain ⟨bdds, Fo, e, hF, sF⟩ := dg_del_key ob mz obT mono inB subB sub ops cv resp (n := n + 2) (by omega) lines hl
        (by omega) md hmd bd a r h
      exact ⟨bdds, Fo, e, dg_fv_le mono hc hF, sF⟩) r h
  refine ⟨T, Y, er, f, rfl, hT, fun x => ?_⟩
  rw [sT, ← pieces_semO ob lines hl sl ok hR swR x]
  simp only [List.mem_map, Term.atom.injEq, exists_eq_right]
  constructor
  · rintro (⟨s, ms, hh⟩ | ⟨a, ma | ma, hh⟩)
    · exact Or.inr ⟨s, ms, hh⟩
    · exact Or.inl (Or.inl ⟨a, ma, hh⟩)
    · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
  · rintro ((⟨a, ma, hh⟩ | ⟨a, ma, hh⟩) | ⟨s, ms, hh⟩)
    · exact Or.inr ⟨a, Or.inl ma, hh⟩
    · exact Or.inr ⟨a, Or.inr ma, hh⟩
    · exact Or.inl ⟨s, ms, hh⟩

/-- `map_update_static/5` deleting a key at a split of static keys, asking for the old values: `:badmap`, or the
values `map_get/2` selects as old values. -/
theorem dg_val_old_static (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject") {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M) (res : Term)
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
      (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") (.atom "true") =
      .ok res) :
    res = .atom "badmap" ∨ ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ w, denMF B den b w = Bool.true) ∧ F M T ∧
      ∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧
        w κ = some x := by
  have szle : sizeOf b ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) := by
    have := Nat.mul_le_mul_left (sizeOf b) (Nat.le_add_left 1 (sizeOf b + 2 ^ sizeOf b))
    simpa using this
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, ri⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have ri : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := ri (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := ri.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inBd : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
          (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]]) (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true")
            (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      have cost : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤
          sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) *
            (sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) +
              2 ^ sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) + 1) + 2 := by
        rw [fcost_cons, lineCost_eq]; simp [fcost]
      obtain ⟨T, Y, er, f, e, hT, sT⟩ := dg_dnf_val_sem ob mz obT mono inB subB sub ops cv resp hn md hmd fb _ hl inBd
        ok nr cost (by simp) hM res run
      exact Or.inr ⟨T, Y, er, f, e, ⟨w₀, (sem w₀).mpr h₀⟩, hT, sT⟩
    · left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom] at run
      exact run.symm
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
      (m := n + 6) (by omega) wb
    have inBd : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
    | cons L rest =>
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
          (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true")
            (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      rw [unf] at run
      obtain ⟨cost, clen⟩ := dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6)
        (by omega) wb rl
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      obtain ⟨T, Y, er, f, e, hT, sT⟩ := dg_dnf_val_sem ob mz obT mono inB subB sub ops cv resp hn md hmd fb _ hl inBd
        ok nr (cl := sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (by omega) (by omega) hM res run
      exact Or.inr ⟨T, Y, er, f, e, ⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hT, sT⟩

end

/-! `map_update/5` deleting a key on the static map types of a group. -/

/-- The levels of the old values of a deletion, for a split and the atoms a negated set adds. -/
noncomputable def delCostDG (rs ds R : List Term) (b : Term) : Nat :=
  sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + ds.length + rs.length + R.length

/-- The levels of the old values of a deletion on a map type and a fixed split are bounded. -/
theorem del_boundDG (X : List (Term × Term)) (rs ds : List Term) (neg : Term) :
    ∃ M, ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      delCostDG rs ds R b ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b R h => by cases h⟩
  | some b =>
    by_cases ex : ∃ R, ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
        .ok (Term.list R)
    · obtain ⟨R₀, hR₀⟩ := ex
      refine ⟨delCostDG rs ds R₀ b, fun b' R h hR => ?_⟩
      obtain rfl := Option.some.inj h
      obtain rfl := list_inj (Except.ok.inj ((hR 0).symm.trans (hR₀ 0)))
      exact Nat.le_refl _
    · exact ⟨0, fun b' R h hR => absurd ⟨R, by obtain rfl := Option.some.inj h; exact hR⟩ ex⟩

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
include pl sp sp' up tr mapC mono inF sub ops lift obT

/-- `map_update/5` deleting a key at a static key type split into `rs`, `neg` and `ds`, asking for the old values, on a
static map type of a group: when it succeeds, `:badmap`, an error, or the values `map_get/2` selects as old values,
in the top level of the fold, once the levels cover the cost of the split. -/
theorem g_delOldDG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key : Term} {rs : List Term} {neg : Term} {ds : List Term}
    (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = []) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject")
    (hM : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      delCostDG rs ds R b ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) {r : Term}
    (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.atom "delete") (.atom md) (.atom "true") =
      .ok r) :
    r = .atom "badmap" ∨ (∃ er, r = .tuple #[.atom "error", er]) ∨
      ∃ T Y er b, r = .tuple #[T, Y, er] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧ F M T ∧
        ∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧
          ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  obtain ⟨ob, -, -, -, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have ops' : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  obtain ⟨rk, rfl⟩ := atoms_of ok.hrs
  obtain ⟨ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk = [] := fun N' e => by have := nr N' e; cases rk <;> simp_all
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D (k + 8)) (.map X) key (.atom "delete") (.atom md)
      (.atom "true") = Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 8)) (.map X)
        (splitT (rk.map Term.atom) neg (ds'.map Term.atom))
        (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases hmd with rfl | rfl | rfl <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk]
  rw [upd] at run
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», sD] at run
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    left
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
    exact run.symm
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 8) (by omega)
    have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
        TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    have only : MOnlyT Nd Tp X ↔ (∀ w, ¬TDen Nd Tp (.map (rmM X)) w) ∧
        ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
      constructor
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => ((sR v).mp hv).2 (h₁ v ((sR v).mp hv).1), ?_⟩
        have hn := h₁ w hw
        obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hw
        exact ⟨w', hw⟩
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => Classical.byContradiction fun ne => h₁ v ((sR v).mpr ⟨hv, ne⟩), ?_⟩
        obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
        refine ⟨gwMp fs, ?_⟩
        have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
        exact hw
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 8)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 8)) (.map X)
          (splitT (rk.map Term.atom) neg (ds'.map Term.atom))
          (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true")
          (.atom "true") with
      | error e => simp [key, mo, hs, Lynx.Except.andAlso] at run
      | ok res =>
        rcases dg_val_old_static ob' mz obT' mono inB subB sub ops' cv resp esem jops jsem (n := k + 2) (by omega) md hmd
          ok nr' hb fb (fun R hR => by have := hM b R hb hR; simp only [delCostDG, List.length_map] at this; omega) res hs
          with rfl | ⟨T, Y, er, f, rfl, ⟨w₀, hw₀⟩, hT, sT⟩
        · left
          simp [key, mo, hs, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
          exact run.symm
        · simp [key, mo, hs, Lynx.Except.andAlso] at run
          split at run
          · right; left; simp at run; exact ⟨er, run.symm⟩
          · right; right
            simp at run
            exact ⟨T, Y, er, b, run.symm, only.mpr ⟨restE, w₀, hw₀⟩, rfl, hT, sT⟩
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm

end

/-- Deleting a key of a static key type from a static map type of a group, asking for the old values: when the update
gives old values, they equal the values `map_get/2` gives at the key type. -/
theorem g_deleteOldDG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true")) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject") :
    ∃ B, ∀ m, B ≤ m → ∀ T Y e, Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md)
        (.atom "true") = .ok (.tuple #[T, Y, e]) →
      ∃ G T', Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) T T' = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, key]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, -, -⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm T Y e run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases hmd with rfl | rfl | rfl <;>
      simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
        Erlang.erlang.«=:=/2», rk m' (by omega), Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  obtain ⟨M₂, hM₂⟩ := get_bound X rs ds neg
  obtain ⟨M₃, hM₃⟩ := del_boundDG X rs ds neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₂ + M₃)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm T Y e run => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk' := rk m' (by omega)
  rcases g_delOldDG pl sp sp' up tr mapC mono inF sub ops lift obT (M := M₂ + M₃) tT sD ok nr md hmd
    (fun b R hb hR => by have := hM₃ b R hb hR; omega) (m := m' + 1) (by omega) hk' run with
    e₁ | ⟨er, e₁⟩ | ⟨T₁, Y₁, er₁, b, e₁, only, hb, hT, sT⟩
  · cases e₁
  · simp at e₁
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₁
  obtain ⟨rfl, rfl, rfl⟩ := e₁
  obtain ⟨G, runG, ⟨rfl, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', -, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tT sD ok
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) hk'
  · exact absurd only nG
  · rw [hb] at hb'
    cases hb'
    refine ⟨_, .map [], runG, by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_⟩
    refine gT_eq_true sp (sub hT) (sub (fN 0)) (m := m' + 1) (by omega) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT x).mp hx
      rw [noKey w hw κ hκ] at wκ
      cases wκ
    · exact absurd hx (obT.den_none x)
  · rw [hb] at hb'
    cases hb'
    refine ⟨_, T', runG, by simp [«got/1», pure, Except.pure], ?_⟩
    exact gT_eq_true sp (sub hT) (sub hT') (m := m' + 1) (by omega) fun x => by rw [sT, sT']

end Elixir.STTDescrProofsTest.Nest
