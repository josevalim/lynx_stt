module

public import Erlang.program
public import RecGroupMapGet
public import RecGroupKeySplit

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The `map_get_*` laws for every recursive group.

The key type of atoms and kinds and its split are the same at every call depth (`key_split_unif`), so the levels the
fold of `map_get/2` climbs are bounded before the call depth is chosen (`get_bound`). `keys_hold/3` intersects open
maps over the class `Tp` of the fold, whose values are the map points whose map field holds every literal it
intersected (`HoldL`), and the literals hold exactly the maps of values with values of the type at the given keys
(`keys_holdG`). -/

/-- The levels of `map_get/2` on a map type and a fixed split are bounded. -/
theorem get_bound (X : List (Term × Term)) (rs ds : List Term) (neg : Term) :
    ∃ M, ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      getCost rs ds R b ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b R h => by cases h⟩
  | some b =>
    by_cases ex : ∃ R, ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
        .ok (Term.list R)
    · obtain ⟨R₀, hR₀⟩ := ex
      refine ⟨getCost rs ds R₀ b, fun b' R h hR => ?_⟩
      obtain rfl := Option.some.inj h
      obtain rfl := list_inj (Except.ok.inj ((hR 0).symm.trans (hR₀ 0)))
      exact Nat.le_refl _
    · exact ⟨0, fun b' R h hR => absurd ⟨R, by obtain rfl := Option.some.inj h; exact hR⟩ ex⟩

/-- Map types of a class whose values are the map points whose map field holds each of some literals. -/
def HoldL (Nd : List Term) (Ty Tp : Term → Prop) (H : Term) (lits : List Term) : Prop :=
  Tp H ∧ (∀ x ∈ lits, MField Ty x) ∧ ∀ w, TDen Nd Tp H w ↔
    (gptW Tp Nd nodeExp w).1.1 = "map" ∧ ∀ x ∈ lits, dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = Bool.true

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x)

include sp' mapC in
theorem holdL_one {x : Term} (fx : MField Ty x) : HoldL Nd Ty Tp (.map [(.atom "map", x)]) [x] :=
  ⟨mapC ⟨_, rfl, descrC_single_map fx⟩, by simpa using fx, fun w => by
    rw [TDen, single_gdw sp'.gc]; simp⟩

include sp' in
theorem holdL_inter {A B : Term} {la lb : List Term} (hA : HoldL Nd Ty Tp A la) (hB : HoldL Nd Ty Tp B lb) :
    ∃ C, (∀ m, Kp + 3 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) A B = .ok C) ∧
      HoldL Nd Ty Tp C (la ++ lb) := by
  obtain ⟨c, hc, rc, sc⟩ := eld_inter sp'.gc hA.1 hB.1
  refine ⟨c, rc, hc, fun x mx => (List.mem_append.mp mx).elim (hA.2.1 x) (hB.2.1 x), fun w => ?_⟩
  rw [TDen, sc, ← TDen, ← TDen, hA.2.2, hB.2.2]
  simp only [List.mem_append]
  constructor
  · rintro ⟨⟨h, ha⟩, -, hb⟩
    exact ⟨h, fun x mx => mx.elim (ha x) (hb x)⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨h, fun x mx => hx x (Or.inl mx)⟩, h, fun x mx => hx x (Or.inr mx)⟩

include sp sp' mapC

/-- `atoms_hold/3` over the class: one open literal of an optional key per atom. -/
theorem atoms_holdG {v : Term} (tv : Ty v) : ∀ (atoms : List Term), (∀ a ∈ atoms, ∃ s, a = .atom s) →
    ∀ (acc : Term) (la : List Term), HoldL Nd Ty Tp acc la → ∃ H lits,
      (∀ m, Kp + 4 ≤ m → Elixir.STTDescrProofsTest.«atoms_hold/3» (D m) (Term.list atoms) v acc = .ok H) ∧
      HoldL Nd Ty Tp H (la ++ lits) ∧ ∀ w', (∀ x ∈ lits, denMF Ty (TDen Nd Ty) x w' = Bool.true) ↔
        ∀ s, .atom s ∈ atoms → OkAt (TDen Nd Ty) v (w' (.atom s))
  | [], _, acc, la, h => ⟨acc, [], fun m _ => by simp [Elixir.STTDescrProofsTest.«atoms_hold/3»], by simpa using h,
      fun w' => by simp⟩
  | a :: rest, ha, acc, la, h => by
    obtain ⟨s, rfl⟩ := ha _ List.mem_cons_self
    obtain ⟨k, rk, key⟩ := open_map_optU s (class_static sp.gc tv)
    have sl : FieldsV Ty [(.atom s, .tuple #[v, .atom "true"])] :=
      ⟨fun x mx => by simp at mx; subst mx; exact ⟨⟨s, rfl⟩, ⟨v, Bool.true, rfl, tv⟩⟩, by simp⟩
    have fl := mleaf_field (Or.inl rfl) sl key
    obtain ⟨C, rC, hC⟩ := holdL_inter sp' h (holdL_one sp' mapC fl)
    obtain ⟨H, lits, rH, hH, sH⟩ := atoms_holdG tv rest (fun a ma => ha a (List.mem_cons_of_mem _ ma)) C _ hC
    refine ⟨H, _ :: lits, fun m hm => ?_, by simpa using hH, fun w' => ?_⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have rk := rk m'
      have rH := rH (m' + 1) hm
      simp only [Term.list] at rk rH ⊢
      simp [Elixir.STTDescrProofsTest.«atoms_hold/3», rk, rC (m' + 1) (by omega), rH]
    · have one : denMF Ty (TDen Nd Ty) (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom s, .tuple #[v, .atom "true"])]])
          w' = Bool.true ↔ OkAt (TDen Nd Ty) v (w' (.atom s)) := by
        rw [denMF_lit sp.gc (Or.inl rfl) sl key, msem_open_one,
          show Term.atom "true" = boolAtom Bool.true from rfl, fieldSem_mk]
        simp [OkAt]
      simp only [List.mem_cons, forall_eq_or_imp, one, sH, Term.atom.injEq]

/-- `kinds_hold/3` over the class: one open literal of a domain per kind. -/
theorem kinds_holdG {v : Term} (tv : Ty v) : ∀ (kinds : List Term), (∀ d ∈ kinds, ∃ s ∈ domainKinds, d = .atom s) →
    ∀ (acc : Term) (la : List Term), HoldL Nd Ty Tp acc la → ∃ H lits,
      (∀ m, Kp + 4 ≤ m → Elixir.STTDescrProofsTest.«kinds_hold/3» (D m) (Term.list kinds) v acc = .ok H) ∧
      HoldL Nd Ty Tp H (la ++ lits) ∧ ∀ w', (∀ x ∈ lits, denMF Ty (TDen Nd Ty) x w' = Bool.true) ↔
        ∀ d, .atom d ∈ kinds → (d = "atom" → ∀ s, OkAt (TDen Nd Ty) v (w' (.atom s))) ∧
          ∀ k i, domKind k = d → OkAt (TDen Nd Ty) v (w' (.dom k i))
  | [], _, acc, la, h => ⟨acc, [], fun m _ => by simp [Elixir.STTDescrProofsTest.«kinds_hold/3»], by simpa using h,
      fun w' => by simp⟩
  | a :: rest, hk, acc, la, h => by
    obtain ⟨d, md, rfl⟩ := hk _ List.mem_cons_self
    obtain ⟨k, rk, key⟩ := open_map_domU sp.gc.ops.term md (class_static sp.gc tv) tv
    have g : TagV Ty (fieldsTerm (domL d v)) := Or.inr (Or.inr ⟨_, rfl, domsV_domLG sp.gc.ops.term d tv⟩)
    have sl : FieldsV Ty [] := ⟨by simp, by simp⟩
    have fl : MField Ty (.tuple #[.integer k, fieldsTerm (domL d v), .nil]) := mleaf_field (l := []) g sl key
    obtain ⟨C, rC, hC⟩ := holdL_inter sp' h (holdL_one sp' mapC fl)
    obtain ⟨H, lits, rH, hH, sH⟩ := kinds_holdG tv rest (fun a ma => hk a (List.mem_cons_of_mem _ ma)) C _ hC
    refine ⟨H, _ :: lits, fun m hm => ?_, by simpa using hH, fun w' => ?_⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have rk := rk m'
      have rH := rH (m' + 1) hm
      simp only [Term.list] at rk rH ⊢
      simp [Elixir.STTDescrProofsTest.«kinds_hold/3», rk, rC (m' + 1) (by omega), rH]
    · have one : denMF Ty (TDen Nd Ty) (.tuple #[.integer k, fieldsTerm (domL d v), .nil]) w' = Bool.true ↔
          (d = "atom" → ∀ s, OkAt (TDen Nd Ty) v (w' (.atom s))) ∧
            ∀ k i, domKind k = d → OkAt (TDen Nd Ty) v (w' (.dom k i)) := by
        rw [show (Term.nil : Term) = fieldsTerm [] from rfl, denMF_lit sp.gc g sl key]
        exact msem_dom (fun x hx => gdw_none sp.gc x hx) (tyBase sp.gc).den_term w'
      simp only [List.mem_cons, forall_eq_or_imp, one, sH, Term.atom.injEq]

/-- `keys_hold/3` over the class: maps whose map field holds literals that hold exactly the maps of values with
values of the type at the keys of the atoms and kinds. -/
theorem keys_holdG (atoms kinds : List Term) (ha : ∀ a ∈ atoms, ∃ s, a = .atom s)
    (hk : ∀ d ∈ kinds, ∃ s ∈ domainKinds, d = .atom s) {v : Term} (tv : Ty v) :
    ∃ H lits, (∀ m, Kp + 4 ≤ m →
        Elixir.STTDescrProofsTest.«keys_hold/3» (D m) (Term.list atoms) (Term.list kinds) v = .ok H) ∧
      HoldL Nd Ty Tp H lits ∧ ∀ w', (∀ x ∈ lits, denMF Ty (TDen Nd Ty) x w' = Bool.true) ↔
        ∀ κ, KeysOf atoms kinds κ → OkAt (TDen Nd Ty) v (w' κ) := by
  have top := holdL_one sp' mapC (Ty := Ty) (Or.inl ⟨61102469, rfl⟩)
  obtain ⟨A, la, rA, hA, sA⟩ := atoms_holdG sp sp' mapC tv atoms ha _ _ top
  obtain ⟨H, lk, rH, hH, sH⟩ := kinds_holdG sp sp' mapC tv kinds hk A _ hA
  refine ⟨H, _, fun m hm => ?_, hH, fun w' => ?_⟩
  · simp [Elixir.STTDescrProofsTest.«keys_hold/3», Elixir.Module.Types.Descr.«open_map/0», rA m hm, rH m hm]
  · simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro h κ hκ
      have ha' := (sA w').mp fun x mx => h x (Or.inl (Or.inr mx))
      have hk' := (sH w').mp fun x mx => h x (Or.inr mx)
      cases κ with
      | atom s =>
        rcases hκ with h₁ | h₁
        · exact ha' s h₁
        · exact (hk' "atom" h₁).1 rfl s
      | dom k i => exact (hk' _ hκ).2 k i rfl
    · intro h x mx
      rcases mx with (rfl | mx) | mx
      · exact denMF_top _ w'
      · exact (sA w').mpr (fun s hs => h (.atom s) (Or.inl hs)) x mx
      · exact (sH w').mpr (fun d hd => ⟨fun e s => by subst e; exact h (.atom s) (Or.inr hd),
          fun k i e => by subst e; exact h (.dom k i) hd⟩) x mx

end

/-! The laws of `map_get/2`, for any recursive node. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) (up : ∀ {x}, Ty x → Tp x)
  (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
include sp sp' up tr

/-- Map types holding only maps, and some, are the non-empty subtypes of the top map type. -/
theorem monly_iffT {X : List (Term × Term)} (tX : Ty (.map X)) :
    MOnlyT Nd Tp X ↔ TSub Nd Tp (.map X) gMapTop ∧ ¬∀ w, ¬TDen Nd Ty (.map X) w := by
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  constructor
  · rintro ⟨h₁, w, hw⟩
    refine ⟨fun v hv => (single_gdw sp'.gc v).mpr ⟨h₁ v hv, ?_⟩, fun h => h w ((tr tX w).mpr hw)⟩
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT (h₁ v hv)
    rw [hw' _ (Or.inl ⟨_, rfl⟩)]
    exact denMF_top _ w'
  · rintro ⟨h₁, h₂⟩
    obtain ⟨w, hw⟩ := Classical.not_forall_not.mp h₂
    exact ⟨fun v hv => ((single_gdw sp'.gc v).mp (h₁ v hv)).1, w, (tr tX w).mp hw⟩

end

/-- The top type is no map type, and not empty. -/
theorem term_not_mapT {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
    (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) :
    ¬TSub Nd Tp (.atom "term") gMapTop ∧ ¬∀ w, ¬TDen Nd Ty (.atom "term") w := by
  refine ⟨fun hs => ?_, fun h => h ⟨.atm .nil, wf_atm _⟩ ((tyBase sp.gc).den_term _)⟩
  have := ((single_gdw sp'.gc _).mp (hs ⟨.atm .nil, wf_atm _⟩ ((tyBase sp'.gc).den_term _))).1
  rw [gptW_atm] at this
  simp at this

/-- On a static type of a group and the key type of atoms and kinds, `map_get/2` gives `:badmap` exactly on types
that are not non-empty types of maps. -/
theorem g_get_badmap {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) (as ks : List Term)
    (ha : ∀ a ∈ as, ∃ s, a = .atom s) (hks : ∀ d ∈ ks, ∃ s ∈ domainKinds, d = .atom s) :
    ∃ B, ∀ m, B ≤ m → ∃ Y res s e,
      Elixir.STTDescrProofsTest.«key_type/2» (D m) (Term.list as) (Term.list ks) = .ok (.map Y) ∧
      Elixir.Module.Types.Descr.«map_get/2» (D m) map (.map Y) = .ok res ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) map gMapTop = .ok (boolAtom s) ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) map = .ok (boolAtom e) ∧
      ((res = .atom "badmap" ∧ ¬(s = Bool.true ∧ e = Bool.false)) ∨
        ((res = .atom "error" ∨ ∃ T, res = .tuple #[.atom "ok", T]) ∧ s = Bool.true ∧ e = Bool.false)) := by
  obtain ⟨Y, rs, neg, ds, Bk, rK, ok, -⟩ := key_split_unif as ks ha hks
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_fold_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, hM⟩ := get_bound (match map with | .map X => X | _ => []) rs ds neg
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift⟩ := lev (n + 1) M
  have tTop : Tp gMapTop := mapC ⟨_, rfl, descrC_single_map (Or.inl ⟨_, rfl⟩)⟩
  have tyT : Ty map := sub (inF tT)
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + 8, fun m hm => ?_⟩
  obtain ⟨rKt, rKs⟩ := rK m (by omega)
  have rs₂ : Elixir.Module.Types.Descr.«subtype?/2» (D m) map gMapTop =
      .ok (boolAtom (bp (TSub Nd Tp map gMapTop))) := by
    rw [sub2_eq, g_sub3T sp' (up tyT) tTop (by omega)]
  have re := g_empty1T sp tyT (m := m) (by omega)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · obtain ⟨n₁, -⟩ := term_not_mapT sp sp'
    exact ⟨Y, _, _, _, rKt, get_map_term _ _, rs₂, re, Or.inl ⟨rfl, fun h' => n₁ (bp_true.mp h'.1)⟩⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, only, -⟩ | ⟨T, b, rfl, -, only, -⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift tT sD ok (fun b R hb hR => hM b R hb hR)
      (m := m) (by omega) rKs
  all_goals refine ⟨Y, _, _, _, rKt, run, rs₂, re, ?_⟩
  · refine Or.inl ⟨rfl, fun ⟨h₁, h₂⟩ => nonly ((monly_iffT sp sp' up tr tyT).mpr ⟨bp_true.mp h₁, ?_⟩)⟩
    exact fun h => absurd (bp_true.mpr h) (by rw [h₂]; simp)
  all_goals
    obtain ⟨h₁, h₂⟩ := (monly_iffT sp sp' up tr tyT).mp only
    rw [bp_true.mpr h₁, bp_false.mpr h₂]
  · exact Or.inr ⟨Or.inl rfl, rfl, rfl⟩
  · exact Or.inr ⟨Or.inr ⟨T, rfl⟩, rfl, rfl⟩

/-- On a static type of a group, `map_get/2` gives values whose maps of the type hold values of that type at the keys
of the atoms and kinds. -/
theorem g_get_sound {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) (as ks : List Term)
    (ha : ∀ a ∈ as, ∃ s, a = .atom s) (hks : ∀ d ∈ ks, ∃ s ∈ domainKinds, d = .atom s) :
    ∃ B, ∀ m, B ≤ m → ∃ Y res,
      Elixir.STTDescrProofsTest.«key_type/2» (D m) (Term.list as) (Term.list ks) = .ok (.map Y) ∧
      Elixir.Module.Types.Descr.«map_get/2» (D m) map (.map Y) = .ok res ∧
      (res = .atom "badmap" ∨ res = .atom "error" ∨ ∃ T H, res = .tuple #[.atom "ok", T] ∧
        Elixir.STTDescrProofsTest.«keys_hold/3» (D m) (Term.list as) (Term.list ks) T = .ok H ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) map H = .ok (.atom "true")) := by
  obtain ⟨Y, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif as ks ha hks
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_fold_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, hM⟩ := get_bound (match map with | .map X => X | _ => []) rs ds neg
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift⟩ := lev (n + 1) M
  have tyT : Ty map := sub (inF tT)
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + 8, fun m hm => ?_⟩
  obtain ⟨rKt, rKs⟩ := rK m (by omega)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨Y, _, rKt, get_map_term _ _, Or.inl rfl⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨T, b, rfl, hT, only, hb, -, sT⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift tT sD ok (fun b R hb hR => hM b R hb hR)
      (m := m) (by omega) rKs
  · exact ⟨Y, _, rKt, run, Or.inl rfl⟩
  · exact ⟨Y, _, rKt, run, Or.inr (Or.inl rfl)⟩
  obtain ⟨H, lits, rH, hH, sH⟩ := keys_holdG sp sp' mapC as ks ha hks (sub hT)
  have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tT).fields "map" b hb)
  have fbT : MField Ty b := fb.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => subB h) ht
  have eqB : ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = denMF Ty (TDen Nd Ty) b w := fun w =>
    denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fb w
  have incl : TSub Nd Tp (.map X) H := by
    intro w hw
    have hn := only.1 w hw
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT, ← eqB] at hw
    refine (hH.2.2 w).mpr ⟨hn, fun x mx => ?_⟩
    rw [hw' x (hH.2.1 x mx)]
    refine (sH w').mpr (fun κ hκ => ?_) x mx
    cases e : w' κ with
    | none => exact Or.inl rfl
    | some y => exact Or.inr ⟨y, rfl, (sT y).mpr ⟨w', hw, κ, (sk κ).mpr hκ, e⟩⟩
  refine ⟨Y, _, rKt, run, Or.inr (Or.inr ⟨T, H, rfl, rH m (by omega), ?_⟩)⟩
  rw [sub2_eq, g_sub3T sp' (up tyT) hH.1 (by omega), bp_true.mpr incl]
  rfl

/-- On a static type of a group, `map_get/2` gives the least type of values its maps hold at the keys of the atoms
and kinds. -/
theorem g_get_least {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (as ks : List Term)
    (ha : ∀ a ∈ as, ∃ s, a = .atom s) (hks : ∀ d ∈ ks, ∃ s ∈ domainKinds, d = .atom s) :
    ∃ B, ∀ m, B ≤ m → ∃ Y res,
      Elixir.STTDescrProofsTest.«key_type/2» (D m) (Term.list as) (Term.list ks) = .ok (.map Y) ∧
      Elixir.Module.Types.Descr.«map_get/2» (D m) map (.map Y) = .ok res ∧
      (res = .atom "badmap" ∨ res = .atom "error" ∨ ∃ T H, res = .tuple #[.atom "ok", T] ∧
        Elixir.STTDescrProofsTest.«keys_hold/3» (D m) (Term.list as) (Term.list ks) value = .ok H ∧
        (Elixir.Module.Types.Descr.«subtype?/2» (D m) map H = .ok (.atom "true") →
          Elixir.Module.Types.Descr.«subtype?/2» (D m) T value = .ok (.atom "true"))) := by
  obtain ⟨Y, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif as ks ha hks
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_fold_setup cn rn [map, value]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨M, hM⟩ := get_bound (match map with | .map X => X | _ => []) rs ds neg
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift⟩ := lev (n + 1 + 1) M
  have tyT : Ty map := sub (inF tT)
  have subB : ∀ {a}, TDA Nd L N (n + 1) a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have tyV : Ty value := subB tV
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  obtain ⟨H, lits, rH, hH, sH⟩ := keys_holdG sp sp' mapC as ks ha hks tyV
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + 8, fun m hm => ?_⟩
  obtain ⟨rKt, rKs⟩ := rK m (by omega)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨Y, _, rKt, get_map_term _ _, Or.inl rfl⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨T, b, rfl, hT, only, hb, -, sT⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift tT sD ok (fun b R hb hR => hM b R hb hR)
      (m := m) (by omega) rKs
  · exact ⟨Y, _, rKt, run, Or.inl rfl⟩
  · exact ⟨Y, _, rKt, run, Or.inr (Or.inl rfl)⟩
  have fb : MField (TDA Nd L N (n + 1)) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tT).fields "map" b hb)
  have fbT : MField Ty b := fb.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => subB h) ht
  have eqB : ∀ w, denMF (TDA Nd L N (n + 1)) (TDen Nd Ty) b w = denMF Ty (TDen Nd Ty) b w := fun w =>
    denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N (n + 1)) K₀).mono (by omega)) fb w
  refine ⟨Y, _, rKt, run, Or.inr (Or.inr ⟨T, H, rfl, rH m (by omega), fun hsub => ?_⟩)⟩
  rw [sub2_eq, g_sub3T sp' (up tyT) hH.1 (by omega)] at hsub
  have incl := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  have vals : TSub Nd Ty T value := fun y hy => by
    obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT y).mp hy
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT w (b :: lits)
      (fun x mx => (List.mem_cons.mp mx).elim (fun e => e ▸ fbT) (hH.2.1 x))
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    have inX : TDen Nd Tp (.map X) (gwMp fs) := by
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b List.mem_cons_self, ← eqB]
      exact hw
    have hl := ((hH.2.2 _).mp (incl _ inX)).2
    have := (sH w).mp (fun x mx => by rw [← hfs x (List.mem_cons_of_mem _ mx)]; exact hl x mx) κ ((sk κ).mp hκ)
    rw [wκ] at this
    rcases this with h' | ⟨x', e, h'⟩
    · cases h'
    · cases e; exact h'
  rw [sub2_eq, g_sub3T sp (sub hT) tyV (by omega), bp_true.mpr vals]
  rfl

/-- On a static non-empty type of maps of a group, `map_get/2` gives `:error` exactly when its maps hold no value at
the keys of the atoms and kinds. -/
theorem g_get_error {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) (as ks : List Term)
    (ha : ∀ a ∈ as, ∃ s, a = .atom s) (hks : ∀ d ∈ ks, ∃ s ∈ domainKinds, d = .atom s) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) map gMapTop = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) map = .ok (.atom "false") → ∃ Y res H s,
      Elixir.STTDescrProofsTest.«key_type/2» (D m) (Term.list as) (Term.list ks) = .ok (.map Y) ∧
      Elixir.Module.Types.Descr.«map_get/2» (D m) map (.map Y) = .ok res ∧
      Elixir.STTDescrProofsTest.«keys_hold/3» (D m) (Term.list as) (Term.list ks) (.map []) = .ok H ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) map H = .ok (boolAtom s) ∧
      ((res = .atom "error" ∧ s = Bool.true) ∨ (s = Bool.false ∧ ∃ T, res = .tuple #[.atom "ok", T])) := by
  obtain ⟨Y, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif as ks ha hks
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_fold_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, hM⟩ := get_bound (match map with | .map X => X | _ => []) rs ds neg
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift⟩ := lev (n + 1) M
  have tTop : Tp gMapTop := mapC ⟨_, rfl, descrC_single_map (Or.inl ⟨_, rfl⟩)⟩
  have tyT : Ty map := sub (inF tT)
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  obtain ⟨H, lits, rH, hH, sH⟩ := keys_holdG sp sp' mapC as ks ha hks sp.gc.ops.none
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + 8, fun m hm hTop hE => ?_⟩
  obtain ⟨rKt, rKs⟩ := rK m (by omega)
  rw [sub2_eq, g_sub3T sp' (up tyT) tTop (by omega)] at hTop
  have onlyT := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hTop))
  rw [g_empty1T sp tyT (by omega)] at hE
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hE))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact absurd onlyT (term_not_mapT sp sp').1
  have only := (monly_iffT sp sp' up tr tyT).mpr ⟨onlyT, ne⟩
  have rs₂ : Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map X) H =
      .ok (boolAtom (bp (TSub Nd Tp (.map X) H))) := by
    rw [sub2_eq, g_sub3T sp' (up tyT) hH.1 (by omega)]
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, b, hb, none⟩ | ⟨T, b, rfl, -, -, hb, ⟨x, hx⟩, sT⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift tT sD ok (fun b R hb hR => hM b R hb hR)
      (m := m) (by omega) rKs
  · exact absurd only nonly
  all_goals
    have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tT).fields "map" b hb)
    have fbT : MField Ty b := fb.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => subB h) ht
    have eqB : ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = denMF Ty (TDen Nd Ty) b w := fun w =>
      denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
        ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fb w
  · refine ⟨Y, _, H, _, rKt, run, rH m (by omega), rs₂, Or.inl ⟨rfl, bp_true.mpr fun w hw => ?_⟩⟩
    have hn := only.1 w hw
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT, ← eqB] at hw
    refine (hH.2.2 w).mpr ⟨hn, fun x mx => ?_⟩
    rw [hw' x (hH.2.1 x mx)]
    exact (sH w').mpr (fun κ hκ => Or.inl (none w' hw κ ((sk κ).mpr hκ))) x mx
  · refine ⟨Y, _, H, _, rKt, run, rH m (by omega), rs₂, Or.inr ⟨bp_false.mpr fun incl => ?_, T, rfl⟩⟩
    obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT x).mp hx
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT w (b :: lits)
      (fun x mx => (List.mem_cons.mp mx).elim (fun e => e ▸ fbT) (hH.2.1 x))
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    have inX : TDen Nd Tp (.map X) (gwMp fs) := by
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b List.mem_cons_self, ← eqB]
      exact hw
    have hl := ((hH.2.2 _).mp (incl _ inX)).2
    have := (sH w).mp (fun x mx => by rw [← hfs x (List.mem_cons_of_mem _ mx)]; exact hl x mx) κ ((sk κ).mp hκ)
    rw [wκ] at this
    rcases this with h' | ⟨x', e, h'⟩
    · cases h'
    · exact gdw_none sp.gc x' h'

/-- On a static type of a group, `map_get/2` of a single atom agrees with `map_fetch_key/2` of that atom: the same
value type, or `:badkey` with `:error` or with an optional key, or `:badmap` on both. -/
theorem g_get_fetch_key {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → ∃ A gres fres,
      Elixir.Module.Types.Descr.«atom/1» (Term.list [.atom a]) = .ok A ∧
      Elixir.Module.Types.Descr.«map_get/2» (D m) map A = .ok gres ∧
      Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) map (.atom a) = .ok fres ∧
      ((gres = .atom "badmap" ∧ fres = .atom "badmap") ∨ (gres = .atom "error" ∧ fres = .atom "badkey") ∨
        (∃ T O, gres = .tuple #[.atom "ok", T] ∧ fres = .atom "badkey" ∧
          Elixir.Module.Types.Descr.«open_map/1» (D m)
            (Term.list [.tuple #[.atom a, .tuple #[.atom "term", .atom "false"]]]) = .ok O ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) map O = .ok (.atom "false")) ∨
        ∃ T e, gres = .tuple #[.atom "ok", T] ∧ fres = .tuple #[.atom "false", e] ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) T e = .ok (.atom "true")) := by
  obtain ⟨Y, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif [.atom a] [] (by simp) (by simp)
  have keyA : ∀ κ, SplitKey rs neg ds κ ↔ κ = .atom a := fun κ => by
    rw [sk]
    cases κ with
    | atom s => simp [KeysOf]
    | dom k i => simp [KeysOf]
  have rA : Elixir.Module.Types.Descr.«atom/1» (Term.list [.atom a]) = .ok (.map Y) := by
    have rY := (rK Bk (Nat.le_refl _)).1
    cases h : Elixir.Module.Types.Descr.«atom/1» (Term.list [.atom a]) with
    | error e => simp [Elixir.STTDescrProofsTest.«key_type/2», Term.list, h] at rY
    | ok r =>
      simp only [Term.list] at h
      simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», Term.list, h] at rY
      rw [rY]
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_fold_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M₁, hM₁⟩ := get_bound (match map with | .map X => X | _ => []) rs ds neg
  obtain ⟨M₂, hM₂⟩ := fetch_key_bound (match map with | .map X => X | _ => [])
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift⟩ :=
    lev (n + 1) (M₁ + M₂)
  have tyT : Ty map := sub (inF tT)
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  obtain ⟨k, rom, keyk⟩ := open_map_runU a (show Static (.atom "term") from Or.inl rfl)
  have sl := fieldsV_req1 (a := a) sp.gc.ops.term
  have flf := mleaf_field (Or.inl rfl) sl keyk
  have tO : Tp (.map [(.atom "map", .tuple #[.integer k, .atom "open",
      fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]])]) := mapC ⟨_, rfl, descrC_single_map flf⟩
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + 8, fun m hm => ?_⟩
  obtain ⟨-, rKs⟩ := rK m (by omega)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨_, _, _, rA, get_map_term _ _, fetch_map_term _ a, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨gres, grun, ⟨rfl, gnon⟩ | ⟨rfl, gonly, b, hb, gnone⟩ | ⟨T, b, rfl, hT, gonly, hb, -, sT⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift tT sD ok
      (fun b R hb hR => Nat.le_trans (hM₁ b R hb hR) (Nat.le_add_right _ _)) (m := m) (by omega) rKs
  all_goals
    obtain ⟨fres, frun, ⟨rfl, fnon⟩ | ⟨rfl, fonly, b', hb', w₀, hw₀, wa⟩ | ⟨e, b', rfl, he, fonly, hb', s₁, s₂⟩⟩ :=
      g_fetch_key pl sp sp' up tr mapC mono inF sub ops lift tT sD a
        (fun b hb => Nat.le_trans (hM₂ b hb) (Nat.le_add_left _ _)) (m := m) (by omega)
  all_goals first
    | exact absurd fonly gnon
    | exact absurd gonly fnon
    | skip
  · exact ⟨_, _, _, rA, grun, frun, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, _, rA, grun, frun, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  all_goals
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tT).fields "map" b hb)
    have fbT : MField Ty b := fb.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => subB h) ht
    have eqB : ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = denMF Ty (TDen Nd Ty) b w := fun w =>
      denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
        ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fb w
  · -- `:error` and a value at the key: no map of the type.
    exfalso
    obtain ⟨w, hw⟩ := gonly.2
    have hn := gonly.1 w hw
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT, ← eqB] at hw
    obtain ⟨x, hx, -⟩ := s₁ w' hw
    rw [gnone w' hw _ ((keyA _).mpr rfl)] at hx
    cases hx
  · -- A value and an optional key.
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨_, _, _, rA, grun, frun, Or.inr (Or.inr (Or.inl ⟨T, _, rfl, rfl, rom m', ?_⟩))⟩
    rw [sub2_eq, g_sub3T sp' (up tyT) tO (by omega), bp_false.mpr fun hs => ?_]
    · rfl
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT w₀
      [b, .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]]]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    have inX : TDen Nd Tp (.map X) (gwMp fs) := by
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp), ← eqB]
      exact hw₀
    have := ((single_gdw sp'.gc _).mp (hs _ inX)).2
    rw [hfs (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]])
      (by simp), denMF_lit sp.gc (Or.inl rfl) sl keyk, msem_req1] at this
    obtain ⟨x, wa', -⟩ := this
    rw [wa] at wa'
    cases wa'
  · -- The same values.
    refine ⟨_, _, _, rA, grun, frun, Or.inr (Or.inr (Or.inr ⟨T, e, rfl, rfl,
      gT_eq_true sp (sub hT) (sub he) (by omega) fun x => ?_⟩))⟩
    rw [sT]
    constructor
    · rintro ⟨w, hw, κ, hκ, wκ⟩
      obtain rfl := (keyA κ).mp hκ
      obtain ⟨x', wa, hx'⟩ := s₁ w hw
      rw [wκ] at wa
      cases wa
      exact hx'
    · intro hx
      obtain ⟨w, hw, wa⟩ := s₂ x hx
      exact ⟨w, hw, .atom a, (keyA _).mpr rfl, wa⟩

end Elixir.STTDescrProofsTest.Nest
