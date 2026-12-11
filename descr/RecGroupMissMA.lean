module

public import Erlang.program
public import RecGroupMissKU
public import RecGroupPutFetch
public import RecGroupGradDel
public import RecGroupUpdLawsBW
public import RecGroupUpdOldK

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `updated/4` on a static map type of a recursive group. The holders `opt_intersection(map, has_key(a))` are fixed
terms (`holdMA`, chosen from their run at every call depth from a bound on), so a deep invariant covering them makes
them types of the group of a large depth, where `map_put_key/3` runs on them. -/

/-- The key of the literal of `has_key/1`. -/
noncomputable def hkKMA (a : String) : Int :=
  Classical.choose (open_map_runU a (show Static (.atom "term") from Or.inl rfl))

/-- The literal of `has_key/1`. -/
noncomputable abbrev hkLitMA (a : String) : Term :=
  .tuple #[.integer (hkKMA a), .atom "open", fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]]

/-- The type `has_key/1` builds. -/
noncomputable abbrev hkMA (a : String) : Term := .map [(.atom "map", hkLitMA a)]

theorem hk_specMA (a : String) :
    (∀ m, Elixir.Module.Types.Descr.«open_map/1» (D (m + 1))
      (Term.list [.tuple #[.atom a, .tuple #[.atom "term", .atom "false"]]]) = .ok (hkMA a)) ∧ KeyOk (hkLitMA a) :=
  Classical.choose_spec (open_map_runU a (show Static (.atom "term") from Or.inl rfl))

theorem has_key_runMA (a : String) (m : Nat) :
    Elixir.STTDescrProofsTest.«has_key/1» (D (m + 1)) (.atom a) = .ok (hkMA a) := by
  simp [Elixir.STTDescrProofsTest.«has_key/1», Elixir.Module.Types.Descr.«term/0», (hk_specMA a).1 m]

open Classical in
/-- The holder of an atom: the intersection with `has_key/1`, when it is fixed from a bound on. -/
noncomputable def holdMA (map : Term) (a : String) : Term :=
  if h : ∃ c B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«opt_intersection/2» (D m) map (hkMA a) = .ok c then
    Classical.choose h
  else .map []

theorem holdMA_eq {map : Term} {a : String} {c : Term} {B : Nat}
    (h : ∀ m, B ≤ m → Elixir.Module.Types.Descr.«opt_intersection/2» (D m) map (hkMA a) = .ok c) :
    holdMA map a = c := by
  have ex : ∃ c B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«opt_intersection/2» (D m) map (hkMA a) = .ok c :=
    ⟨c, B, h⟩
  unfold holdMA
  rw [dite_eq_left ex]
  obtain ⟨B', h'⟩ := Classical.choose_spec ex
  exact Except.ok.inj ((h' (B + B') (by omega)).symm.trans (h (B + B') (by omega)))

/-- A bound for every element of a list from bounds for each. -/
theorem list_boundMA {α : Type} (P : α → Nat → Prop) (mono : ∀ a M M', P a M → M ≤ M' → P a M')
    (ex : ∀ a, ∃ M, P a M) : ∀ A : List α, ∃ M, ∀ a ∈ A, P a M
  | [] => ⟨0, fun a ma => by cases ma⟩
  | a :: A => by
    obtain ⟨M₁, h₁⟩ := ex a
    obtain ⟨M₂, h₂⟩ := list_boundMA P mono ex A
    refine ⟨M₁ + M₂, fun a' ma => ?_⟩
    rcases List.mem_cons.mp ma with rfl | ma
    · exact mono _ _ _ h₁ (by omega)
    · exact mono _ _ _ (h₂ a' ma) (by omega)

/-- The holders have bounded map fields. -/
theorem hold_boundMA (map : Term) (A : List String) :
    ∃ M, ∀ a ∈ A, ∀ Hs b, holdMA map a = .map Hs → mapLookup Hs (.atom "map") = some b →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M := by
  refine list_boundMA (fun a M => ∀ Hs b, holdMA map a = .map Hs → mapLookup Hs (.atom "map") = some b →
    sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M) (fun a M M' h le Hs b e hb => Nat.le_trans (h Hs b e hb) le)
    (fun a => ?_) A
  cases e : holdMA map a with
  | map Hs =>
    obtain ⟨M, hM⟩ := put_bound Hs
    exact ⟨M, fun Hs' b e' hb => by cases e'; exact hM b hb⟩
  | _ => exact ⟨0, fun Hs b e' => by cases e'⟩

/-- The bridge of a map value of the class one up to the maps over `Ty`. -/
abbrev BrMA (Nd : List Term) (Ty Tp : Term → Prop) (w : GW) (w' : MW GW) : Prop :=
  ∀ x, MField Ty x → dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w'

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))

omit pl in
theorem hk_tdaMA (d : Nat) (a : String) (h : HashD N (· ∈ L) (hkMA a)) : TDA Nd L N (d + 1) (hkMA a) :=
  tda_map (descrC_single_map (mleaf_field (Or.inl rfl) (fieldsV_req1 (tda_term d)) (hk_specMA a).2)) h

omit pl in
theorem top_tdaMA (d : Nat) (h : HashD N (· ∈ L) gMapTop) : TDA Nd L N (d + 1) gMapTop :=
  tda_map (descrC_single_map (Or.inl ⟨_, rfl⟩)) h

include sp sp' up tr

omit up tr in
/-- The bridge between a map value of the class one up and the maps over `Ty`: on map values bridged to `w'`,
`has_key/1` holds the maps with the key. -/
theorem hk_denMA (a : String) {w : GW} {w' : MW GW} (hn : (gptW Tp Nd nodeExp w).1.1 = "map")
    (br : ∀ x, MField Ty x → dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w') :
    TDen Nd Tp (hkMA a) w ↔ ∃ x, w' (.atom a) = some x := by
  have flf : MField Ty (hkLitMA a) := mleaf_field (Or.inl rfl) (fieldsV_req1 sp.gc.ops.term) (hk_specMA a).2
  have hr : mapLookup [(.atom "map", hkLitMA a)] (.atom "map") = some (hkLitMA a) := by simp [mapLookup]
  rw [TDen, gdw_map_iff sp'.gc, hn, hr, br _ flf, denMF_lit sp.gc (Or.inl rfl) (fieldsV_req1 sp.gc.ops.term) (hk_specMA a).2, msem_req1]
  exact ⟨fun ⟨x, h, _⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, h, (tyBase sp.gc).den_term x⟩⟩

omit sp up tr in
/-- A map type with a map field, on bridged map values. -/
theorem field_denMA {Z : List (Term × Term)} {r : Term} (hr : mapLookup Z (.atom "map") = some r) (fr : MField Ty r)
    {w : GW} {w' : MW GW} (hn : (gptW Tp Nd nodeExp w).1.1 = "map")
    (br : ∀ x, MField Ty x → dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w') :
    TDen Nd Tp (.map Z) w ↔ denMF Ty (TDen Nd Ty) r w' = Bool.true := by
  rw [TDen, gdw_map_iff sp'.gc, hn, hr, br r fr]

end

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

omit sp sp' up tr mapC mono sub lift obT fT fN in
/-- The holder of an atom in a static map type of a group, when it is a type of the group: a static map type holding
the maps of the type with the key, fixed from a bound on. -/
theorem g_holderMA {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (h0 : 0 < M) (a : String) (hO : HashD N (· ∈ L) (hkMA a))
    (tH : TDA Nd L N (n + 1) (holdMA (.map X) a)) :
    ∃ Hs, holdMA (.map X) a = .map Hs ∧ mapLookup Hs (.atom "dynamic") = none ∧ TDA Nd L N (n + 1) (.map Hs) ∧
      (∀ m, Kl ≤ m → Elixir.Module.Types.Descr.«opt_intersection/2» (D m) (.map X) (hkMA a) = .ok (.map Hs)) ∧
      ∀ w, TDen Nd Ty (.map Hs) w ↔ TDen Nd Ty (.map X) w ∧ TDen Nd Ty (hkMA a) w := by
  have tO := hk_tdaMA (Nd := Nd) n a hO
  obtain ⟨c, -, rc, sc⟩ := (ops [] 0 h0).opt_interU (inF hX) (inF tO)
  have rc' : ∀ m, Kl ≤ m → Elixir.Module.Types.Descr.«opt_intersection/2» (D m) (.map X) (hkMA a) = .ok c :=
    fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rc m hm
  have e := holdMA_eq rc'
  obtain ⟨C, rfl⟩ := opt_inter_map_out (D Kl) (Or.inr ⟨X, rfl, sD⟩) (Y := [(.atom "map", hkLitMA a)])
    (by simp [mapLookup]) (rc' Kl (Nat.le_refl _))
  rw [e] at tH
  exact ⟨C, e, DescrC.static (tda_succ_fields pl.pk.gc.shape tH), tH, rc', sc⟩

omit mapC mono ops lift obT fT fN in
/-- The maps of a holder: those of the type with the key; an empty holder means no map of the type has it. -/
theorem hold_semMA {X Hs : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X)) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) (tHs : TDA Nd L N (n + 1) (.map Hs)) (a : String)
    (hO : HashD N (· ∈ L) (hkMA a))
    (sem : ∀ w, TDen Nd Ty (.map Hs) w ↔ TDen Nd Ty (.map X) w ∧ TDen Nd Ty (hkMA a) w) :
    ((∀ w, ¬TDen Nd Ty (.map Hs) w) →
      ∀ u, ¬(denMF Ty (TDen Nd Ty) b u = Bool.true ∧ ∃ x, u (.atom a) = some x)) ∧
    ∀ ba, mapLookup Hs (.atom "map") = some ba → ∀ u,
      denMF Ty (TDen Nd Ty) ba u = Bool.true ↔ denMF Ty (TDen Nd Ty) b u = Bool.true ∧ ∃ x, u (.atom a) = some x := by
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have fbT : MField Ty b := mfield_up subB (fieldC_map ((tda_succ_fields pl.pk.gc.shape hX).fields "map" b hb))
  have flf : MField Ty (hkLitMA a) := mleaf_field (Or.inl rfl) (fieldsV_req1 sp.gc.ops.term) (hk_specMA a).2
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  have tyX : Ty (.map X) := sub (inF hX)
  have tyO : Ty (hkMA a) := sub (inF (hk_tdaMA n a hO))
  have tyH : Ty (.map Hs) := sub (inF tHs)
  have pt : ∀ (u : MW GW) (xs : List Term), (∀ x ∈ xs, MField Ty x) → b ∈ xs → hkLitMA a ∈ xs →
      ∃ p : GW, (gptW Tp Nd nodeExp p).1.1 = "map" ∧
        (∀ x ∈ xs, dn "map" (some x) (gptW Tp Nd nodeExp p).1.2 = denMF Ty (TDen Nd Ty) x u) ∧
        (TDen Nd Ty (.map Hs) p ↔ denMF Ty (TDen Nd Ty) b u = Bool.true ∧ ∃ x, u (.atom a) = some x) := by
    intro u xs hxs mb ml
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT u xs hxs
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    refine ⟨gwMp fs, hn, hfs, ?_⟩
    have eX : TDen Nd Tp (.map X) (gwMp fs) ↔ denMF Ty (TDen Nd Ty) b u = Bool.true := by
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b mb]
    have hr : mapLookup [(.atom "map", hkLitMA a)] (.atom "map") = some (hkLitMA a) := by simp [mapLookup]
    have eO : TDen Nd Tp (hkMA a) (gwMp fs) ↔ ∃ x, u (.atom a) = some x := by
      rw [TDen, gdw_map_iff sp'.gc, hn, hr, hfs _ ml,
        denMF_lit sp.gc (Or.inl rfl) (fieldsV_req1 sp.gc.ops.term) (hk_specMA a).2, msem_req1]
      exact ⟨fun ⟨x, h, _⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, h, (tyBase sp.gc).den_term x⟩⟩
    rw [sem, tr tyX, tr tyO, eX, eO]
  constructor
  · rintro emp u ⟨hbu, x, hx⟩
    obtain ⟨p, -, -, hp⟩ := pt u [b, hkLitMA a]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
      (by simp) (by simp)
    exact emp p (hp.mpr ⟨hbu, x, hx⟩)
  · intro ba hba u
    have fba : MField Ty ba :=
      mfield_up subB (fieldC_map ((tda_succ_fields pl.pk.gc.shape tHs).fields "map" ba hba))
    obtain ⟨p, hn, hfs, hp⟩ := pt u [ba, b, hkLitMA a]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> assumption)
      (by simp) (by simp)
    rw [← hp, tr tyH, TDen, gdw_map_iff sp'.gc, hn, hba, hfs ba (by simp)]

omit sp' up tr mapC mono ops lift obT fT fN in
/-- `holding/1` is a type of the group holding the maps with every atom. -/
theorem g_holdingMA (hTop : HashD N (· ∈ L) gMapTop) {m : Nat} (hm : K₀ + K + 3 ≤ m) (A : List String)
    (hO : ∀ a ∈ A, HashD N (· ∈ L) (hkMA a)) :
    ∃ H, Elixir.STTDescrProofsTest.«holding/1» (D (m + 1)) (Term.list (A.map Term.atom)) = .ok H ∧
      TDA Nd L N (n + 1) H ∧ ∀ w, TDen Nd Ty H w ↔ TDen Nd Ty gMapTop w ∧ ∀ a ∈ A, TDen Nd Ty (hkMA a) w := by
  induction A with
  | nil =>
    refine ⟨gMapTop, ?_, top_tdaMA n hTop, fun w => by simp⟩
    simp [Elixir.STTDescrProofsTest.«holding/1», Term.list, Elixir.Module.Types.Descr.«open_map/0»]
  | cons a A ih =>
    obtain ⟨H', rH', tH', sH'⟩ := ih (fun a' m' => hO a' (List.mem_cons_of_mem _ m'))
    have tO := hk_tdaMA (Nd := Nd) n a (hO a List.mem_cons_self)
    obtain ⟨c, tc, rc⟩ := pl.pk.gc.inter tO tH'
    obtain ⟨c', -, rc', sc'⟩ := eld_inter sp.gc (sub (inF tO)) (sub (inF tH'))
    have e : c' = c := Except.ok.inj ((rc' (m + K₀ + K + 3) (by omega)).symm.trans (rc _ (by omega)))
    subst e
    refine ⟨c', ?_, tc, fun w => ?_⟩
    · rw [Elixir.STTDescrProofsTest.«holding/1».eq_def]
      simp only [Term.list, List.map] at rH' ⊢
      simp [has_key_runMA a m, rH', rc (m + 1) (by omega)]
    · rw [TDen, sc', ← TDen, ← TDen, sH']
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩

omit fT fN in
/-- `updates/3` on a static map type of a group holding only maps, whose holders are types of the group: the maps
with an atom of the list set to a value of the type, where some map of the type had it. -/
theorem g_updatesMA {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (only : MOnlyT Nd Tp X) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) {v : Term} (hv : Ty v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (h0 : 0 < M) {m : Nat}
    (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) (A : List String) (hO : ∀ a ∈ A, HashD N (· ∈ L) (hkMA a))
    (hH : ∀ a ∈ A, TDA Nd L N (n + 1) (holdMA (.map X) a))
    (hMH : ∀ a ∈ A, ∀ Hs b', holdMA (.map X) a = .map Hs → mapLookup Hs (.atom "map") = some b' →
      sizeOf b' * (sizeOf b' + 2 ^ sizeOf b' + 1) + 2 ≤ M) :
    ∃ U, Elixir.STTDescrProofsTest.«updates/3» (D (m + 1)) (.map X) (Term.list (A.map Term.atom)) v = .ok U ∧
      Tp U ∧ (∀ w, TDen Nd Tp U w → (gptW Tp Nd nodeExp w).1.1 = "map") ∧
      ∀ w w', (gptW Tp Nd nodeExp w).1.1 = "map" → BrMA Nd Ty Tp w w' →
        (TDen Nd Tp U w ↔ ∃ a ∈ A, PutAt (TDen Nd Ty) v a w' ∧
          ∃ x, denMF Ty (TDen Nd Ty) b (setK a (some x) w') = Bool.true) := by
  induction A with
  | nil =>
    refine ⟨.map [], by simp [Elixir.STTDescrProofsTest.«updates/3», Term.list, Elixir.Module.Types.Descr.«none/0»],
      up sp.gc.ops.none, fun w hw => ?_, fun w w' hn br => ?_⟩
    · rw [TDen, gdw_map_iff sp'.gc] at hw
      simp [mapLookup, dn_none] at hw
    · rw [TDen, gdw_map_iff sp'.gc]
      simp [mapLookup, dn_none]
  | cons a A ih =>
    obtain ⟨U', rU', tU', oU', sU'⟩ := ih (fun a' m' => hO a' (List.mem_cons_of_mem _ m'))
      (fun a' m' => hH a' (List.mem_cons_of_mem _ m')) (fun a' m' => hMH a' (List.mem_cons_of_mem _ m'))
    obtain ⟨Hs, eH, sHs, tHs, rc, sc⟩ := g_holderMA pl inF ops hX sD h0 a
      (hO a List.mem_cons_self) (hH a List.mem_cons_self)
    obtain ⟨hE, hF⟩ := hold_semMA pl sp sp' up tr inF sub hX hb tHs a
      (hO a List.mem_cons_self) sc
    have tyHs : Ty (.map Hs) := sub (inF tHs)
    have tyX : Ty (.map X) := sub (inF hX)
    have emp := g_empty1T sp tyHs (m := m + 1) (by omega)
    have rk := has_key_runMA a m
    rw [Elixir.STTDescrProofsTest.«updates/3».eq_def]
    simp only [Term.list, List.map] at rU' ⊢
    by_cases ne : ∀ w, ¬TDen Nd Ty (.map Hs) w
    · rw [bp_true.mpr ne] at emp
      refine ⟨U', ?_, tU', oU', fun w w' hn br => ?_⟩
      · simp [rk, rc (m + 1) (by omega), emp, boolAtom, rU']
      · rw [sU' w w' hn br]
        constructor
        · rintro ⟨a', ma, h⟩; exact ⟨a', List.mem_cons_of_mem _ ma, h⟩
        · rintro ⟨a', ma, h⟩
          rcases List.mem_cons.mp ma with rfl | ma
          · obtain ⟨-, x, hx⟩ := h
            exact absurd ⟨hx, x, by simp [setK]⟩ (hE ne _)
          · exact ⟨a', ma, h⟩
    · rw [bp_false.mpr ne] at emp
      obtain ⟨w₀, hw₀⟩ : ∃ w, TDen Nd Ty (.map Hs) w :=
        Classical.byContradiction fun h => ne fun w hw => h ⟨w, hw⟩
      have onlyH : MOnlyT Nd Tp Hs :=
        ⟨fun w hw => only.1 w ((tr tyX w).mp ((sc w).mp ((tr tyHs w).mpr hw)).1), w₀, (tr tyHs w₀).mp hw₀⟩
      obtain ⟨res, run, ⟨-, no⟩ | ⟨Ya, ba, rfl, -, hba, -, pa⟩⟩ :=
          exU_at (g_put_map pl sp sp' up tr mapC mono inF sub ops lift
            obT tHs sHs a hv sv (fun b' hb' => hMH a List.mem_cons_self Hs b' eH hb')) (m := m + 1) (by omega)
      · exact absurd onlyH no
      obtain ⟨c, tc, rcU, scU⟩ := eld_union sp'.gc (putField_tp sp up mapC pa) tU'
      obtain ⟨r, fr, eY, sr⟩ := pa
      have hYa : ∀ w w', (gptW Tp Nd nodeExp w).1.1 = "map" → BrMA Nd Ty Tp w w' →
          (TDen Nd Tp Ya w ↔ denMF Ty (TDen Nd Ty) r w' = Bool.true) := fun w w' hn br => by
        rcases eY with rfl | ⟨rfl, emp'⟩
        · exact field_denMA sp' (by simp [mapLookup]) fr hn br
        · rw [TDen, gdw_map_iff sp'.gc, hn, emp' w']
          simp [mapLookup, dn_none]
      refine ⟨c, ?_, tc, fun w hw => ?_, fun w w' hn br => ?_⟩
      · simp [rk, rc (m + 1) (by omega), emp, boolAtom, run, Erlang.erlang.«element/2», rU', rcU (m + 1) (by omega)]
      · rcases (scU w).mp hw with h | h
        · rcases eY with rfl | ⟨rfl, -⟩
          · exact ((single_gdw sp'.gc w).mp h).1
          · rw [gdw_map_iff sp'.gc] at h
            simp [mapLookup, dn_none] at h
        · exact oU' w h
      · rw [TDen, scU, ← TDen, ← TDen, sU' w w' hn br, hYa w w' hn br, sr]
        have e : ∀ o, denMF Ty (TDen Nd Ty) ba (setK a o w') = Bool.true ↔
            ∃ x, o = some x ∧ denMF Ty (TDen Nd Ty) b (setK a (some x) w') = Bool.true := fun o => by
          rw [hF ba hba]
          cases o with
          | none => simp [setK]
          | some x => simp [setK]
        simp only [e]
        constructor
        · rintro (⟨p, o, x, rfl, h⟩ | ⟨a', ma, h⟩)
          · exact ⟨a, List.mem_cons_self, p, x, h⟩
          · exact ⟨a', List.mem_cons_of_mem _ ma, h⟩
        · rintro ⟨a', ma, p, x, h⟩
          rcases List.mem_cons.mp ma with rfl | ma
          · exact Or.inl ⟨p, some x, x, rfl, h⟩
          · exact Or.inr ⟨a', ma, p, x, h⟩

omit fT fN in
/-- `updated/4` on a static map type of a group holding only maps, whose holders are types of the group: the maps the
update of the atoms with `:keep` or `:reject` gives. -/
theorem g_updatedMA {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (only : MOnlyT Nd Tp X) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) {v : Term} (hv : Ty v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (h0 : 0 < M) {m : Nat}
    (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) (hTop : HashD N (· ∈ L) gMapTop) (A : List String)
    (hO : ∀ a ∈ A, HashD N (· ∈ L) (hkMA a)) (hH : ∀ a ∈ A, TDA Nd L N (n + 1) (holdMA (.map X) a))
    (hMH : ∀ a ∈ A, ∀ Hs b', holdMA (.map X) a = .map Hs → mapLookup Hs (.atom "map") = some b' →
      sizeOf b' * (sizeOf b' + 2 ^ sizeOf b' + 1) + 2 ≤ M) (keep : Bool) :
    ∃ U, Elixir.STTDescrProofsTest.«updated/4» (D (m + 1)) (.map X) (Term.list (A.map Term.atom)) v (modeT keep) =
        .ok U ∧
      Tp U ∧ (∀ w, TDen Nd Tp U w → (gptW Tp Nd nodeExp w).1.1 = "map") ∧
      ∀ w w', (gptW Tp Nd nodeExp w).1.1 = "map" → BrMA Nd Ty Tp w w' →
        (TDen Nd Tp U w ↔
          ∃ a ∈ A, KeepSemM (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) v keep a w') := by
  obtain ⟨U, rU, tU, oU, sU⟩ := g_updatesMA pl sp sp' up tr mapC mono inF sub ops lift obT hX sD only hb hv sv h0
    hm A hO hH hMH
  cases keep
  · refine ⟨U, by simpa [Elixir.STTDescrProofsTest.«updated/4», modeT] using rU, tU, oU, fun w w' hn br => ?_⟩
    rw [sU w w' hn br]
    simp [KeepSemM]
  · obtain ⟨H, rH, tH, sH⟩ := g_holdingMA pl sp inF sub hTop (m := m) (by omega)
      A hO
    obtain ⟨c, hc, rc, sc⟩ := (ops [] 0 h0).opt_diffU (inF hX) (inF tH)
    obtain ⟨u, tu, ru, su⟩ := eld_union sp'.gc tU (up (sub hc))
    have tyX : Ty (.map X) := sub (inF hX)
    have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
    have fbT : MField Ty b := mfield_up subB (fieldC_map ((tda_succ_fields pl.pk.gc.shape hX).fields "map" b hb))
    refine ⟨u, ?_, tu, fun w hw => ?_, fun w w' hn br => ?_⟩
    · simp [Elixir.STTDescrProofsTest.«updated/4», modeT, rU, rH, Elixir.Module.Types.Descr.«opt_difference/2»,
        rc (m + 1) (by omega), ru (m + 1) (by omega)]
    · rcases (su w).mp hw with h | h
      · exact oU w h
      · exact only.1 w ((tr tyX w).mp ((sc w).mp ((tr (sub hc) w).mpr h)).1)
    · have eX : TDen Nd Ty (.map X) w ↔ denMF Ty (TDen Nd Ty) b w' = Bool.true :=
        (tr tyX w).trans (field_denMA sp' hb fbT hn br)
      have eT : TDen Nd Ty gMapTop w := (tr (sub (inF (top_tdaMA (Nd := Nd) n hTop))) w).mpr
        ((tden_mapTop sp'.gc w).mpr hn)
      have eO : ∀ a, HashD N (· ∈ L) (hkMA a) → (TDen Nd Ty (hkMA a) w ↔ ∃ x, w' (.atom a) = some x) := fun a ha =>
        (tr (sub (inF (hk_tdaMA (Nd := Nd) n a ha))) w).trans (hk_denMA sp sp' a hn br)
      have scw : TDen Nd Ty c w ↔ TDen Nd Ty (.map X) w ∧ ¬TDen Nd Ty H w := sc w
      have shw : TDen Nd Ty H w ↔ TDen Nd Ty gMapTop w ∧ ∀ a ∈ A, TDen Nd Ty (hkMA a) w := sH w
      rw [TDen, su, ← TDen, ← TDen, sU w w' hn br, ← tr (sub hc) w, scw, eX, shw]
      have eH : (TDen Nd Ty gMapTop w ∧ ∀ a ∈ A, TDen Nd Ty (hkMA a) w) ↔ ∀ a ∈ A, ∃ x, w' (.atom a) = some x :=
        ⟨fun ⟨_, h⟩ a ma => (eO a (hO a ma)).mp (h a ma), fun h => ⟨eT, fun a ma => (eO a (hO a ma)).mpr (h a ma)⟩⟩
      rw [eH]
      simp only [KeepSemM, true_and]
      constructor
      · rintro (⟨a, ma, h⟩ | ⟨hx, hn'⟩)
        · exact ⟨a, ma, Or.inl h⟩
        · obtain ⟨a, ma, ha⟩ : ∃ a ∈ A, w' (.atom a) = none := Classical.byContradiction fun hc => hn' fun a ma => by
            cases e : w' (.atom a) with
            | none => exact absurd ⟨a, ma, e⟩ hc
            | some x => exact ⟨x, rfl⟩
          exact ⟨a, ma, Or.inr ⟨ha, hx⟩⟩
      · rintro ⟨a, ma, h | ⟨hn', hx⟩⟩
        · exact Or.inl ⟨a, ma, h⟩
        · exact Or.inr ⟨hx, fun hall => by obtain ⟨x, hx'⟩ := hall a ma; rw [hn'] at hx'; cases hx'⟩

end

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `map_update/5` for `:keep` and `:reject` of a non-empty static value at a static key type, on a static map type
of a group, returns; `:badmap` only on types not only of maps. -/
theorem g_update_okMA {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rk Ds : List String} {neg : Term}
    (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) :
    ∃ r, Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") = .ok r ∧
      (r = .atom "badmap" → ¬MOnlyT Nd Tp X) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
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
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        Lynx.Term.getMapKeys, modeT, keepOp]
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        getMapKeys_single, sZ, modeT, keepOp]
  rw [upd]
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sD]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    refine ⟨.atom "badmap", ?_, fun _ ⟨h₁, w, hw⟩ => ?_⟩
    · simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
    · have hn := h₁ w hw
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
      cases hw
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 10) (by omega)
    have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
        TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    have only : MOnlyT Nd Tp X → (∀ w, ¬TDen Nd Tp (.map (rmM X)) w) ∧
        ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
      rintro ⟨h₁, w, hw⟩
      refine ⟨fun v hv => ((sR v).mp hv).2 (h₁ v ((sR v).mp hv).1), ?_⟩
      have hn := h₁ w hw
      obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hw
      exact ⟨w', hw⟩
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 10)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_split (den := TDen Nd Ty) ob fb ok
      obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem (Q := fun _ _ => True)
          (s := splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (op := keepOp v keep) (f₁ := .atom "true")
          (f₂ := .atom "true") hNa (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
            obtain ⟨T, Y, er, f, e, -⟩ := upd_dnf_krBW ob' mz obT' mono sub fT fN opsA inB cv subcB
              (n := k + 4) (by omega) hv sv' vne keep b fb lines hl hne (fun w => by rw [← cv fb w]; exact inB' w) ok nr
              hneg (fun kk h0 hR => by
                refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMo b R₀ hb rR₀))
                have : kk = R₀.length := by
                  rcases ok.hneg with e | ⟨N', e⟩
                  · subst e; rw [h0 rfl]
                    have := rR₀ 0
                    simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
                    cases R₀ with
                    | nil => rfl
                    | cons _ _ => simp [Term.list] at this
                  · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
                subst this
                unfold updBoundBW; omega)
            exact ⟨T, Y, er, f, e, trivial⟩)
      rcases hres with ⟨rfl, emp⟩ | ⟨T, Y, er, f, rfl, -, -⟩
      · refine ⟨.atom "badmap", ?_, fun _ h => ?_⟩
        · simp [key, mo, rs', Lynx.Except.andAlso,
            Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only h
          rw [emp w] at hw
          cases hw
      · simp only [key, mo, rs', Lynx.Except.andAlso]
        simp
        split <;> exact ⟨_, rfl, fun h => by cases h⟩
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", ?_, fun _ h => restE (only h).1⟩
      simp [key, mo, Lynx.Except.andAlso, boolAtom,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]

end

/-- The split of the type of a non-empty list of atoms: exactly those atoms, required, without duplicates. -/
theorem atoms_splitMA (A : List String) (hA : A ≠ []) :
    ∃ (Yk : List (Term × Term)) (rk : List String) (Bk : Nat),
      (∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Yk) =
        .ok (splitT (rk.map Term.atom) (.atom "nil") (([] : List String).map Term.atom))) ∧
      SplitOk (rk.map Term.atom) (.atom "nil") (([] : List String).map Term.atom) ∧ (∀ s, s ∈ rk ↔ s ∈ A) ∧
      rk.Nodup ∧ rk ≠ [] ∧ Elixir.Module.Types.Descr.«atom/1» (Term.list (A.map Term.atom)) = .ok (.map Yk) := by
  have ha : ∀ a ∈ A.map Term.atom, ∃ s, a = .atom s := fun a ma => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ma; exact ⟨s, rfl⟩
  obtain ⟨Yk, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif (A.map Term.atom) [] ha (by simp)
  have ds0 : ds = [] := by
    cases ds with
    | nil => rfl
    | cons d rest =>
      exfalso
      obtain ⟨s, hs, rfl⟩ := ok.hds d List.mem_cons_self
      by_cases sa : s = "atom"
      · subst sa
        obtain ⟨N', rfl⟩ := ok.hatom.mp List.mem_cons_self
        obtain ⟨c, hc⟩ := fresh_str (A ++ keyStrs N')
        have := (sk (.atom c)).mp (Or.inr ⟨N', rfl, lookup_fresh' fun m => hc (List.mem_append_right _ m)⟩)
        simp only [KeysOf, List.mem_map, Term.atom.injEq, exists_eq_right, List.not_mem_nil, or_false] at this
        exact hc (List.mem_append_left _ this)
      · obtain ⟨k, rfl⟩ := domKind_of hs sa
        have := (sk (.dom k 0)).mp List.mem_cons_self
        simp [KeysOf] at this
  subst ds0
  have neg0 : neg = .atom "nil" := by
    rcases ok.hneg with e | ⟨N', e⟩
    · exact e
    · have := ok.hatom.mpr ⟨N', e⟩; simp at this
  subst neg0
  obtain ⟨rk, rfl⟩ := atoms_of ok.hrs
  have mem : ∀ s, s ∈ rk ↔ s ∈ A := fun s => by
    have := sk (.atom s)
    simp only [SplitKey, KeysOf, List.mem_map, Term.atom.injEq, exists_eq_right, List.not_mem_nil, or_false] at this
    simpa using this
  have rA : Elixir.Module.Types.Descr.«atom/1» (Term.list (A.map Term.atom)) = .ok (.map Yk) := by
    have rY := (rK Bk (Nat.le_refl _)).1
    obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
      cases A with
      | nil => exact absurd rfl hA
      | cons a A' => exact ⟨a, A', rfl⟩
    cases h : Elixir.Module.Types.Descr.«atom/1» (Term.list ((a :: A').map Term.atom)) with
    | error e =>
      simp only [Term.list, List.map] at h rY
      simp [Elixir.STTDescrProofsTest.«key_type/2», h] at rY
    | ok r =>
      simp only [Term.list, List.map] at h rY ⊢
      simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», h] at rY
      first | rw [rY] | rw [← rY] | simp [rY]
  have hrk : rk ≠ [] := fun e => by
    obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ hA
    have := (mem a).mpr ma
    rw [e] at this; cases this
  -- No duplicates, by the split of the same key type over the levels of a node.
  obtain ⟨Y', rY', dY'⟩ := key_type_run (t := .nil) (n := 0) (A.map Term.atom) [] ha (by simp)
  have eY := (rK (Bk + (level .nil 0).K + 24) (by omega)).1.symm.trans (rY' _ (by omega))
  simp only [Except.ok.injEq, Term.map.injEq] at eY
  subst eY
  have nd := split_nodup (t := .nil) (n := 0) dY'.de (m := Bk + 1) ((rK (Bk + 1 + 1) (by omega)).2)
  exact ⟨Yk, rk, Bk, fun m hm => (rK m hm).2, ok, mem, (List.pairwise_map.mp nd).imp fun h e => h (by rw [e]), hrk, rA⟩

/-- `map_update/5` with `:keep` or `:reject` of a non-empty static value at the type of a non-empty list of atoms, on
static types with arrows of a group: unless the put gives `:badmap`, the update gives the errors of the atoms some map
lacks (as `lacking/2` lists them), and when some atom no map lacks, the values `map_get/2` selects as old values and
the maps `updated/4` gives. -/
theorem g_update_missing_atomsMA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (cm : Canonical map) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (A : List String)
    (hA : A ≠ []) :
    ∃ B, ∀ m, B ≤ m → ∃ Kt, Elixir.Module.Types.Descr.«atom/1» (Term.list (A.map Term.atom)) = .ok Kt ∧
      ∃ rk : List String, rk.Nodup ∧ (∀ s, s ∈ rk ↔ s ∈ A) ∧
      ∃ r₁, Elixir.Module.Types.Descr.«map_put/3» (D m) map Kt value = .ok r₁ ∧
      (r₁ = .atom "badmap" ∨ ∃ lk : String → Bool,
        Elixir.STTDescrProofsTest.«lacking/2» (D m) map (Term.list (A.map Term.atom)) =
          .ok (Term.list ((A.filter lk).map fun a => Term.tuple #[.atom "badkey", .atom a])) ∧
        ∀ keep : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
          ∃ r, Elixir.Module.Types.Descr.«map_update/5» (D m) map Kt value (modeT keep) (.atom "true") = .ok r ∧
            ((r = .tuple #[.atom "error", errsKU rk lk] ∧ ∀ a ∈ A, lk a = Bool.true) ∨
              ∃ T Y G T' U, r = .tuple #[T, Y, errsKU rk lk] ∧ (∃ a ∈ A, lk a = Bool.false) ∧
                Elixir.Module.Types.Descr.«map_get/2» (D m) map Kt = .ok G ∧ «got/1» G = .ok T' ∧
                Elixir.Module.Types.Descr.«equal?/2» (D m) T T' = .ok (.atom "true") ∧
                Elixir.STTDescrProofsTest.«updated/4» (D m) map (Term.list (A.map Term.atom)) value (modeT keep) =
                  .ok U ∧
                Elixir.Module.Types.Descr.«equal?/2» (D m) Y U = .ok (.atom "true"))) := by
  classical
  obtain ⟨Yk, rk, Bk, rS, ok, mem, ndk, hrk, rA⟩ := atoms_splitMA A hA
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ :=
    group_put_setupX cn rn ([map, value, gMapTop] ++ A.map hkMA ++ A.map (holdMA map))
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  have hTop : HashD N (· ∈ L) gMapTop := hx _ (by simp)
  have hO : ∀ a ∈ A, HashD N (· ∈ L) (hkMA a) := fun a ma =>
    hx _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ma)))
  have hHh : ∀ a ∈ A, HashD N (· ∈ L) (holdMA map a) := fun a ma =>
    hx _ (List.mem_append_right _ (List.mem_map_of_mem ma))
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, rA, rk, ndk, mem, _, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
  -- The holders are types of the group from a depth on.
  obtain ⟨-, -, Kl₁, -, -, Ty₁, Tp₁, F₁, -, -, up₁, -, -, -, -, -, inF₁, sub₁, -, ops₁, -, -, Bz, top⟩ :=
    lev (n + 1 + 1) 1
  have tdH : ∀ a ∈ A, ∀ j, Bz ≤ j → TDA Nd L N j (holdMA (.map X) a) := by
    intro a ma j hj
    obtain ⟨c, hc, rc, -⟩ := (ops₁ [] 0 (by omega)).opt_interU (inF₁ tM) (inF₁ (hk_tdaMA (n + 1) a (hO a ma)))
    have rc' : ∀ m, Kl₁ ≤ m → Elixir.Module.Types.Descr.«opt_intersection/2» (D m) (.map X) (hkMA a) = .ok c :=
      fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rc m hm
    have e := holdMA_eq rc'
    have hh := hHh a ma
    rw [e] at hh ⊢
    exact (top j hj).1 (up₁ (sub₁ hc)) hh
  -- The levels of depth `J`, covering the map, the value and the holders.
  obtain ⟨K₀, pl⟩ := pkL (Bz + n + 1)
  obtain ⟨M₁, hM₁⟩ := dput_bound X rk.length
  obtain ⟨M₂, hM₂⟩ := old_boundUG X rk [] (.atom "nil")
  obtain ⟨M₃, hM₃⟩ := get_bound X (rk.map Term.atom) (([] : List String).map Term.atom) (.atom "nil")
  obtain ⟨M₄, hM₄⟩ := kr_boundBW X rk [] (.atom "nil")
  obtain ⟨M₅, hM₅⟩ := put_bound X
  obtain ⟨M₆, hM₆⟩ := hold_boundMA (.map X) A
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT, -⟩ :=
    lev (Bz + n + 1 + 1) (M₁ + M₂ + M₃ + M₄ + 2 * M₅ + rk.length + M₆ + 1)
  have tX : TDA Nd L N (Bz + n + 1 + 1) (.map X) := tda_mono (by omega) tM
  have tVJ : TDA Nd L N (Bz + n + 1) value := tda_mono (by omega) tV
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tVJ))
  have tH : ∀ a ∈ A, TDA Nd L N (Bz + n + 1 + 1) (holdMA (.map X) a) := fun a ma => tdH a ma _ (by omega)
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm => ⟨_, rA, rk, ndk, mem, ?_⟩⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk := rS (m' + 1) (by omega)
  obtain ⟨r₁, r₂, run₁, -, ⟨rfl, -, -⟩ | ⟨-, -, rk0⟩ | ⟨-, -, -, b, -, -, onlyX, hb, -, -, -, -, -⟩⟩ :=
    g_update_put_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sD (rk := rk) (Ds := []) tVJ svV ok
      (fun N' (e : Term.atom "nil" = .map N') => by cases e) (fun N' (e : Term.atom "nil" = .map N') => by cases e)
      (fun b hb => by have := hM₁ b hb; omega)
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) hk
  · exact ⟨_, run₁, Or.inl rfl⟩
  · exact absurd rk0 hrk
  let lk : String → Bool := fun a =>
    decide (∃ w, denMF (TDA Nd L N (Bz + n + 1)) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none)
  have hlk : ∀ a, lk a = Bool.true ↔
      ∃ w, denMF (TDA Nd L N (Bz + n + 1)) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none := fun a => by
    simp [lk]
  refine ⟨_, run₁, Or.inr ⟨lk, g_lackingKU pl sp sp' up tr mapC inF sub tX onlyX hb lk hlk
    (Kl := Kl) (m := m') (by omega) A, fun keep hne => ?_⟩⟩
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty value w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  obtain ⟨r, run, nb⟩ := g_update_okMA pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sD tVJ vne svV keep ok
    (fun N' (e : Term.atom "nil" = .map N') => by cases e) (fun N' (e : Term.atom "nil" = .map N') => by cases e)
    (fun b R hb hR => by have := hM₄ b R hb hR; omega) (m := m' + 1) (by omega) hk
  refine ⟨r, run, ?_⟩
  rcases g_update_atoms_errKU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sD rk tVJ vne svV keep lk
      (fun b' hb' a => by rw [hb] at hb'; cases hb'; exact hlk a)
      (fun b' hb' => by have := hM₅ b' hb'; omega) (m := m' + 1) (by omega) hk run with
    rfl | ⟨b', -, hb', T, Y, f, hr, hf⟩
  · exact absurd onlyX (nb rfl)
  rw [hb] at hb'
  cases hb'
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Some atom no map lacks: the old values and the updated maps.
    right
    obtain ⟨a₀, ma₀, la₀⟩ := hf.mp rfl
    have lk₀ : lk a₀ = Bool.false := by simp only [lk, decide_eq_false_iff_not]; exact la₀
    -- The old values, by `map_update/5` asking for them.
    obtain ⟨hT, sT⟩ : F (M₁ + M₂ + M₃ + M₄ + 2 * M₅ + rk.length + M₆ + 1) T ∧
        ∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N (Bz + n + 1)) (TDen Nd Ty) b w = Bool.true ∧
          ∃ κ, SplitKey (rk.map Term.atom) (.atom "nil") (([] : List String).map Term.atom) κ ∧ w κ = some x := by
      rcases g_update_keep_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sD tVJ vne svV keep ok
          (fun N' (e : Term.atom "nil" = .map N') => by cases e)
          (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) hk run with
        e | ⟨er', e⟩ | ⟨T', Y', er', b', e, -, hb', hT', sT'⟩
      · cases e
      · simp at e
      · obtain ⟨rfl, -, -⟩ : T = T' ∧ Y = Y' ∧ errsKU rk lk = er' := by simpa using e
        rw [hb] at hb'
        cases hb'
        exact ⟨hT', sT'⟩
    -- The updated maps, by `map_update/5` and by `updated/4`.
    obtain ⟨U, rU, tU, oU, sU⟩ := g_updatedMA pl sp sp' up tr mapC mono inF sub ops lift obT tX sD onlyX hb tyV
      svV (by omega) (m := m') (by omega) hTop A hO tH (fun a ma Hs b' e hb' => by have := hM₆ a ma Hs b' e hb'; omega) keep
    obtain ⟨Dm, hDm, mY⟩ : ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ ([] : List String) ∧ (keep = Bool.true ∨
        KindHeld (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) d)) ∧
        MapsY Ty (TDen Nd Ty) Y (UpdSemKR (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rk
          (.atom "nil") Dm value keep) := by
      rcases g_update_krBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sD tVJ vne svV keep ok
          (fun N' (e : Term.atom "nil" = .map N') => by cases e) (fun N' (e : Term.atom "nil" = .map N') => by cases e)
          (fun b R hb hR => by have := hM₄ b R hb hR; omega) (m := m' + 1) (by omega) hk run with
        e | ⟨er', e⟩ | ⟨T₂, Y₂, er₂, b₂, e, -, hb₂, -, Dm, hDm, mY⟩
      · cases e
      · simp at e
      · obtain ⟨-, rfl, -⟩ : T = T₂ ∧ Y = Y₂ ∧ errsKU rk lk = er₂ := by simpa using e
        rw [hb] at hb₂
        cases hb₂
        exact ⟨Dm, hDm, mY⟩
    have dm0 : Dm = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd => by simpa using (hDm d).mp hd
    subst dm0
    have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
    have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
    have tY : Tp Y := by
      rcases mY with ⟨rfl, -⟩ | ⟨r, rfl, fr, -⟩
      · exact up sp.gc.ops.none
      · exact mapC ⟨_, rfl, descrC_single_map fr⟩
    have eS : ∀ w', UpdSemKR (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rk (.atom "nil") []
        value keep w' ↔ ∃ a ∈ A, KeepSemM (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) value keep a w' :=
      fun w' => by
        unfold UpdSemKR
        constructor
        · rintro (⟨-, ⟨a, ma, h⟩ | ⟨ne, -⟩⟩ | ⟨N', e, -⟩)
          · exact ⟨a, (mem a).mp ma, h⟩
          · exact absurd rfl ne
          · cases e
        · rintro ⟨a, ma, h⟩
          exact Or.inl ⟨rfl, Or.inl ⟨a, (mem a).mpr ma, h⟩⟩
    have eqY : Elixir.Module.Types.Descr.«equal?/2» (D (m' + 1)) Y U = .ok (.atom "true") := by
      refine gT_eq_true sp' tY tU (m := m' + 1) (by omega) fun w => ?_
      by_cases hn : (gptW Tp Nd nodeExp w).1.1 = "map"
      · obtain ⟨w', br⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT hn
        rw [sU w w' hn br, ← eS w']
        rcases mY with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
        · constructor
          · intro h
            rw [TDen, gdw_map_iff sp'.gc] at h
            simp [mapLookup, dn_none] at h
          · intro h; exact absurd h (emp w')
        · rw [field_denMA sp' (by simp [mapLookup]) fr hn br, sr]
      · constructor
        · intro h
          rcases mY with ⟨rfl, -⟩ | ⟨r, rfl, -, -⟩
          · rw [TDen, gdw_map_iff sp'.gc] at h
            simp [mapLookup, dn_none] at h
          · exact absurd ((single_gdw sp'.gc w).mp h).1 hn
        · intro h; exact absurd (oU w h) hn
    -- The values `map_get/2` selects.
    obtain ⟨G, runG, ⟨-, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', -, sT'⟩⟩ :=
      g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tX sD ok
        (fun b R hb hR => by have := hM₃ b R hb hR; omega) (m := m' + 1) (by omega) hk
    · exact absurd onlyX nG
    · rw [hb] at hb'
      cases hb'
      refine ⟨T, Y, _, .map [], U, rfl, ⟨a₀, (mem a₀).mp ma₀, lk₀⟩, runG,
        by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_, rU, eqY⟩
      refine gT_eq_true sp (sub hT) (sub (fN 0)) (m := m' + 1) (by omega) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT x).mp hx
        rw [noKey w hw κ hκ] at wκ
        cases wκ
      · exact absurd hx (obT.den_none x)
    · rw [hb] at hb'
      cases hb'
      refine ⟨T, Y, _, T', U, rfl, ⟨a₀, (mem a₀).mp ma₀, lk₀⟩, runG, by simp [«got/1», pure, Except.pure], ?_, rU,
        eqY⟩
      exact gT_eq_true sp (sub hT) (sub hT') (m := m' + 1) (by omega) fun x => by rw [sT, sT']
  · -- Every atom some map lacks: an error.
    left
    refine ⟨rfl, fun a ma => ?_⟩
    cases e : lk a
    · exact absurd (hf.mpr ⟨a, (mem a).mpr ma, fun h => by rw [(hlk a).mpr h] at e; cases e⟩) (by simp)
    · rfl

end Elixir.STTDescrProofsTest.Nest
