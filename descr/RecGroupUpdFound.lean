module

public import Erlang.program
public import RecGroupUpdFlag

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Whether `map_update/5` with `:keep` and `:reject` finds the keys of a key type without named atoms, on the static
types of a recursive group: an error exactly when `map_get/2` selects no value. The key types `unnamed_keys?/2` accepts
split into no required atoms (`g_unnamedUG`), from the atom types `atom/0` and `atom/1` of the group's classes. -/

section
variable {Nd L : List Term} {N : Nat}

/-- `atom/0` is a type of every level of a group. -/
theorem atom0_tdaUG (j : Nat) :
    TDA Nd L N (j + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) := by
  refine single_tdaT (j := j) (Or.inr (Or.inl ⟨rfl, ⟨Bool.false, [], rfl, by simp [Lynx.Sets.elements?]⟩, .atom "a",
    by simp [amemV, mapLookup]⟩)) ?_
  refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
  simp at mx
  rcases mx with rfl | rfl
  · exact .atom _
  · exact .map _ (fun e me => by simp at me) (fun e me => by simp at me) (fun e me => by simp at me)

/-- `atom/1` on a non-empty list of atoms is a type of every level of a group holding exactly those atoms. -/
theorem atoms_tdaUG (j : Nat) (A : List Term) (ha : ∀ a ∈ A, ∃ s, a = .atom s) (hne : A ≠ []) :
    ∃ Y, Elixir.Module.Types.Descr.«atom/1» (Term.list A) = .ok (.map Y) ∧ TDA Nd L N (j + 1) (.map Y) ∧
      ∀ q, amemV (mapLookup Y (.atom "atom")) q = Bool.true ↔ q ∈ A := by
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, A = a :: rest := by
    cases A with
    | nil => exact absurd rfl hne
    | cons a rest => exact ⟨a, rest, rfl⟩
  let S := mapPutAll [] ((a :: rest).map (·, Term.nil))
  have hS : ∀ q, (mapLookup S q).isSome = Bool.true ↔ q ∈ a :: rest := by
    intro q
    have := lookup_nil_pairs (a :: rest).reverse (fun x mx => ha x (List.mem_reverse.mp mx)) q
    rw [List.mem_reverse] at this
    have nil : mapLookup ([] : List (Term × Term)) q = none := rfl
    simp only [S]
    rw [mapLookup_mapPutAll, ← List.map_reverse, nil, Option.or_none, this]
  have keyS : ∀ e ∈ S, ∃ s, e.1 = .atom s := fun e me =>
    ha e.1 ((hS e.1).mp ((mapLookup_isSome S e.1).mpr ⟨e, me, compareExact_self _⟩))
  have valS : ∀ e ∈ S, e.2 = .nil := fun e me => by
    rcases mem_mapPutAll me with h | ⟨p, mp, he⟩
    · cases h
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp mp
      exact he
  have set : Lynx.Sets.elements? (.map S) = some S := by
    simp only [Lynx.Sets.elements?, List.all_eq_true]
    rw [ite_eq_left_iff.mpr fun h => absurd ?_ h]
    intro e me
    rw [valS e (mem_of_mem_mapEntries me)]
  refine ⟨[(.atom "atom", .tuple #[.atom "union", .map S])], ?_, ?_, fun q => ?_⟩
  · have pl : Term.properList? (Term.cons a (Term.list rest)) = some (a :: rest) := Term.properList?_list (a :: rest)
    simp only [Term.list] at pl ⊢
    simp [Elixir.Module.Types.Descr.«atom/1», Elixir.Module.Types.Descr.«atom_new/1», Erlang.erlang.«is_list/1»,
      Erlang.sets.«from_list/2», Erlang.sets.«from_list/1», pl]
    rfl
  · refine single_tdaT (j := j) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, S, rfl, set⟩, a, ?_⟩)) ?_
    · simp [amemV, (hS a).mpr List.mem_cons_self]
    · refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
      simp at mx
      rcases mx with rfl | rfl
      · exact .atom _
      · refine .map _ (fun e me => ?_) (fun e me => ?_) (fun e me i hi => ?_)
        · obtain ⟨s, hs⟩ := keyS e me
          rw [hs]; exact .atom _
        · rw [valS e me]; exact .nil
        · obtain ⟨s, hs⟩ := keyS e me
          rw [hs] at hi; cases hi
  · have lk : mapLookup [(Term.atom "atom", Term.tuple #[.atom "union", .map S])] (.atom "atom") =
        some (.tuple #[.atom "union", .map S]) := by simp [mapLookup]
    rw [lk]
    exact hS q

end

/-- A key type `unnamed_keys?/2` accepts, of a level of a group, splits into no required atoms: it holds no atom,
every atom, or every atom but those of a list, while required atoms are finitely many. -/
theorem g_unnamedUG {Nd L : List Term} {N d K₀ : Nat} (pk : GPkg Nd L N (d + 1) K₀)
    {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
    (inF : ∀ {a}, TDA Nd L N (d + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
    (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
    (lift : ∀ {x}, TDA Nd L N (d + 1) x → ∀ w, GDen Nd L N (d + 1) x w ↔ TDen Nd Ty x w) (hM : 0 < M)
    {key atoms : Term} (tk : TDA Nd L N (d + 1) key) {rs : List Term} {neg : Term} {ds : List Term}
    (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = [])
    (sk : ∀ κ, SplitKey rs neg ds κ ↔ GKeyD Nd L N (d + 1) key κ) {m : Nat} (hm : K₀ + 3 + K + Kl ≤ m)
    (h : Elixir.STTDescrProofsTest.«unnamed_keys?/2» (D m) key atoms = .ok (.atom "true")) : rs = [] := by
  simp only [Elixir.STTDescrProofsTest.«unnamed_keys?/2», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨hk, h⟩ := h
  obtain ⟨as, ks, rfl, -, ha, -⟩ := keys_ok hk
  cases rs with
  | nil => rfl
  | cons r rest =>
    exfalso
    obtain ⟨a, rfl⟩ := ok.hrs r List.mem_cons_self
    have hneg : neg = .atom "nil" := by
      rcases ok.hneg with e | ⟨N', e⟩
      · exact e
      · cases nr N' e
    subst hneg
    have strs : ∀ s, GDen Nd L N (d + 1) key ⟨.atm (.atom s), wf_atm _⟩ ↔ .atom s ∈ Term.atom a :: rest := fun s => by
      rw [show GDen Nd L N (d + 1) key ⟨.atm (.atom s), wf_atm _⟩ ↔ GKeyD Nd L N (d + 1) key (.atom s) from Iff.rfl,
        ← sk]
      simp [SplitKey]
    obtain ⟨c, hc⟩ := fresh_str ((as.filterMap fun r => match r with
      | .atom s => some s
      | _ => none) ++ ((Term.atom a :: rest).filterMap fun r => match r with
      | .atom s => some s
      | _ => none))
    have nc : ¬GDen Nd L N (d + 1) key ⟨.atm (.atom c), wf_atm _⟩ := fun hk => hc (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_, (strs c).mp hk, rfl⟩))
    have tA := atom0_tdaUG (Nd := Nd) (L := L) (N := N) d
    have inA : ∀ q, GDen Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])])
        ⟨.atm q, wf_atm q⟩ := fun q => (gden_atmKG pk q).mpr (by simp [amemV, mapLookup])
    simp only [Elixir.Module.Types.Descr.«atom/0», pure, Except.pure, Lynx.Except.ok_bind] at h
    rw [g_disj2 pk tk tA (by omega)] at h
    by_cases dj : ∀ w, GDen Nd L N (d + 1) key w →
        GDen Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) w → False
    · exact dj _ ((strs a).mpr List.mem_cons_self) (inA _)
    rw [bp_false.mpr dj] at h
    rw [g_sub2 pk tA tk (by omega)] at h
    by_cases sb : GSub Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) key
    · exact nc (sb _ (inA _))
    rw [bp_false.mpr sb] at h
    simp only [boolAtom, Bool.false_eq_true, ↓reduceIte, Lynx.Except.orElse_false] at h
    cases as with
    | nil => simp [Erlang.erlang.«/=/2», Term.list] at h
    | cons a' A' =>
      have ne : Erlang.erlang.«/=/2» (Term.list (a' :: A')) .nil = .ok (.atom "true") := by
        simp [Erlang.erlang.«/=/2», Term.list]
      rw [ne, Lynx.Except.andAlso_true] at h
      obtain ⟨cd, hcd, rcd, scd⟩ := (ops [] 0 hM).opt_diff (inF tA) (inF tk) (m := m) (by omega)
      obtain ⟨Y, rY, tY, sY⟩ := atoms_tdaUG (Nd := Nd) (L := L) (N := N) d (a' :: A') ha (by simp)
      simp only [Elixir.Module.Types.Descr.«opt_difference/2», rcd, rY, Lynx.Except.ok_bind] at h
      rw [sub2_eq, g_sub3T sp (sub hcd) (sub (inF tY)) (by omega)] at h
      by_cases s : TSub Nd Ty cd (.map Y)
      · have h₁ : TDen Nd Ty cd ⟨.atm (.atom c), wf_atm _⟩ :=
          (scd _).mpr ⟨(lift tA _).mp (inA _), fun h' => nc ((lift tk _).mpr h')⟩
        have h₂ := (lift tY _).mpr (s _ h₁)
        rw [gden_atmKG pk, sY] at h₂
        exact hc (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h₂, rfl⟩))
      · rw [bp_false.mpr s] at h; simp [boolAtom] at h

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

/-- The named keys of `:keep` and `:reject` of a value with values, on the lines of a static map type of a group. -/
theorem g_hkL_valUG {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x) (keep : Bool) (k : Nat)
    (hk : K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ k) :
    HkLUG Nd L N n Ty F M k (.tuple #[v, .atom "false"]) (if keep then "keep" else "reject") := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  intro lines hl hc bd a
  have := hk_valUG ob' mz obT' mono sub opsA inB cv (n := k + 6) (by omega) hv vne keep lines hl hc bd a
  cases keep <;> exact this

end

/-- `map_update/5` with `:keep` and `:reject` at a key type without named atoms, on static types with arrows of a
group: an error exactly when `map_get/2` selects no value. -/
theorem g_update_foundUG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value atoms : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ keep : Bool,
      Elixir.STTDescrProofsTest.«unnamed_keys?/2» (D m) key atoms = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") → ∀ r,
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom (if keep then "keep" else "reject"))
        (.atom "true") = .ok r → r ≠ .atom "badmap" →
      ∃ G T' e, Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«empty?/1» (D m) T' = .ok (boolAtom e) ∧
        (((∃ er, r = .tuple #[.atom "error", er]) ∧ e = Bool.true) ∨
          ((∃ T Y er, r = .tuple #[T, Y, er]) ∧ e = Bool.false)) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨rk', rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk' = [] := fun N' e => by have := nr N' e; cases rk' <;> simp_all
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm keep _ _ r run nb => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk := rk m' (by omega)
    exfalso
    apply nb
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run <;>
        exact run.symm
    · cases keep <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run <;>
        exact run.symm
  obtain ⟨M₂, hM₂⟩ := old_boundUG X rk' Ds' neg
  obtain ⟨M₃, hM₃⟩ := get_bound X (rk'.map Term.atom) (Ds'.map Term.atom) neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₂ + M₃ + 1)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm keep hun hne r run nb => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk := rk m' (by omega)
  -- No named atoms.
  obtain rfl : rk' = [] := by
    have := g_unnamedUG pl.pk sp inF sub ops lift (by omega) (tda_mono (Nat.le_succ _) tK) ok nr sk
      (m := m' + 1) (by omega) hun
    cases rk' <;> simp_all
  -- The value has values.
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty value w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  have hmd : Mode (if keep then "keep" else "reject") := by
    cases keep
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D (m' + 1)) (.map X) key value
      (.atom (if keep then "keep" else "reject")) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m' + 1)) (.map X)
        (splitT (([] : List String).map Term.atom) neg (Ds'.map Term.atom))
        (.tuple #[.tuple #[.atom "constant", .tuple #[value, .atom "false"]], .atom (if keep then "keep" else "reject")])
        (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        Lynx.Term.getMapKeys]
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        getMapKeys_single, sZ]
  rcases g_flag_updateUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD ok nr' _ hmd
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) upd
      (fun k ek => g_hkL_valUG pl sp sp' up tr mapC mono inF sub ops lift obT tV vne keep k (by omega)) run with
    rfl | ⟨er, extra, mis, f, b, only, hb, rfl, hres, -, -, -, hf⟩
  · exact absurd rfl nb
  have hf := hf (by cases keep <;> simp) rfl
  obtain ⟨G, runG, ⟨-, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', ⟨x₀, hx₀⟩, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tM sD ok
      (fun b R hb hR => by have := hM₃ b R hb hR; omega) (m := m' + 1) (by omega) hk
  · exact absurd only nG
  · rw [hb] at hb'
    cases hb'
    have f0 : f = Bool.false := by
      cases f
      · rfl
      · obtain ⟨x, w, hw, κ, hκ, e⟩ := hf.mp rfl
        rw [noKey w hw κ hκ] at e; cases e
    subst f0
    refine ⟨_, .map [], Bool.true, runG, by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_, ?_⟩
    · rw [g_empty1T sp (sub (fN 0)) (m := m' + 1) (by omega), bp_true.mpr fun w h => obT.den_none w h]
    · rcases hres with ⟨-, rfl⟩ | ⟨e, -⟩
      · exact Or.inl ⟨⟨_, rfl⟩, rfl⟩
      · cases e
  · rw [hb] at hb'
    cases hb'
    have f1 : f = Bool.true := hf.mpr (let ⟨w, hw, κ, hκ, e⟩ := (sT' x₀).mp hx₀; ⟨x₀, w, hw, κ, hκ, e⟩)
    subst f1
    refine ⟨_, T', Bool.false, runG, by simp [«got/1», pure, Except.pure], ?_, ?_⟩
    · rw [g_empty1T sp (sub hT') (m := m' + 1) (by omega), bp_false.mpr fun h => h x₀ hx₀]
    · rcases hres with ⟨e, -⟩ | ⟨-, T, Y, rfl⟩
      · cases e
      · exact Or.inr ⟨⟨T, Y, _, rfl⟩, rfl⟩

end Elixir.STTDescrProofsTest.Nest
