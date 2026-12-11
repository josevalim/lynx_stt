module

public import Erlang.program
public import RecGroupDelFlag

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` deleting a key without named atoms, on the static map types of a recursive group: it gives an
error exactly when `map_get/2` finds nothing (`g_deleteFoundDG`). Key types without named atoms (`unnamed_keys?/2`)
split into no required atoms (`g_unnamedDG`, `dg_unnamed_rs`). -/

/-- A static key type without named atoms splits into no required atoms. -/
theorem dg_unnamed_rs {rs : List Term} {neg : Term} {ds : List Term} (ok : SplitOk rs neg ds)
    (nr : ∀ N, neg = .map N → rs = []) {P : MKey → Prop} (sk : ∀ κ, SplitKey rs neg ds κ ↔ P κ) (A : List String)
    (h : (∀ s, ¬P (.atom s)) ∨ (∀ s, P (.atom s)) ∨ ∀ s, ¬P (.atom s) → s ∈ A) : rs = [] := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    exfalso
    obtain ⟨a, rfl⟩ := ok.hrs r List.mem_cons_self
    have hneg : neg = .atom "nil" := by
      rcases ok.hneg with e | ⟨N, e⟩
      · exact e
      · cases nr N e
    subst hneg
    have strs : ∀ s, P (.atom s) ↔ .atom s ∈ Term.atom a :: rest := fun s => by
      rw [← sk]; simp [SplitKey]
    obtain ⟨c, hc⟩ := fresh_str (A ++ ((Term.atom a :: rest).filterMap fun r => match r with
      | .atom s => some s
      | _ => none))
    have nc : ¬P (.atom c) := fun hk => hc (List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨_, (strs c).mp hk, rfl⟩))
    rcases h with h | h | h
    · exact h a ((strs a).mpr List.mem_cons_self)
    · exact nc (h c)
    · exact hc (List.mem_append_left _ (h c nc))

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp mono inF sub ops lift

omit mono in
/-- `unnamed_keys?/2` on a static key type of a group: the atoms are a list, and the key type holds no atom, every
atom, or every atom but those of the list. -/
theorem g_unnamedDG (hM0 : 0 < M) {key atoms : Term} (tk : TDA Nd L N (n + 1) key) {m : Nat}
    (hm : K₀ + Kl + K + 3 ≤ m)
    (h : Elixir.STTDescrProofsTest.«unnamed_keys?/2» (D m) key atoms = .ok (.atom "true")) :
    ∃ A : List String, atoms = Term.list (A.map Term.atom) ∧ ((∀ s, ¬GKeyD Nd L N (n + 1) key (.atom s)) ∨
      (∀ s, GKeyD Nd L N (n + 1) key (.atom s)) ∨ ∀ s, ¬GKeyD Nd L N (n + 1) key (.atom s) → s ∈ A) := by
  simp only [Elixir.STTDescrProofsTest.«unnamed_keys?/2», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨hk, h⟩ := h
  obtain ⟨as, ks, rfl, -, ha, -⟩ := keys_ok hk
  obtain ⟨A, rfl⟩ := atoms_of ha
  refine ⟨A, rfl, ?_⟩
  -- The type of all atoms.
  have hAx : HashD N (· ∈ L) (.tuple #[.atom "negation", .map []]) := by
    refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
    simp at mx
    rcases mx with rfl | rfl
    · exact .atom _
    · exact .map _ (fun e me => by simp at me) (fun e me => by simp at me) (fun e me i hi => by simp at me)
  have tAT : TDA Nd L N (n + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) :=
    single_tdaT (j := n) (Or.inr (Or.inl ⟨rfl, ⟨Bool.false, [], rfl, by simp [Lynx.Sets.elements?]⟩, .atom "a",
      by simp [amemV, mapLookup]⟩)) hAx
  have inAT : ∀ s, GDen Nd L N (n + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])])
      ⟨.atm (.atom s), wf_atm _⟩ := fun s => (gden_atmKG pl.pk (.atom s)).mpr (by simp [amemV, mapLookup])
  simp only [Elixir.Module.Types.Descr.«atom/0», pure, Except.pure, Lynx.Except.ok_bind] at h
  rw [g_disj2 pl.pk tk tAT (m := m) (by have := pl.pk.gc.hK; omega)] at h
  by_cases dj : ∀ w, GDen Nd L N (n + 1) key w →
      GDen Nd L N (n + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) w → False
  · exact Or.inl fun s hs => dj _ hs (inAT s)
  rw [bp_false.mpr dj] at h
  rw [g_sub2 pl.pk tAT tk (m := m) (by omega)] at h
  by_cases sb : GSub Nd L N (n + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) key
  · exact Or.inr (Or.inl fun s => sb _ (inAT s))
  rw [bp_false.mpr sb] at h
  simp only [boolAtom, Bool.false_eq_true, ↓reduceIte, Lynx.Except.orElse_false] at h
  cases A with
  | nil => simp [Erlang.erlang.«/=/2», Term.list] at h
  | cons a A' =>
    obtain ⟨c, hc, rc, sc⟩ := (ops [] 0 hM0).opt_diffU (inF tAT) (inF tk)
    -- The type of the atoms of the list.
    let S := mapPutAll [] (((a :: A').map Term.atom).map (·, Term.nil))
    have hS : ∀ q, (mapLookup S q).isSome = Bool.true ↔ q ∈ (a :: A').map Term.atom := by
      intro q
      have := lookup_nil_pairs ((a :: A').map Term.atom).reverse (fun x mx => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mx); exact ⟨s, rfl⟩) q
      rw [List.mem_reverse] at this
      have nil : mapLookup ([] : List (Term × Term)) q = none := rfl
      simp only [S]
      rw [mapLookup_mapPutAll, ← List.map_reverse, nil, Option.or_none, this]
    have set : Lynx.Sets.elements? (.map S) = some S := by
      simp only [Lynx.Sets.elements?, List.all_eq_true]
      rw [ite_eq_left_iff.mpr fun h => absurd ?_ h]
      intro e me
      rcases mem_mapPutAll (mem_of_mem_mapEntries me) with h | ⟨p, mp, he⟩
      · cases h
      · obtain ⟨b, -, rfl⟩ := List.mem_map.mp mp
        rw [he]
    have hSx : HashD N (· ∈ L) (.tuple #[.atom "union", .map S]) := by
      refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
      simp at mx
      rcases mx with rfl | rfl
      · exact .atom _
      · refine hashD_map.mpr (hashDE_mapPutAll _ _ (fun e me => by cases me) fun e me => ?_)
        obtain ⟨q, mq, rfl⟩ := List.mem_map.mp me
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp mq
        exact ⟨.atom s, .nil, fun i e => by cases e⟩
    have tY : TDA Nd L N (n + 1) (.map [(.atom "atom", .tuple #[.atom "union", .map S])]) :=
      single_tdaT (j := n) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, S, rfl, set⟩, .atom a,
        by simp [amemV, (hS (.atom a)).mpr (by simp)]⟩)) hSx
    have rY : Elixir.Module.Types.Descr.«atom/1» (Term.list ((a :: A').map Term.atom)) =
        .ok (.map [(.atom "atom", .tuple #[.atom "union", .map S])]) := by
      have pl' : Term.properList? (Term.cons (.atom a) (Term.list (A'.map Term.atom))) =
          some ((a :: A').map Term.atom) := Term.properList?_list ((a :: A').map Term.atom)
      simp only [Term.list, List.map] at pl' ⊢
      simp [Elixir.Module.Types.Descr.«atom/1», Elixir.Module.Types.Descr.«atom_new/1», Erlang.erlang.«is_list/1»,
        Erlang.sets.«from_list/2», Erlang.sets.«from_list/1», pl', S]
    have ne : Erlang.erlang.«/=/2» (Term.list ((a :: A').map Term.atom)) .nil = .ok (.atom "true") := by
      simp [Erlang.erlang.«/=/2», Term.list]
    rw [ne, Lynx.Except.andAlso_true] at h
    simp only [Elixir.Module.Types.Descr.«opt_difference/2», rc m (by omega), rY, Lynx.Except.ok_bind] at h
    rw [sub2_eq, g_sub3T sp (sub hc) (sub (inF tY)) (by omega)] at h
    by_cases sub' : TSub Nd Ty c (.map [(.atom "atom", .tuple #[.atom "union", .map S])])
    · refine Or.inr (Or.inr fun s hs => ?_)
      have inC : TDen Nd Ty c ⟨.atm (.atom s), wf_atm _⟩ :=
        (sc _).mpr ⟨(lift tAT _).mp (inAT s), fun h' => hs ((lift tk _).mpr h')⟩
      have inY := (lift tY _).mpr (sub' _ inC)
      rw [gden_atmKG pl.pk] at inY
      have hl : mapLookup [(Term.atom "atom", Term.tuple #[.atom "union", .map S])] (.atom "atom") =
          some (.tuple #[.atom "union", .map S]) := by simp [mapLookup]
      rw [hl] at inY
      have := (hS (.atom s)).mp inY
      simpa using this
    · rw [bp_false.mpr sub'] at h; simp [boolAtom] at h

end

/-- Deleting a key of a static key type without named atoms from a static map type of a group, with `:keep` or
`:reject`, asking for the old values: unless `:badmap`, an error exactly when `map_get/2` finds nothing. -/
theorem g_deleteFoundDG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true")) (md : String)
    (hmd : md = "keep" ∨ md = "reject") :
    ∃ B, ∀ m, B ≤ m → ∀ atoms, Elixir.STTDescrProofsTest.«unnamed_keys?/2» (D m) key atoms = .ok (.atom "true") →
      ∀ r, Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") = .ok r →
      r ≠ .atom "badmap" →
      ∃ G T' e, Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«empty?/1» (D m) T' = .ok (boolAtom e) ∧
        ((∃ er, r = .tuple #[.atom "error", er]) ↔ e = Bool.true) := by
  have hmd' : Mode md := by rcases hmd with rfl | rfl <;> simp [Mode]
  have nf : md ≠ "force" := by rcases hmd with rfl | rfl <;> simp
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [map, key]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, -, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm atoms _ r run nb => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases hmd with rfl | rfl <;>
      simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
        Erlang.erlang.«=:=/2», rk m' (by omega), Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run <;>
      exact absurd run.symm nb
  obtain ⟨M₂, hM₂⟩ := get_bound X rs ds neg
  obtain ⟨M₃, hM₃⟩ := del_boundDG X rs ds neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₂ + 2 * M₃ + 1)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm atoms hun r run nb => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk' := rk m' (by omega)
  -- No named atoms.
  obtain ⟨A, -, hA⟩ := g_unnamedDG pl sp inF sub ops lift (M := M₂ + 2 * M₃ + 1) (by omega)
    (tda_mono (Nat.le_succ _) tK) (m := m' + 1) (by omega) hun
  have rs0 := dg_unnamed_rs ok nr sk A hA
  subst rs0
  rcases g_flagDG pl sp sp' up tr mapC mono inF sub ops lift obT (M := M₂ + 2 * M₃ + 1) tT sD ok nr hmd'
    (fun b R hb hR => by
      have := hM₃ b R hb hR
      have : sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ delCostDG [] ds R b := by
        simp only [delCostDG]; omega
      omega) (m := m' + 1) (by omega) hk' run with
    e₁ | ⟨er, extra, mis, f, b, only, hb, rfl, hres, -, -, -, hf⟩
  · exact absurd e₁ nb
  have hf := hf nf rfl
  obtain ⟨G, runG, ⟨rfl, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', -, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tT sD ok
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) hk'
  · exact absurd only nG
  · rw [hb] at hb'
    cases hb'
    have e0 := g_empty1T sp (sub (fN 0)) (m := m' + 1) (by omega)
    rw [bp_true.mpr fun w h => obT.den_none w h] at e0
    refine ⟨_, .map [], Bool.true, runG, by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], e0, ?_⟩
    have f0 : f = Bool.false := by
      cases f
      · rfl
      · obtain ⟨x, w, hw, κ, hκ, e⟩ := hf.mp rfl
        rw [noKey w hw κ hκ] at e; cases e
    subst f0
    rcases hres with ⟨-, rfl⟩ | ⟨e, -⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨_, rfl⟩⟩
    · cases e
  · rw [hb] at hb'
    cases hb'
    have e1 := g_empty1T sp (sub hT') (m := m' + 1) (by omega)
    refine ⟨_, T', _, runG, by simp [«got/1», pure, Except.pure], e1, ?_⟩
    rw [bp_true]
    constructor
    · rintro ⟨er', rfl⟩ x hx
      rcases hres with ⟨rfl, -⟩ | ⟨-, T, Y, e⟩
      · obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT' x).mp hx
        have := hf.mpr ⟨x, w, hw, κ, hκ, wκ⟩
        cases this
      · simp at e
    · intro hnone
      rcases hres with ⟨-, rfl⟩ | ⟨rfl, T, Y, rfl⟩
      · exact ⟨_, rfl⟩
      · obtain ⟨x, w, hw, κ, hκ, wκ⟩ := hf.mp rfl
        exact absurd ((sT' x).mpr ⟨w, hw, κ, hκ, wκ⟩) (hnone x)

end Elixir.STTDescrProofsTest.Nest
