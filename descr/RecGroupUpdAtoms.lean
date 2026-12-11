module

public import Erlang.program
public import RecGroupUpdOld
public import RecGroupMapGetLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The law `map_update_force_atoms` for every group: forcing at the type of a list of atoms puts at each atom. -/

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

/-- `puts/3` on a static map type of a group holding only maps: the union of the puts at each atom. -/
theorem g_putsUG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {v : Term} (hv : Ty v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M)
    (only : MOnlyT Nd Tp X) {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) :
    ∀ A : List String, ∃ Z, Elixir.STTDescrProofsTest.«puts/3» (D m) (.map X) (Term.list (A.map Term.atom)) v =
        .ok Z ∧ Tp Z ∧ ∀ w, TDen Nd Tp Z w ↔ ∃ a ∈ A, ∃ Ya b, mapLookup X (.atom "map") = some b ∧
          PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) v a) b Ya ∧ TDen Nd Tp Ya w := by
  intro A
  induction A with
  | nil =>
    refine ⟨.map [], by simp [Elixir.STTDescrProofsTest.«puts/3», Term.list, Elixir.Module.Types.Descr.«none/0»],
      up sp.gc.ops.none, fun w => ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    intro hw
    rw [TDen, gdw_map_iff sp'.gc] at hw
    simp [mapLookup, dn_none] at hw
  | cons a A ih =>
    obtain ⟨Z', rZ', tZ', sZ'⟩ := ih
    obtain ⟨res, run, ⟨-, no⟩ | ⟨Ya, b, rfl, -, hb, -, pa⟩⟩ :=
        exU_at (g_put_map pl sp sp' up tr mapC mono inF sub ops lift obT
          hX sD a hv sv hM) hm
    · exact absurd only no
    obtain ⟨c, tc, rc, sc⟩ := eld_union sp'.gc (putField_tp sp up mapC pa) tZ'
    refine ⟨c, ?_, tc, fun w => ?_⟩
    · simp only [Term.list, List.map, Elixir.STTDescrProofsTest.«puts/3»] at rZ' ⊢
      simp [run, Erlang.erlang.«element/2», rZ', rc m (by omega)]
    · rw [TDen, sc, ← TDen, ← TDen, sZ']
      constructor
      · rintro (h | ⟨a', ma', h⟩)
        · exact ⟨a, List.mem_cons_self, Ya, b, hb, pa, h⟩
        · exact ⟨a', List.mem_cons_of_mem _ ma', h⟩
      · rintro ⟨a', ma', Y', b', hb', pa', h⟩
        rcases List.mem_cons.mp ma' with rfl | ma'
        · rw [hb] at hb'
          cases hb'
          -- Puts at the same atom of the same field hold the same maps.
          left
          obtain ⟨hn, w', hw', pw, o, ho⟩ : (gptW Tp Nd nodeExp w).1.1 = "map" ∧ ∃ w' : MW GW, (∀ x, MField Ty x →
              dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w') ∧
              PutAt (TDen Nd Ty) v a' w' ∧ ∃ o, denMF Ty (TDen Nd Ty) b (setK a' o w') = Bool.true := by
            obtain ⟨w', hw', pw, ho⟩ := putField_den sp sp' up tr pa' w h
            refine ⟨?_, w', hw', pw, ho⟩
            obtain ⟨r, -, e, -⟩ := pa'
            rcases e with rfl | ⟨rfl, -⟩
            · exact ((single_gdw sp'.gc w).mp h).1
            · rw [TDen, gdw_map_iff sp'.gc] at h
              simp [mapLookup, dn_none] at h
          exact putField_mem sp' pa hn hw' pw ⟨o, ho⟩
        · exact Or.inr ⟨a', ma', Y', b', hb', pa', h⟩

end

/-- `map_update/5` forcing a static value at the type of a non-empty list of atoms, on static types with arrows of a
group: unless the put gives `:badmap`, the update gives no errors, the maps of the puts at each atom, and the values
`map_get/2` selects as old values. -/
theorem g_update_force_atomsUG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (cm : Canonical map) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (A : List String)
    (hA : A ≠ []) :
    ∃ B, ∀ m, B ≤ m → ∃ Kt, Elixir.Module.Types.Descr.«atom/1» (Term.list (A.map Term.atom)) = .ok Kt ∧
      ∃ r₁, Elixir.Module.Types.Descr.«map_put/3» (D m) map Kt value = .ok r₁ ∧
      (r₁ = .atom "badmap" ∨ ∃ T Y Z G T',
        Elixir.Module.Types.Descr.«map_update/5» (D m) map Kt value (.atom "force") (.atom "true") =
          .ok (.tuple #[T, Y, .nil]) ∧
        Elixir.STTDescrProofsTest.«puts/3» (D m) map (Term.list (A.map Term.atom)) value = .ok Z ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) Y Z = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«map_get/2» (D m) map Kt = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) T T' = .ok (.atom "true")) := by
  have ha : ∀ a ∈ A.map Term.atom, ∃ s, a = .atom s := fun a ma => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ma; exact ⟨s, rfl⟩
  obtain ⟨Yk, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif (A.map Term.atom) [] ha (by simp)
  -- The split: exactly the atoms, required.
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
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [map, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, rA, _, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨M₁, hM₁⟩ := dput_bound X rk.length
  obtain ⟨M₂, hM₂⟩ := old_boundUG X rk [] (.atom "nil")
  obtain ⟨M₃, hM₃⟩ := get_bound X (rk.map Term.atom) [] (.atom "nil")
  obtain ⟨M₄, hM₄⟩ := put_bound X
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + M₃ + M₄)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm => ⟨_, rA, ?_⟩⟩
  have hk := (rK m (by omega)).2
  obtain ⟨r₁, r₂, run₁, run₂, ⟨rfl, -, -⟩ | ⟨-, -, rk0⟩ | ⟨Y, T, er, b, rfl, rfl, onlyX, hb, -, hT, sT, hE, pY⟩⟩ :=
    g_update_put_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD (rk := rk) (Ds := []) tV svV ok (fun N' (e : Term.atom "nil" = .map N') => by cases e)
      (fun N' (e : Term.atom "nil" = .map N') => by cases e)
      (fun b hb => by have := hM₁ b (by simpa [gMapsOf] using hb); simp at this ⊢; omega)
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m) (by omega) hk
  · exact ⟨_, run₁, Or.inl rfl⟩
  · exact absurd rk0 hrk
  obtain rfl := hE rfl
  refine ⟨_, run₁, Or.inr ?_⟩
  -- The puts at each atom.
  obtain ⟨Z, rZ, tZ, sZ⟩ := g_putsUG pl sp sp' up tr mapC mono inF sub ops lift obT tM sD tyV svV
    (fun b hb => by have := hM₄ b hb; omega) onlyX (m := m) (by omega) A
  have eqY : Elixir.Module.Types.Descr.«equal?/2» (D m) Y Z = .ok (.atom "true") := by
    refine gT_eq_true sp' (dput_tp sp up mapC pY) tZ (m := m) (by omega) fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨hn, w', hw', pw⟩ := dput_den sp sp' up tr pY w hw
      rcases pw with ⟨-, ⟨a, ma, pa, o, ho⟩ | ⟨⟨k, mk⟩, -⟩⟩ | ⟨N', e, -⟩
      · have maA : a ∈ A := (mem a).mp (by simpa using ma)
        obtain ⟨Ya, b', hb', pa', hY⟩ : ∃ Ya b', mapLookup X (.atom "map") = some b' ∧
            PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) value a) b' Ya ∧ TDen Nd Tp Ya w := by
          obtain ⟨res, run, ⟨-, no⟩ | ⟨Ya, b', rfl, -, hb', -, pa'⟩⟩ :=
              exU_at (g_put_map pl sp sp' up tr mapC mono inF sub
                ops lift obT tM sD a tyV svV (fun b hb => by have := hM₄ b hb; omega)) (m := m) (by omega)
          · exact absurd onlyX no
          rw [hb] at hb'
          cases hb'
          exact ⟨Ya, b, hb, pa', putField_mem sp' pa' hn hw' pa ⟨o, ho⟩⟩
        exact (sZ w).mpr ⟨a, maA, Ya, b', hb', pa', hY⟩
      · simp at mk
      · cases e
    · obtain ⟨a, ma, Ya, b', hb', pa', hY⟩ := (sZ w).mp hw
      rw [hb] at hb'
      cases hb'
      obtain ⟨w', hw', pa, ho⟩ := putField_den sp sp' up tr pa' w hY
      have hn : (gptW Tp Nd nodeExp w).1.1 = "map" := by
        obtain ⟨r, -, e, -⟩ := pa'
        rcases e with rfl | ⟨rfl, -⟩
        · exact ((single_gdw sp'.gc w).mp hY).1
        · rw [TDen, gdw_map_iff sp'.gc] at hY
          simp [mapLookup, dn_none] at hY
      exact dput_mem sp' pY hn hw' (Or.inl ⟨rfl, Or.inl ⟨a, by simpa using (mem a).mpr ma, pa, ho⟩⟩)
  -- The values `map_get/2` selects.
  obtain ⟨G, runG, ⟨-, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', -, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tM sD ok
      (fun b R hb hR => by have := hM₃ b R hb hR; omega) (m := m) (by omega) hk
  · exact absurd onlyX nG
  · rw [hb] at hb'
    cases hb'
    refine ⟨T, Y, Z, _, .map [], run₂, rZ, eqY, runG, by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_⟩
    refine gT_eq_true sp (sub hT) (sub (fN 0)) (m := m) (by omega) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT x).mp hx
      rw [noKey w hw κ hκ] at wκ
      cases wκ
    · exact absurd hx (obT.den_none x)
  · rw [hb] at hb'
    cases hb'
    refine ⟨T, Y, Z, _, T', run₂, rZ, eqY, runG, by simp [«got/1», pure, Except.pure], ?_⟩
    exact gT_eq_true sp (sub hT) (sub hT') (m := m) (by omega) fun x => by rw [sT, sT']; rfl

end Elixir.STTDescrProofsTest.Nest
