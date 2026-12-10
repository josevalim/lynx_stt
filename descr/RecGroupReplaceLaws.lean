module

public import Erlang.program
public import RecGroupReplaceIns

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The gradual laws of `tuple_replace_at/3`, for any recursive node: the deletion gives one map at every call depth
from a bound on, named before the invariant (`delU`), which, once hashed, is a gradual type of the group whose bounds
hold the tuples of the bounds of the input without the element at the index; the insertion into it is then compared
with the insertion into the deletion from the bound of the input. -/

theorem gg_monoR {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) {d d' : Nat} (le : d ≤ d')
    {a : Term} (ga : GG Nd L N d a) : GG Nd L N d' a := by
  rcases ga with ⟨ha, sh⟩ | ⟨X, Dy, rfl, hD, hX, hDy, inv, hh, sh⟩
  · exact Or.inl ⟨tda_mono le ha, sh⟩
  · exact Or.inr ⟨X, Dy, rfl, hD, tda_mono le hX, tda_mono le hDy,
      fun w h => (gden_up pkL le hDy w).mp (inv w ((gden_up pkL le hX w).mpr h)), hh, sh⟩

/-- The deletion at `i` from `.map X`, fixed from a bound on. -/
noncomputable def delU (X : List (Term × Term)) (i : Nat) : Term :=
  unifv fun m => Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i)

/-- The intersection of the dynamic part of `X` with the tuples of more than `i` elements, fixed from a bound on. -/
noncomputable def delInterU (X : List (Term × Term)) (i : Nat) (k : Int) : Term :=
  unifv fun m => Elixir.Module.Types.Descr.«opt_intersection/2» (D m) (dynOf X) (tszG k (i + 1))

/-- The intermediate results of deleting at `i` from `.map X`, fixed from a bound on. -/
noncomputable def delNames (X : List (Term × Term)) (i : Nat) (k : Int) : List Term :=
  [tszG k (i + 1), delInterU X i k,
    unifv (fun m => Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (delInterU X i k) (.integer i)),
    unifv (fun m => Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (.map (rmDyn X)) (.integer i)),
    delU X i]

/-- A static map type of a group holds only tuples, some, none of at most `i` elements, exactly when its values are
tuples longer than `i` and it holds one. -/
theorem tonly_delok {Nd L : List Term} {N d : Nat} {X : List (Term × Term)} {i : Nat} :
    (TOnlyG Nd L N d X ∧ ¬ShortG Nd L N d X i) ↔
      ((∀ w, GDen Nd L N d (.map X) w → ∃ u, w = gwTup u ∧ i < u.length) ∧
        ∃ u, GDen Nd L N d (.map X) (gwTup u) ∧ i < u.length) := by
  constructor
  · rintro ⟨⟨only, u, hu⟩, ns⟩
    have long : ∀ u, GDen Nd L N d (.map X) (gwTup u) → i < u.length := fun u hu =>
      Classical.byContradiction fun h => ns ⟨u, hu, by omega⟩
    refine ⟨fun w hw => ?_, u, hu, long u hu⟩
    obtain ⟨u', rfl⟩ := only w hw
    exact ⟨u', rfl, long u' hw⟩
  · rintro ⟨hl, u, hu, l⟩
    refine ⟨⟨fun w hw => let ⟨u, e, _⟩ := hl w hw; ⟨u, e⟩, u, hu⟩, fun ⟨u', hu', l'⟩ => ?_⟩
    obtain ⟨u'', e, l''⟩ := hl _ hu'
    rw [gwTup_inj e] at l'
    omega

/-- `tuple_delete_at/2` on a static map type of a group: one map at every call depth from a bound on, static, which,
once hashed, is a type of the group of every large enough depth; from the bound on, it gives a map exactly when the
type holds only tuples, some, none too short. -/
theorem g_del_statU {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) (lev : DLevC Nd L N) {n : Nat}
    {Y : List (Term × Term)} (hY : TDA Nd L N (n + 1) (.map Y)) (sY : mapLookup Y (.atom "dynamic") = none) (i : Nat)
    (hh : ∀ r, (∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) = .ok r) →
      HashD N (· ∈ L) r) :
    ∃ B Bj, (∀ m, B ≤ m → ((∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) =
        .ok (.map R)) ↔ TOnlyG Nd L N (n + 1) Y ∧ ¬ShortG Nd L N (n + 1) Y i)) ∧
      ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) = .ok (.map R) →
      (∀ m', B ≤ m' → Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m') (.map Y) (.integer i) = .ok (.map R)) ∧
      mapLookup R (.atom "dynamic") = none ∧
      ∀ j, Bj ≤ j → TDA Nd L N j (.map R) ∧ ∀ w, GDen Nd L N j (.map R) w ↔ ∃ u, w = gwTup u ∧
        ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧ GDen Nd L N (n + 1) (.map Y) (gwTup (v₁ ++ y :: v₂)) := by
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, U, hM⟩ := del_bound pl Y
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, -, -, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1) M U
  obtain ⟨dres, rd, -⟩ := g_deleteU pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hY sY i
    (fun b hb wb lines r => hM b hb wb _ lines r)
  have hd := hh _ ⟨_, rd⟩
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5, Bz, fun m hm => ?_, fun m hm R run => ?_⟩
  · obtain ⟨res, run', c⟩ := g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hY sY i
      (fun b hb wb lines r => hM b hb wb _ lines r) (m := m) hm
    rw [run']
    rcases c with ⟨rfl, h⟩ | ⟨rfl, -, h⟩ | ⟨h₁, h₂, r, rfl, -⟩
    · exact ⟨(fun ⟨R, e⟩ => by cases e), fun h' => absurd h'.1 h⟩
    · exact ⟨(fun ⟨R, e⟩ => by cases e), fun h' => absurd h h'.2⟩
    · exact ⟨fun _ => ⟨h₁, h₂⟩, fun _ => ⟨_, rfl⟩⟩
  obtain ⟨res, run', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, r, rfl, tr', sr⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hY sY i
      (fun b hb wb lines r => hM b hb wb _ lines r) (m := m) hm
  · rw [run] at run'; cases run'
  · rw [run] at run'; cases run'
  rw [run] at run'
  cases run'
  have e := Except.ok.inj ((rd m hm).symm.trans run)
  subst e
  refine ⟨rd, by simp [mapLookup], fun j hj => ?_⟩
  have zR : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  obtain ⟨tR, sR⟩ := hBz zR hd j hj
  refine ⟨tR, fun w => (sR w).symm.trans (tup_iff (fun w hw => tden_single_tuple spZ hw) (fun u => ?_) w)⟩
  rw [tden_field spZ mapZ zU trZ (E := G U) id tr' u, sr]

/-- `tuple_delete_at/2` on a gradual type of a group, under a deep invariant covering its intermediate results
(`delNames`): from a bound on, a map result is the same at every call depth, and is a gradual type of the group of
every large enough depth, whose bounds hold the tuples of the bounds of the input without the element at the index. -/
theorem g_del_any {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat} {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) = .ok (tszG k (i + 1)))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))]))
    (hx : ∀ a ∈ delNames X i k, HashD N (· ∈ L) a) :
    ∃ B Bj, (∀ m, B ≤ m → ((∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) =
        .ok (.map R)) ↔ DelOk Nd L N (n + 1) X i)) ∧ ∀ Rd, (∃ m, B ≤ m ∧
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map Rd)) →
      delU X i = .map Rd ∧ (mapLookup X (.atom "dynamic") = none → mapLookup Rd (.atom "dynamic") = none) ∧
      (∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map Rd)) ∧
      ∀ j, Bj ≤ j → GG Nd L N j (.map Rd) ∧
        (∀ w, GDen Nd L N j (lower (.map Rd)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
          GDen Nd L N (n + 1) (lower (.map X)) (gwTup (v₁ ++ y :: v₂))) ∧
        ∀ w, GDen Nd L N j (upper (.map Rd)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
          GDen Nd L N (n + 1) (upper (.map X)) (gwTup (v₁ ++ y :: v₂)) := by
  have hT : HashD N (· ∈ L) (tszG k (i + 1)) := hx _ (by simp [delNames])
  have hdX : HashD N (· ∈ L) (delU X i) := hx _ (by simp [delNames])
  obtain ⟨K₀, pl₀⟩ := pkL n
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gX
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    have tX : TDA Nd L N (n + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    obtain ⟨B, Bj, iffS, st⟩ := g_del_statU pkL lev tX hD i fun r hr => by rw [← unifv_eq hr]; exact hdX
    refine ⟨B, Bj, fun m hm => (iffS m hm).trans ?_, fun Rd ⟨m₀, hm₀, run₀⟩ => ?_⟩
    · unfold DelOk
      rw [lower_static hD, upper_static hD]
      exact tonly_delok
    obtain ⟨runs, sR, sem⟩ := st m₀ hm₀ Rd run₀
    refine ⟨unifv_eq ⟨B, runs⟩, fun _ => sR, runs, fun j hj => ?_⟩
    obtain ⟨tR, sR'⟩ := sem j hj
    refine ⟨Or.inl ⟨tR, Or.inr ⟨Rd, rfl, sR⟩⟩, ?_, ?_⟩
    · rw [lower_static sR, lower_static hD]; exact sR'
    · rw [upper_static sR, upper_static hD]; exact sR'
  | some Dy =>
    have eDy : dynOf X = Dy := by simp [dynOf, hD]
    obtain ⟨B, Bj, iffG, core⟩ := g_del_gradU pkL unf lev gX hD i rk key hT
      (fun c hc => by
        have e : delInterU X i k = c := by simp only [delInterU]; rw [eDy]; exact unifv_eq hc
        rw [← e]; exact hx _ (by simp [delNames]))
      (fun c s hc hs => by
        have e : delInterU X i k = c := by simp only [delInterU]; rw [eDy]; exact unifv_eq hc
        have e' : unifv (fun m => Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (delInterU X i k)
            (.integer i)) = s := by rw [e]; exact unifv_eq hs
        rw [← e']; exact hx _ (by simp [delNames]))
      (fun s hs => by
        rw [← unifv_eq hs]; exact hx _ (by simp [delNames]))
    obtain ⟨inc, -⟩ : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy ∧ True := by
      rcases gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', -, -, inc, -, -⟩
      · cases h
      · cases e; rw [sA] at hD; cases hD
      · cases e; rw [hD] at hD'; cases hD'; exact ⟨inc, trivial⟩
    refine ⟨B, Bj, iffG, fun Rd ex => ?_⟩
    obtain ⟨runs, hsh⟩ := core Rd ex
    have eU : delU X i = .map Rd := unifv_eq ⟨B, runs⟩
    refine ⟨eU, (fun h => by cases h), runs, fun j hj => ?_⟩
    obtain ⟨gR, slo, sup⟩ := hsh (eU ▸ hdX) j hj
    refine ⟨gR, fun w => (slo w).trans Iff.rfl, fun w => (sup w).trans ?_⟩
    rw [upper_dyn hD]
    refine exists_congr fun u => and_congr_right fun _ => exists_congr fun v₁ => exists_congr fun y =>
      exists_congr fun v₂ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h.elim id (inc _), Or.inl⟩

end Elixir.STTDescrProofsTest.Nest
