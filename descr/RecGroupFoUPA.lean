module

public import Erlang.program
public import RecGroupKrUPE

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing a static value and asking for the old values at the split of the upper bound of a gradual key type, on the
parts of a map type of a group (`g_part_forceUP`): the run exists for either static flag (from the put, which runs,
by `upd_old_staticUG` and `static_st_exUP`), and the old values and flags of both splits. -/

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

/-- Forcing a static value at a static split and asking for the old values runs when the put runs, on a map whose map
field is a field of the group. -/
theorem g_static_force_exUP {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {v : Term} (hv : TDA Nd L N n v) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hMo : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {res₀ : Term}
    (run₀ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false") (.atom "true") = .ok res₀)
    (hres : (res₀ = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
      ∃ Y f, res₀ = .tuple #[.map [], Y, .nil, f] ∧ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") = .ok r := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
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
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have hres' : (res₀ = .atom "badmap" ∧ ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.false) ∨
      ∃ Y f, res₀ = .tuple #[.map [], Y, .nil, f] ∧ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
    rcases hres with ⟨e, h⟩ | ⟨Y, f, e, w, hw⟩
    · exact Or.inl ⟨e, fun w => by rw [cv fb w]; exact h w⟩
    · exact Or.inr ⟨Y, f, e, w, by rw [cv fb w]; exact hw⟩
  rcases upd_old_staticUG ob' mz obT' mono sub fT fN opsA inB cv esem jops jsem (n := k + 4) (by omega) hv ok nr
      hb fb hMo run₀ hres' with ⟨-, run'⟩ | ⟨Y, f, -, T, er, run', -⟩
  · exact ⟨_, run'⟩
  · exact ⟨_, run'⟩

/-- `g_static_force_exUP` on the top type or a static map type of the group, from the put of `g_dupd_partGK`, for
either static flag. -/
theorem g_type_force_exUP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {v : Term} (hv : TDA Nd L N n v) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hMo : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop} {res₀ : Term}
    (info : (res₀ = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
      ∃ b, MFieldOfKG Z b ∧ MField (TDA Nd L N n) b ∧ UpdGK Nd Ty b P v res₀)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (run₀ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false") (.atom "true") = .ok res₀)
    (st : Bool) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") (boolAtom st) = .ok r := by
  have fin : ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") = .ok r := by
    rcases info with ⟨-, nb⟩ | ⟨b, mb, fb, hU⟩
    · rcases shZ with rfl | ⟨B, rfl, sB⟩
      · exact absurd (Or.inl ⟨rfl, rfl⟩) (nb _)
      · have hb : mapLookup B (.atom "map") = none := by
          cases h : mapLookup B (.atom "map") with
          | none => rfl
          | some b => exact absurd (Or.inr ⟨B, rfl, h⟩) (nb b)
        refine ⟨.tuple #[.map [], .map [], .nil, .atom "false"], ?_⟩
        rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
        simp [getMapKeys_single, hb]
    · have hres : (res₀ = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
          ∃ Y f, res₀ = .tuple #[.map [], Y, .nil, f] ∧ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true := by
        rcases hU with h | ⟨Y, f, e, ne, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨Y, f, e, ne⟩
      rcases mb with ⟨rfl, rfl⟩ | ⟨B, rfl, hb⟩
      · have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
            some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
        have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
        rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at run₀
        simp only [gk] at run₀
        obtain ⟨r, rr⟩ := g_static_force_exUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb hv ok nr
          (fun R hR => hMo _ R hb hR) hm run₀ hres
        refine ⟨r, ?_⟩
        rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
        simp only [gk]
        exact rr
      · exact g_static_force_exUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb hv ok nr
          (fun R hR => hMo _ R hb hR) hm run₀ hres
  obtain ⟨r, rr⟩ := fin
  cases st
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨r₂, rr₂, -⟩ := static_st_exUP k Z _ _ _ _ _ _ (Or.inl rfl) rr
    exact ⟨r₂, rr₂⟩
  · exact ⟨r, rr⟩

/-- Forcing a static value at the split of a gradual key type and at the split of its upper bound, asking for the old
values, on a part of a map type: the old values and flags of the first, and the second runs with its old values and
flags. -/
theorem g_part_forceUP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) neg₂ r₂ P₂)
    {v : Term} (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M)
    (hMb : ∀ b, MFieldOfKG Z b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₂ ≤ M)
    (hB₁ : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length +
        Os.length ≤ J)
    (hB₂ : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds₂.length + ([] : List String).length + rk₂.length +
        R.length + ([] : List String).length ≤ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11 ≤ m) (st : Bool) {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do) (forceOp v)
      (.atom "true") (boolAtom st) = .ok r₁) :
    OldDelUO Nd Ty (F J) Z rk Os ng Ds Do "force" st r₁ ∧ ∃ r₂,
      Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk₂.map Term.atom) neg₂
        (Ds₂.map Term.atom)) (forceOp v) (.atom "true") (boolAtom st) = .ok r₂ ∧
      OldDelUO Nd Ty (F J) Z rk₂ [] neg₂ Ds₂ [] "force" st r₂ := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  have hkL : ∀ k, k + 10 = m → HkLUG Nd L N n Ty F J k (.tuple #[v, .atom "false"]) "force" := fun k hk =>
    g_hkL_forcePB pl sp sp' up tr mapC mono inF sub opsJ lift obT hv k (by omega)
  obtain ⟨rk', Ds', e₂, gs₂, -, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk' = rk₂ := (map_atom_injUO erk).symm
  obtain rfl : Ds' = Ds₂ := (map_atom_injUO eDs).symm
  obtain ⟨res₀, run₀, info⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hv sv g₂ na₂
    hMb
  obtain ⟨r₂', rr⟩ := g_type_force_exUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hv ok₂ nr₂
    (fun b R hb hR => by have := hB₂ b R hb hR; simp at this; omega) info (by omega) (run₀ m hm Bool.true) st
  refine ⟨g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs (.tuple #[v, .atom "false"])
      (Or.inl rfl) st hB₁ (by omega) hkL h₁, r₂', rr, ?_⟩
  exact g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs₂ (.tuple #[v, .atom "false"])
    (Or.inl rfl) st hB₂ (by omega) hkL (by rw [← e₂]; exact rr)

end

end Elixir.STTDescrProofsTest.Nest
