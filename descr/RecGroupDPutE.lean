module

public import Erlang.program
public import RecGroupDPutD
public import RecGroupDPutG

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put/3` at any static key type on the static map types of a recursive group (`g_dputS`): the puts of
`dnf_putL` on the lines of the map field, within a number of levels bounded by the size of the field and the number
of atoms of the split. -/

/-- The largest climb of a difference of up to `N` literals with one literal. -/
noncomputable def supClimb (N : Nat) : Nat := (List.range (N + 1)).foldr (fun x acc => max (mapClimb x 1) acc) 0

theorem le_supClimb {x N : Nat} (h : x ≤ N) : mapClimb x 1 ≤ supClimb N := by
  unfold supClimb
  have mem : x ∈ List.range (N + 1) := List.mem_range.mpr (by omega)
  generalize List.range (N + 1) = l at mem
  induction l with
  | nil => cases mem
  | cons y l ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact Nat.le_max_left _ _
    · simp only [List.foldr_cons]
      exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

/-- A bound on the levels of the puts at a split with `r` atoms, on lines of cost at most `C`. -/
noncomputable def dputBound (C r : Nat) : Nat :=
  (2 * C + 2) + mapClimb 1 1 + (C + supClimb (2 * C + 1) + 3) + mapClimb 3 1 + 2 + C + r + 1

theorem len_le_fcost {E : Term → Prop} : ∀ {lines : List Term}, (∀ L ∈ lines, MLine E L) →
    lines.length ≤ fcost lines
  | [], _ => by simp [fcost]
  | L :: rest, hl => by
    obtain ⟨tag, l, negs, rfl, -⟩ := hl L List.mem_cons_self
    have := len_le_fcost (lines := rest) fun L' m => hl L' (List.mem_cons_of_mem _ m)
    rw [fcost_cons, lineCost_eq]
    have := Nat.two_pow_pos negs.length
    simp
    omega

theorem dputLvl_le {E : Term → Prop} {lines : List Term} (hl : ∀ L ∈ lines, MLine E L) {C : Nat}
    (hc : fcost lines ≤ C) (rs : List Term) : dputLvl lines rs ≤ dputBound C rs.length := by
  have hlen := len_le_fcost hl
  have sc := le_supClimb (x := fcost lines + lines.length + 1) (N := 2 * C + 1) (by omega)
  unfold dputLvl negLvl boxLvl wlev dputBound
  omega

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

/-- `map_put/3` of a static value at a static key type split into `rs`, `neg` and `ds`, on a static map type of a
group: `:badmap` on types not only of maps, otherwise the puts at the split of the maps of its map field, over
`Ty`, once the levels cover the size of the field and the atoms of the split. -/
theorem g_dputS {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rs : List Term} {neg : Term} {ds : List Term}
    (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb : ∀ b, mapLookup X (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rs.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) :
    ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, res = .tuple #[.atom "ok", Y] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ DPut Ty (TDen Nd Ty)
            (PutSem (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rs neg ds v) Y) := by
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
  have ops' : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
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
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  exact g_dput pl sp sp' up tr mapC mono inF sub ops lift obT hX sD
    (P := fun Ms w => PutSem (TDen Nd Ty) Ms rs neg ds v w) sv hNa
    (fun b hb fb n' hn' lines hl hne hc hneg => dnf_putL ob' mz obT' mono sub fT fN opsA inB subcB cv hn' b lines hl
      hne hv sv' ok nr hneg (Nat.le_trans (dputLvl_le (fun Ln mL => (hl Ln mL).1) hc rs) (hMb b hb))) hm hk

end

end Elixir.STTDescrProofsTest.Nest
