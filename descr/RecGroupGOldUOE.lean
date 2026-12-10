module

public import Erlang.program
public import RecGroupGOldUOD

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_upper_key` on a static map type of a group at one call depth (`g_del_static_coreUO`): deleting at the
upper bound of a gradual key type runs, with old values and maps holding those of deleting at the key type. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop} (sub : ∀ {i a}, F i a → Ty a)
include sp sp' up tr mapC sub

/-- A map type whose maps are among those another gives exactly is its subtype. -/
theorem maps_subUO {J : Nat} {Y Y₂ : Term} {S : MW GW → Prop} (h₁ : MapsYLS (F J) Ty (TDen Nd Ty) Y S)
    (h₂ : MapsYL (F J) Ty (TDen Nd Ty) Y₂ S) {m : Nat} (hm : Kp ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) Y Y₂ = .ok (.atom "true") := by
  obtain ⟨Yl, S', rfl, mU, sS⟩ := mapsDL_of_ylsUK h₁
  have pR : DPut Ty (TDen Nd Ty) S Y₂ := by
    rcases h₂ with ⟨e, nn⟩ | ⟨r, e, fr, sr⟩
    · exact Or.inl ⟨e, nn⟩
    · exact Or.inr ⟨r, e, OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) fr, sr⟩
  have tU : Tp (.map Yl) := mapC ⟨Yl, rfl, descrC_mapsDLUK mU sub⟩
  have incl : TSub Nd Tp (.map Yl) Y₂ := by
    intro w hw
    obtain ⟨hn, w', hw', hS'⟩ := mapsDL_denUK sp sp' up tr (fun h => sub h) mU w hw
    exact dput_mem sp' pR hn hw' (sS w' hS')
  rw [sub2_eq, g_sub3T sp' tU (dput_tp sp up mapC pR) hm, bp_true.mpr incl]
  rfl

end

/-- The results of deleting at a split of the shapes, normalized: `:badmap` with no maps, or old values at the keys and
a flag that holds only when `FoundG` does, and does when there are maps. -/
theorem old_viewUO {Nd : List Term} {Fn Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
    {E : Term → Prop} (eN : E (.map [])) {Z : Term} {rk Os : List String} {ng : Term} {Ds Do : List String}
    {md : String} {st : Bool} {r : Term} (h : OldDelUO Nd Ty E Z rk Os ng Ds Do md st r) :
    (r = .atom "badmap" ∧ ∀ u, ¬MOfUK Nd Ty Z u) ∨ ∃ T Y el f, r = .tuple #[T, Y, Term.list el, boolAtom f] ∧ E T ∧
      (∀ x, TDen Nd Ty T x ↔ ∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) ∧
      (f = Bool.true → FoundG (MOfUK Nd Ty Z) rk Os ng Ds Do md st) ∧
      ((∃ u, MOfUK Nd Ty Z u) → FoundG (MOfUK Nd Ty Z) rk Os ng Ds Do md st → f = Bool.true) ∧
      (f = Bool.true → ∃ u, MOfUK Nd Ty Z u) := by
  rcases h with ⟨rfl | rfl, nm⟩ | ⟨T, Y, el, f, e, ex, hT, sT, fT'⟩
  · exact Or.inl ⟨rfl, nm⟩
  · refine Or.inr ⟨.map [], .map [], [], Bool.false, by simp [Term.list, boolAtom], eN, fun x => ?_,
      fun h => absurd h (by decide), fun ⟨u, hu⟩ => absurd hu (nm u), fun h => absurd h (by decide)⟩
    exact ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩
  · exact Or.inr ⟨T, Y, el, f, e, hT, sT, fT'.mp, fun _ h => fT'.mpr h, fun _ => ex⟩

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

/-- `map_delete_upper_key` on a static map type of a group at one call depth. -/
theorem g_del_static_coreUO {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundUO (.map X) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") =
        .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl hX (m := k + 1) (by omega)
  obtain ⟨bk, kD, -⟩ := descr_keyGP shX
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [supd_badUO sX mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have mo' : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 1)) (.map X) = .ok (.atom "true") := mo
  have kD' : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := kD
  obtain ⟨f₀, h₁⟩ := static_upd_inv sX run
  have h₁' : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (boolAtom Bool.true) = .ok (.tuple #[T, R, er, f₀]) := h₁
  obtain ⟨o₁, y₁, r₂, rr₂, o₂, y₂⟩ := g_part_delUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hX shX gs ok₂
    nr₂ na₂ hsf hKP hmd HR hJ hB hm Bool.true h₁'
  have hY := y₁ T R er f₀ rfl
  rcases old_viewUO sp (fN J) o₁ with ⟨e, -⟩ | ⟨T', Y', el, f, e, hT, sT, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have runE := supd_runUO sX mo' kD' h₁
  rw [run] at runE
  have ft : f = Bool.true := by cases f <;> simp_all
  subst ft
  have fnd := fF rfl
  obtain ⟨rk', Ds', -, gs₂, hk₂, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk₂ = rk' := map_atom_injUO erk
  obtain rfl : Ds₂ = Ds' := map_atom_injUO eDs
  have fnd₂ := foundG_key gs gs₂ (fun κ h => (hk₂ κ).mpr ((hkey κ).mp h)) rfl nr₂ fnd
  have ex := fM rfl
  rcases old_viewUO sp (fN J) o₂ with ⟨rfl, nm⟩ | ⟨T₂, Y₂, el₂, f₂, rfl, hT₂, sT₂, -, fF₂, -⟩
  · obtain ⟨u, hu⟩ := ex; exact absurd hu (nm u)
  obtain rfl := fF₂ ex fnd₂
  have run₂ := supd_runUO sX mo' kD' (s := splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) rr₂
  refine ⟨T₂, Y₂, Term.list el₂, by rw [run₂]; rfl, ?_, maps_subUO (F := F) sp sp' up tr mapC sub (J := J) hY
    (y₂ T₂ Y₂ (Term.list el₂) (boolAtom Bool.true) rfl ex) (by omega)⟩
  rw [sub2_eq, g_sub3T sp (sub hT) (sub hT₂) (by omega), bp_true.mpr (show TSub Nd Ty T T₂ from fun x hx => by
    obtain ⟨w, hw, κ, hκ, e⟩ := (sT x).mp hx
    exact (sT₂ x).mpr ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩)]
  rfl

end

end Elixir.STTDescrProofsTest.Nest
