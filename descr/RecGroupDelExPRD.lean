module

public import Erlang.program
public import RecGroupDelExPRC

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at the split of a gradual key type on a part of a map type of a group: the run exists
(`g_type_gs_exPR`), and its maps are exactly those `DRS` gives (`g_type_drsPR`). -/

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

/-- `g_static_drsPR` on the top type or a static map type of the group. -/
theorem g_type_drsPR {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {rs A' : List String}
    (hp : (neg = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, neg = .map N ∧ rs = [] ∧ A' = A)) {md : String}
    (hmd : Mode md) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (cOp (.map []) Bool.true md)
        (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s (cOp (.map []) Bool.true md) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    (∃ u, MOfUK Nd Ty Z u) → MapsYL (F M') Ty (TDen Nd Ty) Y (DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs neg Ds A' md) := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at h
    have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    rw [mOf_fieldUK (Or.inl ⟨rfl, rfl⟩)]
    exact g_static_drsPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) hsf hp hmd
      hM' (fun R hR => hMk _ R hb hR) HR hm st h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      rw [mOf_fieldUK (Or.inr ⟨B, rfl, hb⟩)]
      exact g_static_drsPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        hsf hp hmd hM' (fun R hR => hMk _ R hb hR) HR hm st h
    | none =>
      intro ⟨u, b, hZb, _⟩
      rcases hZb with ⟨e, -⟩ | ⟨B', e, hb'⟩
      · cases e
      · cases e; rw [hb] at hb'; cases hb'

/-- `g_static_gs_exPR` on the top type or a static map type of the group. -/
theorem g_type_gs_exPR {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String}
    (gs : GSplit rk Os ng Ds Do) {md : String} (hmd : Mode md) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    obtain ⟨res, h⟩ := g_static_gs_exPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) gs hmd
      hM' (fun R hR => hMk _ R hb hR) hm st
    refine ⟨res, ?_⟩
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk]
    exact h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      exact g_static_gs_exPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        gs hmd hM' (fun R hR => hMk _ R hb hR) hm st
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
      simp [getMapKeys_single, hb]

end

end Elixir.STTDescrProofsTest.Nest
