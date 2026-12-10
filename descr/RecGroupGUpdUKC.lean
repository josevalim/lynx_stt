module

public import Erlang.program
public import RecGroupGUpdUKB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static/5` keeping, rejecting or deleting at a split related to a static split of the shapes, on the top
type or a static map type of a group (`g_type_krUK`, `g_type_delUK`), and the upper bound of `map_update_unchecked/4`
on a gradual map type from the updates of its parts (`g_gupd_upperUK`). -/

/-- The maps of the map field of the top type or a static map type, over a class. -/
def MOfUK (Nd : List Term) (Ty : Term → Prop) (Z : Term) (u : MW GW) : Prop :=
  ∃ b, MFieldOfKG Z b ∧ denMF Ty (TDen Nd Ty) b u = Bool.true

theorem mOf_fieldUK {Nd : List Term} {Ty : Term → Prop} {Z b : Term} (hb : MFieldOfKG Z b) :
    MOfUK Nd Ty Z = fun u => denMF Ty (TDen Nd Ty) b u = Bool.true :=
  funext fun u => propext ⟨fun ⟨b', hb', h⟩ => by rw [mfieldOf_uniqGK hb hb']; exact h, fun h => ⟨b, hb, h⟩⟩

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

/-- `g_static_krUK` on the top type or a static map type of the group. -/
theorem g_type_krUK {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {KP : MKey → Prop}
    (hKP : ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ → KP κ) {v : Term} (hv : TDA Nd L N n v)
    (vne : ∃ x, TDen Nd Ty v x) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (keep : Bool) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (keepOp v keep) (.atom "true") st₁ =
        .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ → RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s (keepOp v keep) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    MapsYLS (F M') Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep) := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at h
    have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    rw [mOf_fieldUK (Or.inl ⟨rfl, rfl⟩)]
    exact g_static_krUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) hsf hKP hv
      vne sv keep hM' (fun R hR => hMk _ R hb hR) HR hm st h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      rw [mOf_fieldUK (Or.inr ⟨B, rfl, hb⟩)]
      exact g_static_krUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        hsf hKP hv vne sv keep hM' (fun R hR => hMk _ R hb hR) HR hm st h
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
      simp [getMapKeys_single, hb] at h
      exact Or.inl h.2.1.symm

/-- `g_static_delUK` on the top type or a static map type of the group. -/
theorem g_type_delUK {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {KP : MKey → Prop}
    (hKP : ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ → KP κ) {md : String} (hmd : Mode md)
    {M' : Nat} (hM' : M' < M)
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
    MapsYLS (F M') Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP md) := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at h
    have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    rw [mOf_fieldUK (Or.inl ⟨rfl, rfl⟩)]
    exact g_static_delUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) hsf hKP hmd
      hM' (fun R hR => hMk _ R hb hR) HR hm st h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      rw [mOf_fieldUK (Or.inr ⟨B, rfl, hb⟩)]
      exact g_static_delUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        hsf hKP hmd hM' (fun R hR => hMk _ R hb hR) HR hm st h
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
      simp [getMapKeys_single, hb] at h
      exact Or.inl h.2.1.symm

end

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- The upper bound of `map_update_unchecked/4` on a map type whose parts' updates have map fields of level `j`: a
static map type, one level up, whose maps are maps of the parts' updates. -/
theorem g_gupd_upperUK {j : Nat} (hj : j < M) {X : List (Term × Term)} {s op : Term} {S : Term → MW V → Prop}
    {m : Nat} (hm : K + 4 ≤ m)
    (hsem : ∀ Z st T Y er f, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
      Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s op (.atom "true") st = .ok (.tuple #[T, Y, er, f]) →
      MapsYLS (F j) Ty den Y (S Z))
    {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") =
      .ok (.tuple #[T, R, er])) :
    ∃ (U : List (Term × Term)) (S' : MW V → Prop),
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok (.map U) ∧ MapsDL (F (j + 1)) Ty den U S' ∧
      ∀ w, S' w → S (.map (rmDyn X)) w ∨ ∃ Dy, mapLookup X (.atom "dynamic") = some Dy ∧ S Dy w := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    obtain ⟨f, hs⟩ := static_upd_inv (m := k + 1) hD run
    obtain ⟨Yl, S', rfl, mY, sY⟩ := mapsDL_of_ylsUK (hsem _ _ _ _ _ _ (Or.inl (by rw [rmDyn_static hD])) hs)
    refine ⟨Yl, S', ?_, ⟨mY.1, fun c hc => mfield_lvl mono (Nat.le_succ _) (mY.2.1 c hc), mY.2.2⟩,
      fun w h => Or.inl (by rw [rmDyn_static hD]; exact sY w h)⟩
    rw [upper_bound_run (Or.inr ⟨Yl, rfl, fun Dy e => by rw [mapsDL_static mY] at e; cases e⟩),
      upper_static (mapsDL_static mY)]
  | some Dy =>
    obtain ⟨Yd, res, sd, ⟨Td, ed, fd, hdy⟩, sYd, hres, hsd, hR⟩ := grad_upd_inv (m := k + 1) hD
      (fun Td Yd ed fd h => by
        rcases hsem _ _ _ _ _ _ (Or.inr hD) h with rfl | ⟨r, rfl, -, -⟩
        · exact ⟨[], rfl, by simp [mapLookup]⟩
        · exact ⟨_, rfl, by simp [mapLookup]⟩) run
    obtain ⟨Yd', S₂, eYd, mYd, sYd'⟩ := mapsDL_of_ylsUK (hsem _ _ _ _ _ _ (Or.inr hD) hdy)
    cases eYd
    obtain ⟨Sd, S₁, rfl, mSd, sSd⟩ : ∃ (Sd : List (Term × Term)) (S₁ : MW V → Prop), sd = .map Sd ∧
        MapsDL (F j) Ty den Sd S₁ ∧ ∀ w, S₁ w → S (.map (rmDyn X)) w := by
      rcases hsd with ⟨rfl, rfl⟩ | ⟨a, e, f, rfl⟩
      · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun _ h => h.elim⟩
      · exact mapsDL_of_ylsUK (hsem _ _ _ _ _ _ (Or.inl rfl) hres)
    obtain ⟨U, U', rfl, lU, mU⟩ := opt_union_dynUK obT mono sub fT fN ops hj (k := k) (by omega) mSd mYd hR
    refine ⟨U', _, ?_, mU, fun w h => h.elim (fun h => Or.inl (sSd w h)) fun h => Or.inr ⟨Dy, rfl, sYd' w h⟩⟩
    rw [upper_bound_run (Or.inr ⟨U, rfl, fun Dy' e => by rw [lU] at e; cases e; exact Or.inr ⟨U', rfl⟩⟩),
      upper_dyn lU]

end

end Elixir.STTDescrProofsTest.Nest
