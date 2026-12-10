module

public import Erlang.program
public import RecGroupDelExPRD
public import RecGroupGPrecPD
public import RecGroupInsPrecise

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at the split of a gradual key type on a part of a map type of a group, at one call depth
(`g_part_precPR`): the run exists, its old values and flag are those `OldDelUO` gives, and its maps, when the part has
maps, exactly those `DRS` gives. -/

/-- The bounds of the levels of a part: of the static split of the shapes, of the split's existence and old values. -/
def PartBoundPR (Z : Term) (rk Os : List String) (ng : Term) (Ds Do : List String) (A Df : List String) (nf : Term)
    (J : Nat) : Prop :=
  ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) nf b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Df.length R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length +
        Os.length ≤ J)

/-- The levels of a part are bounded. -/
theorem part_boundPR (Z : Term) (rk Os : List String) (ng : Term) (Ds Do A Df : List String) (nf : Term) :
    ∃ J, PartBoundPR Z rk Os ng Ds Do A Df nf J := by
  cases hb : mapLookup (fieldsGU Z) (.atom "map") with
  | none => exact ⟨0, fun b R h => by rw [hb] at h; cases h⟩
  | some b =>
    obtain ⟨C₁, h₁⟩ := keys_lenUO b nf
    obtain ⟨C₃, h₃⟩ := keys_lenUO b ng
    refine ⟨updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Df.length C₁ +
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length C₃ +
      (2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + C₃ + Os.length),
      fun b' R h => ?_⟩
    rw [hb] at h
    obtain rfl := Option.some.inj h
    refine ⟨fun hR => ?_, fun hR => ?_, fun hR => ?_⟩
    · have := h₁ R hR; unfold updBoundBW at *; omega
    · have := h₃ R hR; unfold updBoundBW at *; omega
    · have := h₃ R hR; omega

theorem part_bound_monoPR {Z : Term} {rk Os : List String} {ng : Term} {Ds Do A Df : List String} {nf : Term}
    {J J' : Nat} (le : J ≤ J') (h : PartBoundPR Z rk Os ng Ds Do A Df nf J) :
    PartBoundPR Z rk Os ng Ds Do A Df nf J' :=
  fun b R hb => let ⟨a, c, e⟩ := h b R hb
    ⟨fun x => Nat.le_trans (a x) le, fun x => Nat.le_trans (c x) le, fun x => Nat.le_trans (e x) le⟩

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

/-- Deleting at the split of a gradual key type on a part of a map type: the run, its old values and flag, and its
maps. -/
theorem g_part_precPR {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundPR Z rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do) (cOp (.map []) Bool.true md)
        (.atom "true") (boolAtom st) = .ok r ∧
      OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r ∧
      ∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' md) := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  obtain ⟨r, hr⟩ := g_type_gs_exPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs hmd hJ (fun b R hb hR => (hB b R hb).2.1 hR) hm st
  refine ⟨r, hr, g_type_old_delUO pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs hmd st
      (fun b R hb hR => (hB b R hb).2.2 hR) hm hr, fun T Y er f e ex => ?_⟩
  subst e
  exact g_type_drsPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hsf hp hmd hJ (fun b R hb hR => (hB b R hb).1 hR) HR hm (boolAtom st) hr ex

end

end Elixir.STTDescrProofsTest.Nest
