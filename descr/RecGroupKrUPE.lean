module

public import Erlang.program
public import RecGroupKrUPD

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `:keep` and `:reject` of a static value at the split of a gradual key type and at the split of its upper bound, on a
static or gradual map type whose parts are static types of a recursive group, from a bound on (`g_kr_mapUP`). -/

/-- The parts of a map type of the laws: a static map type, or a gradual one whose static part is empty or a static
type of the group and whose dynamic part is a static type of the group. -/
def MPartsUP (node : Term) (d : Nat) (X : List (Term × Term)) : Prop :=
  (mapLookup X (.atom "dynamic") = none ∧ Canonical (.map X) ∧
    «arrows_static?/2» (.map X) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∨
  ∃ Dy, mapLookup X (.atom "dynamic") = some Dy ∧ Canonical (.map (rmDyn X)) ∧
    (rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
    Canonical Dy ∧ «arrows_static?/2» Dy (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")

/-- `:keep` and `:reject` of a static value of the laws at the split of a gradual key type and at the split of its
upper bound, on a map type of the laws, from a bound on. -/
theorem g_kr_mapUP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X : List (Term × Term)} (hP : MPartsUP node d X) {v : Term} (cv : Canonical v)
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)))
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) (keep : Bool) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) v = .ok (.atom "false") → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (keepOp v keep) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
          (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (keepOp v keep) (.atom "true") =
          .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨A, Df, nf, hsf, hKP, HR⟩ := forms_ofUK hs (modeS keep) (mode_modeS keep)
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, hkey⟩ := gform_strs hs
  have HR' : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂ := fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ =>
    HR m bdd dnf _ st₁ st₂ (by rw [keepOp_cOp] at h₁; exact h₁) (by rw [keepOp_cOp] at h₂; exact h₂)
  rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
  · obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setupUO cn rn [.map X, v]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hXs cX (hx _ (by simp))
    obtain ⟨tV, sV⟩ := arrows_static_tda cn mt d hv cv (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J, hB⟩ := part_boundUO (.map X) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J + 1)
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm hne T R er run => ?_⟩
    have tyV : Ty v := sub (inF (tda_mono (Nat.le_succ _) tV))
    have vne : ∃ x, TDen Nd Ty v x := by
      rw [g_empty1T sp tyV (m := m) (by omega)] at hne
      by_cases h : ∀ w, ¬TDen Nd Ty v w
      · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
      · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
    exact g_kr_static_coreUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sX gs ok₂ nr₂ na₂ hkey hsf hKP
      tV vne sV keep HR' (J := J) (by omega) hB hm run
  · obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map (rmDyn X), Dy, v]
    have tS : TDA Nd L N (d + 1 + 1) (.map (rmDyn X)) := by
      rcases hS with e | hS
      · rw [e]; exact tda_map descrC_nil hashD_none
      · exact (arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))).1
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    obtain ⟨tV, sV⟩ := arrows_static_tda cn mt d hv cv (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundUO (.map (rmDyn X)) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂
    obtain ⟨J₂, hB₂⟩ := part_boundUO Dy rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + 1)
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm hne T R er run => ?_⟩
    have tyV : Ty v := sub (inF (tda_mono (Nat.le_succ _) tV))
    have vne : ∃ x, TDen Nd Ty v x := by
      rw [g_empty1T sp tyV (m := m) (by omega)] at hne
      by_cases h : ∀ w, ¬TDen Nd Ty v w
      · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
      · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
    exact g_kr_grad_coreUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg (fun h u => unf h u) hD tS tD shD
      gs ok₂ nr₂ na₂ hkey hsf hKP tV vne sV keep HR' (J := J₁ + J₂) (by omega)
      (part_bound_monoUO (by omega) hB₁) (part_bound_monoUO (by omega) hB₂) hm run

end Elixir.STTDescrProofsTest.Nest
