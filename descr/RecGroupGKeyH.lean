module

public import Erlang.program
public import RecGroupGKeyG

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_upper` for every recursive group (`g_put_gradual_upperGK`). -/

/-- The gradual put at a first split and the static put at a second split on the dynamic part, at the call depths of a
second deep invariant covering the updates and extra static map types, whose `map_only?/1` runs. -/
theorem g_gput_upper2_runGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {X : List (Term × Term)} {Dy v : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (cS : Canonical (.map (rmDyn X))) (cDy : Canonical Dy) (cv : Canonical v)
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hDy : «arrows_static?/2» Dy (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hI : rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s₁ neg₁ : Term} {r₁ : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₁ : GDnf s₁ neg₁ r₁ P₁) (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {s₂ neg₂ : Term} {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf s₂ neg₂ r₂ P₂) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w)
    (extra : List (List (Term × Term))) (cE : ∀ A ∈ extra, Canonical (.map A))
    (hE : ∀ A ∈ extra, «arrows_static?/2» (.map A) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → (∀ A ∈ extra, ∃ b : Bool, Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map A) =
        .ok (boolAtom b)) ∧
      ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₁ (forceOp v) (.atom "false") =
          .ok res ∧
        (res = .atom "badmap" ∨ ∃ R u, putRes res = .ok (.tuple #[.atom "ok", R]) ∧
          Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v)
            (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y, putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
              Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true"))) := by
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, runS₁, runD₁, -, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, hxE, po⟩ :=
    g_gput_setup2GK cn rn d cS cDy cv hS hDy hI hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono (extra.map Term.map)
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ⟨fun A mA => ?_, ?_⟩⟩
  · have tA := (arrows_static_tda cn mt (d + 1) (hE A mA) (cE A mA) (hxE _ (List.mem_map_of_mem mA))).1
    exact map_onlyGP plJ (tda_mono (by omega) tA) (m := m) (by omega)
  · exact g_gupd_upper2GK plJ sp mono fT fN inF sub cg ops lift hD po.one.tS po.one.tD po.one.shD po.one.eS po.one.tSd
      po.one.sSd po.one.dd po.two.dd po.inD (m := m) (by omega) (runS₁ m (by omega)) (runD₁ m (by omega))
      (runD₂ m (by omega))

/-- The static puts at two splits into a static map type: the first is a subtype of the second. -/
theorem g_supd_upper2GK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {B : List (Term × Term)} {v : Term} (cB : Canonical (.map B))
    (hB : «arrows_static?/2» (.map B) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (cv : Canonical v) (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s₁ neg₁ : Term} {r₁ : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₁ : GDnf s₁ neg₁ r₁ P₁) (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {s₂ neg₂ : Term} {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf s₂ neg₂ r₂ P₂) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) :
    ∃ Bd, ∀ m, Bd ≤ m → ∃ r₁, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp v)
        (.atom "false") = .ok r₁ ∧ (r₁ = .atom "badmap" ∨ ∃ Y₁ u, putRes r₁ = .ok (.tuple #[.atom "ok", Y₁]) ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) Y₁ = .ok u ∧
        ∃ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "false") =
          .ok r₂ ∧ (r₂ = .atom "badmap" ∨ ∃ Y₂, putRes r₂ = .ok (.tuple #[.atom "ok", Y₂]) ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y₂ = .ok (.atom "true"))) := by
  have e0 : rmDyn [(Term.atom "dynamic", Term.map B)] = [] := by simp [rmDyn]
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, -, runD₁, -, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, -, po⟩ :=
    g_gput_setup2GK (X := [(.atom "dynamic", .map B)]) cn rn d (by rw [e0]; exact canon_nilGP) cB cv (Or.inl e0) hB
      (Or.inl e0) hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono []
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  have sB : mapLookup B (.atom "dynamic") = none := by
    rcases po.one.shD with e | ⟨B', e, h⟩
    · cases e
    · cases e; exact h
  have nn : ∀ w, ¬GDen Nd L N (J + 1) (.map []) w := fun w => gdw_none plJ.pk.gc w
  have tN : TDA Nd L N (J + 1) (.map []) := tda_map descrC_nil hashD_none
  have weak : ∀ {rd Sd : Term}, (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd,
      rd = .tuple #[.map [], .map Yd, .nil, fd] ∧ TDA Nd L N (J + 1) (.map Yd) ∧
      mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w) →
      (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True) :=
    fun h => h.imp id (Or.imp id fun ⟨Yd, fd, e, t, sY, em, _⟩ => ⟨Yd, fd, e, t, sY, em, trivial⟩)
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ?_⟩
  obtain ⟨q₁, rq₁, h₁⟩ := g_supd2GK plJ sp mono fT fN inF sub cg ops lift po.one.tD sB (m := m) (by omega)
    (weak po.one.dd) (runD₁ m (by omega))
  obtain ⟨q₂, rq₂, h₂⟩ := g_supd2GK plJ sp mono fT fN inF sub cg ops lift po.one.tD sB (m := m) (by omega)
    (weak po.two.dd) (runD₂ m (by omega))
  refine ⟨q₁, rq₁, ?_⟩
  rcases h₁ with rfl | ⟨Yd₁, fd₁, e₁, tY₁, sY₁, h₁⟩
  · exact Or.inl rfl
  -- The left put, empty or the update, with the values of the dynamic update.
  obtain ⟨Y₁, hY₁, tY₁', sY₁', sem₁⟩ : ∃ Y₁ : List (Term × Term), putRes q₁ = .ok (.tuple #[.atom "ok", .map Y₁]) ∧
      TDA Nd L N (J + 1) (.map Y₁) ∧ mapLookup Y₁ (.atom "dynamic") = none ∧
      ∀ w, GDen Nd L N (J + 1) (.map Y₁) w → GDen Nd L N (J + 1) (.map Yd₁) w := by
    rcases h₁ with ⟨⟨-, emp⟩, rfl⟩ | rfl
    · exact ⟨[], by simp [putRes, pure, Except.pure], tN, rfl, fun w hw => absurd hw (nn w)⟩
    · exact ⟨Yd₁, by simp [putRes, pure, Except.pure], tY₁, sY₁, fun w hw => hw⟩
  refine Or.inr ⟨.map Y₁, .map Y₁, hY₁, ub_staticGP (Or.inr ⟨Y₁, rfl, sY₁'⟩) _, q₂, rq₂, ?_⟩
  rcases h₂ with rfl | ⟨Yd₂, fd₂, e₂, tY₂, sY₂, ⟨⟨-, emp⟩, rfl⟩ | rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨.map [], by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops lift
      (sub (inF tY₁')) sp.gc.ops.none (by omega) fun w hw => ?_⟩
    exact absurd (po.inD Yd₁ fd₁ Yd₂ fd₂ e₁ e₂ w (sem₁ w ((lift tY₁' w).mpr hw))) (emp w)
  · refine Or.inr ⟨.map Yd₂, by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops lift
      (sub (inF tY₁')) (sub (inF tY₂)) (by omega) fun w hw => ?_⟩
    exact (lift tY₂ w).mp (po.inD Yd₁ fd₁ Yd₂ fd₂ e₁ e₂ w (sem₁ w ((lift tY₁' w).mpr hw)))

end Elixir.STTDescrProofsTest.Nest
