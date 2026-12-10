module

public import Erlang.program
public import RecGroupGKeyL

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_atom` for every recursive group, the steps: putting at an atom of the upper bound of a gradual key
type is putting at the split of one atom, whose puts are puts at the split of the key type (`gkey_atomPA`), and the
static put at a first split into the dynamic part is a subtype of the upper bound of the gradual put at a second split,
when the dynamic update at the first holds values of the one at the second (`g_gupd_rev2PA`). -/

/-- An upper bound of a key type holding an atom: the top type, or a map type whose atom field holds it. -/
def AtomInPA (k : Term) (s : String) : Prop :=
  k = .atom "term" ∨ ∃ Y, k = .map Y ∧ amemV (mapLookup Y (.atom "atom")) (.atom s) = Bool.true

theorem upper_svPA {v : Term} (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) :
    upper v = v := by
  rcases sv with rfl | ⟨Z, rfl, sZ⟩
  · rfl
  · exact upper_static sZ

/-- `map_put_key/3` of a static value on a map type is the put at the split of the one atom. -/
theorem put_key_staticPA {m : Nat} {X : List (Term × Term)} {s : String} {v : Term}
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«map_put_key/3» (D m) (.map X) (.atom s) v = (do
      let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT [.atom s] (.atom "nil") []) (forceOp v) (.atom "false")
      putRes r) := by
  unfold Elixir.Module.Types.Descr.«map_put_key/3» Elixir.Module.Types.Descr.«map_put_shared/3»
  rcases sv with rfl | ⟨Z, rfl, sZ⟩
  · simp [Term.list, splitT, putRes]
    rfl
  · simp [getMapKeys_single, sZ, Term.list, splitT, putRes]
    rfl

theorem put_key_termPA {m : Nat} {s : String} {v : Term} :
    Elixir.Module.Types.Descr.«map_put_key/3» (D m) (.atom "term") (.atom s) v = .ok (.atom "badmap") := by
  simp [Elixir.Module.Types.Descr.«map_put_key/3»]

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

/-- A static update at a first split on the dynamic part of a gradual map type, and the gradual update at a second
split, whose dynamic update holds the first's: the static put is a subtype of the upper bound of the gradual put. -/
theorem g_gupd_rev2PA {X : List (Term × Term)} {Dy value rd₁ rS₂ Sd₂ fs₂ rd₂ : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (tS : TDA Nd L N (J + 1) (.map (rmDyn X)))
    (tD : TDA Nd L N (J + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (dd₁ : rd₁ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd₁ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True)
    (eS₂ : StatGP rS₂ Sd₂ fs₂) (tSd₂ : TDA Nd L N (J + 1) Sd₂)
    (sSd₂ : ∃ S, Sd₂ = .map S ∧ mapLookup S (.atom "dynamic") = none)
    (dd₂ : rd₂ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd₂ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd₂ w → GDen Nd L N (J + 1) (.map Yd) w)
    (inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] →
      rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
      ∀ w, GDen Nd L N (J + 1) (.map Yd₁) w → GDen Nd L N (J + 1) (.map Yd₂) w)
    {s₁ s₂ : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (hd₁ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₁ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₁)
    (hS₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS₂)
    (hd₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₂) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₂ (forceOp value) (.atom "false") =
        .ok res ∧
      (res = .atom "badmap" ∨ ∃ R u, putRes res = .ok (.tuple #[.atom "ok", R]) ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp value)
          (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y, putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) Y u = .ok (.atom "true"))) := by
  obtain ⟨bS, res, mo, run, cs⟩ := g_gupd_run2GK plJ sp mono fT fN inF sub cg ops lift hD tS shD eS₂ tSd₂ sSd₂ dd₂
    (m := m) (by omega) hS₂ hd₂
  rcases cs with ⟨rfl, -⟩ | ⟨rfl, hbD, Yd₂, fd₂, erd₂, hres⟩
  · exact ⟨_, run, Or.inl rfl⟩
  -- The dynamic update at the second split.
  obtain ⟨tY₂, em₂⟩ : TDA Nd L N (J + 1) (.map Yd₂) ∧
      ((fd₂ = .atom "false" ∨ fd₂ = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd₂) w) := by
    rcases dd₂ with e | nb | ⟨Yd', fd', e, tY, -, em, -⟩
    · rw [erd₂] at e; cases e
    · obtain ⟨b, hb⟩ := hbD; exact absurd hb (nb b)
    · rw [erd₂] at e
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨tY, em⟩
  have nn : ∀ w, ¬TDen Nd Ty (.map []) w := fun w => gdw_none sp.gc w
  have tyN : Ty (.map []) := sp.gc.ops.none
  -- The left side: the static update at the first split, given the values of the right side.
  have left : ∀ u, Ty u → (∀ w, GDen Nd L N (J + 1) (.map Yd₂) w → TDen Nd Ty u w) →
      ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp value)
        (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y, putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) Y u = .ok (.atom "true")) := by
    intro u tu hu B eB
    subst eB
    have sB : mapLookup B (.atom "dynamic") = none := by
      rcases shD with e | ⟨B', e, h⟩
      · cases e
      · cases e; exact h
    obtain ⟨r, rr, h⟩ := g_supd2GK plJ sp mono fT fN inF sub cg ops lift tD sB hm dd₁ hd₁
    refine ⟨r, rr, ?_⟩
    rcases h with rfl | ⟨Yd₁, fd₁, e₁, tY₁, -, ⟨⟨-, emp⟩, rfl⟩ | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨.map [], by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops lift
        tyN tu (by omega) fun w hw => absurd hw (nn w)⟩
    · exact Or.inr ⟨.map Yd₁, by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops lift
        (sub (inF tY₁)) tu (by omega) fun w hw => hu w (inD Yd₁ fd₁ Yd₂ fd₂ e₁ erd₂ w ((lift tY₁ w).mpr hw))⟩
  rcases hres with ⟨fe, rfl⟩ | ⟨fe, c, rfl, gc, lc, uc, slo, sup⟩
  · -- No dynamic put: the right side is empty, and so is the left side.
    refine ⟨_, run, Or.inr ⟨.map [], .map [], by simp [putRes, pure, Except.pure],
      by rw [upper_bound_run (Or.inr ⟨[], rfl, fun Dy h => by simp [mapLookup] at h⟩)]; rfl,
      left _ tyN fun w hw => absurd hw (em₂ fe w)⟩⟩
  · exact ⟨_, run, Or.inr ⟨c, upper c, by simp [putRes, pure, Except.pure], upper_bound_run (GGT.ubGN gc),
      left _ (sub uc) fun w hw => (sup w).mpr ((lift tY₂ w).mp hw)⟩⟩

end

/-- The static put at a first split on the dynamic part, and the gradual put at a second split, at the call depths of a
second deep invariant covering the updates and extra static map types, whose `map_only?/1` runs. -/
theorem g_gput_rev2_runPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
      ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₂ (forceOp v) (.atom "false") =
          .ok res ∧
        (res = .atom "badmap" ∨ ∃ R u, putRes res = .ok (.tuple #[.atom "ok", R]) ∧
          Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp v)
            (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y, putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
              Elixir.Module.Types.Descr.«subtype?/2» (D m) Y u = .ok (.atom "true"))) := by
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, -, runD₁, runS₂, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, hxE, po⟩ :=
    g_gput_setup2GK cn rn d cS cDy cv hS hDy hI hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono (extra.map Term.map)
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ⟨fun A mA => ?_, ?_⟩⟩
  · have tA := (arrows_static_tda cn mt (d + 1) (hE A mA) (cE A mA) (hxE _ (List.mem_map_of_mem mA))).1
    exact map_onlyGP plJ (tda_mono (by omega) tA) (m := m) (by omega)
  · exact g_gupd_rev2PA plJ sp mono fT fN inF sub cg ops lift hD po.one.tS po.one.tD po.one.shD
      (po.one.dd.imp id (Or.imp id fun ⟨Yd, fd, e, t, sY, em, _⟩ => ⟨Yd, fd, e, t, sY, em, trivial⟩))
      po.two.eS po.two.tSd po.two.sSd po.two.dd po.inD (m := m) (by omega) (runD₁ m (by omega))
      (runS₂ m (by omega)) (runD₂ m (by omega))

/-- Static puts at two splits into a static map type: the first is a subtype of the second, which is static. -/
theorem g_supd_sub2s_runPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
    ∃ Bd, ∀ m, Bd ≤ m → ∃ r₁ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp v)
        (.atom "false") = .ok r₁ ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "false") = .ok r₂ ∧
      (r₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes r₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes r₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        (∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd R₂ = .ok R₂) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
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
  obtain ⟨r₁, r₂, rr₁, rr₂, h⟩ := g_supd_sub2GK plJ sp mono fT fN inF sub cg ops lift po.one.tD sB (m := m) (by omega)
    (weak po.one.dd) (weak po.two.dd) po.inD po.badD (runD₁ m (by omega)) (runD₂ m (by omega))
  obtain ⟨r₂', rr₂', h₂⟩ := g_supd3GK plJ sp mono fT fN inF sub cg ops lift po.one.tD sB (m := m) (by omega)
    (weak po.two.dd) (runD₂ m (by omega))
  rw [rr₂] at rr₂'
  obtain rfl := Except.ok.inj rr₂'
  refine ⟨r₁, r₂, rr₁, rr₂, ?_⟩
  rcases h with h | ⟨R₁, R₂, p₁, p₂, sb⟩
  · exact Or.inl h
  refine Or.inr ⟨R₁, R₂, p₁, p₂, ?_, sb⟩
  rcases h₂ with ⟨rfl, -⟩ | ⟨-, -, Yd, fd, -, -, sY, ⟨-, rfl⟩ | rfl⟩
  · simp [putRes, pure, Except.pure] at p₂
  · simp [putRes, pure, Except.pure] at p₂
    subst p₂
    exact ub_staticGP (Or.inr ⟨[], rfl, rfl⟩)
  · simp [putRes, pure, Except.pure] at p₂
    subst p₂
    exact ub_staticGP (Or.inr ⟨Yd, rfl, sY⟩)

end Elixir.STTDescrProofsTest.Nest
