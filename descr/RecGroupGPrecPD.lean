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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_atom` for every recursive group (`g_put_gradual_atomPA`): putting at an atom of the upper bound
of a gradual key type into the upper bound of a map type is a subtype of the upper bound of the put at the key type. -/

/-- The upper bound of a gradual type of the laws. -/
theorem ub_gradPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) {a : Term}
    {n : Nat} (ca : Canonical a)
    (hB : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (dd : Dispatcher) : Elixir.Module.Types.Descr.«upper_bound/1» dd a = .ok (upper a) := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [a]
  exact ub_upperGK cn mt ca (hx _ (by simp)) hB dd

/-- The upper bound of a gradual key type of the laws: a static type of the group whose atom sets hold atoms. -/
theorem upper_keyPA {node : Term} (cn : Canonical node) {Nd L : List Term} {N : Nat} (mt : node ∈ Nd) (d : Nat)
    {key : Term} (ck : Canonical key) (hx : HashD N (· ∈ L) key) {B : Nat}
    (hK : ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    TDA Nd L N (d + 1) (upper key) ∧
      (upper key = .atom "term" ∨ ∃ Y, upper key = .map Y ∧ mapLookup Y (.atom "dynamic") = none) ∧
      ∀ Y, upper key = .map Y → ∀ tag S, mapLookup Y (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
        (tag = "union" ∨ tag = "negation") → ASet S := by
  have hA := key_asetKG cn mt d (hK B (Nat.le_refl _)) ck hx
  rcases gradual_casesGP cn mt ck hx hK with ⟨hs, sk⟩ | ⟨X, Dy, rfl, hD, -, cDy, -, hDy, -⟩
  · obtain ⟨tk, -⟩ := arrows_static_tda cn mt d hs ck hx
    rw [upper_svPA sk]
    refine ⟨tk, sk, fun Y e => ?_⟩
    subst e
    exact hA Y (Or.inl rfl)
  · obtain ⟨tD, sD⟩ := arrows_static_tda cn mt d hDy cDy (hashD_of_lookup hx hD)
    rw [upper_dyn hD]
    refine ⟨tD, sD, fun Y e => ?_⟩
    subst e
    exact hA Y (Or.inr ⟨X, rfl, hD⟩)

/-- The split of a gradual key type of the laws, fixed from a bound on, as static splits whose puts its runs give,
one of which selects an atom its upper bound holds. -/
theorem gkey_atomPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : String} (hin : AtomInPA (upper key) s) :
    ∃ (Bk : Nat) (sk neg : Term) (Ss : List (List Term × Term × List Term)) (r : Nat),
      (∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok sk) ∧
      GDnf sk neg r (PutAny Ss) ∧ (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) ∧
      ∃ sp ∈ Ss, SplitKey sp.1 sp.2.1 sp.2.2 (.atom s) := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [key]
  obtain ⟨Kk, plK⟩ := pkL d
  have hk₀ := hK (BK + Kk) (by omega)
  have gK := gg_of_gradual cn mt d plK.pk (m := BK + Kk) (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨sk, neg, Ss, r, rs', neg', ds', run, g, na, oks, -, -, -, skS⟩ :=
    key_splitGK plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  -- The split of the upper bound selects the atoms it holds.
  obtain ⟨tU, sU, aU⟩ := upper_keyPA cn mt d ck (hx _ (by simp)) (fun m hm => hK m hm)
  obtain ⟨rs₀, neg₀, ds₀, run₀, -, -, -, sk₀⟩ := g_key_splitD plK.pk tU sU aU
  have e := (run Kk (Nat.le_refl _)).2
  rw [run₀ Kk (Nat.le_refl _)] at e
  simp only [splitT, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  have key₀ : SplitKey rs₀ neg₀ ds₀ (.atom s) := by
    refine (sk₀ _).mpr ?_
    show GDen Nd L N (d + 1) (upper key) ⟨.atm (.atom s), wf_atm _⟩
    rcases hin with e | ⟨Y, e, h⟩
    · rw [e]; exact (tyBase plK.pk.gc).den_term _
    · rw [e]; exact (gden_atmKG plK.pk (.atom s)).mpr h
  have key' : SplitKey rs' neg' ds' (.atom s) := by
    rw [← list_inj e.1, ← e.2.2.1, ← list_inj e.2.2.2]; exact key₀
  obtain ⟨sp, msp, ksp⟩ := (skS _).mpr key'
  refine ⟨Kk + 1, sk, neg, Ss, r, fun m hm => ?_, g, na, oks, sp, msp, ksp⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact (run m' (by omega)).1

/-- An atom whose type is a subtype of the upper bound of a gradual key type of the laws is held by it. -/
theorem atom_inPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : String}
    (hsub : ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) (atomT s) (upper key) =
      .ok (.atom "true")) : AtomInPA (upper key) s := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Bs, hs⟩ := hsub
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [key, atomT s]
  obtain ⟨K₀, pl⟩ := pkL d
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, -, -, -, inF, sub, -, lift, -⟩ := lev (d + 1) 0
  obtain ⟨tU, sU, -⟩ := upper_keyPA cn mt d ck (hx _ (by simp)) (fun m hm => hK m hm)
  have hA : HashD N (· ∈ L) (atomT s) := hx _ (by simp)
  have tA : TDA Nd L N (d + 1) (atomT s) :=
    single_tdaT (j := d) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, _, rfl, by simp [Lynx.Sets.elements?]⟩, .atom s,
      by simp [amemV, mapLookup]⟩)) (by unfold atomT at hA; cases hA with | map _ h₁ h₂ _ => exact h₂ (.atom "atom", .tuple #[.atom "union", .map [(.atom s, .nil)]]) (by simp))
  have h := hs (Bs + K) (by omega)
  rw [sub2_eq, g_sub3T sp (sub (inF tA)) (sub (inF tU)) (by omega)] at h
  have subA := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj h))
  have inA : TDen Nd Ty (atomT s) ⟨.atm (.atom s), wf_atm _⟩ :=
    (lift tA _).mp ((gden_atmKG pl.pk (.atom s)).mpr (by simp [amemV, mapLookup]))
  have inU := (lift tU _).mpr (subA _ inA)
  rcases sU with e | ⟨Y, e, -⟩
  · exact Or.inl e
  · rw [e] at inU
    exact Or.inr ⟨Y, e, (gden_atmKG pl.pk (.atom s)).mp inU⟩

/-- On gradual types of a group, putting at an atom of the upper bound of a key type into the upper bound of a map
type is a subtype of the upper bound of putting at the key type. -/
theorem g_put_gradual_atomPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : String}
    (hsub : ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) (atomT s) (upper key) =
      .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ R₁ R,
      Elixir.Module.Types.Descr.«map_put_key/3» (D m) (upper map) (.atom s) (upper value) =
        .ok (.tuple #[.atom "ok", R₁]) →
      Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.tuple #[.atom "ok", R]) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ u = .ok (.atom "true") := by
  have hin := atom_inPA cn rn d ck hGk hsub
  obtain ⟨Bk, sk, neg, Ss, r, runK, g, na, oks, sp₀, msp₀, ksp₀⟩ := gkey_atomPA cn rn d ck hGk hin
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  -- The split of the one atom, whose puts are puts at the key type.
  have okA : SplitOk [Term.atom s] (.atom "nil") [] := ⟨by simp, Or.inl rfl, by simp, by simp⟩
  have gA : GDnf (splitT [.atom s] (.atom "nil") []) (.atom "nil") [Term.atom s].length
      (PutAny [([.atom s], .atom "nil", [])]) :=
    gdnf_iff (gdnf_split okA fun N e => nomatch e) fun den M v w =>
      (putAny_single (sp := ([.atom s], .atom "nil", [])) den M v w).symm
  have naA : ∀ N', Term.atom "nil" = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s := fun N' e => nomatch e
  have oksA : ∀ sp ∈ [([Term.atom s], Term.atom "nil", ([] : List Term))],
      SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = [] := by
    intro sp msp; simp only [List.mem_singleton] at msp; subst msp; exact ⟨okA, fun N e => nomatch e⟩
  have keys : ∀ κ, SplitKey [Term.atom s] (.atom "nil") [] κ → SplitKey sp₀.1 sp₀.2.1 sp₀.2.2 κ := by
    intro κ h
    cases κ with
    | atom s' =>
      rcases h with h | ⟨N, e, -⟩
      · simp at h; subst h; exact ksp₀
      · cases e
    | dom k i => simp [SplitKey] at h
  have hPmA : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      PutAny [([Term.atom s], Term.atom "nil", ([] : List Term))] den M₁ v w →
      PutAny [([Term.atom s], Term.atom "nil", ([] : List Term))] den M₂ v w :=
    fun den M₁ M₂ v w h p => putAny_monoGK oksA den M₁ M₂ v w h p
  have hPm : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      PutAny Ss den M₁ v w → PutAny Ss den M₂ v w :=
    fun den M₁ M₂ v w h p => putAny_monoGK oks den M₁ M₂ v w h p
  have hmono : ∀ {V : Type} (den : Term → V → Prop) M v w,
      PutAny [([Term.atom s], Term.atom "nil", ([] : List Term))] den M v w → PutAny Ss den M v w := by
    intro V den M v w p
    obtain ⟨sp, msp, hp⟩ := p
    simp only [List.mem_singleton] at msp
    subst msp
    exact ⟨sp₀, msp₀, put_mono (fun u h => h) (fun x h => h) okA (oks sp₀ msp₀).1 (oks sp₀ msp₀).2 keys hp⟩
  -- The put at the atom from the update at its split.
  have fin : ∀ {M map : Term} {m : Nat} {R₁ R : Term} {r₁ res : Term},
      Elixir.Module.Types.Descr.«map_put_key/3» (D m) M (.atom s) (upper value) = putRes r₁ →
      Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = putRes res →
      (r₁ = .atom "badmap" ∨ res = .atom "badmap" ∨ ∃ Y₁ Y u, putRes r₁ = .ok (.tuple #[.atom "ok", Y₁]) ∧
        putRes res = .ok (.tuple #[.atom "ok", Y]) ∧ Elixir.Module.Types.Descr.«upper_bound/1» (D m) Y = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) Y₁ u = .ok (.atom "true")) →
      Elixir.Module.Types.Descr.«map_put_key/3» (D m) M (.atom s) (upper value) = .ok (.tuple #[.atom "ok", R₁]) →
      Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.tuple #[.atom "ok", R]) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ u = .ok (.atom "true") := by
    intro M mp m R₁ R r₁ res f₁ f₂ h p₁ p₂
    rw [f₁] at p₁
    rw [f₂] at p₂
    rcases h with rfl | rfl | ⟨Y₁, Y, u, h₁, h₂, hu, sb⟩
    · simp [putRes, pure, Except.pure] at p₁
    · simp [putRes, pure, Except.pure] at p₂
    · rw [h₁] at p₁
      rw [h₂] at p₂
      simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, true_and, and_true] at p₁ p₂
      subst p₁ p₂
      exact ⟨u, hu, sb⟩
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · have uv : upper value = value := upper_svPA sv
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨0, fun m _ R₁ R _ run => by simp [Elixir.Module.Types.Descr.«map_put/3»] at run⟩
      -- A static map type and a static value: both puts are static.
      have uX : upper (.map X) = .map X := upper_static sX
      obtain ⟨Bd, run⟩ := g_supd_sub2s_runPA cn rn d cm hs cv hvs gA naA g na hPmA hPm hmono
      refine ⟨Bk + Bd, fun m hm R₁ R p₁ p₂ => ?_⟩
      obtain ⟨r₁, r₂, rr₁, rr₂, h⟩ := run m (by omega)
      rw [uX, uv] at p₁
      refine fin (M := .map X) (by rw [uv, put_key_staticPA sv, rr₁]; rfl)
        (by rw [put_static_value_g (X := X) (runK m (by omega)) sv, rr₂]; rfl) ?_ (by rw [uv]; exact p₁) p₂
      rcases h with h | ⟨Y₁, Y, p₁', p₂', ub, sb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨Y₁, Y, Y, p₁', p₂', ub _, sb⟩)
    · -- A gradual map type and a static value: the upper bound of the map type is its dynamic part.
      have uX : upper (.map X) = Dy := upper_dyn hD
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      obtain ⟨B, run⟩ := g_gput_rev2_runPA cn rn d hD cS cDy cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hvs gA naA g na
        hPmA hPm hmono [] (by simp) (by simp)
      refine ⟨Bk + B, fun m hm R₁ R p₁ p₂ => ?_⟩
      rw [uX] at p₁
      rcases shD with rfl | ⟨Bm, rfl, sB⟩
      · rw [put_key_termPA] at p₁; cases p₁
      obtain ⟨-, res, rres, hres⟩ := run m (by omega)
      rcases hres with rfl | ⟨Y, u, hY, hu, stat⟩
      · rw [put_static_value_g (X := X) (runK m (by omega)) sv, rres] at p₂; simp [putRes, pure, Except.pure] at p₂
      obtain ⟨r₁, rr₁, h₁⟩ := stat Bm rfl
      refine fin (M := .map Bm) (by rw [uv, put_key_staticPA sv, rr₁]; rfl)
        (by rw [put_static_value_g (X := X) (runK m (by omega)) sv, rres]; rfl) ?_ p₁ p₂
      rcases h₁ with h | ⟨Y₁, p₁', sb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨Y₁, Y, u, p₁', hY, hu, sb⟩)
  -- A gradual value: its dynamic part is put into the type holding the map type's upper bound as dynamic part.
  have uV : upper (.map Zv) = Dv := upper_dyn hZ
  have svD := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
  have main : ∀ {X : List (Term × Term)}, Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      (upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none) →
      ∃ B, ∀ m, B ≤ m → ∀ R₁ R,
        Elixir.Module.Types.Descr.«map_put_key/3» (D m) (upper (.map X)) (.atom s) (upper (.map Zv)) =
          .ok (.tuple #[.atom "ok", R₁]) →
        Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) = .ok (.tuple #[.atom "ok", R]) →
        ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ u = .ok (.atom "true") := by
    intro X cS hS cY hY shY
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
    obtain ⟨B, run⟩ := g_gput_rev2_runPA cn rn d hD' cS' cY cDv (Or.inl e0) hY (Or.inl e0) hDv gA naA g na
      hPmA hPm hmono [rmDyn X] (by simpa using cS) (by simpa using hS)
    refine ⟨Bk + B, fun m hm R₁ R p₁ p₂ => ?_⟩
    rw [uV] at p₁
    rcases shY with e | ⟨Bm, e, sB⟩
    · rw [e, put_key_termPA] at p₁; cases p₁
    obtain ⟨mos, res, rres, hres⟩ := run m (by omega)
    obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
    have hk := runK m (by omega)
    cases b
    · rw [put_gradual_value_bad hk hZ mo] at p₂; cases p₂
    have pv := put_gradual_value_g hk hZ mo
    rcases hres with rfl | ⟨Y, u, hY, hu, stat⟩
    · rw [pv, rres] at p₂; simp [putRes, pure, Except.pure] at p₂
    obtain ⟨r₁, rr₁, h₁⟩ := stat Bm e
    rw [e] at p₁
    refine fin (M := .map Bm) (by rw [uV, put_key_staticPA svD, rr₁]; rfl) (by rw [pv, rres]; rfl) ?_
      (by rw [uV]; exact p₁) p₂
    rcases h₁ with h | ⟨Y₁, p₁', sb⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨Y₁, Y, u, p₁', hY, hu, sb⟩)
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ R₁ R _ run => by simp [Elixir.Module.Types.Descr.«map_put/3»] at run⟩
    have uX : upper (.map X) = .map X := upper_static sX
    have rX : rmDyn X = X := rmDyn_static sX
    exact main (by rw [rX]; exact cm) (by rw [rX]; exact hs) (by rw [uX]; exact cm) (by rw [uX]; exact hs)
      (by rw [uX]; exact Or.inr ⟨X, rfl, sX⟩)
  · have uX : upper (.map X) = Dy := upper_dyn hD
    have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
    exact main cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy) (by rw [uX]; exact shD)

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The setup of `map_put_precise` for every recursive group: putting static values at one split of keys into several
static map types or top types (the jobs), with results fixed at every call depth from a bound on, which a second deep
invariant covers; the results of jobs whose map types and values are included in those of others are included in theirs
(`g_jobs_setupPA`). -/

/-- Inclusion of types in every invariant of a group holding both. -/
def SubAllPA (a b : Term) : Prop :=
  ∀ (Nd L : List Term) (N d K : Nat), GPkg Nd L N d K → TDA Nd L N d a → TDA Nd L N d b → GSub Nd L N d a b

theorem suball_reflPA (a : Term) : SubAllPA a a := fun _ _ _ _ _ _ _ _ _ h => h

theorem suball_nonePA (a : Term) : SubAllPA (.map []) a := fun _ _ _ _ _ pk _ _ w h => absurd h (gdw_none pk.gc w)

theorem suball_transPA {a b c : Term} (hab : SubAllPA a b) (hbc : SubAllPA b c)
    (tb : ∀ (Nd L : List Term) (N d K : Nat), GPkg Nd L N d K → TDA Nd L N d a → TDA Nd L N d c → TDA Nd L N d b) :
    SubAllPA a c := fun Nd L N d K pk ta tc w h =>
  hbc Nd L N d K pk (tb Nd L N d K pk ta tc) tc w (hab Nd L N d K pk ta (tb Nd L N d K pk ta tc) w h)

/-- Inclusions checked by `subtype?/2` from a bound on. -/
theorem suball_of_subPA {a b : Term}
    (h : ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true")) :
    SubAllPA a b := by
  intro Nd L N d K pk ta tb
  obtain ⟨B, h⟩ := h
  have e := h (B + K) (by omega)
  rw [g_sub2 pk ta tb (by omega)] at e
  exact bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj e))

/-- Inclusions checked by an empty difference from a bound on. -/
theorem suball_of_diffPA {a b : Term}
    (h : ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true")) : SubAllPA a b := by
  intro Nd L N d K pk ta tb
  obtain ⟨BI, hI⟩ := h
  obtain ⟨c, tc, run⟩ := pk.gc.diff ta tb
  have h := hI (BI + K) (by omega)
  rw [run (BI + K) (by omega)] at h
  simp only [Except.bind] at h
  rw [g_empty1 pk tc (show K ≤ BI + K by omega)] at h
  have none : ∀ w, ¬GDen Nd L N d c w := bp_true.mp (boolAtom_inj (by simpa using h))
  have sem := pk.ex.1.diff ta tb (show K ≤ BI + K by omega) (run (BI + K) (by omega))
  exact fun w hw => Classical.byContradiction fun hn => none w ((sem w).mpr ⟨hw, hn⟩)

/-- The values of the result of a job. -/
def JobYPA (Nd L : List Term) (N J : Nat) (r : Term) (w : GW) : Prop :=
  ∃ Y f, r = .tuple #[.map [], .map Y, .nil, f] ∧ GDen Nd L N (J + 1) (.map Y) w

/-- What the second deep invariant gives of the update of a static map type or the top type at a split, as the
static and gradual updates read it. -/
def JobGPA (Nd L : List Term) (N J : Nat) (Z r : Term) : Prop :=
  (r = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Z b) ∨ ∃ Yd fd, r = .tuple #[.map [], .map Yd, .nil, fd] ∧
    TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
    ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True) ∧
  ∃ Sd fs, StatGP r Sd fs ∧ TDA Nd L N (J + 1) Sd ∧ (∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none) ∧
    ((fs = .atom "false" ∨ fs = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) Sd w) ∧
    ((∀ b, ¬MFieldOfKG Z b) → fs = .atom "false")

section
variable {Nd : List Term} {Fn Ty Tp : Term → Prop} {K Kp : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  (sp' : SPkg Fn Nd Tp nodeExp Kp) (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
include sp sp' up tr

/-- The top type holds, over `Ty`, maps of the map field of a map type holding it. -/
theorem mfield_sub_termPA {X' : List (Term × Term)} {b' : Term} (hb' : mapLookup X' (.atom "map") = some b')
    (fb' : MField Ty b') (sub : TSub Nd Tp (.atom "term") (.map X')) (w : MW GW) :
    denMF Ty (TDen Nd Ty) b' w = Bool.true := by
  obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
    (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) w [b']
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x rfl; assumption)
  have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
  have := sub (gwMp fs) (show TDen Nd Tp (.atom "term") (gwMp fs) from (tyBase sp'.gc).den_term _)
  rw [TDen, gdw_map_iff sp'.gc, hn, hb', hfs b' (by simp)] at this
  exact this

/-- Map types of a subtype hold, over `Ty`, maps of the map field of the supertype, for the top type too. -/
theorem mfield_subPA {Z₁ Z₂ b₁ b₂ : Term} (h₁ : MFieldOfKG Z₁ b₁) (h₂ : MFieldOfKG Z₂ b₂) (fb₁ : MField Ty b₁)
    (fb₂ : MField Ty b₂) (sub : TSub Nd Tp Z₁ Z₂) (w : MW GW) (hw : denMF Ty (TDen Nd Ty) b₁ w = Bool.true) :
    denMF Ty (TDen Nd Ty) b₂ w = Bool.true := by
  rcases h₂ with ⟨rfl, rfl⟩ | ⟨B₂, rfl, hb₂⟩
  · exact denMF_top _ w
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨B₁, rfl, hb₁⟩
  · exact mfield_sub_termPA sp sp' up tr hb₂ fb₂ sub w
  · exact mfield_sub_of sp sp' up tr hb₁ hb₂ fb₁ fb₂ sub w hw

/-- A map type whose map field holds a map has a map field when included in another. -/
theorem mfield_existsPA {Z₁ Z₂ b₁ : Term} (h₁ : MFieldOfKG Z₁ b₁) (fb₁ : MField Ty b₁) (sub : TSub Nd Tp Z₁ Z₂)
    (sh₂ : Z₂ = .atom "term" ∨ ∃ B, Z₂ = .map B) {w : MW GW} (hw : denMF Ty (TDen Nd Ty) b₁ w = Bool.true) :
    ∃ b₂, MFieldOfKG Z₂ b₂ := by
  rcases sh₂ with rfl | ⟨B₂, rfl⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
  cases hb₂ : mapLookup B₂ (.atom "map") with
  | some b₂ => exact ⟨b₂, Or.inr ⟨B₂, rfl, hb₂⟩⟩
  | none =>
    exfalso
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
      (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) w [b₁]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x rfl; assumption)
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    have inZ : TDen Nd Tp Z₁ (gwMp fs) := by
      rcases h₁ with ⟨rfl, -⟩ | ⟨B₁, rfl, hb₁⟩
      · exact (show TDen Nd Tp (.atom "term") (gwMp fs) from (tyBase sp'.gc).den_term _)
      · rw [TDen, gdw_map_iff sp'.gc, hn, hb₁, hfs b₁ (by simp)]
        exact hw
    have := sub _ inZ
    rw [TDen, gdw_map_iff sp'.gc, hn, hb₂, dn_none] at this
    cases this

end

theorem mem_jobs₁PA {jobs : List (Term × Term)} {jb : Term × Term} (mj : jb ∈ jobs) (f : Term × Term → Term)
    (extra : List Term) :
    jb.1 ∈ jobs.map Prod.fst ++ jobs.map Prod.snd ++ jobs.map f ++ extra :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mj)))

theorem mem_jobs₂PA {jobs : List (Term × Term)} {jb : Term × Term} (mj : jb ∈ jobs) (f : Term × Term → Term)
    (extra : List Term) :
    jb.2 ∈ jobs.map Prod.fst ++ jobs.map Prod.snd ++ jobs.map f ++ extra :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mj)))

theorem mem_jobs₃PA {jobs : List (Term × Term)} {jb : Term × Term} (mj : jb ∈ jobs) (f : Term × Term → Term)
    (extra : List Term) :
    f jb ∈ jobs.map Prod.fst ++ jobs.map Prod.snd ++ jobs.map f ++ extra :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mj))

/-- Putting static values at one split of keys into static map types or top types of a group (the jobs): the updates
run the same way at every call depth from a bound on, a second deep invariant covers them, and the results of jobs whose
map types and values are included in those of others are included in theirs. -/
theorem g_jobs_setupPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) (jobs : List (Term × Term))
    (hj : ∀ jb ∈ jobs, Canonical jb.1 ∧ (jb.1 = .map [] ∨
      «arrows_static?/2» jb.1 (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
      Canonical jb.2 ∧ «arrows_static?/2» jb.2 (.tuple #[.integer n, node]) = .ok (.atom "true"))
    {s neg : Term} {r : Nat} {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g : GDnf s neg r P) (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v₁ v₂ w, (∀ u, M₁ u → M₂ u) →
      (∀ x, den v₁ x → den v₂ x) → P den M₁ v₁ w → P den M₂ v₂ w) (extra : List Term) :
    ∃ (B₀ : Nat) (res : Term × Term → Term),
      (∀ jb ∈ jobs, ∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) jb.1 s
        (forceOp jb.2) (.atom "false") (boolAtom st) = .ok (res jb)) ∧
      ∃ (Nd L : List Term) (N J : Nat), n + 1 ≤ J ∧ node ∈ Nd ∧ (∀ a ∈ extra, HashD N (· ∈ L) a) ∧
        (∀ d, ∃ K, GPkgL Nd L N d K) ∧ LevGP Nd L N ∧
        (∀ jb ∈ jobs, TDA Nd L N (J + 1) jb.1 ∧ JobGPA Nd L N J jb.1 (res jb)) ∧
        (∀ jb₁ ∈ jobs, ∀ jb₂ ∈ jobs, SubAllPA jb₁.1 jb₂.1 → (∃ b, MFieldOfKG jb₁.1 b) → res jb₁ ≠ .atom "badmap" →
          (∃ b, MFieldOfKG jb₂.1 b) ∧ res jb₂ ≠ .atom "badmap") ∧
        (∀ jb₁ ∈ jobs, ∀ jb₂ ∈ jobs, SubAllPA jb₁.1 jb₂.1 → ((∀ b, ¬MFieldOfKG jb₁.1 b) ∨ SubAllPA jb₁.2 jb₂.2) →
          ∀ Y₁ f₁, res jb₁ = .tuple #[.map [], .map Y₁, .nil, f₁] →
            ∀ w, GDen Nd L N (J + 1) (.map Y₁) w → JobYPA Nd L N J (res jb₂) w) := by
  -- The parts, possibly empty.
  have tSany : ∀ {Nd L : List Term} {N : Nat} {Z : Term}, node ∈ Nd → HashD N (· ∈ L) Z → Canonical Z →
      (Z = .map [] ∨ «arrows_static?/2» Z (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      TDA Nd L N (n + 1 + 1) Z ∧ (Z = .atom "term" ∨ ∃ A, Z = .map A ∧ mapLookup A (.atom "dynamic") = none) := by
    intro Nd L N Z mt hh cZ hZ
    rcases hZ with rfl | hZ
    · exact ⟨tda_map descrC_nil hashD_none, Or.inr ⟨[], rfl, rfl⟩⟩
    · exact arrows_static_tda cn mt (n + 1) hZ cZ hh
  have bnd : ∀ (l : List (Term × Term)), ∃ M, ∀ jb ∈ l, ∀ b, MFieldOfKG jb.1 b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r ≤ M := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons jb l ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨M', hM'⟩ := dput_boundGP jb.1 r
      refine ⟨M + M', fun jb' mj b hb => ?_⟩
      rcases List.mem_cons.mp mj with rfl | mj
      · have := hM' b hb; omega
      · have := hM jb' mj b hb; omega
  obtain ⟨M, hM⟩ := bnd jobs
  -- A first deep invariant fixing the updates.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_put_setup cn rn (jobs.map Prod.fst ++ jobs.map Prod.snd)
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, fT₀, fN₀, inF₀, sub₀, ops₀, lift₀,
    obT₀⟩ := lev₀ (n + 1 + 1) M
  have ex₀ : ∀ jb : Term × Term, ∃ r' : Term, jb ∈ jobs → ∀ m, K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 ≤ m →
      ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) jb.1 s (forceOp jb.2) (.atom "false")
        (boolAtom st) = .ok r' := by
    intro jb
    by_cases mj : jb ∈ jobs
    · obtain ⟨cZ, hZ, cv, hv⟩ := hj jb mj
      have t := tSany mt₀ (hx₀ _ (List.mem_append_left _ (List.mem_map_of_mem mj))) cZ hZ
      obtain ⟨tV, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (List.mem_append_right _ (List.mem_map_of_mem mj)))
      obtain ⟨r', run, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ t.1 t.2
        tV sV g na (hM jb mj)
      exact ⟨r', fun _ => run⟩
    · exact ⟨.nil, fun h => absurd h mj⟩
  obtain ⟨res, hres⟩ := Classical.axiomOfChoice ex₀
  -- A second deep invariant covering the updates.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setupXGP cn rn
    (jobs.map Prod.fst ++ jobs.map Prod.snd ++ jobs.map (fun jb => r2GP (res jb)) ++ extra)
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT, Bz, top⟩ :=
    lev (n + 1 + 1) M
  have big : K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 ≤
      K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11) := by omega
  have big' : K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11 ≤
      K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11) := by omega
  have info : ∀ jb ∈ jobs, TDA Nd L N (n + 1 + 1) jb.1 ∧ TDA Nd L N (n + 1) jb.2 ∧
      ((res jb = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG jb.1 b) ∨
        ∃ b, MFieldOfKG jb.1 b ∧ MField (TDA Nd L N (n + 1)) b ∧ UpdGK Nd Ty b P jb.2 (res jb)) := by
    intro jb mj
    obtain ⟨cZ, hZ, cv, hv⟩ := hj jb mj
    have t := tSany mt (hx _ (mem_jobs₁PA mj _ extra)) cZ hZ
    obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (mem_jobs₂PA mj _ extra))
    obtain ⟨r', run', inf⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN t.1 t.2 tV sV g na
      (hM jb mj)
    have e : res jb = r' := Except.ok.inj ((hres jb mj _ big Bool.true).symm.trans (run' _ big' Bool.true))
    rw [e]
    exact ⟨t.1, tV, inf⟩
  -- The depth of the group covering the updates.
  obtain ⟨hTp, Fj, T, KT, spT, subTp, subA, trTp, trA⟩ := top (Bz + n + 1 + 1) (by omega)
  have br : ∀ {x}, Tp x → TDA Nd L N (Bz + n + 1 + 1) x → ∀ w, GDen Nd L N (Bz + n + 1 + 1) x w ↔ TDen Nd Tp x w :=
    fun tp ta w => (trA ta w).trans (trTp tp w).symm
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fT' : ∀ {b}, MField (TDA Nd L N (n + 1)) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N (n + 1))) (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty)
      (fun _ h => subB h) h) fb
  have tNone : TDA Nd L N (Bz + n + 1 + 1) (.map []) := tda_map descrC_nil hashD_none
  have nNone : ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map []) w := fun w => gdw_none (pkL (Bz + n + 1)).choose_spec.pk.gc w
  -- Inclusions of the invariant as inclusions over `Tp`.
  have tsub : ∀ {a b : Term}, TDA Nd L N (n + 1 + 1) a → TDA Nd L N (n + 1 + 1) b → SubAllPA a b → TSub Nd Tp a b :=
    fun ta tb h w hw => (tr (sub (inF tb)) w).mp ((lift tb w).mp (h _ _ _ _ _ pl.pk ta tb w ((lift ta w).mpr
      ((tr (sub (inF ta)) w).mpr hw))))
  have tsubV : ∀ {a b : Term}, TDA Nd L N (n + 1) a → TDA Nd L N (n + 1) b → SubAllPA a b →
      ∀ x, TDen Nd Ty a x → TDen Nd Ty b x := fun ta tb h x hx => by
    have ta' := tda_mono (Nat.le_succ _) ta
    have tb' := tda_mono (Nat.le_succ _) tb
    exact (lift tb' x).mp (h _ _ _ _ _ pl.pk ta' tb' x ((lift ta' x).mpr hx))
  -- The jobs, as the static and gradual updates read them.
  have job : ∀ jb ∈ jobs, JobGPA Nd L N (Bz + n + 1) jb.1 (res jb) := by
    intro jb mj
    obtain ⟨-, -, inf⟩ := info jb mj
    have mem := hx _ (mem_jobs₃PA mj (fun jb => r2GP (res jb)) extra)
    refine ⟨?_, ?_⟩
    · rcases inf with ⟨e, nb⟩ | ⟨b, mb, fb, ⟨e, -⟩ | ⟨Y, f, e, ne, hf, pY⟩⟩
      · exact Or.inr (Or.inl nb)
      · exact Or.inl e
      obtain ⟨Yd, rfl, sYd⟩ := dput_shapeGP pY
      have tpY : Tp (.map Yd) := dput_tp sp up mapC pY
      rw [e] at mem
      have tY : TDA Nd L N (Bz + n + 1 + 1) (.map Yd) := hTp tpY mem
      refine Or.inr (Or.inr ⟨Yd, f, e, tY, sYd, fun fe w hw => ?_, trivial⟩)
      obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
    · rcases inf with ⟨e, nb⟩ | ⟨b, mb, fb, ⟨e, emp⟩ | ⟨Y, f, e, ne, hf, pY⟩⟩
      · exact ⟨.map [], .atom "false", Or.inr e, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w, fun _ => rfl⟩
      · exact ⟨.map [], .atom "false", Or.inl ⟨e, rfl, rfl⟩, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w,
          fun h => absurd mb (h b)⟩
      · have tpY : Tp Y := dput_tp sp up mapC pY
        rw [e] at mem
        have tY : TDA Nd L N (Bz + n + 1 + 1) Y := hTp tpY mem
        refine ⟨Y, f, Or.inr e, tY, dput_shapeGP pY, fun fe w hw => ?_, fun h => absurd mb (h b)⟩
        obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
        rcases hf with rfl | h
        · rcases fe with e | e <;> simp at e
        · exact h w' hp
  refine ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11, res, fun jb mj => hres jb mj, Nd, L, N, Bz + n + 1, by omega,
    mt, fun a ma => hx a (List.mem_append_right _ ma), pkL, lev,
    fun jb mj => ⟨tda_mono (by omega) (info jb mj).1, job jb mj⟩, ?_, ?_⟩
  · -- A job holding maps does not give `:badmap`, nor does a job of a map type holding it.
    intro jb₁ mj₁ jb₂ mj₂ s12 ⟨b₁, mb₁⟩ ok₁
    obtain ⟨t₁, -, inf₁⟩ := info jb₁ mj₁
    obtain ⟨t₂, -, inf₂⟩ := info jb₂ mj₂
    obtain ⟨w₀, hw₀, fb₁⟩ : ∃ w, denMF Ty (TDen Nd Ty) b₁ w = Bool.true ∧ MField (TDA Nd L N (n + 1)) b₁ := by
      rcases inf₁ with ⟨-, nb⟩ | ⟨b, mb, fb, ⟨e, -⟩ | ⟨Y, f, -, ⟨w, hw⟩, -⟩⟩
      · exact absurd mb₁ (nb b₁)
      · exact absurd e ok₁
      · obtain rfl := mfieldOf_uniqGK mb mb₁; exact ⟨w, hw, fb⟩
    have sb := tsub t₁ t₂ s12
    have sh₂ : jb₂.1 = .atom "term" ∨ ∃ B, jb₂.1 = .map B := by
      rcases (hj jb₂ mj₂).2.1 with e | h
      · exact Or.inr ⟨[], e⟩
      · rcases (arrows_static_tda cn mt (n + 1) h (hj jb₂ mj₂).1 (hx _ (mem_jobs₁PA mj₂ _ extra))).2 with
          e | ⟨A, e, -⟩
        · exact Or.inl e
        · exact Or.inr ⟨A, e⟩
    obtain ⟨b₂, mb₂⟩ := mfield_existsPA sp sp' up tr mb₁ (fT' fb₁) sb sh₂ hw₀
    refine ⟨⟨b₂, mb₂⟩, fun bad => ?_⟩
    rcases inf₂ with ⟨-, nb⟩ | ⟨b, mb, fb, ⟨-, emp⟩ | ⟨Y, f, e, -⟩⟩
    · exact nb b₂ mb₂
    · obtain rfl := mfieldOf_uniqGK mb mb₂
      have := mfield_subPA sp sp' up tr mb₁ mb (fT' fb₁) (fT' fb) sb w₀ hw₀
      rw [emp w₀] at this; cases this
    · rw [e] at bad; cases bad
  · -- The results of included jobs are included.
    intro jb₁ mj₁ jb₂ mj₂ s12 sv Y₁ f₁ e₁ w hw
    obtain ⟨t₁, tv₁, inf₁⟩ := info jb₁ mj₁
    obtain ⟨t₂, tv₂, inf₂⟩ := info jb₂ mj₂
    have mem₁ := hx _ (mem_jobs₃PA mj₁ (fun jb => r2GP (res jb)) extra)
    have mem₂ := hx _ (mem_jobs₃PA mj₂ (fun jb => r2GP (res jb)) extra)
    rcases inf₁ with ⟨e, -⟩ | ⟨b₁, mb₁, fb₁, ⟨e, -⟩ | ⟨Z₁, g₁, e, ne₁, -, p₁⟩⟩
    · rw [e₁] at e
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      obtain ⟨rfl, -⟩ := e
      exact absurd hw (nNone w)
    · rw [e₁] at e; cases e
    rw [e₁] at e
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, true_and] at e
    obtain ⟨rfl, rfl, -⟩ := e
    have tp₁ : Tp (.map Y₁) := dput_tp sp up mapC p₁
    rw [e₁] at mem₁
    have tY₁ : TDA Nd L N (Bz + n + 1 + 1) (.map Y₁) := hTp tp₁ mem₁
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr p₁ w ((br tp₁ tY₁ w).mp hw)
    have sb := tsub t₁ t₂ s12
    have sv' : SubAllPA jb₁.2 jb₂.2 := sv.resolve_left fun nb => nb b₁ mb₁
    obtain ⟨w₀, hw₀⟩ := ne₁
    rcases inf₂ with ⟨e, nb⟩ | ⟨b₂, mb₂, fb₂, ⟨e, emp⟩ | ⟨Z₂, g₂, e, -, -, p₂⟩⟩
    · -- The second job has no map field, so the first holds no map.
      exfalso
      have sh₂ : jb₂.1 = .atom "term" ∨ ∃ B, jb₂.1 = .map B := by
        rcases (hj jb₂ mj₂).2.1 with e | h
        · exact Or.inr ⟨[], e⟩
        · rcases (arrows_static_tda cn mt (n + 1) h (hj jb₂ mj₂).1 (hx _ (mem_jobs₁PA mj₂ _ extra))).2 with
            e | ⟨A, e, -⟩
          · exact Or.inl e
          · exact Or.inr ⟨A, e⟩
      obtain ⟨b₂, mb₂⟩ := mfield_existsPA sp sp' up tr mb₁ (fT' fb₁) sb sh₂ hw₀
      exact nb b₂ mb₂
    · -- The second job's map field holds no map, so neither does the first's.
      exfalso
      have := mfield_subPA sp sp' up tr mb₁ mb₂ (fT' fb₁) (fT' fb₂) sb w₀ hw₀
      rw [emp w₀] at this; cases this
    obtain ⟨Y₂, rfl, -⟩ := dput_shapeGP p₂
    have tp₂ : Tp (.map Y₂) := dput_tp sp up mapC p₂
    rw [e] at mem₂
    have tY₂ : TDA Nd L N (Bz + n + 1 + 1) (.map Y₂) := hTp tp₂ mem₂
    exact ⟨Y₂, g₂, e, (br tp₂ tY₂ w).mpr (dput_mem sp' p₂ hn hw' (hPm _ _ _ _ _ _
      (fun u hu => mfield_subPA sp sp' up tr mb₁ mb₂ (fT' fb₁) (fT' fb₂) sb u hu) (tsubV tv₁ tv₂ sv') hp))⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_precise` for every recursive group, the two ways a put runs on the jobs of `g_jobs_setupPA`: a static put
on a static map type (`g_spathPA`) and a gradual put (`g_gpathPA`), each `:badmap` for its reasons or a gradual type
whose bounds hold the results of the jobs of its lower and upper parts. -/

/-- What a put gives on the jobs of its lower and upper parts. -/
def PathPA (Nd L : List Term) (N J : Nat) (Ty : Term → Prop) (m : Nat) (Lp : List (Term × Term)) (UP rL rU res : Term) :
    Prop :=
  (res = .atom "badmap" ∧ (Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Lp) = .ok (.atom "false") ∨
    (∀ b, ¬MFieldOfKG UP b) ∨ rU = .atom "badmap")) ∨
  (Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Lp) = .ok (.atom "true") ∧ (∃ b, MFieldOfKG UP b) ∧
    rU ≠ .atom "badmap" ∧ ∃ R, putRes res = .ok (.tuple #[.atom "ok", R]) ∧ GGT Nd Ty R ∧
    (∀ w, TDen Nd Ty (lower R) w ↔ JobYPA Nd L N J rL w) ∧ (∀ w, TDen Nd Ty (upper R) w ↔ JobYPA Nd L N J rU w))

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

/-- The static put on a static map type of a group, from its job. -/
theorem g_spathPA {B : List (Term × Term)} (tB : TDA Nd L N (J + 1) (.map B))
    (sB : mapLookup B (.atom "dynamic") = none) {value r s : Term} (jb : JobGPA Nd L N J (.map B) r) {m : Nat}
    (hm : KJ + Kl + K + 2 ≤ m)
    (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map B) s (forceOp value)
      (.atom "false") (boolAtom st) = .ok r) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s (forceOp value) (.atom "false") =
      .ok res ∧ PathPA Nd L N J Ty m B (.map B) r r res := by
  obtain ⟨res, run, h⟩ := g_supd3GK plJ sp mono fT fN inF sub cg ops lift tB sB hm jb.1 hd
  refine ⟨res, run, ?_⟩
  rcases h with ⟨rfl, why⟩ | ⟨mo, ⟨b, hb⟩, Yd, fd, e, tY, sY, h⟩
  · refine Or.inl ⟨rfl, ?_⟩
    rcases why with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl fun b hb => ?_)
      rcases hb with ⟨e, -⟩ | ⟨B', e, hb⟩
      · cases e
      · cases e; rw [h] at hb; cases hb
    · exact Or.inr (Or.inr h)
  have nn : ∀ w, ¬TDen Nd Ty (.map []) w := fun w => gdw_none sp.gc w
  have jy : ∀ w, JobYPA Nd L N J r w ↔ GDen Nd L N (J + 1) (.map Yd) w := fun w => by
    constructor
    · rintro ⟨Y, f, e', hw⟩
      rw [e] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e'
      obtain ⟨rfl, -⟩ := e'
      exact hw
    · exact fun hw => ⟨Yd, fd, e, hw⟩
  refine Or.inr ⟨mo, ⟨b, Or.inr ⟨B, rfl, hb⟩⟩, by rw [e]; simp, ?_⟩
  rcases h with ⟨⟨-, emp⟩, rfl⟩ | rfl
  · have lN : lower (.map []) = .map [] := by simp [lower, rmDyn]
    have uN : upper (.map []) = .map [] := by simp [upper, mapLookup]
    refine ⟨.map [], by simp [putRes, pure, Except.pure], ggt_noneGK sp, fun w => ?_, fun w => ?_⟩
    · rw [lN]; exact iff_of_false (nn w) fun h => emp w ((jy w).mp h)
    · rw [uN]; exact iff_of_false (nn w) fun h => emp w ((jy w).mp h)
  · have gY : GGT Nd Ty (.map Yd) := Or.inl ⟨sub (inF tY), Or.inr ⟨Yd, rfl, sY⟩⟩
    refine ⟨.map Yd, by simp [putRes, pure, Except.pure], gY, fun w => ?_, fun w => ?_⟩
    · rw [lower_static sY, jy w]; exact (lift tY w).symm
    · rw [upper_static sY, jy w]; exact (lift tY w).symm

/-- The gradual put on a gradual map type of a group, from the jobs of its parts, the static one's results in the
dynamic one's. -/
theorem g_gpathPA {X : List (Term × Term)} {Dy value rS rd s : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (tS : TDA Nd L N (J + 1) (.map (rmDyn X)))
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (jS : JobGPA Nd L N J (.map (rmDyn X)) rS) (jD : JobGPA Nd L N J Dy rd)
    (inc : ∀ Y₁ f₁, rS = .tuple #[.map [], .map Y₁, .nil, f₁] →
      ∀ w, GDen Nd L N (J + 1) (.map Y₁) w → JobYPA Nd L N J rd w)
    {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (hS : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS)
    (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp value) (.atom "false") =
      .ok res ∧ PathPA Nd L N J Ty m (rmDyn X) Dy rS rd res := by
  obtain ⟨Sd, fs, eS, tSd, sSd, -, -⟩ := jS.2
  -- The static results are among the dynamic ones.
  have sdY : ∀ w, GDen Nd L N (J + 1) Sd w → JobYPA Nd L N J rS w := fun w hw => by
    rcases eS with ⟨-, rfl, -⟩ | e
    · exact absurd hw (gdw_none plJ.pk.gc w)
    · obtain ⟨S, rfl, -⟩ := sSd
      exact ⟨S, fs, e, hw⟩
  have ySd : ∀ w, JobYPA Nd L N J rS w → GDen Nd L N (J + 1) Sd w := fun w ⟨Y, f, e, hw⟩ => by
    rcases eS with ⟨e', -⟩ | e'
    · rw [e] at e'; cases e'
    · rw [e] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at e'
      obtain ⟨rfl, -⟩ := e'
      exact hw
  have dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w := by
    rcases jD.1 with h | h | ⟨Yd, fd, e, tY, sY, em, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨Yd, fd, e, tY, sY, em, fun w hw => ?_⟩)
    obtain ⟨Y, f, e', hw'⟩ := sdY w hw
    obtain ⟨Y₂, f₂, e₂, hw₂⟩ := inc Y f e' w hw'
    rw [e] at e₂
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e₂
    obtain ⟨rfl, -⟩ := e₂
    exact hw₂
  obtain ⟨bS, res, mo, run, cs⟩ := g_gupd_run2GK plJ sp mono fT fN inF sub cg ops lift hD tS shD eS tSd sSd dd
    (m := m) (by omega) hS hd
  refine ⟨res, run, ?_⟩
  rcases cs with ⟨rfl, why⟩ | ⟨rfl, hbD, Yd, fd, erd, hres⟩
  · refine Or.inl ⟨rfl, ?_⟩
    rcases why with rfl | h | h
    · exact Or.inl mo
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨tY, em⟩ : TDA Nd L N (J + 1) (.map Yd) ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) := by
    rcases dd with e | nb | ⟨Yd', fd', e, tY, -, em, -⟩
    · rw [erd] at e; cases e
    · obtain ⟨b, hb⟩ := hbD; exact absurd hb (nb b)
    · rw [erd] at e
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨tY, em⟩
  have jy : ∀ w, JobYPA Nd L N J rd w ↔ GDen Nd L N (J + 1) (.map Yd) w := fun w => by
    constructor
    · rintro ⟨Y, f, e', hw⟩
      rw [erd] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e'
      obtain ⟨rfl, -⟩ := e'
      exact hw
    · exact fun hw => ⟨Yd, fd, erd, hw⟩
  have incl : ∀ w, JobYPA Nd L N J rS w → GDen Nd L N (J + 1) (.map Yd) w := fun w ⟨Y, f, e, hw⟩ =>
    (jy w).mp (inc Y f e w hw)
  refine Or.inr ⟨mo, hbD, by rw [erd]; simp, ?_⟩
  have nn : ∀ w, ¬TDen Nd Ty (.map []) w := fun w => gdw_none sp.gc w
  rcases hres with ⟨fe, rfl⟩ | ⟨fe, c, rfl, gc, -, -, slo, sup⟩
  · have lN : lower (.map []) = .map [] := by simp [lower, rmDyn]
    have uN : upper (.map []) = .map [] := by simp [upper, mapLookup]
    refine ⟨.map [], by simp [putRes, pure, Except.pure], ggt_noneGK sp, fun w => ?_, fun w => ?_⟩
    · rw [lN]; exact iff_of_false (nn w) fun h => em fe w (incl w h)
    · rw [uN]; exact iff_of_false (nn w) fun h => em fe w ((jy w).mp h)
  · refine ⟨c, by simp [putRes, pure, Except.pure], gc, fun w => ?_, fun w => ?_⟩
    · rw [slo w]
      exact ⟨fun h => sdY w ((lift tSd w).mpr h), fun h => (lift tSd w).mp (ySd w h)⟩
    · rw [sup w, jy w]
      exact (lift tY w).symm

end

/-- `map_only?/1` on a static map type of a group: whether it holds maps only. -/
theorem map_only_semPA {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Z : List (Term × Term)}
    (tZ : TDA Nd L N (J + 1) (.map Z)) {m : Nat} (hm : KJ ≤ m) :
    Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (boolAtom (bp (∀ w,
      GDen Nd L N (J + 1) (.map Z) w → (gptW (TDA Nd L N (J + 1)) Nd nodeExp w).1.1 = "map"))) := by
  have sX := tda_succ_fields plJ.pk.gc.shape tZ
  have tR : TDA Nd L N (J + 1) (.map (rmM Z)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD tZ))
  have e : bp (∀ w, ¬GDen Nd L N (J + 1) (.map (rmM Z)) w) =
      bp (∀ w, GDen Nd L N (J + 1) (.map Z) w → (gptW (TDA Nd L N (J + 1)) Nd nodeExp w).1.1 = "map") := by
    congr 1
    apply propext
    have sR : ∀ w, GDen Nd L N (J + 1) (.map (rmM Z)) w ↔
        GDen Nd L N (J + 1) (.map Z) w ∧ (gptW (TDA Nd L N (J + 1)) Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [GDen, GDen, gdw_map_iff plJ.pk.gc, gdw_map_iff plJ.pk.gc, lookup_rmM]
      by_cases h : (gptW (TDA Nd L N (J + 1)) Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    constructor
    · intro h w hw
      exact Classical.byContradiction fun hn => h w ((sR w).mpr ⟨hw, hn⟩)
    · intro h w hw
      exact ((sR w).mp hw).2 (h w ((sR w).mp hw).1)
  rw [← e]
  simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
    equalExact_eq_decide]
  exact g_empty1 plJ.pk tR hm

/-- Map types holding maps only hold only maps of subtypes. -/
theorem map_only_monoPA {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Z₁ Z₂ : List (Term × Term)}
    (t₁ : TDA Nd L N (J + 1) (.map Z₁)) (t₂ : TDA Nd L N (J + 1) (.map Z₂))
    (sub : GSub Nd L N (J + 1) (.map Z₂) (.map Z₁)) {m : Nat} (hm : KJ ≤ m)
    (h : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z₁) = .ok (.atom "true")) :
    Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z₂) = .ok (.atom "true") := by
  rw [map_only_semPA plJ t₁ hm] at h
  have h' := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj h))
  rw [map_only_semPA plJ t₂ hm, bp_true.mpr fun w hw => h' w (sub w hw)]
  rfl

/-- The top type does not hold maps only. -/
theorem map_only_termPA {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Z : List (Term × Term)}
    (tZ : TDA Nd L N (J + 1) (.map Z)) (sub : GSub Nd L N (J + 1) (.atom "term") (.map Z)) {m : Nat} (hm : KJ ≤ m)
    (h : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (.atom "true")) : False := by
  rw [map_only_semPA plJ tZ hm] at h
  have h' := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj h))
  have := h' ⟨.atm .nil, wf_atm _⟩ (sub _ ((tyBase plJ.pk.gc).den_term _))
  rw [gptW_nameKG] at this
  simp [gvNameKG] at this

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_precise` for every recursive group, the sides: how `map_put/3` runs on a map type and a value
(`PathDescPA`, `side_descPA`), and what it gives on the jobs of its lower and upper parts (`SideOutPA`, `g_sidePA`);
two sides whose jobs are included give precise results (`g_combinePA`). -/

/-- How `map_put/3` runs at a split of keys: a static put on a static map type, a gradual put on a gradual map type of
a static value, or the put of the dynamic part of a gradual value. -/
def PathDescPA (Bk : Nat) (sk mp key v : Term) (Lx : List (Term × Term)) (LP UP vt : Term) : Prop :=
  (∃ B, mapLookup B (.atom "dynamic") = none ∧ Lx = B ∧ LP = .map B ∧ UP = .map B ∧
    ∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = (do
      let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) sk (forceOp vt) (.atom "false")
      putRes r)) ∨
  (∃ X, mapLookup X (.atom "dynamic") = some UP ∧ Lx = rmDyn X ∧ LP = .map (rmDyn X) ∧
    ∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = (do
      let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) sk (forceOp vt) (.atom "false")
      putRes r)) ∨
  (∃ X, Lx = rmDyn X ∧ LP = .map [] ∧ mapLookup (dynG X) (.atom "dynamic") = some UP ∧ ∀ m, Bk ≤ m →
    (Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Lx) = .ok (.atom "false") →
      Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = .ok (.atom "badmap")) ∧
    (Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Lx) = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = (do
        let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map (dynG X)) sk (forceOp vt)
          (.atom "false")
        putRes r)))

/-- What `map_put/3` gives on the jobs of the lower and upper parts. -/
def SideOutPA (Nd L : List Term) (N J : Nat) (Ty : Term → Prop) (m : Nat) (mp key v : Term)
    (Lx : List (Term × Term)) (UP rL rU : Term) : Prop :=
  (Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = .ok (.atom "badmap") ∧
    (Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Lx) = .ok (.atom "false") ∨
      (∀ b, ¬MFieldOfKG UP b) ∨ rU = .atom "badmap")) ∨
  (Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Lx) = .ok (.atom "true") ∧ (∃ b, MFieldOfKG UP b) ∧
    rU ≠ .atom "badmap" ∧ ∃ R, Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = .ok (.tuple #[.atom "ok", R]) ∧
    GGT Nd Ty R ∧ (∀ w, TDen Nd Ty (lower R) w ↔ JobYPA Nd L N J rL w) ∧
    (∀ w, TDen Nd Ty (upper R) w ↔ JobYPA Nd L N J rU w))

theorem side_of_pathPA {Nd L : List Term} {N J : Nat} {Ty : Term → Prop} {m : Nat} {mp key v : Term}
    {Lx : List (Term × Term)} {UP rL rU res : Term} (p : PathPA Nd L N J Ty m Lx UP rL rU res)
    (run : Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = putRes res) :
    SideOutPA Nd L N J Ty m mp key v Lx UP rL rU := by
  rcases p with ⟨rfl, why⟩ | ⟨mo, fld, nb, R, pr, gR, lo, up⟩
  · exact Or.inl ⟨by rw [run]; rfl, why⟩
  · exact Or.inr ⟨mo, fld, nb, R, by rw [run, pr], gR, lo, up⟩

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

/-- `map_put/3` on a side, from the jobs of its lower and upper parts. -/
theorem g_sidePA {Bk : Nat} {sk mp key v : Term} {Lx : List (Term × Term)} {LP UP vt rL rU : Term}
    (pd : PathDescPA Bk sk mp key v Lx LP UP vt) (tLx : TDA Nd L N (J + 1) (.map Lx))
    (shU : UP = .atom "term" ∨ ∃ B, UP = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (jL : JobGPA Nd L N J LP rL) (jU : JobGPA Nd L N J UP rU)
    (inc : ∀ Y f, rL = .tuple #[.map [], .map Y, .nil, f] →
      ∀ w, GDen Nd L N (J + 1) (.map Y) w → JobYPA Nd L N J rU w)
    {m : Nat} (hk : Bk ≤ m) (hm : KJ + Kl + K + 2 ≤ m)
    (runL : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) LP sk (forceOp vt) (.atom "false")
      (boolAtom st) = .ok rL)
    (runU : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) UP sk (forceOp vt) (.atom "false")
      (boolAtom st) = .ok rU) :
    SideOutPA Nd L N J Ty m mp key v Lx UP rL rU := by
  rcases pd with ⟨B, sB, rfl, rfl, rfl, put⟩ | ⟨X, hD, rfl, rfl, put⟩ | ⟨X, rfl, rfl, hD, put⟩
  · obtain rfl : rL = rU := Except.ok.inj ((runL Bool.true).symm.trans (runU Bool.true))
    obtain ⟨res, run, p⟩ := g_spathPA plJ sp mono fT fN inF sub cg ops lift tLx sB jU hm runU
    exact side_of_pathPA p (by rw [put m hk, run]; rfl)
  · obtain ⟨res, run, p⟩ := g_gpathPA plJ sp mono fT fN inF sub cg ops lift hD tLx shU jL jU inc hm runL runU
    exact side_of_pathPA p (by rw [put m hk, run]; rfl)
  · obtain ⟨b, mo⟩ := map_onlyGP plJ tLx (m := m) (by omega)
    cases b
    · exact Or.inl ⟨(put m hk).1 mo, Or.inl mo⟩
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have tN : TDA Nd L N (J + 1) (.map (rmDyn (dynG X))) := by rw [e0]; exact tda_map descrC_nil hashD_none
    have jL' : JobGPA Nd L N J (.map (rmDyn (dynG X))) rL := by rw [e0]; exact jL
    have runL' : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn (dynG X))) sk (forceOp vt)
        (.atom "false") (boolAtom st) = .ok rL := by rw [e0]; exact runL
    obtain ⟨res, run, p⟩ := g_gpathPA plJ sp mono fT fN inF sub cg ops lift hD tN shU jL' jU inc hm runL' runU
    have run' : Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = putRes res := by
      rw [(put m hk).2 mo, run]; rfl
    rcases p with ⟨rfl, why⟩ | ⟨-, fld, nb, R, pr, gR, lo, up⟩
    · refine Or.inl ⟨by rw [run']; rfl, ?_⟩
      rcases why with h | h | h
      · exfalso
        have tE : TDA Nd L N (J + 1) (.map []) := tda_map descrC_nil hashD_none
        rw [e0, map_only_semPA plJ tE (show KJ ≤ m by omega),
          bp_true.mpr fun w hw => absurd hw (gdw_none plJ.pk.gc w)] at h
        simp [boolAtom] at h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inr ⟨mo, fld, nb, R, by rw [run', pr], gR, lo, up⟩

end

/-- Two sides whose jobs are included give precise results. -/
theorem g_combinePA {Nd L : List Term} {N J : Nat} {Fn Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
    {m : Nat} (hm : K ≤ m) {mp₁ mp₂ key v₁ v₂ : Term} {Lx₁ Lx₂ : List (Term × Term)} {UP₁ UP₂ rL₁ rL₂ rU₁ rU₂ : Term}
    (s₁ : SideOutPA Nd L N J Ty m mp₁ key v₁ Lx₁ UP₁ rL₁ rU₁)
    (s₂ : SideOutPA Nd L N J Ty m mp₂ key v₂ Lx₂ UP₂ rL₂ rU₂)
    (mo12 : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Lx₁) = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Lx₂) = .ok (.atom "true"))
    (x2 : (∃ b, MFieldOfKG UP₁ b) → rU₁ ≠ .atom "badmap" → (∃ b, MFieldOfKG UP₂ b) ∧ rU₂ ≠ .atom "badmap")
    (lo : ∀ w, JobYPA Nd L N J rL₂ w → JobYPA Nd L N J rL₁ w)
    (up : ∀ w, JobYPA Nd L N J rU₁ w → JobYPA Nd L N J rU₂ w) {R : Term}
    (hR : Elixir.Module.Types.Descr.«map_put/3» (D m) mp₁ key v₁ = .ok (.tuple #[.atom "ok", R])) :
    ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) mp₂ key v₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
      «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  rcases s₁ with ⟨e, -⟩ | ⟨mo₁, f₁, nb₁, R', run', g₁, l₁, u₁⟩
  · rw [e] at hR; cases hR
  rw [run'] at hR
  simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, true_and, and_true] at hR
  subst hR
  obtain ⟨f₂, nb₂⟩ := x2 f₁ nb₁
  rcases s₂ with ⟨-, h | h | h⟩ | ⟨-, -, -, R₂, run₂, g₂, l₂, u₂⟩
  · rw [mo12 mo₁] at h; simp at h
  · obtain ⟨b, hb⟩ := f₂; exact absurd hb (h b)
  · exact absurd h nb₂
  exact ⟨R₂, run₂, g_prec_bounds sp hm (lower_bound_run g₁.shape) (upper_bound_run g₁.ubGN)
    (lower_bound_run g₂.shape) (upper_bound_run g₂.ubGN) g₁.lo g₁.up g₂.lo g₂.up
    (fun w h => (l₁ w).mpr (lo w ((l₂ w).mp h))) (fun w h => (u₂ w).mpr (up w ((u₁ w).mp h)))⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_precise` for every recursive group (`g_put_precisePA`): putting a less precise value at a key type into a
less precise map type gives a less precise type. Both sides run as jobs of one invariant (`g_jobs_setupPA`), whose
lower parts are included one way and upper parts the other way. -/

theorem lower_svPA {v : Term} (sv : ∀ Z, v = .map Z → mapLookup Z (.atom "dynamic") = none) : lower v = v := by
  cases v with
  | map Z => exact lower_static (sv Z rfl)
  | _ => rfl

/-- The split of a gradual key type of the laws, fixed from a bound on, as static splits whose puts its runs give. -/
theorem gkey_oksPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ (Bk : Nat) (sk neg : Term) (Ss : List (List Term × Term × List Term)) (r : Nat),
      (∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok sk) ∧
      GDnf sk neg r (PutAny Ss) ∧ (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [key]
  obtain ⟨Kk, plK⟩ := pkL d
  have hk₀ := hK (BK + Kk) (by omega)
  have gK := gg_of_gradual cn mt d plK.pk (m := BK + Kk) (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨sk, neg, Ss, r, rs', neg', ds', run, g, na, oks, -⟩ :=
    key_splitGK plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  refine ⟨Kk + 1, sk, neg, Ss, r, fun m hm => ?_, g, na, oks⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact (run m' (by omega)).1

/-- Precise gradual types of the laws: the lower bound of the second is included in that of the first, and the upper
bound of the first in that of the second. -/
theorem prec_suballPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    {a b : Term} {n : Nat} (ca : Canonical a) (cb : Canonical b)
    (ha : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hb : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) b (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) a b = .ok (.atom "true")) :
    SubAllPA (lower b) (lower a) ∧ SubAllPA (upper a) (upper b) := by
  have sh : ∀ {x : Term}, Canonical x →
      (∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) x (.tuple #[.integer n, node]) = .ok (.atom "true")) →
      x = .atom "term" ∨ ∃ X, x = .map X := by
    intro x cx ⟨B, h⟩
    obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [x]
    rcases gradual_casesGP cn mt cx (hx _ (by simp)) h with ⟨-, rfl | ⟨A, rfl, -⟩⟩ | ⟨X, Dy, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨A, rfl⟩
    · exact Or.inr ⟨X, rfl⟩
  obtain ⟨B, pr⟩ := pr
  have both : ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) (lower b) (lower a) = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (upper a) (upper b) = .ok (.atom "true") := by
    intro m hm
    have h := pr m hm
    unfold «precise?/2» at h
    simp only [lower_bound_run (sh cb hb), lower_bound_run (sh ca ha), ub_gradPA cn rn ca ha, ub_gradPA cn rn cb hb,
      Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true] at h
    exact h
  exact ⟨suball_of_subPA ⟨B, fun m hm => (both m hm).1⟩, suball_of_subPA ⟨B, fun m hm => (both m hm).2⟩⟩

/-- How `map_put/3` runs on a gradual map type and a gradual value of the laws, and the jobs of its parts. -/
theorem side_descPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {mp v key : Term} (cm : Canonical mp) (cv : Canonical v)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) mp (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {Bk : Nat} {sk : Term}
    (runK : ∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok sk) :
    mp = .atom "term" ∨ ∃ (Lx : List (Term × Term)) (LP UP vt : Term), PathDescPA Bk sk mp key v Lx LP UP vt ∧
      lower mp = .map Lx ∧ upper mp = UP ∧ upper v = vt ∧
      ((vt = v ∧ LP = .map Lx ∧ ∀ Z, v = .map Z → mapLookup Z (.atom "dynamic") = none) ∨
        (LP = .map [] ∧ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") ≠ none)) ∧
      (Canonical LP ∧ (LP = .map [] ∨
        «arrows_static?/2» LP (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))) ∧
      (Canonical UP ∧ «arrows_static?/2» UP (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
      (Canonical vt ∧ «arrows_static?/2» vt (.tuple #[.integer d, node]) = .ok (.atom "true")) ∧
      SubAllPA LP UP ∧ Canonical (.map Lx) ∧ (Lx = [] ∨
        «arrows_static?/2» (.map Lx) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
      (UP = .atom "term" ∨ ∃ B, UP = .map B ∧ mapLookup B (.atom "dynamic") = none) := by
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [mp, v]
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  -- A gradual value: its dynamic part is put into the type holding the map type's upper bound as dynamic part.
  have g2 : ∀ {X Zv : List (Term × Term)} {Dv : Term}, mp = .map X → v = .map Zv →
      mapLookup Zv (.atom "dynamic") = some Dv → Canonical Dv →
      «arrows_static?/2» Dv (.tuple #[.integer d, node]) = .ok (.atom "true") → Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      (upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none) →
      ∃ (Lx : List (Term × Term)) (LP UP vt : Term), PathDescPA Bk sk mp key v Lx LP UP vt ∧
        lower mp = .map Lx ∧ upper mp = UP ∧ upper v = vt ∧
        ((vt = v ∧ LP = .map Lx ∧ ∀ Z, v = .map Z → mapLookup Z (.atom "dynamic") = none) ∨
          (LP = .map [] ∧ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") ≠ none)) ∧
        (Canonical LP ∧ (LP = .map [] ∨
          «arrows_static?/2» LP (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))) ∧
        (Canonical UP ∧ «arrows_static?/2» UP (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
        (Canonical vt ∧ «arrows_static?/2» vt (.tuple #[.integer d, node]) = .ok (.atom "true")) ∧
        SubAllPA LP UP ∧ Canonical (.map Lx) ∧ (Lx = [] ∨
          «arrows_static?/2» (.map Lx) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
        (UP = .atom "term" ∨ ∃ B, UP = .map B ∧ mapLookup B (.atom "dynamic") = none) := by
    intro X Zv Dv emp ev hZ cDv hDv cS hS cU hU shU
    subst emp ev
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    refine ⟨rmDyn X, .map [], upper (.map X), Dv, Or.inr (Or.inr ⟨X, rfl, rfl, hD', fun m hm =>
      ⟨fun mo => put_gradual_value_bad (runK m hm) hZ mo, fun mo => put_gradual_value_g (runK m hm) hZ mo⟩⟩),
      rfl, rfl, upper_dyn hZ, Or.inr ⟨rfl, Zv, rfl, by rw [hZ]; simp⟩, ⟨canon_nilGP, Or.inl rfl⟩, ⟨cU, hU⟩,
      ⟨cDv, hDv⟩, suball_nonePA _, cS, Or.inr hS, shU⟩
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, ev, hZ, -, cDv, -, hDv, -⟩
  · have st : ∀ Z, v = .map Z → mapLookup Z (.atom "dynamic") = none := fun Z e => by
      subst e
      rcases sv with h | ⟨Z', h, s⟩
      · cases h
      · cases h; exact s
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, em, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨B, rfl, sB⟩
      · exact Or.inl rfl
      -- A static map type and a static value: a static put.
      exact Or.inr ⟨B, .map B, .map B, v, Or.inl ⟨B, sB, rfl, rfl, rfl, fun m hm =>
        put_static_value_g (runK m hm) sv⟩, lower_static sB, upper_static sB, upper_svPA sv,
        Or.inl ⟨rfl, rfl, st⟩, ⟨cm, Or.inr hs⟩, ⟨cm, hs⟩, ⟨cv, hvs⟩, suball_reflPA _, cm, Or.inr hs,
        Or.inr ⟨B, rfl, sB⟩⟩
    · -- A gradual map type and a static value: a gradual put.
      subst em
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      exact Or.inr ⟨rmDyn X, .map (rmDyn X), Dy, v, Or.inr (Or.inl ⟨X, hD, rfl, rfl, fun m hm =>
        put_static_value_g (runK m hm) sv⟩), rfl, upper_dyn hD, upper_svPA sv, Or.inl ⟨rfl, rfl, st⟩,
        ⟨cS, Or.inr hS⟩, ⟨cDy, hDy⟩, ⟨cv, hvs⟩, suball_of_diffPA ⟨BG, hI⟩, cS, Or.inr hS, shD⟩
  · rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, em, hD, cS, cDy, hS, hDy, -⟩
    · rcases sm with rfl | ⟨B, rfl, sB⟩
      · exact Or.inl rfl
      have rB : rmDyn B = B := rmDyn_static sB
      have uB : upper (.map B) = .map B := upper_static sB
      exact Or.inr (g2 rfl ev hZ cDv hDv (by rw [rB]; exact cm) (by rw [rB]; exact hs) (by rw [uB]; exact cm)
        (by rw [uB]; exact hs) (by rw [uB]; exact Or.inr ⟨B, rfl, sB⟩))
    · have uX : upper (.map X) = Dy := upper_dyn hD
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by rw [em]; simp)) hD)).2
      exact Or.inr (g2 em ev hZ cDv hDv cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy) (by rw [uX]; exact shD))

/-- On gradual types of a group, putting a less precise value into a less precise map type, keeping the dynamic part
of the value, gives a less precise type. -/
theorem g_put_precisePA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value map2 value2 : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (cm₂ : Canonical map2) (cv₂ : Canonical value2)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hG₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGv₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value2 (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) map map2 = .ok (.atom "true"))
    (prv : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) value value2 = .ok (.atom "true"))
    (kd : ∀ Z, value = .map Z → mapLookup Z (.atom "dynamic") ≠ none →
      ∃ Z₂, value2 = .map Z₂ ∧ mapLookup Z₂ (.atom "dynamic") ≠ none) :
    ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.tuple #[.atom "ok", R]) →
      ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) map2 key value2 = .ok (.tuple #[.atom "ok", R₂]) ∧
        «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, sk, neg, Ss, r, runK, g, na, oks⟩ := gkey_oksPA cn rn d ck hGk
  have hPm : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v₁ v₂ w, (∀ u, M₁ u → M₂ u) →
      (∀ x, den v₁ x → den v₂ x) → PutAny Ss den M₁ v₁ w → PutAny Ss den M₂ v₂ w :=
    fun den M₁ M₂ v₁ v₂ w hM hv ⟨sp, msp, h⟩ => ⟨sp, msp, put_mono hM hv (oks sp msp).1 (oks sp msp).1
      (oks sp msp).2 (fun _ h => h) h⟩
  obtain ⟨sLo, sUp⟩ := prec_suballPA cn rn cm cm₂ hG hG₂ pr
  obtain ⟨sLoV, sUpV⟩ := prec_suballPA cn rn cv cv₂ hGv hGv₂ prv
  rcases side_descPA cn rn d cm cv hG hGv runK with rfl |
    ⟨Lx₁, LP₁, UP₁, vt₁, pd₁, lo₁, up₁, uv₁, cs₁, jL₁, jU₁, jv₁, sLU₁, cLx₁, aLx₁, shU₁⟩
  · exact ⟨0, fun m _ R h => by simp [Elixir.Module.Types.Descr.«map_put/3»] at h⟩
  rcases side_descPA cn rn d cm₂ cv₂ hG₂ hGv₂ runK with e₂ |
    ⟨Lx₂, LP₂, UP₂, vt₂, pd₂, lo₂, up₂, uv₂, cs₂, jL₂, jU₂, jv₂, sLU₂, cLx₂, aLx₂, shU₂⟩
  · -- The less precise map type is not the top type: its lower bound holds maps only.
    subst e₂
    obtain ⟨B₀, res, runs, Nd, L, N, J, hJ, mt, hxE, pkL, lev, jobsG, -, X1⟩ :=
      g_jobs_setupPA cn rn d [(LP₁, vt₁), (UP₁, vt₁)] (by
        intro jb mj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
        rcases mj with rfl | rfl
        · exact ⟨jL₁.1, jL₁.2, jv₁⟩
        · exact ⟨jU₁.1, Or.inr jU₁.2, jv₁⟩) g na hPm [.map Lx₁]
    obtain ⟨KJ, plJ⟩ := pkL J
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := lev (J + 1) 1
    have t₁ : TDA Nd L N (J + 1) (.map Lx₁) := by
      rcases aLx₁ with e | a
      · rw [e]; exact tda_map descrC_nil hashD_none
      · exact tda_mono (by omega) (arrows_static_tda cn mt (d + 1) a cLx₁ (hxE _ (by simp))).1
    have mL : (LP₁, vt₁) ∈ [(LP₁, vt₁), (UP₁, vt₁)] := by simp
    have mU : (UP₁, vt₁) ∈ [(LP₁, vt₁), (UP₁, vt₁)] := by simp
    refine ⟨Bk + B₀ + KJ + Kl + K + 2, fun m hm R hR => ?_⟩
    have s₁ := g_sidePA plJ sp mono fT fN inF sub cg ops lift pd₁ t₁ shU₁ (jobsG _ mL).2 (jobsG _ mU).2
      (X1 _ mL _ mU sLU₁ (Or.inr (suball_reflPA _))) (m := m) (by omega) (by omega) (runs _ mL m (by omega))
      (runs _ mU m (by omega))
    rcases s₁ with ⟨e, -⟩ | ⟨mo₁, -⟩
    · rw [e] at hR; cases hR
    exfalso
    have sT : GSub Nd L N (J + 1) (.atom "term") (.map Lx₁) := by
      have h := sLo
      rw [lo₁] at h
      exact h _ _ _ _ _ plJ.pk (tda_term _) t₁
    exact map_only_termPA plJ t₁ sT (m := m) (by omega) mo₁
  -- Both sides run as jobs of one invariant.
  obtain ⟨B₀, res, runs, Nd, L, N, J, hJ, mt, hxE, pkL, lev, jobsG, X2, X1⟩ :=
    g_jobs_setupPA cn rn d [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] (by
      intro jb mj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl | rfl | rfl
      · exact ⟨jL₁.1, jL₁.2, jv₁⟩
      · exact ⟨jU₁.1, Or.inr jU₁.2, jv₁⟩
      · exact ⟨jL₂.1, jL₂.2, jv₂⟩
      · exact ⟨jU₂.1, Or.inr jU₂.2, jv₂⟩) g na hPm [.map Lx₁, .map Lx₂]
  obtain ⟨KJ, plJ⟩ := pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := lev (J + 1) 1
  have tLx : ∀ {Lx : List (Term × Term)}, Canonical (.map Lx) → (Lx = [] ∨
      «arrows_static?/2» (.map Lx) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      Term.map Lx ∈ [Term.map Lx₁, Term.map Lx₂] → TDA Nd L N (J + 1) (.map Lx) := by
    intro Lx c a mem
    rcases a with e | a
    · rw [e]; exact tda_map descrC_nil hashD_none
    · exact tda_mono (by omega) (arrows_static_tda cn mt (d + 1) a c (hxE _ mem)).1
  have t₁ := tLx cLx₁ aLx₁ (by simp)
  have t₂ := tLx cLx₂ aLx₂ (by simp)
  have mL₁ : (LP₁, vt₁) ∈ [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] := by simp
  have mU₁ : (UP₁, vt₁) ∈ [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] := by simp
  have mL₂ : (LP₂, vt₂) ∈ [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] := by simp
  have mU₂ : (UP₂, vt₂) ∈ [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] := by simp
  -- The jobs of the lower parts are included one way, those of the upper parts the other way.
  have sUP : SubAllPA UP₁ UP₂ := by rw [← up₁, ← up₂]; exact sUp
  have sVt : SubAllPA vt₁ vt₂ := by rw [← uv₁, ← uv₂]; exact sUpV
  have lo : ∀ w, JobYPA Nd L N J (res (LP₂, vt₂)) w → JobYPA Nd L N J (res (LP₁, vt₁)) w := by
    rintro w ⟨Y, f, e, hw⟩
    rcases cs₂ with ⟨rfl, rfl, st₂⟩ | ⟨rfl, -⟩
    · rcases cs₁ with ⟨rfl, rfl, st₁⟩ | ⟨-, Z, ev, hZ⟩
      · refine X1 _ mL₂ _ mL₁ (by rw [← lo₁, ← lo₂]; exact sLo) (Or.inr ?_) Y f e w hw
        have h := sLoV
        rw [lower_svPA st₁, lower_svPA st₂] at h
        exact h
      · obtain ⟨Z₂, e₂, h₂⟩ := kd Z ev hZ
        exact absurd (st₂ Z₂ e₂) h₂
    · refine X1 _ mL₂ _ mL₁ (suball_nonePA _) (Or.inl fun b h => ?_) Y f e w hw
      rcases h with ⟨e, -⟩ | ⟨B, e, hb⟩
      · cases e
      · cases e; simp [mapLookup] at hb
  have up : ∀ w, JobYPA Nd L N J (res (UP₁, vt₁)) w → JobYPA Nd L N J (res (UP₂, vt₂)) w := by
    rintro w ⟨Y, f, e, hw⟩
    exact X1 _ mU₁ _ mU₂ sUP (Or.inr sVt) Y f e w hw
  have sL : GSub Nd L N (J + 1) (.map Lx₂) (.map Lx₁) := by
    have h := sLo
    rw [lo₁, lo₂] at h
    exact h _ _ _ _ _ plJ.pk t₂ t₁
  refine ⟨Bk + B₀ + KJ + Kl + K + 2, fun m hm R hR => ?_⟩
  have s₁ := g_sidePA plJ sp mono fT fN inF sub cg ops lift pd₁ t₁ shU₁ (jobsG _ mL₁).2 (jobsG _ mU₁).2
    (X1 _ mL₁ _ mU₁ sLU₁ (Or.inr (suball_reflPA _))) (m := m) (by omega) (by omega) (runs _ mL₁ m (by omega))
    (runs _ mU₁ m (by omega))
  have s₂ := g_sidePA plJ sp mono fT fN inF sub cg ops lift pd₂ t₂ shU₂ (jobsG _ mL₂).2 (jobsG _ mU₂).2
    (X1 _ mL₂ _ mU₂ sLU₂ (Or.inr (suball_reflPA _))) (m := m) (by omega) (by omega) (runs _ mL₂ m (by omega))
    (runs _ mU₂ m (by omega))
  exact g_combinePA sp (m := m) (by omega) s₁ s₂ (map_only_monoPA plJ t₁ t₂ sL (by omega)) (X2 _ mU₁ _ mU₂ sUP) lo up
    hR

end Elixir.STTDescrProofsTest.Nest
