module

public import Erlang.program
public import RecGroupGPrecPA

@[expose] public section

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
