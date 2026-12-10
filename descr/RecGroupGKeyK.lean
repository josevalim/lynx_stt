module

public import Erlang.program
public import RecGroupGKeyJ

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Puts at two splits into the same map type, the first's puts being puts of the second: when the first does not give
`:badmap` neither does the second, and its result is a subtype (`g_gupd_sub2GK` on gradual map types,
`g_supd_sub2GK` on static ones). -/

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

omit plJ mono fT fN inF sub cg ops lift in
theorem ggt_noneGK : GGT Nd Ty (.map []) := Or.inl ⟨sp.gc.ops.none, Or.inr ⟨[], rfl, rfl⟩⟩

/-- Gradual updates at two splits of a gradual map type of a group. -/
theorem g_gupd_sub2GK {X : List (Term × Term)} {Dy value rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂ : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (tS : TDA Nd L N (J + 1) (.map (rmDyn X)))
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (eS₁ : StatGP rS₁ Sd₁ fs₁) (tSd₁ : TDA Nd L N (J + 1) Sd₁)
    (sSd₁ : ∃ S, Sd₁ = .map S ∧ mapLookup S (.atom "dynamic") = none)
    (dd₁ : rd₁ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd₁ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd₁ w → GDen Nd L N (J + 1) (.map Yd) w)
    (eS₂ : StatGP rS₂ Sd₂ fs₂) (tSd₂ : TDA Nd L N (J + 1) Sd₂)
    (sSd₂ : ∃ S, Sd₂ = .map S ∧ mapLookup S (.atom "dynamic") = none)
    (dd₂ : rd₂ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd₂ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd₂ w → GDen Nd L N (J + 1) (.map Yd) w)
    (inS : ∀ w, GDen Nd L N (J + 1) Sd₁ w → GDen Nd L N (J + 1) Sd₂ w)
    (inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] →
      rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
      ∀ w, GDen Nd L N (J + 1) (.map Yd₁) w → GDen Nd L N (J + 1) (.map Yd₂) w)
    (badD : rd₁ = .atom "badmap" ↔ rd₂ = .atom "badmap")
    {s₁ s₂ : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (hS₁ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₁ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS₁)
    (hd₁ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₁ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₁)
    (hS₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS₂)
    (hd₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₂) :
    ∃ res₁ res₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₁ (forceOp value)
        (.atom "false") = .ok res₁ ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₂ (forceOp value) (.atom "false") =
        .ok res₂ ∧
      (res₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes res₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes res₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
  obtain ⟨bS₁, res₁, mo₁, run₁, cs₁⟩ := g_gupd_run2GK plJ sp mono fT fN inF sub cg ops lift hD tS shD eS₁ tSd₁ sSd₁
    dd₁ (m := m) (by omega) hS₁ hd₁
  obtain ⟨bS₂, res₂, mo₂, run₂, cs₂⟩ := g_gupd_run2GK plJ sp mono fT fN inF sub cg ops lift hD tS shD eS₂ tSd₂ sSd₂
    dd₂ (m := m) (by omega) hS₂ hd₂
  refine ⟨res₁, res₂, run₁, run₂, ?_⟩
  rcases cs₁ with ⟨rfl, -⟩ | ⟨rfl, hbD, Yd₁, fd₁, erd₁, hres₁⟩
  · exact Or.inl rfl
  have eb : bS₂ = Bool.true := by
    rw [mo₁] at mo₂
    have := Except.ok.inj mo₂
    cases bS₂
    · simp [boolAtom] at this
    · rfl
  subst eb
  rcases cs₂ with ⟨rfl, bad⟩ | ⟨-, -, Yd₂, fd₂, erd₂, hres₂⟩
  · exfalso
    rcases bad with e | nb | e
    · cases e
    · obtain ⟨b, hb⟩ := hbD; exact nb b hb
    · rw [← badD, erd₁] at e; cases e
  -- The values of both dynamic updates, and the static ones within them.
  have info : ∀ {rd Sd : Term} {Yd : List (Term × Term)} {fd : Term}, rd = .tuple #[.map [], .map Yd, .nil, fd] →
      (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
        TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
        ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
        ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w) →
      TDA Nd L N (J + 1) (.map Yd) ∧
        ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
        ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w := by
    intro rd Sd Yd fd e dd
    rcases dd with e' | nb | ⟨Yd', fd', e', tY, -, em, incl⟩
    · rw [e] at e'; cases e'
    · obtain ⟨b, hb⟩ := hbD; exact absurd hb (nb b)
    · rw [e] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact ⟨tY, em, incl⟩
  obtain ⟨tY₁, em₁, -⟩ := info erd₁ dd₁
  obtain ⟨tY₂, em₂, incl₂⟩ := info erd₂ dd₂
  have i12 := inD Yd₁ fd₁ Yd₂ fd₂ erd₁ erd₂
  have nn : ∀ w, ¬TDen Nd Ty (.map []) w := fun w => gdw_none sp.gc w
  have lN : lower (.map []) = .map [] := by simp [lower, rmDyn]
  have uN : upper (.map []) = .map [] := by simp [upper, mapLookup]
  have gN := ggt_noneGK sp (Nd := Nd)
  have hmK : K ≤ m := by omega
  have pE : putRes (.tuple #[.atom "error", .nil]) = .ok (.tuple #[.atom "ok", .map []]) := by
    simp [putRes, pure, Except.pure]
  have pC : ∀ c, putRes (.tuple #[.map [(.atom "dynamic", .map [])], c, .nil]) = .ok (.tuple #[.atom "ok", c]) := by
    intro c; simp [putRes, pure, Except.pure]
  rcases hres₁ with ⟨fe₁, rfl⟩ | ⟨fe₁, c₁, rfl, gc₁, -, uc₁, slo₁, sup₁⟩ <;>
    rcases hres₂ with ⟨fe₂, rfl⟩ | ⟨fe₂, c₂, rfl, gc₂, -, uc₂, slo₂, sup₂⟩
  · exact Or.inr ⟨_, _, pE, pE, ggT_sub_true sp gN gN hmK (fun w h => h) (fun w h => h)⟩
  · exact Or.inr ⟨_, _, pE, pC c₂, ggT_sub_true sp gN gc₂ hmK (fun w h => by rw [lN] at h; exact absurd h (nn w))
      (fun w h => by rw [uN] at h; exact absurd h (nn w))⟩
  · exact Or.inr ⟨_, _, pC c₁, pE, ggT_sub_true sp gc₁ gN hmK
      (fun w h => absurd (incl₂ w (inS w ((lift tSd₁ w).mpr ((slo₁ w).mp h)))) (em₂ fe₂ w))
      (fun w h => absurd (i12 w ((lift tY₁ w).mpr ((sup₁ w).mp h))) (em₂ fe₂ w))⟩
  · exact Or.inr ⟨_, _, pC c₁, pC c₂, ggT_sub_true sp gc₁ gc₂ hmK
      (fun w h => (slo₂ w).mpr ((lift tSd₂ w).mp (inS w ((lift tSd₁ w).mpr ((slo₁ w).mp h)))))
      (fun w h => (sup₂ w).mpr ((lift tY₂ w).mp (i12 w ((lift tY₁ w).mpr ((sup₁ w).mp h)))))⟩

/-- Static updates at two splits of a static map type of a group. -/
theorem g_supd_sub2GK {B : List (Term × Term)} (tD : TDA Nd L N (J + 1) (.map B))
    (sB : mapLookup B (.atom "dynamic") = none) {value rd₁ rd₂ s₁ s₂ : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (dd₁ : rd₁ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd₁ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True)
    (dd₂ : rd₂ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd₂ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True)
    (inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] →
      rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
      ∀ w, GDen Nd L N (J + 1) (.map Yd₁) w → GDen Nd L N (J + 1) (.map Yd₂) w)
    (badD : rd₁ = .atom "badmap" ↔ rd₂ = .atom "badmap")
    (hd₁ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map B) s₁ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₁)
    (hd₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map B) s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₂) :
    ∃ r₁ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp value) (.atom "false") =
        .ok r₁ ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp value) (.atom "false") = .ok r₂ ∧
      (r₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes r₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes r₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
  obtain ⟨r₁, rr₁, h₁⟩ := g_supd3GK plJ sp mono fT fN inF sub cg ops lift tD sB hm dd₁ hd₁
  obtain ⟨r₂, rr₂, h₂⟩ := g_supd3GK plJ sp mono fT fN inF sub cg ops lift tD sB hm dd₂ hd₂
  refine ⟨r₁, r₂, rr₁, rr₂, ?_⟩
  rcases h₁ with ⟨rfl, -⟩ | ⟨mo, ⟨b, hb⟩, Yd₁, fd₁, e₁, tY₁, sY₁, h₁⟩
  · exact Or.inl rfl
  rcases h₂ with ⟨rfl, bad⟩ | ⟨-, -, Yd₂, fd₂, e₂, tY₂, sY₂, h₂⟩
  · exfalso
    rcases bad with e | e | e
    · rw [mo] at e; simp at e
    · rw [hb] at e; cases e
    · rw [← badD, e₁] at e; cases e
  have i12 := inD Yd₁ fd₁ Yd₂ fd₂ e₁ e₂
  have nn : ∀ w, ¬GDen Nd L N (J + 1) (.map []) w := fun w => gdw_none plJ.pk.gc w
  have tN : TDA Nd L N (J + 1) (.map []) := tda_map descrC_nil hashD_none
  have hmK : K ≤ m := by omega
  obtain ⟨Y₁, p₁, t₁, s₁'⟩ : ∃ Y₁ : List (Term × Term), putRes r₁ = .ok (.tuple #[.atom "ok", .map Y₁]) ∧
      TDA Nd L N (J + 1) (.map Y₁) ∧ ∀ w, GDen Nd L N (J + 1) (.map Y₁) w → GDen Nd L N (J + 1) (.map Yd₁) w := by
    rcases h₁ with ⟨-, rfl⟩ | rfl
    · exact ⟨[], by simp [putRes, pure, Except.pure], tN, fun w h => absurd h (nn w)⟩
    · exact ⟨Yd₁, by simp [putRes, pure, Except.pure], tY₁, fun w h => h⟩
  rcases h₂ with ⟨⟨-, emp⟩, rfl⟩ | rfl
  · refine Or.inr ⟨_, .map [], p₁, by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops
      lift (sub (inF t₁)) sp.gc.ops.none hmK fun w h => ?_⟩
    exact absurd (i12 w (s₁' w ((lift t₁ w).mpr h))) (emp w)
  · exact Or.inr ⟨_, .map Yd₂, p₁, by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops
      lift (sub (inF t₁)) (sub (inF tY₂)) hmK fun w h => (lift tY₂ w).mp (i12 w (s₁' w ((lift t₁ w).mpr h)))⟩

end

end Elixir.STTDescrProofsTest.Nest
