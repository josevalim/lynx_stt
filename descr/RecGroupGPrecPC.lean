module

public import Erlang.program
public import RecGroupGPrecPB

@[expose] public section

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
