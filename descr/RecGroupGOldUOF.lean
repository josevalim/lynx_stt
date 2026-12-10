module

public import Erlang.program
public import RecGroupGOldUOE

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The maps of updates as gradual types over the class one up: map types with a single map field read as the sets of
maps over `Ty` their field holds (`mapsDL_iffUO`), and `opt_union/2` of a static update with a dynamic one made dynamic
is a gradual type whose bounds hold the maps of the static one and of both (`g_map_unionUO`). -/

/-- The values of the class one up that are maps whose map field, read over `Ty`, holds a map of a set. -/
def MSemUO (Nd : List Term) (Ty Tp : Term → Prop) (S : MW GW → Prop) (w : GW) : Prop :=
  (gptW Tp Nd nodeExp w).1.1 = "map" ∧ ∃ w' : MW GW, (∀ x, MField Ty x →
    dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w') ∧ S w'

theorem msem_monoUO {Nd : List Term} {Ty Tp : Term → Prop} {S S' : MW GW → Prop} (h : ∀ w, S w → S' w) {w : GW}
    (hw : MSemUO Nd Ty Tp S w) : MSemUO Nd Ty Tp S' w :=
  let ⟨hn, w', hw', hs⟩ := hw; ⟨hn, w', hw', h w' hs⟩

/-- A map type with a single map field of a class exactly as maps of a set. -/
theorem mapsDL_of_ylUO {V : Type} {E Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S : MW V → Prop}
    (h : MapsYL E Ty den Y S) : ∃ Yl, Y = .map Yl ∧ MapsDL E Ty den Yl S := by
  rcases h with ⟨rfl, n⟩ | ⟨r, rfl, fr, sr⟩
  · exact ⟨[], rfl, mapsDL_nil n⟩
  · exact ⟨_, rfl, mapsDL_field fr sr⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
include sp sp' up tr

/-- The values of a map type with a single map field of a class, in the class one up. -/
theorem mapsDL_iffUO {E : Term → Prop} (inc : ∀ {a}, E a → Ty a) {U : List (Term × Term)} {S : MW GW → Prop}
    (h : MapsDL E Ty (TDen Nd Ty) U S) (w : GW) : TDen Nd Tp (.map U) w ↔ MSemUO Nd Ty Tp S w := by
  refine ⟨fun hw => mapsDL_denUK sp sp' up tr inc h w hw, fun ⟨hn, w', hw', hs⟩ => ?_⟩
  obtain ⟨c, hc, hcw⟩ := (h.2.2 w').mpr hs
  have fc : MField Ty c := OField.mono (fun _ h => MLit.mono (fun _ h => inc h) h) (h.2.1 c hc)
  rw [TDen, gdw_map_iff sp'.gc, hn, hc, hw' c fc]
  exact hcw

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp Kl M : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kl)
include sp sp' up tr mapC mono sub fT fN ops obT

/-- `opt_union/2` of a static map type with a single map field of a level and a dynamic one: a gradual type over the
class one up, whose lower bound holds the maps of the first and whose upper bound those of both. -/
theorem g_map_unionUO {j : Nat} (hj : j < M) {A B : List (Term × Term)} {S₁ S₂ : MW GW → Prop}
    (hA : MapsDL (F j) Ty (TDen Nd Ty) A S₁) (hB : MapsDL (F j) Ty (TDen Nd Ty) B S₂) {m : Nat} (hm : Kl + 4 ≤ m) :
    ∃ R, Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map A) (.map [(.atom "dynamic", .map B)]) = .ok R ∧
      GGT Nd Tp R ∧ (∀ w, TDen Nd Tp (lower R) w ↔ MSemUO Nd Ty Tp S₁ w) ∧
      ∀ w, TDen Nd Tp (upper R) w ↔ MSemUO Nd Ty Tp (fun u => S₁ u ∨ S₂ u) w := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  -- The run exists.
  obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map A)
      (.map [(.atom "dynamic", .map B)]) = .ok R := by
    rw [show Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) =
      Elixir.Module.Types.Descr.«opt_union/3» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) (.map [])
      from rfl]
    by_cases nA : A = []
    · subst nA; rw [opt_union_nil_l]; exact ⟨_, rfl⟩
    · have nB : [(Term.atom "dynamic", Term.map B)] ≠ [] := by simp
      rw [opt_union_run_grad _ _ nA nB (Or.inr (by simp [mapLookup]))]
      have aB : alignT [(Term.atom "dynamic", Term.map B)] = [(Term.atom "dynamic", Term.map B)] := by
        simp [alignT, mapLookup]
      rw [aB]
      have keys : ∀ q, (mapLookup [(Term.atom "dynamic", Term.map B)] q).isSome → ∃ n, q = .atom n := by
        intro q h
        by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
        · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
        · simp [mapLookup, equalExact_eq_decide, e] at h
      obtain ⟨U', rU', -⟩ := dyn_unionUK obT mono sub fT fN ops hj (k := k) (by omega) hA hB
      have sA : mapLookup A (.atom "dynamic") = none := mapsDL_static hA
      have aA : mapLookup (alignT A) (.atom "dynamic") = some (.map A) := by
        rw [align_dyn, upper_static sA]
      obtain ⟨U, rU, -⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
        (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []))
        (fun q x y => ouF_callGO (k + 1) (.map []) q x y) _ _ keys (fun q x y hx hy => by
          have hq : q = .atom "dynamic" := by
            by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
            · exact (compareExact_eq_atom q _).mp e
            · simp [mapLookup, equalExact_eq_decide, e] at hy
          subst hq
          rw [aA] at hx; cases hx
          simp [mapLookup] at hy; subst hy
          exact ⟨_, by rw [opt_union_dyn]; exact rU'⟩)
      exact ⟨_, rU⟩
  obtain ⟨U, U', rfl, lU, mU⟩ := opt_union_dynUK obT mono sub fT fN ops hj (k := k) (by omega) hA hB run
  obtain ⟨U₀, e₀, look⟩ := opt_union_dyn_lookGU (D (k + 2)) (mapsDL_static hA) _ run
  cases e₀
  have dA : DescrC Fn (TField Ty) (LF Ty) (MField Ty) A := descrC_mapsDLUK hA sub
  have dU : DescrC Fn (TField Ty) (LF Ty) (MField Ty) (rmDyn U) :=
    ⟨fun q h => dA.keys q (by rw [← look]; exact h), fun name x h => dA.fields name x (by rw [← look]; exact h)⟩
  have loU : ∀ w, TDen Nd Tp (lower (.map U)) w ↔ MSemUO Nd Ty Tp S₁ w := fun w => by
    simp only [lower]
    rw [TDen, gdw_lookup_congr sp'.gc look w]
    exact mapsDL_iffUO sp sp' up tr (fun h => sub h) hA w
  have upU : ∀ w, TDen Nd Tp (upper (.map U)) w ↔ MSemUO Nd Ty Tp (fun u => S₁ u ∨ S₂ u) w := fun w => by
    rw [upper_dyn lU]
    exact mapsDL_iffUO sp sp' up tr (fun h => sub h) mU w
  refine ⟨_, run, Or.inr ⟨U, .map U', rfl, lU, mapC ⟨_, rfl, dU⟩, mapC ⟨U', rfl, descrC_mapsDLUK mU sub⟩,
    fun w hw => ?_, Or.inr ⟨U', rfl⟩⟩, loU, upU⟩
  have := (upU w).mpr (msem_monoUO (fun u h => Or.inl h) ((loU w).mp hw))
  rwa [upper_dyn lU] at this

end

end Elixir.STTDescrProofsTest.Nest
