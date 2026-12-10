module

public import Erlang.program
public import RecGroupGOldUOB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_unchecked/4` on a gradual map type from the static updates of its parts (`gupd_runUO`), and on a static
map type (`supd_runUO`): the old values unite the static ones with the dynamic ones made dynamic, and the maps
likewise; an error when the dynamic part (or the static type) finds no key. -/

/-- `map_update_unchecked/4` on a gradual map type whose parts pass the checks, from their static updates. -/
theorem gupd_runUO {m : Nat} {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    {s op : Term} (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true"))
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true")) {rS : Term}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s op (.atom "true") (.atom "true") =
      .ok rS)
    {sv sd : Term} {se : List Term}
    (sS : (rS = .atom "badmap" ∧ sv = .map [] ∧ sd = .map [] ∧ se = []) ∨ ∃ fs, rS = .tuple #[sv, sd, Term.list se, fs])
    {Y : List (Term × Term)} {ed : List Term} {fd : Bool} {T₀ : Term}
    (hd : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s op (.atom "true") (.atom "false") =
      .ok (.tuple #[T₀, .map Y, Term.list ed, boolAtom fd]))
    (sY : mapLookup Y (.atom "dynamic") = none) {dT : Term}
    (hTd : ((T₀ = .atom "term" ∨ ∃ Z, T₀ = .map Z ∧ mapLookup Z (.atom "dynamic") = none) ∧
        dT = .map [(.atom "dynamic", T₀)]) ∨
      ∃ x y z A, T₀ = .tuple #[x, y, z] ∧ Unf (D m) T₀ A ∧ mapLookup A (.atom "dynamic") = none ∧
        dT = .map [(.atom "dynamic", .map A)])
    {T R : Term} (rT : Elixir.Module.Types.Descr.«opt_union/2» (D m) sv dT = .ok T)
    (rR : Elixir.Module.Types.Descr.«opt_union/2» (D m) sd (.map [(.atom "dynamic", .map Y)]) = .ok R) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") =
      .ok (if fd then .tuple #[T, R, Term.list (se ++ ed)] else .tuple #[.atom "error", Term.list (se ++ ed)]) := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl
  rw [eS]
  simp only [Lynx.Except.ok_bind]
  simp only [kD, mo, Lynx.Except.andAlso, hd, Lynx.Except.ok_bind, hS]
  have fY : (Y.find? fun entry => decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = Ordering.eq)) = none := by
    simpa [mapLookup] using sY
  cases fd
  · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
      simp [boolAtom, Lynx.Term.isMember, append_list, app_nil_l, Term.list]
  rcases hTd with ⟨sh, rfl⟩ | ⟨x, y, z, A, rfl, uA, sA, rfl⟩
  · rcases sh with rfl | ⟨Z, rfl, sZ⟩
    · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [boolAtom, Lynx.Term.isMember, getMapKeys, getMapKeys_single, fY, rT, rR, append_list, app_nil_l]
    · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [boolAtom, Lynx.Term.isMember, getMapKeys_single, sZ, sY, rT, rR, append_list, app_nil_l]
  · have dA : Elixir.Module.Types.Descr.«dynamic/1» (D m) (.map A) = .ok (.map [(.atom "dynamic", .map A)]) := by
      unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
    have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
    rcases uA with ⟨e, -⟩ | e | ⟨-, r', rr, ⟨rfl, ta⟩ | rfl⟩
    · cases e
    · cases e
    · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [boolAtom, Lynx.Term.isMember, gt, rr, unfold_term, ta, dA, getMapKeys_single, sY, rT, rR, append_list,
          app_nil_l]
    · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [boolAtom, Lynx.Term.isMember, gt, rr, unfold_map, dA, getMapKeys_single, sY, rT, rR, append_list,
          app_nil_l]

section
variable {m : Nat} {s op : Term}

/-- A gradual update gives `:badmap` when the static part holds other than maps or the dynamic part has no map
field, for any operation. -/
theorem gupd_badUO {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy) {bS bk : Bool}
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (boolAtom bS))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (boolAtom bk))
    (h : bS = Bool.false ∨ bk = Bool.false) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl
  rw [eS]
  simp only [Lynx.Except.ok_bind]
  rcases h with rfl | rfl
  · cases bk <;>
      simp [kD, mo, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]
  · simp [kD, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]

/-- A gradual update whose dynamic update gives `:badmap` gives `:badmap`, for any operation. -/
theorem gupd_badDUO {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true"))
    (hd : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s op (.atom "true") (.atom "false") =
      .ok (.atom "badmap")) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl
  rw [eS]
  simp only [Lynx.Except.ok_bind]
  simp [kD, mo, Lynx.Except.andAlso, hd, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]

/-- A static update gives `:badmap` when the type holds other than maps or has no map field, for any operation. -/
theorem supd_badUO {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none) {bS bk : Bool}
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (boolAtom bS))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (boolAtom bk))
    (h : bS = Bool.false ∨ bk = Bool.false) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s op (.atom "true") = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  rcases h with rfl | rfl
  · cases bk <;>
      simp [kD, mo, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
  · simp [kD, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]

/-- A static update: `:badmap` when `map_update_static/5` gives `:badmap`, an error when it finds no key, the
result otherwise, for any operation. -/
theorem supd_runUO {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (.atom "true")) {T Y : Term}
    {el : List Term} {f : Bool}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map Z) s op (.atom "true") (.atom "true") =
      .ok (.tuple #[T, Y, Term.list el, boolAtom f])) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s op (.atom "true") =
      .ok (if f then .tuple #[T, Y, Term.list el] else .tuple #[.atom "error", Term.list el]) := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  cases f <;> simp [kD, mo, hS, Lynx.Except.andAlso, boolAtom, Lynx.Term.isMember]

theorem supd_badSUO {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (.atom "true"))
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map Z) s op (.atom "true") (.atom "true") =
      .ok (.atom "badmap")) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s op (.atom "true") = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  simp [kD, mo, hS, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]

end

/-- `opt_union/3` of a node unfolding to a static map `A` and a map with a dynamic part: the union with `A` aligned. -/
theorem opt_union_node_dynUO (d : Dispatcher) {Xa A : List (Term × Term)} {c : Term}
    (hXa : mapLookup Xa (.atom "dynamic") = some c) (sA : mapLookup A (.atom "dynamic") = none) {e : Term}
    (tr : IsTriple e) (uA : Unf d e A) (S : Term) :
    Elixir.Module.Types.Descr.«opt_union/3» d e (.map Xa) S =
      Elixir.Module.Types.Descr.«opt_union/3» d (.map (alignT A)) (.map Xa) S := by
  have nXa : Xa ≠ [] := by intro h; subst h; simp [mapLookup] at hXa
  have nA : alignT A ≠ [] := by simp [alignT, sA]
  rw [opt_union_run_grad d S nA nXa (Or.inr (by rw [hXa]; rfl))]
  have aX : alignT Xa = Xa := by simp [alignT, hXa]
  have aA : alignT (alignT A) = alignT A := by
    rw [alignT.eq_1 (alignT A), align_dyn A]
  rw [aX, aA]
  obtain ⟨x, y, z, rfl⟩ := tr
  have cm : Term.compare (Term.fuel (.tuple #[x, y, z]) (.map [])) (.tuple #[x, y, z]) (.map []) ≠ .eq := by
    rw [Term.compare_step]; simp [Compare.compareStep]
  have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
  rcases uA with ⟨e, -⟩ | e | ⟨-, r, rr, ⟨rfl, ta⟩ | rfl⟩
  · cases e
  · cases e
  · unfold Elixir.Module.Types.Descr.«opt_union/3»
    simp [getMapKeys_single, Erlang.erlang.«==/2», hXa, sA, rr, unfold_term, ta, Erlang.maps.«put/3», alignT, cm,
      mapPut_of_lookup_none sA, nXa]
  · unfold Elixir.Module.Types.Descr.«opt_union/3»
    simp [getMapKeys_single, Erlang.erlang.«==/2», hXa, sA, rr, unfold_map, Erlang.maps.«put/3», alignT, cm,
      mapPut_of_lookup_none sA, nXa]

section
variable {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1) K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pk sp mono fT fN inF sub cg ops lift unf

/-- The old values of a gradual update: `opt_union/2` of the static old values with the dynamic ones made dynamic, a
gradual type one level up with the static ones as lower bound and both as upper bound. -/
theorem g_old_unionUO {j : Nat} (hj : j < M) {sv T₀ : Term} (hsv : F j sv) (hT₀ : F j T₀) {m : Nat}
    (hm : Kl + 3 ≤ m) :
    ∃ dT T, (((T₀ = .atom "term" ∨ ∃ Z, T₀ = .map Z ∧ mapLookup Z (.atom "dynamic") = none) ∧
        dT = .map [(.atom "dynamic", T₀)]) ∨
      ∃ x y z A, T₀ = .tuple #[x, y, z] ∧ Unf (D m) T₀ A ∧ mapLookup A (.atom "dynamic") = none ∧
        dT = .map [(.atom "dynamic", .map A)]) ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) sv dT = .ok T ∧ GGT Nd Ty T ∧
      (∀ y, TDen Nd Ty (lower T) y ↔ TDen Nd Ty sv y) ∧
      ∀ y, TDen Nd Ty (upper T) y ↔ TDen Nd Ty sv y ∨ TDen Nd Ty T₀ y := by
  obtain ⟨c₁, hc₁, sc₁, shc₁, cases₁⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hT₀
  have gb : GGT Nd Ty (.map [(.atom "dynamic", c₁)]) := by
    refine Or.inr ⟨_, c₁, rfl, by simp [mapLookup], ?_, sub hc₁, fun w h => ?_,
      shc₁.imp id fun ⟨C, e, _⟩ => ⟨C, e⟩⟩
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]]; exact sp.gc.ops.none
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]] at h; exact absurd h (gdw_none sp.gc w)
  have loB : lower (.map [(.atom "dynamic", c₁)]) = .map [] := by simp [lower, rmDyn]
  have upB : upper (.map [(.atom "dynamic", c₁)]) = c₁ := by simp [upper, mapLookup]
  -- The static old values, as a gradual type.
  obtain ⟨b₂, ga, lb, ub, elb, eub, eq⟩ : ∃ b₂, GGT Nd Ty b₂ ∧ (∀ y, TDen Nd Ty (lower b₂) y ↔ TDen Nd Ty sv y) ∧
      (∀ y, TDen Nd Ty (upper b₂) y ↔ TDen Nd Ty sv y) ∧ F j (lower b₂) ∧ F j (upper b₂) ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) sv (.map [(.atom "dynamic", c₁)]) =
        Elixir.Module.Types.Descr.«opt_union/2» (D m) b₂ (.map [(.atom "dynamic", c₁)]) := by
    obtain ⟨c, hc, sc, shc, cases⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hsv
    rcases cases with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
    · rcases shc with rfl | ⟨C, rfl, sC⟩
      · exact ⟨_, ggT_term sp, fun _ => Iff.rfl, fun _ => Iff.rfl, hc, hc, rfl⟩
      · exact ⟨_, Or.inl ⟨sub hc, Or.inr ⟨C, rfl, sC⟩⟩, by rw [lower_static sC]; exact fun _ => Iff.rfl,
          by rw [upper_static sC]; exact fun _ => Iff.rfl, by rw [lower_static sC]; exact hc,
          by rw [upper_static sC]; exact hc, rfl⟩
    · have eA : lower (.map (alignT A)) = .map A ∧ upper (.map (alignT A)) = .map A := by
        refine ⟨by simp only [lower, rmDyn_alignT, rmDyn_static sA], ?_⟩
        rw [upper_dyn (align_dyn A), upper_static sA]
      refine ⟨.map (alignT A), Or.inr ⟨_, .map A, rfl, by rw [align_dyn A, upper_static sA], ?_, sub hc,
        fun w h => ?_, Or.inr ⟨A, rfl⟩⟩, by rw [eA.1]; exact sc, by rw [eA.2]; exact sc,
        by rw [eA.1]; exact hc, by rw [eA.2]; exact hc, ?_⟩
      · rw [rmDyn_alignT, rmDyn_static sA]; exact sub hc
      · rwa [rmDyn_alignT, rmDyn_static sA] at h
      · simp only [Elixir.Module.Types.Descr.«opt_union/2»]
        exact opt_union_node_dynUO (D m) (c := c₁) (by simp [mapLookup]) sA ⟨_, _, _, rfl⟩ (uA m (by omega)) _
  obtain ⟨c, rc, gc, -, lo, up⟩ := ggR_opt_union sp mono sub (ops [] j hj) (cg (j + 1)) (fT (j + 1))
    ga gb elb eub (by rw [loB]; exact fN j) (by rw [upB]; exact hc₁) (m := m) (by omega)
  refine ⟨.map [(.atom "dynamic", c₁)], c, ?_, by rw [eq]; simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc,
    gc, fun y => ?_, fun y => ?_⟩
  · rcases cases₁ with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
    · exact Or.inl ⟨shc₁, rfl⟩
    · exact Or.inr ⟨x, y, z, A, rfl, uA m (by omega), sA, rfl⟩
  · rw [lo y, loB, lb y]
    exact ⟨fun h => h.resolve_right (gdw_none sp.gc y), Or.inl⟩
  · rw [up y, upB, ub y, sc₁ y]

end

end Elixir.STTDescrProofsTest.Nest
