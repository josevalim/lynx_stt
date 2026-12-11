module

public import Erlang.program
public import RecGroupOpt
public import RecOptArrowAll

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Combinators whose calls agree give the same results. -/

theorem mapM_congr_memGO {α β : Type} {f g : α → Except Exception β} :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (by simp), mapM_congr_memGO xs (fun y my => h y (by simp [my]))]

theorem mapM_ok_invGO {α β : Type} {f : α → Except Exception β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, x, hx => by simp at hx
  | a :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      cases hr : xs.mapM f with
      | error e => rw [hr] at h; cases h
      | ok bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, ha⟩
        · exact mapM_ok_invGO hr x hx

/-- Merges whose calls on the shared keys agree give the same result. -/
theorem merge_detGO {d₁ d₂ : Dispatcher} {fn₁ fn₂ : Term} {l r : List (Term × Term)}
    (a₁ : ∃ e m n c, fn₁ = .function e m n 3 c) (a₂ : ∃ e m n c, fn₂ = .function e m n 3 c)
    (h : ∀ e ∈ mapEntries r, ∀ v, mapLookup l e.1 = some v → d₁.pure fn₁ #[e.1, v, e.2] = d₂.pure fn₂ #[e.1, v, e.2]) :
    Elixir.Module.Types.Descr.«symmetrical_merge/3» d₁ (.map l) (.map r) fn₁ =
      Elixir.Module.Types.Descr.«symmetrical_merge/3» d₂ (.map l) (.map r) fn₂ := by
  obtain ⟨e₁, m₁, n₁, c₁, rfl⟩ := a₁
  obtain ⟨e₂, m₂, n₂, c₂, rfl⟩ := a₂
  simp only [Elixir.Module.Types.Descr.«symmetrical_merge/3», Erlang.maps.«merge_with/3»]
  rw [mapM_congr_memGO _ (fun e me => ?_)]
  cases hl : mapLookup l e.1 with
  | none => rfl
  | some v => simp only []; rw [show Dispatch.dispatch d₁ _ _ = d₁.pure _ _ from rfl, h e me v hl]; rfl

/-- The shared keys of a merge that runs have calls that run. -/
theorem merge_callsGO {d : Dispatcher} {ex : Bool} {mo na : String} {cs : Array Term} {l r : List (Term × Term)}
    {out : Term}
    (h : Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map l) (.map r) (.function ex mo na 3 cs) = .ok out)
    (keys : ∀ q, (mapLookup r q).isSome → ∃ n, q = .atom n) :
    ∀ q x y, mapLookup l q = some x → mapLookup r q = some y →
      ∃ u, d.pure (.function ex mo na 3 cs) #[q, x, y] = .ok u := by
  intro q x y hx hy
  obtain ⟨e, me, qe, rfl⟩ := lookup_found _ q y (by rw [mapLookup_mapEntries]; exact hy)
  obtain ⟨n, hn⟩ := keys e.1 (by rw [← mapLookup_congr qe, hy]; rfl)
  rw [hn] at qe
  obtain rfl := (compareExact_eq_atom q n).mp qe
  simp only [Elixir.Module.Types.Descr.«symmetrical_merge/3», Erlang.maps.«merge_with/3»] at h
  obtain ⟨ys, hm⟩ := bind_ok_inv h
  obtain ⟨y', hy'⟩ := mapM_ok_invGO hm.1 e me
  have hl : mapLookup l e.1 = some x := by rw [hn]; exact hx
  simp only [hl] at hy'
  cases hc : Dispatch.dispatch (m := Except Exception) d (.function ex mo na 3 cs) #[e.1, x, e.2] with
  | error _ => rw [hc] at hy'; cases hy'
  | ok u => exact ⟨u, by rw [← hn]; exact hc⟩


theorem disp_pureGO (d : Dispatcher) (f : Term) (a : Array Term) :
    Dispatch.dispatch (m := Except Exception) d f a = d.pure f a := rfl

/-- Differences whose calls agree give the same result. -/
theorem ddiff_congrGO {k : Nat} {fn₁ fn₂ : Term}
    (h : ∀ q a b, (D k).pure fn₁ #[q, a, b] = (D k).pure fn₂ #[q, a, b]) (x y : Term) :
    Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 1)) x y fn₁ =
      Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 1)) x y fn₂ := by
  have hc : ∀ c₁ c₂ c₃ : Term,
      (D (k + 1)).pure (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3 #[fn₁])
        #[c₁, c₂, c₃] =
      (D (k + 1)).pure (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3 #[fn₂])
        #[c₁, c₂, c₃] := by
    intro c₁ c₂ c₃
    rw [Erlang.program.«Elixir.Module.Types.Descr:-dynamic_difference/3-fun-0-/3».pure,
      Erlang.program.«Elixir.Module.Types.Descr:-dynamic_difference/3-fun-0-/3».pure]
    unfold Elixir.Module.Types.Descr.«-dynamic_difference/3-fun-0-/4»
    simp only [h]
  rw [Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def, Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def]
  simp only [Erlang.maps.«fold/3», disp_pureGO, pure_bind, hc]


/-- Intersections whose calls on the shared keys agree give the same result. -/
theorem inter_detGO {d₁ d₂ : Dispatcher} {fn₁ fn₂ : Term} {l r : List (Term × Term)}
    (a₁ : ∃ e m n c, fn₁ = .function e m n 3 c) (a₂ : ∃ e m n c, fn₂ = .function e m n 3 c)
    (h : ∀ e ∈ mapEntries l, ∀ v, mapLookup r e.1 = some v → d₁.pure fn₁ #[e.1, e.2, v] = d₂.pure fn₂ #[e.1, e.2, v])
    (hf : ∀ i, Erlang.maps.«filter/2» (m := Except Exception) d₁
      (.function false "Elixir.Module.Types.Descr" "-symmetrical_intersection/3-fun-0-" 2 #[]) i =
      Erlang.maps.«filter/2» (m := Except Exception) d₂
      (.function false "Elixir.Module.Types.Descr" "-symmetrical_intersection/3-fun-0-" 2 #[]) i) :
    Elixir.Module.Types.Descr.«symmetrical_intersection/3» d₁ (.map l) (.map r) fn₁ =
      Elixir.Module.Types.Descr.«symmetrical_intersection/3» d₂ (.map l) (.map r) fn₂ := by
  obtain ⟨e₁, m₁, n₁, c₁, rfl⟩ := a₁
  obtain ⟨e₂, m₂, n₂, c₂, rfl⟩ := a₂
  simp only [Elixir.Module.Types.Descr.«symmetrical_intersection/3», Erlang.maps.«intersect_with/3», pure_bind]
  rw [mapM_congr_memGO _ (fun e me => ?_)]
  · cases (List.mapM _ (mapEntries l) : Except Exception _) with
    | error _ => rfl
    | ok ys => simp only [bind, Except.bind, pure, Except.pure]; exact hf _
  cases hl : mapLookup r e.1 with
  | none => rfl
  | some v => simp only [disp_pureGO, h e me v hl]

/-- The shared keys of an intersection that runs have calls that run. -/
theorem inter_callsGO {d : Dispatcher} {ex : Bool} {mo na : String} {cs : Array Term} {l r : List (Term × Term)}
    {out : Term}
    (h : Elixir.Module.Types.Descr.«symmetrical_intersection/3» d (.map l) (.map r) (.function ex mo na 3 cs) = .ok out)
    (keys : ∀ q, (mapLookup l q).isSome → ∃ n, q = .atom n) :
    ∀ q x y, mapLookup l q = some x → mapLookup r q = some y →
      ∃ u, d.pure (.function ex mo na 3 cs) #[q, x, y] = .ok u := by
  intro q x y hx hy
  obtain ⟨e, me, qe, rfl⟩ := lookup_found _ q x (by rw [mapLookup_mapEntries]; exact hx)
  obtain ⟨n, hn⟩ := keys e.1 (by rw [← mapLookup_congr qe, hx]; rfl)
  rw [hn] at qe
  obtain rfl := (compareExact_eq_atom q n).mp qe
  simp only [Elixir.Module.Types.Descr.«symmetrical_intersection/3», Erlang.maps.«intersect_with/3», pure_bind] at h
  obtain ⟨i, hi⟩ := bind_ok_inv h
  obtain ⟨ys, hm⟩ := bind_ok_inv hi.1
  obtain ⟨y', hy'⟩ := mapM_ok_invGO hm.1 e me
  have hl : mapLookup r e.1 = some y := by rw [hn]; exact hy
  simp only [hl] at hy'
  cases hc : Dispatch.dispatch (m := Except Exception) d (.function ex mo na 3 cs) #[e.1, e.2, y] with
  | error _ => rw [hc] at hy'; cases hy'
  | ok u => exact ⟨u, by rw [← hn]; exact hc⟩


/-! The optimized operations of static maps. -/

abbrev ouFGO (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" 3 #[S]
abbrev ouDGO (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_union/4-fun-0-" 3 #[S]
abbrev oiFGO (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_intersection/3-anonymous-0-" 3 #[S]
abbrev oiDGO (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_intersection/4-fun-0-" 3 #[S]
abbrev od0FGO (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-0-" 3 #[S]
abbrev od1FGO (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-1-" 3 #[S]
abbrev od2FGO (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-2-" 3 #[S]

theorem opt_union_static_runGO (d : Dispatcher) {X Y : List (Term × Term)} (S : Term) (nX : X ≠ []) (nY : Y ≠ [])
    (sX : mapLookup X (.atom "dynamic") = none) (sY : mapLookup Y (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«opt_union/3» d (.map X) (.map Y) S =
      Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map X) (.map Y) (ouFGO S) := by
  unfold Elixir.Module.Types.Descr.«opt_union/3»
  simp [getMapKeys_single, Erlang.erlang.«==/2», sX, sY, nX, nY]

theorem opt_inter_static_runGO (d : Dispatcher) {X Y : List (Term × Term)} (S : Term)
    (sX : mapLookup X (.atom "dynamic") = none) (sY : mapLookup Y (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«opt_intersection/3» d (.map X) (.map Y) S =
      Elixir.Module.Types.Descr.«symmetrical_intersection/3» d (.map X) (.map Y) (oiFGO S) := by
  unfold Elixir.Module.Types.Descr.«opt_intersection/3»
  simp [getMapKeys_single, sX, sY]

theorem opt_diff_static_runGO (d : Dispatcher) {a : Term} {Y : List (Term × Term)} (S : Term) (nY : Y ≠ [])
    (ha : a = .atom "term" ∨ ∃ X, a = .map X ∧ mapLookup X (.atom "dynamic") = none)
    (sY : mapLookup Y (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«opt_difference/3» d a (.map Y) S =
      Elixir.Module.Types.Descr.«dynamic_difference/3» d a (.map Y) (od0FGO S) := by
  unfold Elixir.Module.Types.Descr.«opt_difference/3»
  rcases ha with rfl | ⟨X, rfl, sX⟩
  · simp [Erlang.erlang.«==/2», nY, unfold_map, sY, Erlang.erlang.«is_map_key/2», any_key, Lynx.Except.orElse]
  · have c : Term.compare (Term.fuel (.map X) (.atom "term")) (.map X) (.atom "term") ≠ .eq := by
      rw [compare_step]; simp [Compare.compareStep]
    simp [Erlang.erlang.«==/2», nY, c, unfold_map, sX, sY, Erlang.erlang.«is_map_key/2», any_key,
      Lynx.Except.orElse]

theorem ouF_callGO (k : Nat) (S q x y : Term) :
    (D (k + 1)).pure (ouFGO S) #[q, x, y] = Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y S := by
  rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_union/3-anonymous-0-/3».pure]; rfl

theorem ouD_callGO (k : Nat) (S q x y : Term) :
    (D (k + 1)).pure (ouDGO S) #[q, x, y] = Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y S := by
  rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_union/4-fun-0-/3».pure]; rfl

theorem oiF_callGO (k : Nat) (S q x y : Term) :
    (D (k + 1)).pure (oiFGO S) #[q, x, y] = Elixir.Module.Types.Descr.«opt_intersection/4» (D k) q x y S := by
  rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_intersection/3-anonymous-0-/3».pure]; rfl

theorem oiD_callGO (k : Nat) (S q x y : Term) :
    (D (k + 1)).pure (oiDGO S) #[q, x, y] = Elixir.Module.Types.Descr.«opt_intersection/4» (D k) q x y S := by
  rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_intersection/4-fun-0-/3».pure]; rfl

theorem od0_callGO (k : Nat) (S q x y : Term) :
    (D (k + 1)).pure (od0FGO S) #[q, x, y] = Elixir.Module.Types.Descr.«opt_difference/4» (D k) q x y S := by
  rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]; rfl

theorem od1_callGO (k : Nat) (S q x y : Term) :
    (D (k + 1)).pure (od1FGO S) #[q, x, y] = Elixir.Module.Types.Descr.«opt_difference/4» (D k) q x y S := by
  rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-1-/3».pure]; rfl

theorem od2_callGO (k : Nat) (S q x y : Term) :
    (D (k + 1)).pure (od2FGO S) #[q, x, y] = Elixir.Module.Types.Descr.«opt_difference/4» (D k) q x y S := by
  rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-2-/3».pure]; rfl


/-! Shapes of the results. -/

theorem ddstep_mapGO {d : Dispatcher} {fn k v acc r : Term}
    (h : Elixir.Module.Types.Descr.«-dynamic_difference/3-fun-0-/4» d fn k v acc = .ok r) : ∃ R, r = .map R := by
  unfold Elixir.Module.Types.Descr.«-dynamic_difference/3-fun-0-/4» at h
  simp only at h
  split at h
  · obtain ⟨val, hv, h⟩ := bind_ok_inv h
    simp only [Except.ok_bind] at h
    split at h
    · cases acc with
      | map R =>
        simp [Erlang.erlang.«is_map/1», Erlang.maps.«update/3»] at h
        split at h
        · simp only [Except.ok.injEq] at h; exact ⟨_, h.symm⟩
        · cases h
      | _ => simp [Erlang.erlang.«is_map/1»] at h
    · cases acc with
      | map R => simp [Erlang.maps.«remove/2»] at h; exact ⟨_, h.symm⟩
      | _ => simp [Erlang.maps.«remove/2»] at h
    · cases h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h

theorem foldlM_mapGO {f : Term → Term × Term → Except Exception Term}
    (step : ∀ acc e r, (∃ R, acc = .map R) → f acc e = .ok r → ∃ R, r = .map R) :
    ∀ (xs : List (Term × Term)) (init r : Term), (∃ R, init = .map R) → xs.foldlM f init = .ok r → ∃ R, r = .map R
  | [], init, r, hi, h => by simp [List.foldlM] at h; cases h; exact hi
  | x :: xs, init, r, hi, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok_inv h
    exact foldlM_mapGO step xs a r (step init x a hi ha) h

/-- Differences of maps or of the top type are maps. -/
theorem ddiff_mapGO {k : Nat} {x y fn c : Term} (hx : x = .atom "term" ∨ ∃ X, x = .map X)
    (hy : y = .atom "term" ∨ ∃ Y, y = .map Y)
    (h : Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 1)) x y fn = .ok c) :
    c = .atom "term" ∨ ∃ C, c = .map C := by
  rw [Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def] at h
  rcases hy with rfl | ⟨Y, rfl⟩
  · have c' : Term.compare (Term.fuel (.atom "term") (.map [])) (.atom "term") (.map []) ≠ .eq := by
      rw [compare_step]; simp [Compare.compareStep]
    simp [Erlang.erlang.«==/2», c'] at h; exact Or.inr ⟨_, h.symm⟩
  by_cases nY : Y = []
  · subst nY; simp [Erlang.erlang.«==/2»] at h; cases h; exact hx
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  have fold : ∀ I, (Erlang.maps.«fold/3» (D (k + 1))
      (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3 #[fn]) (.map I) (.map Y) :
        Except Exception Term) = .ok c → c = .atom "term" ∨ ∃ C, c = .map C := by
    intro I hf
    simp only [Erlang.maps.«fold/3»] at hf
    refine Or.inr (foldlM_mapGO (fun acc e r hacc hr => ?_) _ _ _ ⟨I, rfl⟩ hf)
    rw [disp_pureGO, Erlang.program.«Elixir.Module.Types.Descr:-dynamic_difference/3-fun-0-/3».pure] at hr
    exact ddstep_mapGO hr
  rcases hx with rfl | ⟨X, rfl⟩
  · simp [Erlang.erlang.«==/2», map_ne_none nY, term] at h
    exact fold T h
  · simp [Erlang.erlang.«==/2», map_ne_none nY] at h
    exact fold X h

/-! Gradual types over a semantic class with exact checks. -/

abbrev TDen (Nd : List Term) (Ty : Term → Prop) (a : Term) (w : GW) : Prop := gdw Ty Nd nodeExp a w

def TSub (Nd : List Term) (Ty : Term → Prop) (a b : Term) : Prop := ∀ w, TDen Nd Ty a w → TDen Nd Ty b w

/-- Gradual types over a class: the top type or static maps of the class, or maps whose static part and dynamic part
are types of the class, the static part holding values of the dynamic one only, and the dynamic part the top type or a
map. -/
def GGT (Nd : List Term) (Ty : Term → Prop) (a : Term) : Prop :=
  (Ty a ∧ (a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none)) ∨
  ∃ X Dy, a = .map X ∧ mapLookup X (.atom "dynamic") = some Dy ∧ Ty (.map (rmDyn X)) ∧
    Ty Dy ∧ TSub Nd Ty (.map (rmDyn X)) Dy ∧ (Dy = .atom "term" ∨ ∃ B, Dy = .map B)

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp


theorem g_sub3T {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom (bp (TSub Nd Ty a b))) := by
  obtain ⟨s, hs⟩ := sp.gc.ops.gsub ha hb []
  rw [hs m hm, bool_bp (sp.sub3 ha hb hm (hs m hm))]
  rfl

theorem g_esubT {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) =
      .ok (boolAtom (bp (TSub Nd Ty a b))) := by
  obtain ⟨s, hs⟩ := sp.gc.ops.sub ha hb []
  rw [hs m hm, bool_bp (sp.esub ha hb hm (hs m hm))]
  rfl

theorem g_sstatT {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map []) = .ok (boolAtom (bp (TSub Nd Ty a b))) := by
  rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
  by_cases same : compareExact (fuel b a) b a = .eq
  · have c := compare_eq_of_compareExact_eq _ _ same
    rw [bp_true.mpr (show TSub Nd Ty a b from fun w h => gdw_resp sp.gc hb ha c w h)]
    simp [Erlang.erlang.«=:=/2», same]
  · simp [Erlang.erlang.«=:=/2», same, g_esubT sp ha hb hm]

theorem g_emptyT {a : Term} (ha : Ty a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) =
      .ok (boolAtom (bp (∀ w, ¬TDen Nd Ty a w))) := by
  obtain ⟨s, hs⟩ := sp.gc.ops.empty ha []
  rw [hs m hm, bool_bp (sp.empty ha hm (hs m hm))]

theorem g_empty1T {a : Term} (ha : Ty a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (bp (∀ w, ¬TDen Nd Ty a w))) := by
  rcases sp.gc.cases ha with rfl | mn | ⟨A, rfl, -⟩
  · rw [empty1_term, bp_false.mpr fun h => h ⟨.atm .nil, wf_atm _⟩ ((tyBase sp.gc).den_term _)]
    rfl
  · obtain ⟨k, x, S, rfl⟩ := sp.gc.shape _ mn
    rw [empty1_triple]; exact g_emptyT sp ha hm
  · rw [empty1_map]; exact g_emptyT sp ha hm

/-- Types with arrows equal by comparison hold the same values. -/
theorem g_respT {a b : Term} (ha : Ty a) (hb : Ty b)
    (c : Term.compare (Term.fuel a b) a b = .eq) (w : GW) : TDen Nd Ty a w ↔ TDen Nd Ty b w :=
  ⟨fun h => gdw_resp sp.gc hb ha (Term.compare_eq_symm c) w h, fun h => gdw_resp sp.gc ha hb c w h⟩

/-- Maps hold the values of their fields other than the dynamic part. -/
theorem gdw_rmDynT (X : List (Term × Term)) (w : GW) :
    TDen Nd Ty (.map (rmDyn X)) w ↔ TDen Nd Ty (.map X) w := by
  dsimp only [TDen]
  rw [gdw_map_iff sp.gc, gdw_map_iff sp.gc, lookup_rmDyn_name X (names_ne_dyn (gptW _ _ _ w).2.1)]

/-- Gradual maps equal by comparison hold the same values in their static parts. -/
theorem gdw_lower_congrT {X Y : List (Term × Term)} (hX : Ty (.map (rmDyn X)))
    (hY : Ty (.map (rmDyn Y)))
    (c : Term.compare (Term.fuel (.map X) (.map Y)) (.map X) (.map Y) = .eq) (w : GW) :
    TDen Nd Ty (.map (rmDyn X)) w ↔ TDen Nd Ty (.map (rmDyn Y)) w := by
  obtain ⟨X', eX, sX⟩ : ∃ M, Term.map (rmDyn X) = .map M ∧
      DescrC (Fn) (TField (Ty)) (LF (Ty)) (MField (Ty)) M := by
    rcases sp.gc.cases hX with h | mn | h
    · cases h
    · exact absurd mn (map_notin sp.gc _)
    · exact h
  obtain ⟨Y', eY, sY⟩ : ∃ M, Term.map (rmDyn Y) = .map M ∧
      DescrC (Fn) (TField (Ty)) (LF (Ty)) (MField (Ty)) M := by
    rcases sp.gc.cases hY with h | mn | h
    · cases h
    · exact absurd mn (map_notin sp.gc _)
    · exact h
  simp only [Term.map.injEq] at eX eY
  dsimp only [TDen]
  rw [gdw_map_iff sp.gc, gdw_map_iff sp.gc]
  have ne := names_ne_dyn (gptW (Ty) Nd nodeExp w).2.1
  rw [lookup_rmDyn_name X ne, lookup_rmDyn_name Y ne]
  have rel := lookup_rel_cmp c (.atom (gptW (Ty) Nd nodeExp w).1.1)
  cases hx : mapLookup X (.atom (gptW (Ty) Nd nodeExp w).1.1) <;>
    cases hy : mapLookup Y (.atom (gptW (Ty) Nd nodeExp w).1.1) <;> rw [hx, hy] at rel <;> cases rel
  rename_i x y cmp
  have fx := sX.fields _ x (by rw [← eX, lookup_rmDyn_name X ne]; exact hx)
  have fy := sY.fields _ y (by rw [← eY, lookup_rmDyn_name Y ne]; exact hy)
  rw [fieldC_congr (FV := FVal (Ty) (gdw (Ty) Nd nodeExp)) (kindsCongr _ _ tlw)
    (fun f => sp.gc.fn.ops.funF f) fx fy cmp _ (gptW _ _ _ w).2.2]

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat}


theorem GGT.lo {a : Term} (ga : GGT Nd Ty a) : Ty (lower a) := by
  rcases ga with ⟨ha, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, hX, -, -⟩
  · exact ha
  · simpa [lower, rmDyn_static sA] using ha
  · exact hX

theorem GGT.up {a : Term} (ga : GGT Nd Ty a) : Ty (upper a) := by
  rcases ga with ⟨ha, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, hDy, -⟩
  · exact ha
  · simpa [upper, sA] using ha
  · rw [upper_dyn hD]; exact hDy

theorem GGT.inv {a : Term} (ga : GGT Nd Ty a) : TSub Nd Ty (lower a) (upper a) := by
  rcases ga with ⟨ha, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, -, inv, -⟩
  · exact fun _ h => h
  · simp only [lower, upper, rmDyn_static sA, sA, Option.getD_none]; exact fun _ h => h
  · rw [upper_dyn hD]; exact inv

theorem GGT.shape {a : Term} (ga : GGT Nd Ty a) : a = .atom "term" ∨ ∃ X, a = .map X := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, -⟩⟩ | ⟨X, Dy, rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, rfl⟩
  · exact Or.inr ⟨X, rfl⟩


variable (sp : SPkg Fn Nd Ty nodeExp K)
include sp


/-- Gradual types of a group equal by comparison have the same bounds. -/
theorem gg_congrT {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b)
    (c : Term.compare (Term.fuel a b) a b = .eq) (w : GW) :
    (TDen Nd Ty (lower a) w ↔ TDen Nd Ty (lower b) w) ∧
      (TDen Nd Ty (upper a) w ↔ TDen Nd Ty (upper b) w) := by
  rcases ga.shape with rfl | ⟨X, rfl⟩ <;> rcases gb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [compare_step] at c; simp [Compare.compareStep] at c
  · rw [compare_step] at c; simp [Compare.compareStep] at c
  · have rel := lookup_rel_cmp c (.atom "dynamic")
    cases hx : mapLookup X (.atom "dynamic") <;> cases hy : mapLookup Y (.atom "dynamic") <;> rw [hx, hy] at rel <;>
      cases rel
    · have lx := ga.lo; have ly := gb.lo
      simp only [lower, upper, rmDyn_static hx, rmDyn_static hy, hx, hy, Option.getD_none] at lx ly ⊢
      exact ⟨g_respT sp lx ly c w, g_respT sp lx ly c w⟩
    · rename_i x y cmp
      have ux := ga.up; have uy := gb.up
      rw [upper_dyn hx] at ux ⊢; rw [upper_dyn hy] at uy ⊢
      exact ⟨gdw_lower_congrT sp ga.lo gb.lo c w, g_respT sp ux uy cmp w⟩

/-- Gradual subtyping on maps of a group compares both bounds exactly. -/
theorem gg_sub_mapsT {X Y : List (Term × Term)} (gX : GGT Nd Ty (.map X)) (gY : GGT Nd Ty (.map Y))
    {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map X) (.map Y) =
      .ok (boolAtom (bp (TSub Nd Ty (lower (.map X)) (lower (.map Y)) ∧
        TSub Nd Ty (upper (.map X)) (upper (.map Y))))) := by
  have iX := gX.inv
  have iY := gY.inv
  have lX := gX.lo
  have lY := gY.lo
  have uX := gX.up
  have uY := gY.up
  cases hx : mapLookup X (.atom "dynamic") with
  | none =>
    have eX : lower (.map X) = .map X := by simp [lower, rmDyn_static hx]
    have eX' : upper (.map X) = .map X := by simp [upper, hx]
    rw [eX] at lX iX ⊢; rw [eX'] at iX ⊢
    cases hy : mapLookup Y (.atom "dynamic") with
    | none =>
      have eY : lower (.map Y) = .map Y := by simp [lower, rmDyn_static hy]
      have eY' : upper (.map Y) = .map Y := by simp [upper, hy]
      rw [eY] at lY ⊢; rw [eY']
      rw [sub2_eq, g_sub3T sp lX lY hm, bp_congr (and_self_iff (a := TSub Nd Ty (.map X) (.map Y))).symm]
    | some Dy =>
      have run := g_sstatT sp lX lY hm
      have e : TSub Nd Ty (.map X) (lower (.map Y)) ∧ TSub Nd Ty (.map X) (upper (.map Y)) ↔
          TSub Nd Ty (.map X) (lower (.map Y)) := ⟨fun h => h.1, fun h => ⟨h, fun v hv => iY v (h v hv)⟩⟩
      rw [bp_congr e]
      simp only [lower] at run ⊢
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2», Erlang.maps.«remove/2»]
      simpa [rmDyn] using run
  | some Dx =>
    cases hy : mapLookup Y (.atom "dynamic") with
    | none =>
      have eY : lower (.map Y) = .map Y := by simp [lower, rmDyn_static hy]
      have eY' : upper (.map Y) = .map Y := by simp [upper, hy]
      rw [eY] at lY ⊢; rw [eY']
      rw [upper_dyn hx] at uX iX ⊢
      have run := g_sstatT sp uX lY hm
      have e : TSub Nd Ty (lower (.map X)) (.map Y) ∧ TSub Nd Ty Dx (.map Y) ↔ TSub Nd Ty Dx (.map Y) :=
        ⟨fun h => h.2, fun h => ⟨fun v hv => h v (iX v hv), h⟩⟩
      rw [bp_congr e]
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2», map_get_dyn hx, run]
    | some Dy =>
      rw [upper_dyn hx] at uX
      rw [upper_dyn hy] at uY
      have r₁ := g_esubT sp uX uY hm
      have r₂ := g_esubT sp lX lY hm
      rw [upper_dyn hx, upper_dyn hy]
      simp only [lower] at r₂ ⊢
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2»]
      rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
      by_cases sm : compareExact (fuel (.map Y) (.map X)) (.map Y) (.map X) = .eq
      · have cg := gg_congrT sp gY gX (compare_eq_of_compareExact_eq _ _ sm)
        have P : TSub Nd Ty (.map (rmDyn X)) (.map (rmDyn Y)) ∧ TSub Nd Ty Dx Dy := by
          refine ⟨fun w h => (cg w).1.mpr h, fun w h => ?_⟩
          have := (cg w).2.mpr (by rw [upper_dyn hx]; exact h)
          rwa [upper_dyn hy] at this
        simp [Erlang.erlang.«=:=/2», sm, bp_true.mpr P]
      · simp [Erlang.erlang.«=:=/2», sm]
        rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
        simp [getMapKeys_single, hx, hy, r₁, Erlang.maps.«remove/2», Lynx.Except.andAlso]
        rw [← rmDyn, ← rmDyn, r₂]
        by_cases h₁ : TSub Nd Ty Dx Dy <;> by_cases h₂ : TSub Nd Ty (.map (rmDyn X)) (.map (rmDyn Y)) <;>
          simp [h₁, h₂, boolAtom]

omit sp in
theorem gsub_congrT {x x' y y' : Term} (hx : ∀ w, TDen Nd Ty x w ↔ TDen Nd Ty x' w)
    (hy : ∀ w, TDen Nd Ty y w ↔ TDen Nd Ty y' w) : TSub Nd Ty x y ↔ TSub Nd Ty x' y' :=
  ⟨fun h w hw => (hy w).mp (h w ((hx w).mpr hw)), fun h w hw => (hy w).mpr (h w ((hx w).mp hw))⟩

/-- Gradual subtyping of a group compares both bounds exactly. -/
theorem gg_subT {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b =
      .ok (boolAtom (bp (TSub Nd Ty (lower a) (lower b) ∧ TSub Nd Ty (upper a) (upper b)))) := by
  obtain ⟨T, term, -, -, -, sT⟩ := unfolded_term_fields
  have gT : GGT Nd Ty (.map T) := Or.inl ⟨sp.tyT T term, Or.inr ⟨T, rfl, sT⟩⟩
  have lT : ∀ w, TDen Nd Ty (lower (.map T)) w ↔ TDen Nd Ty (lower (.atom "term")) w := fun w => by
    rw [show lower (.map T) = .map T by simp [lower, rmDyn_static sT]]
    exact ⟨fun _ => (tyBase sp.gc).den_term w, fun _ => (gdw_unfolded_term sp.gc term w).1⟩
  have uT : ∀ w, TDen Nd Ty (upper (.map T)) w ↔ TDen Nd Ty (upper (.atom "term")) w := fun w => by
    rw [show upper (.map T) = .map T by simp [upper, sT]]
    exact ⟨fun _ => (tyBase sp.gc).den_term w, fun _ => (gdw_unfolded_term sp.gc term w).1⟩
  have fin : ∀ {P Q : Prop}, (P ↔ Q) → Except.ok (ε := Exception) (boolAtom (bp P)) = .ok (boolAtom (bp Q)) :=
    fun h => by rw [bp_congr h]
  rcases ga.shape with rfl | ⟨X, rfl⟩ <;> rcases gb.shape with rfl | ⟨Y, rfl⟩
  · rw [subtype_term_l term, subtype_term_r term, gg_sub_mapsT sp gT gT hm]
    exact fin (and_congr (gsub_congrT lT lT) (gsub_congrT uT uT))
  · rw [subtype_term_l term, gg_sub_mapsT sp gT gb hm]
    exact fin (and_congr (gsub_congrT lT fun _ => Iff.rfl) (gsub_congrT uT fun _ => Iff.rfl))
  · rw [subtype_term_r term, gg_sub_mapsT sp ga gT hm]
    exact fin (and_congr (gsub_congrT (fun _ => Iff.rfl) lT) (gsub_congrT (fun _ => Iff.rfl) uT))
  · exact gg_sub_mapsT sp ga gb hm

/-- `equal?/2` on gradual types of a group checks subtyping both ways. -/
theorem gg_equalT {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) a b =
      .ok (boolAtom (bp (TSub Nd Ty (lower a) (lower b) ∧ TSub Nd Ty (upper a) (upper b)) &&
        bp (TSub Nd Ty (lower b) (lower a) ∧ TSub Nd Ty (upper b) (upper a)))) := by
  have r₁ := gg_subT sp ga gb hm
  have r₂ := gg_subT sp gb ga hm
  by_cases c : Term.compare (Term.fuel a b) a b = .eq
  · have cg := gg_congrT sp ga gb c
    rw [bp_true.mpr ⟨fun v => (cg v).1.mp, fun v => (cg v).2.mp⟩,
      bp_true.mpr ⟨fun v => (cg v).1.mpr, fun v => (cg v).2.mpr⟩]
    simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Erlang.erlang.«==/2», c, Term.true]
  · simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Lynx.Except.andAlso, Erlang.erlang.«==/2», c,
      Term.false, r₁, r₂]
    cases bp (TSub Nd Ty (lower a) (lower b) ∧ TSub Nd Ty (upper a) (upper b)) <;> rfl

end


/-! More on gradual types over a class. -/

theorem rmDyn_staticGO (X : List (Term × Term)) : mapLookup (rmDyn X) (.atom "dynamic") = none := by
  rw [lookup_rmDyn]; simp

theorem rb_noneGO {R : Term → Prop} (rn : R (.map [])) : R (lower (.map [])) ∧ R (upper (.map [])) := by
  have e : lower (.map []) = .map [] := lower_static (X := []) rfl
  have e' : upper (.map []) = .map [] := upper_static (X := []) rfl
  rw [e, e']; exact ⟨rn, rn⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp

theorem g_staticT {c : Term} (hc : Ty c) (Y : List (Term × Term)) (e : c = .map Y) :
    mapLookup Y (.atom "dynamic") = none := by
  subst e
  rcases sp.gc.cases hc with h | h | ⟨M, h, sM⟩
  · cases h
  · exact absurd h (map_notin sp.gc Y)
  · cases h; exact sM.static

omit sp in
theorem GGT.lo_shape {a : Term} (ga : GGT Nd Ty a) : lower a = .atom "term" ∨ ∃ A, lower a = .map A := by
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

omit sp in
theorem GGT.up_shape {a : Term} (ga : GGT Nd Ty a) : upper a = .atom "term" ∨ ∃ A, upper a = .map A := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, -, -, sh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, upper_static sA⟩
  · rw [upper_dyn hD]; exact sh

theorem ggT_term : GGT Nd Ty (.atom "term") := Or.inl ⟨sp.gc.ops.term, Or.inl rfl⟩

theorem ggT_none : GGT Nd Ty (.map []) := Or.inl ⟨sp.gc.ops.none, Or.inr ⟨[], rfl, rfl⟩⟩

/-- The static shape of the class's types that are the top type or maps. -/
theorem statT {c : Term} (hc : Ty c) (sh : c = .atom "term" ∨ ∃ A, c = .map A) :
    c = .atom "term" ∨ ∃ A, c = .map A ∧ mapLookup A (.atom "dynamic") = none := by
  rcases sh with rfl | ⟨A, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, rfl, g_staticT sp hc A rfl⟩

theorem GGT.lo_stat {a : Term} (ga : GGT Nd Ty a) :
    lower a = .atom "term" ∨ ∃ A, lower a = .map A ∧ mapLookup A (.atom "dynamic") = none :=
  statT sp ga.lo ga.lo_shape

theorem GGT.up_stat {a : Term} (ga : GGT Nd Ty a) :
    upper a = .atom "term" ∨ ∃ A, upper a = .map A ∧ mapLookup A (.atom "dynamic") = none :=
  statT sp ga.up ga.up_shape

/-- Putting a dynamic part that includes the static one. -/
theorem g_put_dynT {sp' dp : Term} (hs : Ty sp') (hd : Ty dp)
    (ss : sp' = .atom "term" ∨ ∃ S, sp' = .map S) (sd : dp = .atom "term" ∨ ∃ B, dp = .map B)
    (inv : TSub Nd Ty sp' dp) {R : Term → Prop} (rs : R sp') (rd : R dp) (rt : R (.atom "term"))
    (rn : R (.map [])) :
    ∃ c, Elixir.Module.Types.Descr.«put_dynamic/2» sp' dp = .ok c ∧ GGT Nd Ty c ∧ (R (lower c) ∧ R (upper c)) ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty sp' w) ∧ (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty dp w) := by
  have tt := fun w => (tyBase sp.gc).den_term w
  rcases ss with rfl | ⟨S, rfl⟩
  · exact ⟨_, by unfold Elixir.Module.Types.Descr.«put_dynamic/2»; rfl, ggT_term sp, ⟨rt, rt⟩, fun w => Iff.rfl,
      fun w => ⟨fun _ => inv w (tt w), fun _ => tt w⟩⟩
  have st := g_staticT sp hs S rfl
  have gS : GGT Nd Ty (.map S) := Or.inl ⟨hs, Or.inr ⟨S, rfl, st⟩⟩
  by_cases e₁ : Term.compare (Term.fuel (.map S) dp) (.map S) dp = .eq
  · refine ⟨_, ?_, gS, by rw [lower_static st, upper_static st]; exact ⟨rs, rs⟩, fun w => by rw [lower_static st],
      fun w => by rw [upper_static st]; exact g_respT sp hs hd e₁ w⟩
    unfold Elixir.Module.Types.Descr.«put_dynamic/2»
    simp [Erlang.erlang.«==/2», e₁]
  by_cases e₂ : Term.compare (Term.fuel dp (.map [])) dp (.map []) = .eq
  · have none : ∀ w, ¬TDen Nd Ty dp w := fun w h => gdw_none sp.gc w ((g_respT sp hd sp.gc.ops.none e₂ w).mp h)
    refine ⟨_, ?_, ggT_none sp, rb_noneGO rn,
      fun w => ⟨fun h => absurd h (gdw_none sp.gc w), fun h => absurd (inv w h) (none w)⟩,
      fun w => ⟨fun h => absurd h (gdw_none sp.gc w), fun h => absurd h (none w)⟩⟩
    unfold Elixir.Module.Types.Descr.«put_dynamic/2»
    simp [Erlang.erlang.«==/2», e₁, e₂]
  have hD : mapLookup (S ++ [(.atom "dynamic", dp)]) (.atom "dynamic") = some dp := by
    rw [mapLookup_append, st]; simp [mapLookup]
  have eS : rmDyn (S ++ [(.atom "dynamic", dp)]) = S := by rw [rmDyn_append_dyn, rmDyn_static st]
  refine ⟨_, ?_, Or.inr ⟨_, dp, rfl, hD, by rw [eS]; exact hs, hd, by rw [eS]; exact inv, sd⟩,
    ⟨by simp only [lower]; rw [eS]; exact rs, by rw [upper_dyn hD]; exact rd⟩,
    fun w => by simp only [lower]; rw [eS], fun w => by rw [upper_dyn hD]⟩
  unfold Elixir.Module.Types.Descr.«put_dynamic/2»
  simp [Erlang.erlang.«==/2», e₁, e₂, Erlang.maps.«put/3», mapPut_of_lookup_none st]

end

theorem opt_diff_static_anyGO (d : Dispatcher) {x y : Term} (S : Term)
    (hx : x = .atom "term" ∨ ∃ X, x = .map X ∧ mapLookup X (.atom "dynamic") = none)
    (hy : y = .atom "term" ∨ ∃ Y, y = .map Y ∧ mapLookup Y (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«opt_difference/3» d x y S =
      Elixir.Module.Types.Descr.«dynamic_difference/3» d x y (od0FGO S) := by
  rcases hy with rfl | ⟨Y, rfl, sY⟩
  · have c : Term.compare (Term.fuel (.atom "term") (.map [])) (.atom "term") (.map []) ≠ .eq := by
      rw [compare_step]; simp [Compare.compareStep]
    unfold Elixir.Module.Types.Descr.«opt_difference/3» Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», c]
  by_cases nY : Y = []
  · subst nY
    unfold Elixir.Module.Types.Descr.«opt_difference/3» Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2»]
  exact opt_diff_static_runGO d S nY hx sY


/-! Optimized operations of gradual types over a class, given those of their static and dynamic parts. -/

theorem opt_diff_term_rGO (d : Dispatcher) (a S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/3» d a (.atom "term") S = .ok (.map []) := by
  unfold Elixir.Module.Types.Descr.«opt_difference/3»; rfl

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  {E R : Term → Prop} {Ke : Nat} (eR : ∀ {a}, E a → R a) (rT : ∀ {a}, R a → Ty a)
  (oa : OptAt E E R GW (gdw Ty Nd nodeExp) Ke []) (rt : R (.atom "term")) (rn : R (.map []))
include sp eR rT oa rt rn

/-- Optimized differences of gradual types over a class subtract the upper bound of the second type from the lower
bound of the first, and the lower bound of the second from the upper bound of the first; with the bounds of the inputs
in `E`, the bounds of the result are in the result class `R` of the operations of `E`. -/
theorem ggR_opt_diff {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map []) = .ok c ∧ GGT Nd Ty c ∧
      (R (lower c) ∧ R (upper c)) ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∧ ¬TDen Nd Ty (upper b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∧ ¬TDen Nd Ty (lower b) w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have tt := fun w => (tyBase sp.gc).den_term w
  have nn := fun w => gdw_none sp.gc w
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨_, opt_diff_term_rGO _ _ _, ggT_none sp, rb_noneGO rn,
      fun w => ⟨fun h => absurd h (nn w), fun h => absurd (tt w) h.2⟩,
      fun w => ⟨fun h => absurd h (nn w), fun h => absurd (tt w) h.2⟩⟩
  by_cases nY : Y = []
  · subst nY
    exact ⟨a, opt_diff_nil_r _ _ _, ga, ⟨eR ela, eR eua⟩, fun w => ⟨fun h => ⟨h, nn w⟩, And.left⟩,
      fun w => ⟨fun h => ⟨h, nn w⟩, And.left⟩⟩
  by_cases st : (a = .atom "term" ∨ ∃ X, a = .map X ∧ mapLookup X (.atom "dynamic") = none) ∧
      mapLookup Y (.atom "dynamic") = none
  · have la : lower a = a ∧ upper a = a := by
      rcases st.1 with rfl | ⟨X, rfl, sX⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨lower_static sX, upper_static sX⟩
    have ea : E a := by rw [← la.1]; exact ela
    have eb : E (.map Y) := by rw [← lower_static st.2]; exact elb
    obtain ⟨c, hc, run, sem⟩ := oa.opt_diff ea eb (m := k + 2) (by omega)
    have sc : c = .atom "term" ∨ ∃ C, c = .map C := by
      rw [opt_diff_static_runGO _ _ nY st.1 st.2] at run
      exact ddiff_mapGO (k := k + 1) (st.1.imp id fun ⟨X, e, _⟩ => ⟨X, e⟩) (Or.inr ⟨Y, rfl⟩) run
    have sc' := statT sp (rT hc) sc
    have lc : lower c = c ∧ upper c = c := by
      rcases sc' with rfl | ⟨C, rfl, sC⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨lower_static sC, upper_static sC⟩
    refine ⟨c, run, Or.inl ⟨rT hc, sc'⟩, by rw [lc.1, lc.2]; exact ⟨hc, hc⟩, fun w => ?_, fun w => ?_⟩
    · rw [lc.1, la.1, upper_static st.2]; exact sem w
    · rw [lc.2, la.2, lower_static st.2]; exact sem w
  have g : (∃ X, a = .map X ∧ (mapLookup X (.atom "dynamic")).isSome) ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    rcases ga.shape with rfl | ⟨X, rfl⟩
    · cases hY : mapLookup Y (.atom "dynamic")
      · exact absurd ⟨Or.inl rfl, hY⟩ st
      · exact Or.inr rfl
    · cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic")
      · exact absurd ⟨Or.inr ⟨X, rfl, hX⟩, hY⟩ st
      · exact Or.inr rfl
      · exact Or.inl ⟨X, rfl, by rw [hX]; rfl⟩
      · exact Or.inl ⟨X, rfl, by rw [hX]; rfl⟩
  have c01 : ∀ x y, Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 2)) x y (od1FGO (.map [])) =
      Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 2)) x y (od0FGO (.map [])) :=
    ddiff_congrGO (k := k + 1) (fun q x y => by rw [od1_callGO, od0_callGO])
  have c02 : ∀ x y, Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 2)) x y (od2FGO (.map [])) =
      Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 2)) x y (od0FGO (.map [])) :=
    ddiff_congrGO (k := k + 1) (fun q x y => by rw [od2_callGO, od0_callGO])
  obtain ⟨dp, hdp, rdp, sdp⟩ := oa.opt_diff eua elb (m := k + 2) (by omega)
  obtain ⟨sq, hsq, rsq, ssq⟩ := oa.opt_diff ela eub (m := k + 2) (by omega)
  rw [opt_diff_static_anyGO _ _ (GGT.up_stat sp ga) (GGT.lo_stat sp gb)] at rdp
  rw [opt_diff_static_anyGO _ _ (GGT.lo_stat sp ga) (GGT.up_stat sp gb)] at rsq
  have shp : ∀ {x : Term}, (x = .atom "term" ∨ ∃ X, x = .map X ∧ mapLookup X (.atom "dynamic") = none) →
      x = .atom "term" ∨ ∃ X, x = .map X := fun h => h.imp id fun ⟨X, e, _⟩ => ⟨X, e⟩
  obtain ⟨c, rc, gc, bc, lc, uc⟩ := g_put_dynT sp (rT hsq) (rT hdp)
    (ddiff_mapGO (k := k + 1) (shp (GGT.lo_stat sp ga)) (shp (GGT.up_stat sp gb)) rsq)
    (ddiff_mapGO (k := k + 1) (shp (GGT.up_stat sp ga)) (shp (GGT.lo_stat sp gb)) rdp) (fun w h => by
      have h' := (ssq w).mp h
      exact (sdp w).mpr ⟨ga.inv w h'.1, fun h'' => h'.2 (gb.inv w h'')⟩) hsq hdp rt rn
  refine ⟨c, ?_, gc, bc, fun w => (lc w).trans (ssq w), fun w => (uc w).trans (sdp w)⟩
  rw [opt_diff_run_grad _ _ nY ga.shape g]
  show (do
      let dp ← Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 2)) (upper a) (lower (.map Y))
        (od1FGO (.map []))
      let sp ← Elixir.Module.Types.Descr.«dynamic_difference/3» (D (k + 2)) (lower a) (upper (.map Y))
        (od2FGO (.map []))
      Elixir.Module.Types.Descr.«put_dynamic/2» sp dp) = _
  rw [c01, c02, rdp, rsq]
  simpa using rc

/-- Optimized negations of gradual types over a class negate both bounds, crossing them. -/
theorem ggR_opt_neg {a : Term} (ga : GGT Nd Ty a) (ela : E (lower a)) (eua : E (upper a)) (et : E (.atom "term"))
    {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_negation/1» (D m) a = .ok c ∧ GGT Nd Ty c ∧ (R (lower c) ∧ R (upper c)) ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ ¬TDen Nd Ty (upper a) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ ¬TDen Nd Ty (lower a) w) := by
  have tt := fun w => (tyBase sp.gc).den_term w
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · refine ⟨_, ?_, ggT_none sp, rb_noneGO rn,
      fun w => ⟨fun h => absurd h (gdw_none sp.gc w), fun h => absurd (tt w) h⟩,
      fun w => ⟨fun h => absurd h (gdw_none sp.gc w), fun h => absurd (tt w) h⟩⟩
    rw [Elixir.Module.Types.Descr.«opt_negation/1».eq_def]; rfl
  obtain ⟨c, run, gc, bc, lc, uc⟩ := ggR_opt_diff sp eR rT oa rt rn (ggT_term sp) ga et et ela eua hm
  refine ⟨c, ?_, gc, bc, fun w => (lc w).trans ⟨fun h => h.2, fun h => ⟨tt w, h⟩⟩,
    fun w => (uc w).trans ⟨fun h => h.2, fun h => ⟨tt w, h⟩⟩⟩
  rw [Elixir.Module.Types.Descr.«opt_negation/1».eq_def]
  simpa [Elixir.Module.Types.Descr.«opt_difference/2», Elixir.Module.Types.Descr.«term/0», unfold_map] using run

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  {E : Term → Prop} {Ke : Nat} (eT : ∀ {a}, E a → Ty a)
  (oa : OptAt E E Ty GW (gdw Ty Nd nodeExp) Ke [])
include sp eT oa

/-- Optimized differences of gradual types over a class subtract the upper bound of the second type from the lower
bound of the first, and the lower bound of the second from the upper bound of the first. -/
theorem ggT_opt_diff {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map []) = .ok c ∧ GGT Nd Ty c ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∧ ¬TDen Nd Ty (upper b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∧ ¬TDen Nd Ty (lower b) w) :=
  let ⟨c, run, gc, _, lo, up⟩ := ggR_opt_diff sp eT (fun h => h) oa sp.gc.ops.term sp.gc.ops.none ga gb ela eua elb eub hm
  ⟨c, run, gc, lo, up⟩

/-- Optimized negations of gradual types over a class negate both bounds, crossing them. -/
theorem ggT_opt_neg {a : Term} (ga : GGT Nd Ty a) (ela : E (lower a)) (eua : E (upper a)) (et : E (.atom "term"))
    {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_negation/1» (D m) a = .ok c ∧ GGT Nd Ty c ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ ¬TDen Nd Ty (upper a) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ ¬TDen Nd Ty (lower a) w) :=
  let ⟨c, run, gc, _, lo, up⟩ := ggR_opt_neg sp eT (fun h => h) oa sp.gc.ops.term sp.gc.ops.none ga ela eua et hm
  ⟨c, run, gc, lo, up⟩

end


/-! Optimized unions of gradual types over a class. -/

theorem mergeR_nil_lGO {f : Term → Term → Term → Except Exception Term} (R : List (Term × Term)) :
    MergeR f [] R R := fun q => ⟨fun h => by rw [h]; rfl, fun y h _ => h, fun x y u h => by simp [mapLookup] at h⟩

theorem mergeR_nil_rGO {f : Term → Term → Term → Except Exception Term} (L : List (Term × Term)) :
    MergeR f L [] L := fun q => ⟨fun _ => rfl, fun y h => by simp [mapLookup] at h, fun x y u _ h => by
      simp [mapLookup] at h⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp

theorem keysT {A : List (Term × Term)} (h : Ty (.map A)) : ∀ q, (mapLookup A q).isSome → ∃ n, q = .atom n := by
  intro q hq
  rcases sp.gc.cases h with e | mn | ⟨M, e, sM⟩
  · cases e
  · exact absurd mn (map_notin sp.gc A)
  · cases e; obtain ⟨n, -, e⟩ := sM.keys q hq; exact ⟨n, e⟩

variable {E R : Term → Prop} {Ke : Nat} (eR : ∀ {a}, E a → R a) (rT : ∀ {a}, R a → Ty a)
  (oa : OptUAt E E R GW (gdw Ty Nd nodeExp) Ke [])
  (rcong : ∀ {A B : List (Term × Term)}, R (.map B) → (∀ q, mapLookup A q = mapLookup B q) → R (.map A))
  (rt : R (.atom "term"))
include eR rT oa

/-- The merge of static maps of `E` with the optimized unions of their fields, from call depth `Ke`: its lookups
are those of a type of `R` holding the union of their values. -/
theorem static_unionT {A B : List (Term × Term)} (hA : E (.map A)) (hB : E (.map B))
    (sA : mapLookup A (.atom "dynamic") = none) (sB : mapLookup B (.atom "dynamic") = none) {k : Nat}
    (hk : Ke ≤ k + 1) :
    ∃ Us, MergeR (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map [])) A B Us ∧
      R (.map Us) ∧ (∀ w, TDen Nd Ty (.map Us) w ↔ TDen Nd Ty (.map A) w ∨ TDen Nd Ty (.map B) w) ∧
      ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
        ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) = .ok u := by
  have nn := fun w => gdw_none sp.gc w
  by_cases nA : A = []
  · subst nA
    exact ⟨B, mergeR_nil_lGO B, eR hB, fun w => ⟨Or.inr, fun h => h.elim (fun h => absurd h (nn w)) id⟩,
      fun q x y h => by simp [mapLookup] at h⟩
  by_cases nB : B = []
  · subst nB
    exact ⟨A, mergeR_nil_rGO A, eR hA, fun w => ⟨Or.inl, fun h => h.elim id (fun h => absurd h (nn w))⟩,
      fun q x y _ h => by simp [mapLookup] at h⟩
  obtain ⟨c, hc, run, sem⟩ := oa.opt_union hA hB (m := k + 1) hk
  rw [opt_union_static_runGO _ _ nA nB sA sB] at run
  have calls₁ := merge_callsGO run (keysT sp (rT <| eR hB))
  have calls : ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) = .ok u := fun q x y hx hy => by
    obtain ⟨u, hu⟩ := calls₁ q x y hx hy
    exact ⟨u, by rw [← ouF_callGO]; exact hu⟩
  obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map [])) (fun q x y => ouF_callGO k _ q x y)
    A B (keysT sp (rT <| eR hB)) calls
  have e := run.symm.trans rU
  cases e
  exact ⟨U, lU, hc, sem, calls⟩

include rcong rt in
/-- Unions of the dynamic parts, as `opt_union/4` takes them. -/
theorem dyn_unionT {x y : Term} (hx : E x) (hy : E y) (sx : x = .atom "term" ∨ ∃ X, x = .map X)
    (sy : y = .atom "term" ∨ ∃ Y, y = .map Y) {k : Nat} (hk : Ke ≤ k + 1) :
    ∃ u, Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) x y (ouDGO (.map [])) = .ok u ∧ R u ∧
      (u = .atom "term" ∨ ∃ U, u = .map U) ∧ ∀ w, TDen Nd Ty u w ↔ TDen Nd Ty x w ∨ TDen Nd Ty y w := by
  have tt := fun w => (tyBase sp.gc).den_term w
  rcases sx with rfl | ⟨X, rfl⟩
  · exact ⟨_, dyn_union_term_l _ _ _, rt, Or.inl rfl, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  rcases sy with rfl | ⟨Y, rfl⟩
  · exact ⟨_, dyn_union_term_r _ _ _, rt, Or.inl rfl, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  have sX := g_staticT sp (rT <| eR hx) X rfl
  have sY := g_staticT sp (rT <| eR hy) Y rfl
  obtain ⟨Us, mU, tU, semU, calls⟩ := static_unionT sp eR rT oa hx hy sX sY (k := k) hk
  obtain ⟨V, rV, lV⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "-opt_union/4-fun-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map [])) (fun q x y => ouD_callGO k _ q x y)
    X Y (keysT sp (rT <| eR hy)) calls
  have look : ∀ q, mapLookup V q = mapLookup Us q := mergeR_lookup lV mU calls
  refine ⟨_, by rw [dyn_union_maps]; exact rV, rcong tU look, Or.inr ⟨V, rfl⟩, fun w => ?_⟩
  exact (gdw_lookup_congr sp.gc look w).trans (semU w)

include rcong rt in
/-- Optimized unions of gradual types over a class unite both bounds; with the bounds of the inputs in `E`, the bounds
of the result are in the result class `R` of the operations of `E`. -/
theorem ggR_opt_union {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map []) = .ok c ∧ GGT Nd Ty c ∧
      (R (lower c) ∧ R (upper c)) ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∨ TDen Nd Ty (lower b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∨ TDen Nd Ty (upper b) w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have tt := fun w => (tyBase sp.gc).den_term w
  have nn := fun w => gdw_none sp.gc w
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact ⟨_, opt_union_term_left _ _ _, ggT_term sp, ⟨rt, rt⟩, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩,
      fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨_, opt_union_term_r _ _ _, ggT_term sp, ⟨rt, rt⟩, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩,
      fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  by_cases nX : X = []
  · subst nX
    exact ⟨_, opt_union_nil_l _ _ _, gb, ⟨eR elb, eR eub⟩, fun w => ⟨Or.inr, fun h => h.elim (fun h => absurd h (nn w)) id⟩,
      fun w => ⟨Or.inr, fun h => h.elim (fun h => absurd h (nn w)) id⟩⟩
  by_cases nY : Y = []
  · subst nY
    exact ⟨_, opt_union_nil_r _ _ _, ga, ⟨eR ela, eR eua⟩, fun w => ⟨Or.inl, fun h => h.elim id (fun h => absurd h (nn w))⟩,
      fun w => ⟨Or.inl, fun h => h.elim id (fun h => absurd h (nn w))⟩⟩
  by_cases st : mapLookup X (.atom "dynamic") = none ∧ mapLookup Y (.atom "dynamic") = none
  · have eX : E (.map X) := by rw [← lower_static st.1]; exact ela
    have eY : E (.map Y) := by rw [← lower_static st.2]; exact elb
    obtain ⟨Us, -, tU, semU, calls⟩ := static_unionT sp eR rT oa eX eY st.1 st.2 (k := k + 1) (by omega)
    obtain ⟨c, hc, run, sem⟩ := oa.opt_union eX eY (m := k + 2) (by omega)
    obtain ⟨U, rU, -⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
      (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []))
      (fun q x y => ouF_callGO (k + 1) _ q x y) X Y (keysT sp (rT <| eR eY)) calls
    rw [opt_union_static_runGO _ _ nX nY st.1 st.2] at run
    have e := run.symm.trans rU
    cases e
    have sU := g_staticT sp (rT hc) U rfl
    rw [lower_static st.1, lower_static st.2, upper_static st.1, upper_static st.2]
    exact ⟨_, by rw [opt_union_static_runGO _ _ nX nY st.1 st.2]; exact rU, Or.inl ⟨rT hc, Or.inr ⟨U, rfl, sU⟩⟩,
      by rw [lower_static sU, upper_static sU]; exact ⟨hc, hc⟩,
      by rw [lower_static sU]; exact sem, by rw [upper_static sU]; exact sem⟩
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp_all
  have hlX : E (.map (rmDyn X)) := ela
  have hlY : E (.map (rmDyn Y)) := elb
  obtain ⟨Us, mU, tU, semU, calls⟩ := static_unionT sp eR rT oa hlX hlY (rmDyn_staticGO X) (rmDyn_staticGO Y)
    (k := k + 1) (by omega)
  obtain ⟨Du, rDu, tDu, shDu, semDu⟩ := dyn_unionT sp eR rT oa rcong rt eua eub (GGT.up_shape ga) (GGT.up_shape gb)
    (k := k) (by omega)
  have callsA : ∀ q x y, mapLookup (alignT X) q = some x → mapLookup (alignT Y) q = some y →
      ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []) = .ok u := by
    intro q x y hx hy
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · obtain rfl := (compareExact_eq_atom q _).mp e
      rw [align_dyn] at hx hy; cases hx; cases hy
      exact ⟨Du, by rw [opt_union_dyn]; exact rDu⟩
    · rw [align_lookup X e] at hx; rw [align_lookup Y e] at hy
      exact calls q x y hx hy
  have keysY : ∀ q, (mapLookup (alignT Y) q).isSome → ∃ n, q = .atom n := by
    intro q h
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
    · rw [align_lookup Y e] at h; exact keysT sp (rT <| eR hlY) q h
  obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []))
    (fun q x y => ouF_callGO (k + 1) _ q x y) (alignT X) (alignT Y) keysY callsA
  have run : Elixir.Module.Types.Descr.«opt_union/3» (D (k + 2)) (.map X) (.map Y) (.map []) = .ok (.map U) :=
    (opt_union_run_grad _ _ nX nY g).trans rU
  have lookL : ∀ q, mapLookup (rmDyn U) q = mapLookup Us q := by
    have m₁ := mergeR_rmDyn lU
    rw [rmDyn_alignT, rmDyn_alignT] at m₁
    exact mergeR_lookup m₁ mU calls
  have tL := rcong tU lookL
  have eL : ∀ w, TDen Nd Ty (.map (rmDyn U)) w ↔ TDen Nd Ty (.map Us) w := gdw_lookup_congr sp.gc lookL
  have dU : mapLookup U (.atom "dynamic") = some Du :=
    (lU _).2.2 _ _ _ (align_dyn X) (align_dyn Y) (by rw [opt_union_dyn]; exact rDu)
  have lo : ∀ w, TDen Nd Ty (lower (.map U)) w ↔
      TDen Nd Ty (lower (.map X)) w ∨ TDen Nd Ty (lower (.map Y)) w := fun w => (eL w).trans (semU w)
  have up : ∀ w, TDen Nd Ty (upper (.map U)) w ↔
      TDen Nd Ty (upper (.map X)) w ∨ TDen Nd Ty (upper (.map Y)) w := fun w => by
    rw [upper_dyn dU]; exact semDu w
  refine ⟨_, run, Or.inr ⟨U, Du, rfl, dU, rT tL, rT tDu, fun w h => ?_, shDu⟩, ⟨tL, by rw [upper_dyn dU]; exact tDu⟩,
    lo, up⟩
  have := (up w).mpr (((lo w).mp h).imp (ga.inv w) (gb.inv w))
  rwa [upper_dyn dU] at this

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  {E : Term → Prop} {Ke : Nat} (eT : ∀ {a}, E a → Ty a)
  (oa : OptAt E E Ty GW (gdw Ty Nd nodeExp) Ke [])
  (tcong : ∀ {A B : List (Term × Term)}, Ty (.map B) → (∀ q, mapLookup A q = mapLookup B q) → Ty (.map A))
include sp eT oa tcong

/-- Optimized unions of gradual types over a class unite both bounds. -/
theorem ggT_opt_union {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map []) = .ok c ∧ GGT Nd Ty c ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∨ TDen Nd Ty (lower b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∨ TDen Nd Ty (upper b) w) :=
  let ⟨c, run, gc, _, lo, up⟩ := ggR_opt_union sp eT (fun h => h) oa.toU tcong sp.gc.ops.term ga gb ela eua elb eub hm
  ⟨c, run, gc, lo, up⟩

end


/-! Optimized intersections of gradual types over a class. -/

theorem opt_inter_dynGO (d : Dispatcher) {x y c S : Term}
    (run : Elixir.Module.Types.Descr.«dynamic_intersection/3» d x y (oiDGO S) = .ok c)
    (hc : c = .atom "term" ∨ ∃ C, c = .map C) :
    Elixir.Module.Types.Descr.«opt_intersection/4» d (.atom "dynamic") x y S = .ok (dynZero c) := by
  unfold Elixir.Module.Types.Descr.«opt_intersection/4»
  rcases hc with rfl | ⟨C, rfl⟩
  · have c : Term.compare (Term.fuel (.atom "term") (.map [])) (.atom "term") (.map []) ≠ .eq := by
      rw [compare_step]; simp [Compare.compareStep]
    simp [run, Erlang.erlang.«==/2», dynZero, c]
  · cases C <;> simp [run, Erlang.erlang.«==/2», dynZero]

theorem dyn_inter_term_lGO (d : Dispatcher) (b f : Term) :
    Elixir.Module.Types.Descr.«dynamic_intersection/3» d (.atom "term") b f = .ok b := by
  unfold Elixir.Module.Types.Descr.«dynamic_intersection/3»; rfl

theorem dyn_inter_term_rGO (d : Dispatcher) (A : List (Term × Term)) (f : Term) :
    Elixir.Module.Types.Descr.«dynamic_intersection/3» d (.map A) (.atom "term") f = .ok (.map A) := by
  unfold Elixir.Module.Types.Descr.«dynamic_intersection/3»; rfl

theorem dyn_inter_mapsGO (d : Dispatcher) (A B : List (Term × Term)) (f : Term) :
    Elixir.Module.Types.Descr.«dynamic_intersection/3» d (.map A) (.map B) f =
      Elixir.Module.Types.Descr.«symmetrical_intersection/3» d (.map A) (.map B) f := by
  unfold Elixir.Module.Types.Descr.«dynamic_intersection/3»; simp

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  {E R : Term → Prop} {Ke : Nat} (eR : ∀ {a}, E a → R a) (rT : ∀ {a}, R a → Ty a)
  (oa : OptAt E E R GW (gdw Ty Nd nodeExp) Ke [])
  (rcong : ∀ {A B : List (Term × Term)}, R (.map B) → (∀ q, mapLookup A q = mapLookup B q) → R (.map A))
include sp eR rT oa

/-- The intersection of static maps of `E` with the optimized intersections of their fields. -/
theorem static_interT {A B : List (Term × Term)} (hA : E (.map A)) (hB : E (.map B))
    (sA : mapLookup A (.atom "dynamic") = none) (sB : mapLookup B (.atom "dynamic") = none) {k : Nat}
    (hk : Ke ≤ k + 1) :
    ∃ I, Elixir.Module.Types.Descr.«symmetrical_intersection/3» (D (k + 1)) (.map A) (.map B) (oiFGO (.map [])) =
        .ok (.map I) ∧
      InterR (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D k) q x y (.map [])) A B I ∧
      R (.map I) ∧ (∀ w, TDen Nd Ty (.map I) w ↔ TDen Nd Ty (.map A) w ∧ TDen Nd Ty (.map B) w) ∧
      ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
        ∃ u, Elixir.Module.Types.Descr.«opt_intersection/4» (D k) q x y (.map []) = .ok u := by
  obtain ⟨c, hc, run, sem⟩ := oa.opt_inter hA hB (m := k + 1) hk
  rw [opt_inter_static_runGO _ _ sA sB] at run
  have calls₁ := inter_callsGO run (keysT sp (rT <| eR hA))
  have calls : ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      ∃ u, Elixir.Module.Types.Descr.«opt_intersection/4» (D k) q x y (.map []) = .ok u := fun q x y hx hy => by
    obtain ⟨u, hu⟩ := calls₁ q x y hx hy
    exact ⟨u, by rw [← oiF_callGO]; exact hu⟩
  obtain ⟨I, rI, lI⟩ := intersect_gen k "Elixir.Module.Types.Descr" "-opt_intersection/3-anonymous-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D k) q x y (.map []))
    (fun q x y => oiF_callGO k _ q x y) A B (keysT sp (rT <| eR hA)) calls
  have e := run.symm.trans rI
  cases e
  exact ⟨I, rI, lI, hc, sem, calls⟩

/-- Intersections of the dynamic parts, as `opt_intersection/4` takes them. -/
theorem dyn_interT {x y : Term} (hx : E x) (hy : E y) (sx : x = .atom "term" ∨ ∃ X, x = .map X)
    (sy : y = .atom "term" ∨ ∃ Y, y = .map Y) {k : Nat} (hk : Ke ≤ k + 1) :
    ∃ u, Elixir.Module.Types.Descr.«dynamic_intersection/3» (D (k + 1)) x y (oiDGO (.map [])) = .ok u ∧ R u ∧
      (u = .atom "term" ∨ ∃ U, u = .map U) ∧ ∀ w, TDen Nd Ty u w ↔ TDen Nd Ty x w ∧ TDen Nd Ty y w := by
  have tt := fun w => (tyBase sp.gc).den_term w
  rcases sx with rfl | ⟨X, rfl⟩
  · exact ⟨_, dyn_inter_term_lGO _ _ _, eR hy, sy, fun w => ⟨fun h => ⟨tt w, h⟩, And.right⟩⟩
  rcases sy with rfl | ⟨Y, rfl⟩
  · exact ⟨_, dyn_inter_term_rGO _ _ _, eR hx, Or.inr ⟨X, rfl⟩, fun w => ⟨fun h => ⟨h, tt w⟩, And.left⟩⟩
  have sX := g_staticT sp (rT <| eR hx) X rfl
  have sY := g_staticT sp (rT <| eR hy) Y rfl
  obtain ⟨I, rI, -, tI, semI, -⟩ := static_interT sp eR rT oa hx hy sX sY (k := k) hk
  refine ⟨_, ?_, tI, Or.inr ⟨I, rfl⟩, semI⟩
  rw [dyn_inter_mapsGO, ← rI]
  exact inter_detGO ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ (fun e _ v _ => by rw [oiD_callGO, oiF_callGO])
    (fun _ => rfl)

include rcong in
/-- Optimized intersections of gradual types over a class intersect both bounds; with the bounds of the inputs in `E`,
the bounds of the result are in the result class `R` of the operations of `E`. -/
theorem ggR_opt_inter {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map []) = .ok c ∧ GGT Nd Ty c ∧
      (R (lower c) ∧ R (upper c)) ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∧ TDen Nd Ty (lower b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∧ TDen Nd Ty (upper b) w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have tt := fun w => (tyBase sp.gc).den_term w
  have nn := fun w => gdw_none sp.gc w
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · refine ⟨b, by unfold Elixir.Module.Types.Descr.«opt_intersection/3»; rfl, gb, ⟨eR elb, eR eub⟩,
      fun w => ⟨fun h => ⟨tt w, h⟩, And.right⟩, fun w => ⟨fun h => ⟨tt w, h⟩, And.right⟩⟩
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · refine ⟨_, by unfold Elixir.Module.Types.Descr.«opt_intersection/3»; rfl, ga, ⟨eR ela, eR eua⟩,
      fun w => ⟨fun h => ⟨h, tt w⟩, And.left⟩, fun w => ⟨fun h => ⟨h, tt w⟩, And.left⟩⟩
  by_cases st : mapLookup X (.atom "dynamic") = none ∧ mapLookup Y (.atom "dynamic") = none
  · have eX : E (.map X) := by rw [← lower_static st.1]; exact ela
    have eY : E (.map Y) := by rw [← lower_static st.2]; exact elb
    obtain ⟨I, rI, -, hI, sem, -⟩ := static_interT sp eR rT oa eX eY st.1 st.2 (k := k + 1) (by omega)
    have sI := g_staticT sp (rT hI) I rfl
    rw [lower_static st.1, lower_static st.2, upper_static st.1, upper_static st.2]
    exact ⟨_, by rw [opt_inter_static_runGO _ _ st.1 st.2]; exact rI, Or.inl ⟨rT hI, Or.inr ⟨I, rfl, sI⟩⟩,
      by rw [lower_static sI, upper_static sI]; exact ⟨hI, hI⟩,
      by rw [lower_static sI]; exact sem, by rw [upper_static sI]; exact sem⟩
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp_all
  have hlX : E (.map (rmDyn X)) := ela
  have hlY : E (.map (rmDyn Y)) := elb
  obtain ⟨Il, -, lIl, tIl, sIl, calls⟩ := static_interT sp eR rT oa hlX hlY (rmDyn_staticGO X) (rmDyn_staticGO Y)
    (k := k + 1) (by omega)
  obtain ⟨Di, rDi, hDi, shDi, sDi⟩ := dyn_interT sp eR rT oa eua eub (GGT.up_shape ga) (GGT.up_shape gb)
    (k := k) (by omega)
  have callsA : ∀ q x y, mapLookup (alignT X) q = some x → mapLookup (alignT Y) q = some y →
      ∃ u, Elixir.Module.Types.Descr.«opt_intersection/4» (D (k + 1)) q x y (.map []) = .ok u := by
    intro q x y hx hy
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · obtain rfl := (compareExact_eq_atom q _).mp e
      rw [align_dyn] at hx hy; cases hx; cases hy
      exact ⟨_, opt_inter_dynGO _ rDi shDi⟩
    · rw [align_lookup X e] at hx; rw [align_lookup Y e] at hy
      exact calls q x y hx hy
  have keysX : ∀ q, (mapLookup (alignT X) q).isSome → ∃ n, q = .atom n := by
    intro q h
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
    · rw [align_lookup X e] at h; exact keysT sp (rT <| eR hlX) q h
  obtain ⟨I, rI, lI⟩ := intersect_gen (k + 1) "Elixir.Module.Types.Descr" "-opt_intersection/3-anonymous-0-"
    #[.map []] (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D (k + 1)) q x y (.map []))
    (fun q x y => oiF_callGO (k + 1) _ q x y) (alignT X) (alignT Y) keysX callsA
  have run : Elixir.Module.Types.Descr.«opt_intersection/3» (D (k + 2)) (.map X) (.map Y) (.map []) =
      .ok (.map I) := (opt_inter_run_grad _ _ g).trans rI
  have lookL : ∀ q, mapLookup (rmDyn I) q = mapLookup Il q := by
    have m₁ := interR_rmDyn lI
    rw [rmDyn_alignT, rmDyn_alignT] at m₁
    exact interR_lookup m₁ lIl calls
  have tL := rcong tIl lookL
  have eL : ∀ w, TDen Nd Ty (.map (rmDyn I)) w ↔ TDen Nd Ty (.map Il) w := gdw_lookup_congr sp.gc lookL
  have lo : ∀ w, TDen Nd Ty (lower (.map I)) w ↔
      TDen Nd Ty (lower (.map X)) w ∧ TDen Nd Ty (lower (.map Y)) w := fun w => (eL w).trans (sIl w)
  have dI := (lI _).2.2 _ _ _ (align_dyn X) (align_dyn Y) (opt_inter_dynGO _ rDi shDi)
  by_cases z : Di = .map []
  · subst z
    have none : mapLookup I (.atom "dynamic") = none := by rw [dI]; simp [dynZero, kept]
    have empty : ∀ w, ¬(TDen Nd Ty (upper (.map X)) w ∧ TDen Nd Ty (upper (.map Y)) w) := fun w h =>
      nn w ((sDi w).mpr h)
    have lo' := lo
    rw [lower_static none] at lo'
    have tI : R (.map I) := by rw [← rmDyn_static none]; exact tL
    refine ⟨_, run, Or.inl ⟨rT tI, Or.inr ⟨I, rfl, none⟩⟩, ⟨tL, by rw [upper_static none]; exact tI⟩, lo,
      fun w => ?_⟩
    rw [upper_static none, lo']
    exact ⟨fun h => absurd ⟨ga.inv w h.1, gb.inv w h.2⟩ (empty w), fun h => absurd h (empty w)⟩
  · have kD : dynZero Di = Di := by
      rcases shDi with rfl | ⟨C, rfl⟩
      · rfl
      · cases C
        · exact absurd rfl z
        · rfl
    have keep : kept (.atom "dynamic", Di) = Bool.true := by
      rcases shDi with rfl | ⟨C, rfl⟩ <;> simp [kept]
    have hD : mapLookup I (.atom "dynamic") = some Di := by rw [dI, kD]; simp [keep]
    have up : ∀ w, TDen Nd Ty (upper (.map I)) w ↔
        TDen Nd Ty (upper (.map X)) w ∧ TDen Nd Ty (upper (.map Y)) w := fun w => by
      rw [upper_dyn hD]; exact sDi w
    refine ⟨_, run, Or.inr ⟨I, Di, rfl, hD, rT tL, rT hDi, fun w h => ?_, shDi⟩,
      ⟨tL, by rw [upper_dyn hD]; exact hDi⟩, lo, up⟩
    have := (up w).mpr (((lo w).mp h).imp (ga.inv w) (gb.inv w))
    rwa [upper_dyn hD] at this

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  {E : Term → Prop} {Ke : Nat} (eT : ∀ {a}, E a → Ty a)
  (oa : OptAt E E Ty GW (gdw Ty Nd nodeExp) Ke [])
  (tcong : ∀ {A B : List (Term × Term)}, Ty (.map B) → (∀ q, mapLookup A q = mapLookup B q) → Ty (.map A))
include sp eT oa tcong

/-- Optimized intersections of gradual types over a class intersect both bounds. -/
theorem ggT_opt_inter {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map []) = .ok c ∧ GGT Nd Ty c ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∧ TDen Nd Ty (lower b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∧ TDen Nd Ty (upper b) w) :=
  let ⟨c, run, gc, _, lo, up⟩ := ggR_opt_inter sp eT (fun h => h) oa tcong ga gb ela eua elb eub hm
  ⟨c, run, gc, lo, up⟩

end


/-! Checks on gradual types over a class. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp

theorem ggT_eq_true {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) {m : Nat} (hm : K ≤ m)
    (lo : ∀ w, TDen Nd Ty (lower a) w ↔ TDen Nd Ty (lower b) w)
    (up : ∀ w, TDen Nd Ty (upper a) w ↔ TDen Nd Ty (upper b) w) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) a b = .ok (.atom "true") := by
  rw [gg_equalT sp ga gb hm,
    bp_true.mpr (show TSub Nd Ty (lower a) (lower b) ∧ TSub Nd Ty (upper a) (upper b) from
      ⟨fun w => (lo w).mp, fun w => (up w).mp⟩),
    bp_true.mpr (show TSub Nd Ty (lower b) (lower a) ∧ TSub Nd Ty (upper b) (upper a) from
      ⟨fun w => (lo w).mpr, fun w => (up w).mpr⟩)]
  rfl

theorem ggT_sub_true {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) {m : Nat} (hm : K ≤ m)
    (lo : TSub Nd Ty (lower a) (lower b)) (up : TSub Nd Ty (upper a) (upper b)) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
  rw [gg_subT sp ga gb hm, bp_true.mpr ⟨lo, up⟩]; rfl

end

/-! Gradual types of a group are gradual types over the class of the optimized operations. -/

theorem td_lookup_congrGO {Fn : Term → Prop} {Nd L : List Term} {N : Nat} (hn : ∀ X : List (Term × Term), Term.map X ∉ Nd) :
    ∀ (k : Nat) {A B : List (Term × Term)}, TD Fn Nd L N (k + 1) (.map B) →
      (∀ q, mapLookup A q = mapLookup B q) → TD Fn Nd L N (k + 1) (.map A)
  | 0, A, B, h, e => by
    rcases h with ⟨-, h | h | ⟨M, h, sM⟩⟩ | ⟨C, h, sC⟩
    · cases h
    · exact absurd h (hn B)
    · cases h
      exact Or.inr ⟨A, rfl, (sM.mono_el fun _ h => e0_eld h).congr e⟩
    · cases h; exact Or.inr ⟨A, rfl, sC.congr e⟩
  | k + 1, A, B, h, e => by
    rcases h with h | ⟨C, h, sC⟩
    · exact Or.inl (td_lookup_congrGO hn k h e)
    · cases h; exact Or.inr ⟨A, rfl, sC.congr e⟩

theorem gg_liftGO {Nd L : List Term} {N d : Nat} {Ty : Term → Prop}
    (lift : ∀ {x}, TDA Nd L N d x → Ty x ∧ ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) {a : Term}
    (ga : GG Nd L N d a) :
    GGT Nd Ty a ∧ (∀ w, GDen Nd L N d (lower a) w ↔ TDen Nd Ty (lower a) w) ∧
      (∀ w, GDen Nd L N d (upper a) w ↔ TDen Nd Ty (upper a) w) := by
  refine ⟨?_, (lift ga.lo).2, (lift ga.up).2⟩
  rcases ga with ⟨ha, sh⟩ | ⟨X, Dy, rfl, hD, hX, hDy, inv, -, sh⟩
  · exact Or.inl ⟨(lift ha).1, sh⟩
  · exact Or.inr ⟨X, Dy, rfl, hD, (lift hX).1, (lift hDy).1,
      fun w h => ((lift hDy).2 w).mp (inv w (((lift hX).2 w).mpr h)), sh⟩

/-- The laws with a recursive node and optimized operations: for any inputs, the inputs that are gradual types of the
laws are gradual types of the node's group at one level deeper than the depth of the laws, and the types with arrows of
that depth lie in a semantic class with exact checks, closed under lookups, where their optimized operations run. -/
theorem group_opt_setupGO {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (n : Nat)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N K₀ K Ke : Nat) (Fn Ty : Term → Prop), GPkg Nd L N (n + 1) K₀ ∧
      (∀ a ∈ ins, Canonical a → ∀ m, K₀ ≤ m →
        «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") → GG Nd L N (n + 1) a) ∧
      SPkg Fn Nd Ty nodeExp K ∧ OptAt (TDA Nd L N (n + 1)) (TDA Nd L N (n + 1)) Ty GW (gdw Ty Nd nodeExp) Ke [] ∧
      (∀ {A B : List (Term × Term)}, Ty (.map B) → (∀ q, mapLookup A q = mapLookup B q) → Ty (.map A)) ∧
      ∀ {x}, TDA Nd L N (n + 1) x → Ty x ∧ ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  obtain ⟨K₀, pk⟩ := gpkg_of G (n + 1)
  obtain ⟨C, K, Ke, sp, oa⟩ := env_optFA env hn dis G.g G.no (n + 1)
  refine ⟨_, L, N, K₀, K, Ke, _, _, pk, fun a ma ca m hm h => gg_of_gradual cn root_mem n pk hm h ca (hx a ma),
    sp, oa [], fun {A B} hB look => ?_, fun hx => tda_liftFA G.g G.no sp.gc hx⟩
  have e : n + 1 + 1 + C = (n + 1 + C) + 1 := by omega
  rw [e] at hB ⊢
  exact td_lookup_congrGO (map_notin pk.gc) _ hB look

/-! The laws with one optimized operation, for any recursive node. -/

section
variable {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (n : Nat)
include cn rn

theorem group_opt_inter_sub_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ i, Elixir.Module.Types.Descr.«opt_intersection/2» (D m) l r = .ok i ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) i l = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) i r = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Ke, Fn, Ty, pk, gg, sp, oa, tcong, lift⟩ := group_opt_setupGO cn rn n [l, r]
  refine ⟨K₀ + K + Ke + 2, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨tb, -, -⟩ := gg_liftGO lift gb
  obtain ⟨i, run, gi, lo, up⟩ := ggT_opt_inter sp (fun h => (lift h).1) oa tcong ta tb ga.lo ga.up gb.lo gb.up
    (m := m) (by omega)
  refine ⟨i, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using run,
    ggT_sub_true sp gi ta (by omega) (fun w h => ((lo w).mp h).1) (fun w h => ((up w).mp h).1),
    ggT_sub_true sp gi tb (by omega) (fun w h => ((lo w).mp h).2) (fun w h => ((up w).mp h).2)⟩

theorem group_opt_union_sup_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ u, Elixir.Module.Types.Descr.«opt_union/2» (D m) l r = .ok u ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) l u = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) r u = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Ke, Fn, Ty, pk, gg, sp, oa, tcong, lift⟩ := group_opt_setupGO cn rn n [l, r]
  refine ⟨K₀ + K + Ke + 2, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨tb, -, -⟩ := gg_liftGO lift gb
  obtain ⟨u, run, gu, lo, up⟩ := ggT_opt_union sp (fun h => (lift h).1) oa tcong ta tb ga.lo ga.up gb.lo gb.up
    (m := m) (by omega)
  refine ⟨u, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using run,
    ggT_sub_true sp ta gu (by omega) (fun w h => (lo w).mpr (Or.inl h)) (fun w h => (up w).mpr (Or.inl h)),
    ggT_sub_true sp tb gu (by omega) (fun w h => (lo w).mpr (Or.inr h)) (fun w h => (up w).mpr (Or.inr h))⟩

theorem group_opt_union_equal_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ c u, Elixir.Module.Types.Descr.«bare_union/2» (D m) l r = .ok c ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) l r = .ok u ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c u = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Ke, Fn, Ty, pk, gg, sp, oa, tcong, lift⟩ := group_opt_setupGO cn rn n [l, r]
  refine ⟨K₀ + K + Ke + 4, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, la, ua⟩ := gg_liftGO lift ga
  obtain ⟨tb, lb, ub⟩ := gg_liftGO lift gb
  obtain ⟨c, rc, gc, lc, uc⟩ := gg_union pk ga gb (m := m) (by omega)
  obtain ⟨tc, lc', uc'⟩ := gg_liftGO lift gc
  obtain ⟨u, run, gu, lo, up⟩ := ggT_opt_union sp (fun h => (lift h).1) oa tcong ta tb ga.lo ga.up gb.lo gb.up
    (m := m) (by omega)
  refine ⟨c, u, rc, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using run,
    ggT_eq_true sp tc gu (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [← lc' w, lc w, la w, lb w, lo w]
  · rw [← uc' w, uc w, ua w, ub w, up w]

theorem group_opt_inter_equal_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ c u, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) l r = .ok c ∧
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) l r = .ok u ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c u = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Ke, Fn, Ty, pk, gg, sp, oa, tcong, lift⟩ := group_opt_setupGO cn rn n [l, r]
  refine ⟨K₀ + K + Ke + 4, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, la, ua⟩ := gg_liftGO lift ga
  obtain ⟨tb, lb, ub⟩ := gg_liftGO lift gb
  obtain ⟨c, rc, gc, lc, uc⟩ := gg_inter pk ga gb (m := m) (by omega)
  obtain ⟨tc, lc', uc'⟩ := gg_liftGO lift gc
  obtain ⟨u, run, gu, lo, up⟩ := ggT_opt_inter sp (fun h => (lift h).1) oa tcong ta tb ga.lo ga.up gb.lo gb.up
    (m := m) (by omega)
  refine ⟨c, u, rc, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using run,
    ggT_eq_true sp tc gu (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [← lc' w, lc w, la w, lb w, lo w]
  · rw [← uc' w, uc w, ua w, ub w, up w]

theorem group_opt_diff_equal_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ c u, Elixir.Module.Types.Descr.«bare_difference/2» (D m) l r = .ok c ∧
      Elixir.Module.Types.Descr.«opt_difference/2» (D m) l r = .ok u ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c u = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Ke, Fn, Ty, pk, gg, sp, oa, tcong, lift⟩ := group_opt_setupGO cn rn n [l, r]
  refine ⟨K₀ + K + Ke + 4, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, la, ua⟩ := gg_liftGO lift ga
  obtain ⟨tb, lb, ub⟩ := gg_liftGO lift gb
  obtain ⟨c, rc, gc, lc, uc⟩ := gg_diff pk ga gb (m := m) (by omega)
  obtain ⟨tc, lc', uc'⟩ := gg_liftGO lift gc
  obtain ⟨u, run, gu, lo, up⟩ := ggT_opt_diff sp (fun h => (lift h).1) oa ta tb ga.lo ga.up gb.lo gb.up
    (m := m) (by omega)
  refine ⟨c, u, rc, by simpa [Elixir.Module.Types.Descr.«opt_difference/2»] using run,
    ggT_eq_true sp tc gu (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [← lc' w, lc w, la w, ub w, lo w]
  · rw [← uc' w, uc w, ua w, lb w, up w]

theorem group_opt_neg_equal_law (a : Term) (ca : Canonical a) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ c u, Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok c ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) a = .ok u ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c u = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Ke, Fn, Ty, pk, gg, sp, oa, tcong, lift⟩ := group_opt_setupGO cn rn n [a]
  refine ⟨K₀ + K + Ke + 4, fun m hm h => ?_⟩
  have ga := gg a (by simp) ca m (by omega) h
  obtain ⟨ta, la, ua⟩ := gg_liftGO lift ga
  obtain ⟨c, rc, gc, lc, uc⟩ := gg_neg pk ga (m := m) (by omega)
  obtain ⟨tc, lc', uc'⟩ := gg_liftGO lift gc
  obtain ⟨u, run, gu, lo, up⟩ := ggT_opt_neg sp (fun h => (lift h).1) oa ta ga.lo ga.up (tda_term (n + 1))
    (m := m) (by omega)
  refine ⟨c, u, rc, run, ggT_eq_true sp tc gu (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [← lc' w, lc w, ua w, lo w]
  · rw [← uc' w, uc w, la w, up w]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws applying an optimized operation to the results of another, for any recursive node. The leveled operations
above the types with arrows of a group climb one class per operation, and their classes are closed under maps with
the same lookups, so the bounds of the gradual results of one level lie in the next one (`ggR_opt_*`), where the next
operation runs. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ c₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
  (fo : FnOk Fn Nd L N exp c₀)
include g no mfx cov fo

/-- Leveled operations above the hashed nested types of depth `d`, whose classes are closed under maps with the same
lookups. -/
theorem tdh_levels_cong (d M : Nat) : ∃ C₀ Kl, ∃ F : Nat → Term → Prop, (∀ {i a}, F i a → F (i + 1) a) ∧
    (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧ (∀ {a}, TDHF Fn Nd L N d a → F 0 a) ∧
    (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
    ∀ C, C₀ ≤ C → (∀ {i a}, F i a → TD Fn Nd L N C a) ∧
      ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N C) Nd exp) Kl M S := by
  obtain ⟨G, tw, hd, cg⟩ := tdh_towers g no mfx cov fo d
  obtain ⟨C₀, Kd, lev⟩ := tw.levels 0 M
  obtain ⟨cM, hcM⟩ := tw.dep (0 + M)
  refine ⟨max C₀ cM, Kd, fun i => G (0 + min i M), fun h => tw.le (by omega) h, fun _ => tw.term _,
    fun _ => tw.none _, fun {a} h => ?_, fun i {A B} h e => cg _ h e,
    fun C hC => ⟨fun h => td_mono (by omega) (hcM (tw.le (by omega) h)), fun S => lev C (by omega) S⟩⟩
  show G (0 + min 0 M) a
  rw [Nat.zero_min]
  exact hd h

end

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {v : Term} (hn : VarOf S v)
  (dis : ArgsDistinct A v)
include env hn dis

/-- Leveled optimized operations above the types with arrows of every depth (as `env_levelsFA`), whose classes are
closed under maps with the same lookups. -/
theorem env_levelsFAC {L : List Term} {N : Nat} (g : GroupOk (groupNodes k S A v) L N 3)
    (no : NodesOk FunTop (groupNodes k S A v) L N nodeExp) (d M : Nat) :
    ∃ C K Kl, ∃ F : Nat → Term → Prop,
      SPkg (FA (groupNodes k S A v) L N d) (groupNodes k S A v)
        (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) nodeExp K ∧
      (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
      (∀ {a}, TDA (groupNodes k S A v) L N d a → F 0 a) ∧
      (∀ {i a}, F i a → TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) a) ∧
      (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
      ∀ (S' : List (Term × Term)), LevelOpsC F GW
        (gdw (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) (groupNodes k S A v) nodeExp)
        Kl M S' := by
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA g no acov d
  obtain ⟨C₀, Kl, F, mono, fT, fN, inF, cg, lev⟩ :=
    tdh_levels_cong g no (group_mfx env hn g) (env_covers env hn) fo d M
  obtain ⟨K, pk⟩ := spkg_FA g no acov d C₀
  obtain ⟨sub, ops⟩ := lev (d + 1 + C₀) (by omega)
  exact ⟨C₀, K, Kl, F, pk, mono, fT, fN, fun h => inF ⟨tda_tdFA (Nat.le_succ d) h, tda_hashD h⟩, sub, cg, ops⟩

end

/-! Gradual types over a class: their upper bounds. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp

/-- The upper bound of a gradual type over a class is a static gradual type over the class. -/
theorem ggT_upperGN {a : Term} (ga : GGT Nd Ty a) :
    GGT Nd Ty (upper a) ∧ lower (upper a) = upper a ∧ upper (upper a) = upper a := by
  rcases GGT.up_stat sp ga with h | ⟨B, h, sB⟩
  · rw [h]; exact ⟨ggT_term sp, rfl, rfl⟩
  · have u := ga.up
    rw [h] at u ⊢
    exact ⟨Or.inl ⟨u, Or.inr ⟨B, rfl, sB⟩⟩, lower_static sB, upper_static sB⟩

omit sp in
/-- Gradual types over a class have dynamic parts that `upper_bound/1` returns. -/
theorem GGT.ubGN {a : Term} (ga : GGT Nd Ty a) : UB a := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, -, -, sh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, rfl, fun Dy h => by rw [sA] at h; cases h⟩
  · exact Or.inr ⟨X, rfl, fun Dy' h => by rw [hD] at h; cases h; exact sh⟩

end

/-- The laws with a recursive node and two optimized operations: for any inputs, the inputs that are gradual types of
the laws are gradual types of the node's group at one level deeper than the depth of the laws, the types with arrows
of that depth lie in the first of two levels of classes inside a semantic class with exact checks, closed under
lookups, and the optimized operations of each level give elements of the next one. -/
theorem group_opt_nest_setupGN {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) (ins : List Term) :
    ∃ (Nd L : List Term) (N K₀ K Kl : Nat) (Fn Ty : Term → Prop) (F : Nat → Term → Prop), GPkg Nd L N (n + 1) K₀ ∧
      (∀ a ∈ ins, Canonical a → ∀ m, K₀ ≤ m →
        «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") → GG Nd L N (n + 1) a) ∧
      SPkg Fn Nd Ty nodeExp K ∧ (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧
      (∀ i, F i (.map [])) ∧ (∀ {a}, TDA Nd L N (n + 1) a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
      (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
      (∀ i, i < 2 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) ∧
      ∀ {x}, TDA Nd L N (n + 1) x → Ty x ∧ ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  obtain ⟨K₀, pk⟩ := gpkg_of G (n + 1)
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no (n + 1) 2
  refine ⟨_, L, N, K₀, K, Kl, _, _, F, pk, fun a ma ca m hm h => gg_of_gradual cn root_mem n pk hm h ca (hx a ma),
    sp, mono, fT, fN, inF, sub, cg, fun i hi => ?_, fun hx => tda_liftFA G.g G.no sp.gc hx⟩
  obtain ⟨od, oi, ou⟩ := ops [] i hi
  exact OptAt.mk3 ou oi od

/-! The laws with two optimized operations, for any recursive node. -/

section
variable {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (n : Nat)
include cn rn

theorem group_opt_inter_neg_law (a : Term) (ca : Canonical a) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ x i, Elixir.Module.Types.Descr.«opt_negation/1» (D m) a = .ok x ∧
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) a x = .ok i ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D m) i = .ok (lower i) ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) (lower i) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Kl, Fn, Ty, F, pk, gg, sp, mono, fT, fN, inF, sub, cg, oa, lift⟩ :=
    group_opt_nest_setupGN cn rn n [a]
  refine ⟨K₀ + K + Kl + 2, fun m hm h => ?_⟩
  have ga := gg a (by simp) ca m (by omega) h
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨x, rx, gx, ⟨lx₁, ux₁⟩, lx, -⟩ := ggR_opt_neg sp mono sub (oa 0 (by omega)) (fT 1) (fN 1) ta
    (inF ga.lo) (inF ga.up) (fT 0) (m := m) (by omega)
  obtain ⟨i, ri, gi, -, li, -⟩ := ggR_opt_inter sp mono sub (oa 1 (by omega)) (cg 2) ta gx
    (mono (inF ga.lo)) (mono (inF ga.up)) lx₁ ux₁ (m := m) (by omega)
  refine ⟨x, i, rx, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using ri, lower_bound_run gi.shape, ?_⟩
  rw [g_empty1T sp gi.lo (by omega), bp_true.mpr fun w h => ((lx w).mp ((li w).mp h).2) (ta.inv w ((li w).mp h).1)]
  rfl

theorem group_opt_union_neg_law (a : Term) (ca : Canonical a) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ x u, Elixir.Module.Types.Descr.«opt_negation/1» (D m) a = .ok x ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) a x = .ok u ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) u = .ok (upper u) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (.atom "term") (upper u) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Kl, Fn, Ty, F, pk, gg, sp, mono, fT, fN, inF, sub, cg, oa, lift⟩ :=
    group_opt_nest_setupGN cn rn n [a]
  refine ⟨K₀ + K + Kl + 2, fun m hm h => ?_⟩
  have ga := gg a (by simp) ca m (by omega) h
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨x, rx, gx, ⟨lx₁, ux₁⟩, -, ux⟩ := ggR_opt_neg sp mono sub (oa 0 (by omega)) (fT 1) (fN 1) ta
    (inF ga.lo) (inF ga.up) (fT 0) (m := m) (by omega)
  obtain ⟨u, ru, gu, -, -, uu⟩ := ggR_opt_union sp mono sub (oa 1 (by omega)).toU (cg 2) (fT 2) ta gx
    (mono (inF ga.lo)) (mono (inF ga.up)) lx₁ ux₁ (m := m) (by omega)
  refine ⟨x, u, rx, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru, upper_bound_run gu.ubGN, ?_⟩
  obtain ⟨gU, lU, uU⟩ := ggT_upperGN sp gu
  have all : TSub Nd Ty (.atom "term") (upper u) := fun w _ => by
    refine (uu w).mpr ?_
    by_cases hw : TDen Nd Ty (upper a) w
    · exact Or.inl hw
    · exact Or.inr ((ux w).mpr fun hl => hw (ta.inv w hl))
  exact ggT_sub_true sp (ggT_term sp) gU (by omega) (by rw [lU]; exact all) (by rw [uU]; exact all)

theorem group_opt_de_morgan_union_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ u x nl nr y, Elixir.Module.Types.Descr.«opt_union/2» (D m) l r = .ok u ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) u = .ok x ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) l = .ok nl ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) r = .ok nr ∧
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) nl nr = .ok y ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) x y = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Kl, Fn, Ty, F, pk, gg, sp, mono, fT, fN, inF, sub, cg, oa, lift⟩ :=
    group_opt_nest_setupGN cn rn n [l, r]
  refine ⟨K₀ + K + Kl + 2, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨tb, -, -⟩ := gg_liftGO lift gb
  have o0 := oa 0 (by omega)
  have o1 := oa 1 (by omega)
  obtain ⟨u, ru, gu, ⟨lu₁, uu₁⟩, lu, uu⟩ := ggR_opt_union sp mono sub o0.toU (cg 1) (fT 1) ta tb
    (inF ga.lo) (inF ga.up) (inF gb.lo) (inF gb.up) (m := m) (by omega)
  obtain ⟨x, rx, gx, -, lx, ux⟩ := ggR_opt_neg sp mono sub o1 (fT 2) (fN 2) gu lu₁ uu₁ (fT 1) (m := m) (by omega)
  obtain ⟨nl, rl, gl, ⟨ll₁, ul₁⟩, ll, ul⟩ := ggR_opt_neg sp mono sub o0 (fT 1) (fN 1) ta
    (inF ga.lo) (inF ga.up) (fT 0) (m := m) (by omega)
  obtain ⟨nr, rr, gr, ⟨lr₁, ur₁⟩, lr, ur⟩ := ggR_opt_neg sp mono sub o0 (fT 1) (fN 1) tb
    (inF gb.lo) (inF gb.up) (fT 0) (m := m) (by omega)
  obtain ⟨y, ry, gy, -, ly, uy⟩ := ggR_opt_inter sp mono sub o1 (cg 2) gl gr ll₁ ul₁ lr₁ ur₁ (m := m) (by omega)
  refine ⟨u, x, nl, nr, y, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru, rx, rl, rr,
    by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using ry,
    ggT_eq_true sp gx gy (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [lx, uu, ly, ll, lr]; exact not_or
  · rw [ux, lu, uy, ul, ur]; exact not_or

theorem group_opt_de_morgan_inter_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ i x nl nr y, Elixir.Module.Types.Descr.«opt_intersection/2» (D m) l r = .ok i ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) i = .ok x ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) l = .ok nl ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) r = .ok nr ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) nl nr = .ok y ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) x y = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Kl, Fn, Ty, F, pk, gg, sp, mono, fT, fN, inF, sub, cg, oa, lift⟩ :=
    group_opt_nest_setupGN cn rn n [l, r]
  refine ⟨K₀ + K + Kl + 2, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨tb, -, -⟩ := gg_liftGO lift gb
  have o0 := oa 0 (by omega)
  have o1 := oa 1 (by omega)
  obtain ⟨i, ri, gi, ⟨li₁, ui₁⟩, li, ui⟩ := ggR_opt_inter sp mono sub o0 (cg 1) ta tb
    (inF ga.lo) (inF ga.up) (inF gb.lo) (inF gb.up) (m := m) (by omega)
  obtain ⟨x, rx, gx, -, lx, ux⟩ := ggR_opt_neg sp mono sub o1 (fT 2) (fN 2) gi li₁ ui₁ (fT 1) (m := m) (by omega)
  obtain ⟨nl, rl, gl, ⟨ll₁, ul₁⟩, ll, ul⟩ := ggR_opt_neg sp mono sub o0 (fT 1) (fN 1) ta
    (inF ga.lo) (inF ga.up) (fT 0) (m := m) (by omega)
  obtain ⟨nr, rr, gr, ⟨lr₁, ur₁⟩, lr, ur⟩ := ggR_opt_neg sp mono sub o0 (fT 1) (fN 1) tb
    (inF gb.lo) (inF gb.up) (fT 0) (m := m) (by omega)
  obtain ⟨y, ry, gy, -, ly, uy⟩ := ggR_opt_union sp mono sub o1.toU (cg 2) (fT 2) gl gr ll₁ ul₁ lr₁ ur₁
    (m := m) (by omega)
  refine ⟨i, x, nl, nr, y, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using ri, rx, rl, rr,
    by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ry,
    ggT_eq_true sp gx gy (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [lx, ui, ly, ll, lr]; exact Classical.not_and_iff_not_or_not
  · rw [ux, li, uy, ul, ur]; exact Classical.not_and_iff_not_or_not

end

end Elixir.STTDescrProofsTest.Nest
