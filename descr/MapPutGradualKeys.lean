module

public import Erlang.program
public import MapPutDomain

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- Forcing without the old values, `map_update_static_dnf/6` reads the domains of a split only through their
concatenation. -/
theorem dnf_domains (m : Nat) (bdd dnf rs os neg : Term) (rds ods : List Term) (v st : Term) :
    Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D m) bdd dnf
        (.tuple #[rs, os, neg, Term.list rds, Term.list ods]) (forceOp v) (.atom "false") st =
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D m) bdd dnf
        (.tuple #[rs, os, neg, Term.list (rds ++ ods), .nil]) (forceOp v) (.atom "false") st := by
  have appNil : Erlang.erlang.«++/2» (Term.list (rds ++ ods)) .nil = .ok (Term.list (rds ++ ods)) := by
    simp
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  simp [forceOp, Erlang.erlang.«==/2», Erlang.erlang.«not/1», Lynx.Term.isMember, appNil]

theorem foldl1_list_append (d : Dispatcher) (f : Term) : ∀ (xs ys : List Term) (acc : Term),
    Erlang.lists.«foldl_1/3» d f acc (Term.list (xs ++ ys)) =
      (Erlang.lists.«foldl_1/3» d f acc (Term.list xs) >>= fun r => Erlang.lists.«foldl_1/3» d f r (Term.list ys))
  | [], ys, acc => by simp [Erlang.lists.«foldl_1/3»]
  | x :: xs, ys, acc => by
    rw [List.cons_append]
    simp only [Term.list]
    rw [Erlang.lists.«foldl_1/3».eq_def, Erlang.lists.«foldl_1/3».eq_def]
    simp only
    cases d.pure f #[x, acc] with
    | error e => rfl
    | ok a => simpa using foldl1_list_append d f xs ys a

theorem foldl_fun (d : Dispatcher) (mo nm : String) (c : Array Term) (acc : Term) (xs : List Term) :
    Erlang.lists.«foldl/3» d (.function false mo nm 2 c) acc (Term.list xs) =
      Erlang.lists.«foldl_1/3» d (.function false mo nm 2 c) acc (Term.list xs) := by
  cases xs with
  | nil => simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Erlang.lists.«foldl_1/3»]
  | cons x xs =>
    simp only [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Term.list]
    conv => rhs; rw [Erlang.lists.«foldl_1/3».eq_def]
    simp

/-- Forcing without the old values, the step of `map_update_named_keys/8` does not read whether the key is
required. -/
theorem named_step_req (d : Dispatcher) (dnf v st build key acc : Term) :
    Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf (forceOp v) (.atom "true") st build
        (.atom "false") (.atom "true") key acc =
      Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf (forceOp v) (.atom "false") st build
        (.atom "false") (.atom "true") key acc := by
  unfold Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»
  split
  · unfold Elixir.Module.Types.Descr.«map_update_named_key/5»
    by_cases hb : build = .atom "false"
    · subst hb; simp [forceOp, Lynx.Term.isMember]
    by_cases ht : build = .atom "true"
    · subst ht
      simp only [forceOp, Lynx.Term.isMember, equalExact_eq_decide]
      cases Elixir.Module.Types.Descr.«map_dnf_pop_key/2» d dnf key <;> simp
    · split <;> simp_all [forceOp]
  · rfl

/-- Forcing without the old values, `map_update_named_keys/8` folds the step over the keys. -/
theorem named_keys_fold (m : Nat) (acc dnf v req st build : Term) (keys : List Term) :
    Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf (Term.list keys) (forceOp v) req st
        (.atom "false") build =
      Erlang.lists.«foldl_1/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
        #[dnf, forceOp v, req, st, build, .atom "false", .atom "true"]) acc (Term.list keys) := by
  simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», forceOp, Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
    Erlang.erlang.«not/1», Lynx.Except.orElse, foldl_fun]

theorem named_keys_req (m : Nat) (acc dnf v st build : Term) (keys : List Term) :
    Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf (Term.list keys) (forceOp v) (.atom "true")
        st (.atom "false") build =
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf (Term.list keys) (forceOp v)
        (.atom "false") st (.atom "false") build := by
  rw [named_keys_fold, named_keys_fold]
  refine foldl1_congr _ _ _ (fun x a => ?_) _ acc
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
    Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure, named_step_req]

/-- Forcing without the old values and without a negated set, `map_update_static_dnf/6` puts optional keys as
required ones. -/
theorem dnf_optional (m : Nat) (bdd dnf : Term) (rs os ds : List Term) (v st : Term) :
    Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 1)) bdd dnf
        (.tuple #[Term.list rs, Term.list os, .atom "nil", Term.list ds, .nil]) (forceOp v) (.atom "false") st =
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 1)) bdd dnf
        (.tuple #[Term.list (rs ++ os), .nil, .atom "nil", Term.list ds, .nil]) (forceOp v) (.atom "false") st := by
  have app1 : Erlang.erlang.«++/2» (Term.list []) (Term.list os) = .ok (Term.list os) := by
    simpa using append_list [] os
  have app2 : Erlang.erlang.«++/2» (Term.list []) .nil = .ok .nil := by simpa using append_list [] []
  have app3 : Erlang.erlang.«++/2» (Term.list ds) .nil = .ok (Term.list ds) := by simp
  have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have nilL : Term.list ([] : List Term) = .nil := rfl
  have nkNil : ∀ acc req build, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf .nil
      (forceOp v) req st (.atom "false") build = .ok acc := fun acc req build => by
    rw [← nilL, named_keys_fold]; simp [Erlang.lists.«foldl_1/3»]
  have req : ∀ acc, Erlang.lists.«foldl_1/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr"
      "-map_update_named_keys/8-fun-0-" 2 #[dnf, forceOp v, .atom "true", st, .atom "true", .atom "false", .atom "true"])
      acc (Term.list os) = Erlang.lists.«foldl_1/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr"
      "-map_update_named_keys/8-fun-0-" 2 #[dnf, forceOp v, .atom "false", st, .atom "true", .atom "false",
        .atom "true"]) acc (Term.list os) := fun acc => by
    rw [← named_keys_fold, ← named_keys_fold, named_keys_req]
  have nkNil' : ∀ acc req build, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf .nil
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) req st (.atom "false") build =
      .ok acc := nkNil
  have fold' : ∀ acc req build (keys : List Term), Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc
      dnf (Term.list keys) (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) req st
      (.atom "false") build =
      Erlang.lists.«foldl_1/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
        #[dnf, forceOp v, req, st, build, .atom "false", .atom "true"]) acc (Term.list keys) :=
    fun acc req build keys => named_keys_fold m acc dnf v req st build keys
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  simp [forceOp, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Term.isMember,
    Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2», Term.properList?, e0,
    nkNil', fold', foldl1_list_append, app1, app2, app3]
  cases ds with
  | nil => simp [Term.list, req]
  | cons d ds =>
    have ne : Term.compare ((Term.list (d :: ds)).fuel .nil) (Term.list (d :: ds)) .nil ≠ .eq := by
      rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
    simp [ne, req]
  done


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term

/-- Sets of atoms, as `atoms?/1` accepts them. -/
def ASet (S : List (Term × Term)) : Prop := ∀ e ∈ mapEntries S, (∃ s, e.1 = .atom s) ∧ e.2 = .nil

theorem atom_keys_aset : ∀ (es : List (Term × Term)),
    «atom_keys?/1» (Term.list (es.map fun e => .tuple #[e.1, e.2])) = .ok Term.true →
      ∀ e ∈ es, (∃ s, e.1 = .atom s) ∧ e.2 = .nil
  | [], _ => by simp
  | ⟨k, w⟩ :: rest, h => by
    by_cases hw : w = .nil
    · subst hw
      simp only [List.map_cons, Term.list, «atom_keys?/1», Term.true, Lynx.Except.andAlso_eq_true] at h
      intro e me
      rcases List.mem_cons.mp me with rfl | me
      · cases k <;> simp [Erlang.erlang.«is_atom/1»] at h
        exact ⟨⟨_, rfl⟩, rfl⟩
      · exact atom_keys_aset rest (by simpa [Term.true] using h.2) e me
    · exfalso
      rw [«atom_keys?/1».eq_def] at h
      simp only [List.map_cons, Term.list] at h
      split at h <;> simp_all [Term.true]

theorem negatable_fields_set {depth : Term} : ∀ (es : List (Term × Term)),
    «negatable_fields?/2» (Term.list (es.map fun e => .tuple #[e.1, e.2])) depth = .ok Term.true →
    ∀ tag S, (.atom "atom", .tuple #[.atom tag, .map S]) ∈ es → (tag = "union" ∨ tag = "negation") → ASet S
  | [], _ => by simp
  | ⟨k, w⟩ :: rest, h => by
    simp only [List.map_cons, Term.list, «negatable_fields?/2», Term.true, Lynx.Except.andAlso_eq_true] at h
    intro tag S mS htag
    rcases List.mem_cons.mp mS with e | mS
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have h1 := h.1
      unfold «negatable_field?/2» «nested_field?/2» at h1
      rcases htag with rfl | rfl
      · simp at h1
        simp only [Term.list, «valid_fields?/1», «atoms?/1», Erlang.maps.«to_list/1»,
          Lynx.Except.andAlso_eq_true, Lynx.Except.ok_bind] at h1
        exact fun e me => atom_keys_aset _ (by simpa [Term.list, Term.true] using h1.1.1) e me
      · simp at h1
        simp only [Term.list, «valid_fields?/1», «atoms?/1», Erlang.maps.«to_list/1»,
          Lynx.Except.andAlso_eq_true, Lynx.Except.ok_bind] at h1
        exact fun e me => atom_keys_aset _ (by simpa [Term.list, Term.true] using h1.1) e me
    · exact negatable_fields_set rest h.2 tag S mS htag

/-- The atom sets of static types of the laws are sets of atoms. -/
theorem static_atom_set {Y : List (Term × Term)} {d t : Term}
    (h : «arrows_static?/2» (.map Y) (.tuple #[d, t]) = .ok (.atom "true")) :
    ∀ tag S, mapLookup Y (.atom "atom") = some (.tuple #[.atom tag, .map S]) → (tag = "union" ∨ tag = "negation") →
      ASet S := by
  intro tag S hS htag
  simp only [«arrows_static?/2», «opt_negatable?/2», «negatable?/2», Erlang.maps.«to_list/1»,
    Lynx.Except.andAlso_eq_true, Lynx.Except.ok_bind] at h
  have fields := negatable_fields_set (depth := .tuple #[d, t]) (mapEntries Y)
    (by simpa [Term.true] using h.1.1)
  obtain ⟨p, mp, qp, ep⟩ := lookup_found _ _ _ (by rw [mapLookup_mapEntries]; exact hS)
  rw [atom_compareExact_eq] at qp
  obtain ⟨p₁, p₂⟩ := p
  simp only at qp ep
  subst qp ep
  exact fields tag S mp htag

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem aset_elements {S : List (Term × Term)} (h : ASet S) : Lynx.Sets.elements? (.map S) = some S := by
  rw [Erlang.sets.elements_iff]
  intro key value found
  obtain ⟨e, me, -, rfl⟩ := entry_of_lookup_entries found
  exact (h e me).2

theorem aset_atom {S : List (Term × Term)} (h : ASet S) {q : Term} (hq : (mapLookup S q).isSome) :
    ∃ s, q = .atom s := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨e, me, qe, -⟩ := entry_of_lookup_entries hx
  obtain ⟨s, es⟩ := (h e me).1
  rw [es, compareExact_eq_atom] at qe
  exact ⟨s, qe⟩

/-- Sets of atoms list their atoms. -/
theorem aset_list {S : List (Term × Term)} (h : ASet S) (d : Dispatcher) :
    ∃ A : List String, Erlang.sets.«to_list/1» d (.map S) = .ok (Term.list (A.map Term.atom)) ∧
      ∀ s, s ∈ A ↔ (mapLookup S (.atom s)).isSome := by
  obtain ⟨A, hA⟩ : ∃ A : List String, (mapEntries S).map Prod.fst = A.map Term.atom := by
    have : ∀ es : List (Term × Term), (∀ e ∈ es, ∃ s, e.1 = .atom s) → ∃ A : List String, es.map Prod.fst = A.map Term.atom := by
      intro es
      induction es with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons e es ih =>
        intro he
        obtain ⟨s, hs⟩ := he e List.mem_cons_self
        obtain ⟨B, hB⟩ := ih fun x mx => he x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, by simp [hs, hB]⟩
    exact this _ fun e me => (h e me).1
  refine ⟨A, by simp [Erlang.sets.«to_list/1», Erlang.maps.«keys/1», hA], fun s => ?_⟩
  constructor
  · intro ms
    have : Term.atom s ∈ (mapEntries S).map Prod.fst := by rw [hA]; exact List.mem_map_of_mem ms
    obtain ⟨e, me, he⟩ := List.mem_map.mp this
    rw [← he, mapLookup_of_mem_mapEntries me]; rfl
  · intro hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨e, me, ec, -⟩ := entry_of_lookup_entries hx
    have : e.1 ∈ (mapEntries S).map Prod.fst := List.mem_map_of_mem me
    rw [hA] at this
    obtain ⟨s', ms', es'⟩ := List.mem_map.mp this
    rw [← es', compareExact_eq_atom] at ec
    injection ec with ec; subst ec; exact ms'

/-- Set operations on sets of atoms give sets of atoms. -/
theorem aset_of_elements {R : List (Term × Term)} (hR : Lynx.Sets.elements? (.map R) = some R)
    (ha : ∀ q, (mapLookup R q).isSome → ∃ s, q = .atom s) : ASet R := by
  intro e me
  have := (Erlang.sets.elements_iff R).mp hR e.1 e.2 (mapLookup_of_mem_mapEntries me)
  exact ⟨ha e.1 (by rw [mapLookup_of_mem_mapEntries me]; rfl), this⟩

theorem aset_union {S T : List (Term × Term)} (hS : ASet S) (hT : ASet T) :
    ∃ R, Erlang.sets.«union/2» (.map S) (.map T) = .ok (.map R) ∧ ASet R ∧
      ∀ q, (mapLookup R q).isSome = ((mapLookup S q).isSome || (mapLookup T q).isSome) := by
  obtain ⟨R, run, eR, mR⟩ := Erlang.sets.union_member _ _ S T (aset_elements hS) (aset_elements hT)
  refine ⟨R, run, aset_of_elements eR fun q hq => ?_, mR⟩
  rw [mR] at hq
  rcases Bool.or_eq_true_iff.mp hq with h | h
  · exact aset_atom hS h
  · exact aset_atom hT h

theorem aset_inter {S T : List (Term × Term)} (hS : ASet S) (hT : ASet T) :
    ∃ R, Erlang.sets.«intersection/2» (.map S) (.map T) = .ok (.map R) ∧ ASet R ∧
      ∀ q, (mapLookup R q).isSome = ((mapLookup S q).isSome && (mapLookup T q).isSome) := by
  obtain ⟨R, run, eR, mR⟩ := Erlang.sets.intersection_member _ _ S T (aset_elements hS) (aset_elements hT)
  refine ⟨R, run, aset_of_elements eR fun q hq => ?_, mR⟩
  rw [mR] at hq
  exact aset_atom hS (Bool.and_eq_true_iff.mp hq).1

theorem aset_sub {S T : List (Term × Term)} (hS : ASet S) (hT : ASet T) :
    ∃ R, Erlang.sets.«subtract/2» (.map S) (.map T) = .ok (.map R) ∧ ASet R ∧
      ∀ q, (mapLookup R q).isSome = ((mapLookup S q).isSome && !(mapLookup T q).isSome) := by
  obtain ⟨R, run, eR, mR⟩ := Erlang.sets.subtract_member _ _ S T (aset_elements hS) (aset_elements hT)
  refine ⟨R, run, aset_of_elements eR fun q hq => ?_, mR⟩
  rw [mR] at hq
  exact aset_atom hS (Bool.and_eq_true_iff.mp hq).1

theorem aset_hNa {S : List (Term × Term)} (h : ASet S) : ∀ e ∈ mapEntries S, ∃ s, e.1 = .atom s :=
  fun e me => (h e me).1

/-- The puts at any of a list of splits of static keys. -/
def PutAny (Ss : List (List Term × Term × List Term)) {V : Type} (den : Term → V → Prop) (M : MW V → Prop) (v : Term)
    (w : MW V) : Prop :=
  ∃ sp ∈ Ss, PutSem den M sp.1 sp.2.1 sp.2.2 v w

theorem putAny_single {sp : List Term × Term × List Term} {V : Type} (den : Term → V → Prop) (M : MW V → Prop)
    (v : Term) (w : MW V) : PutAny [sp] den M v w ↔ PutSem den M sp.1 sp.2.1 sp.2.2 v w := by
  simp [PutAny]

/-- List differences of atoms keep the atoms the second list misses. -/
theorem diff_atoms (a b : List Term) (ha : ∀ x ∈ a, ∃ s, x = .atom s) :
    ∃ c, Erlang.erlang.«--/2» (Term.list a) (Term.list b) = .ok (Term.list c) ∧ (∀ x ∈ c, x ∈ a) ∧
      ∀ x ∈ a, x ∉ b → x ∈ c := by
  refine ⟨List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc) a b,
    by simp [Erlang.erlang.«--/2»], ?_⟩
  induction b generalizing a with
  | nil => exact ⟨fun x h => h, fun x h _ => h⟩
  | cons y b ih =>
    simp only [List.foldl_cons]
    obtain ⟨h₁, h₂⟩ := ih (List.eraseP _ a) (fun x mx => ha x (List.mem_of_mem_eraseP mx))
    refine ⟨fun x mx => List.mem_of_mem_eraseP (h₁ x mx), fun x mx nb => h₂ x ?_ fun m => nb (List.mem_cons_of_mem _ m)⟩
    obtain ⟨s, rfl⟩ := ha x mx
    refine (List.mem_eraseP_of_neg ?_).mpr mx
    simp only [decide_eq_true_eq, atom_compareExact_eq]
    rintro rfl
    exact nb List.mem_cons_self



end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem put_static_value_g {m : Nat} {X : List (Term × Term)} {key v s : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v = (do
      let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false")
      putRes r) := by
  unfold Elixir.Module.Types.Descr.«map_put/3» Elixir.Module.Types.Descr.«map_put_shared/3»
  rcases sv with rfl | ⟨Z, rfl, sZ⟩
  · simp [hk, putRes]
    rfl
  · simp [hk, getMapKeys_single, sZ, putRes]
    rfl

theorem put_gradual_value_g {m : Nat} {X : List (Term × Term)} {key s : Term} {Zv : List (Term × Term)} {Dv : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s)
    (hZ : mapLookup Zv (.atom "dynamic") = some Dv)
    (hmo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true")) :
    Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) = (do
      let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map (dynG X)) s (forceOp Dv) (.atom "false")
      putRes r) := by
  have hmo' : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (X.filter fun entry =>
      !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic") entry.fst = .eq))) =
      .ok (.atom "true") := hmo
  unfold Elixir.Module.Types.Descr.«map_put/3» Elixir.Module.Types.Descr.«map_put_shared/3»
  rw [Elixir.Module.Types.Descr.«map_gradual/1».eq_def]
  cases hX : mapLookup X (.atom "dynamic") <;>
    simp [hk, getMapKeys_single, hZ, hX, dynG, putRes, Erlang.maps.«remove/2», hmo'] <;> rfl


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem foldl1_relP (P : Term → Term → Prop) (d : Dispatcher) (f₁ f₂ : Term)
    (hs : ∀ x a b a' b', P a b → d.pure f₁ #[x, a] = .ok a' → d.pure f₂ #[x, b] = .ok b' → P a' b') :
    ∀ (l a b : Term) {r₁ r₂ : Term}, P a b → Erlang.lists.«foldl_1/3» d f₁ a l = .ok r₁ →
      Erlang.lists.«foldl_1/3» d f₂ b l = .ok r₂ → P r₁ r₂
  | .cons x l, a, b, r₁, r₂, hab, h₁, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁ h₂
    simp only at h₁ h₂
    cases e₁ : d.pure f₁ #[x, a] with
    | error e => rw [e₁] at h₁; cases h₁
    | ok a' =>
      cases e₂ : d.pure f₂ #[x, b] with
      | error e => rw [e₂] at h₂; cases h₂
      | ok b' =>
        rw [e₁] at h₁; rw [e₂] at h₂
        exact foldl1_relP P d f₁ f₂ hs l a' b' (hs x a b a' b' hab e₁ e₂) (by simpa using h₁) (by simpa using h₂)
  | .nil, a, b, r₁, r₂, hab, h₁, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁ h₂
    simp only [pure, Except.pure, Except.ok.injEq] at h₁ h₂
    subst h₁ h₂; exact hab
  | .atom _, _, _, _, _, _, h₁, _ | .integer _, _, _, _, _, _, h₁, _ | .float _, _, _, _, _, _, h₁, _
  | .tuple _, _, _, _, _, _, h₁, _ | .map _, _, _, _, _, _, h₁, _ | .bitstring _ _ _, _, _, _, _, _, h₁, _
  | .function _ _ _ _ _, _, _, _, _, _, h₁, _ | .pid _, _, _, _, _, _, h₁, _ | .reference _, _, _, _, _, _, h₁, _ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁; simp at h₁

theorem foldl_relP (P : Term → Term → Prop) (d : Dispatcher) {mo nm : String} {c₁ c₂ : Array Term}
    (hs : ∀ x a b a' b', P a b → d.pure (.function false mo nm 2 c₁) #[x, a] = .ok a' →
      d.pure (.function false mo nm 2 c₂) #[x, b] = .ok b' → P a' b')
    (l a b : Term) {r₁ r₂ : Term} (hab : P a b)
    (h₁ : Erlang.lists.«foldl/3» d (.function false mo nm 2 c₁) a l = .ok r₁)
    (h₂ : Erlang.lists.«foldl/3» d (.function false mo nm 2 c₂) b l = .ok r₂) : P r₁ r₂ := by
  have conv : ∀ c acc r, Erlang.lists.«foldl/3» d (.function false mo nm 2 c) acc l = .ok r →
      Erlang.lists.«foldl_1/3» d (.function false mo nm 2 c) acc l = .ok r := by
    intro c acc r h
    simp only [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»] at h
    rw [Erlang.lists.«foldl_1/3».eq_def]
    cases l <;> simp_all
  exact foldl1_relP P d _ _ hs l a b hab (conv _ _ _ h₁) (conv _ _ _ h₂)

/-- `map_update_named_keys/8` over appended keys updates the first keys and then the others. -/
theorem named_keys_append (m : Nat) (acc dnf op req st rt bo : Term) (A B : List Term) :
    Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf (Term.list (A ++ B)) op req st rt bo =
      (Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf (Term.list A) op req st rt bo >>=
        fun r => Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) r dnf (Term.list B) op req st rt bo) := by
  simp only [Elixir.Module.Types.Descr.«map_update_named_keys/8»]
  cases h₁ : Erlang.erlang.«element/2» (.integer 2) op with
  | error e => simp
  | ok o =>
    cases h₂ : Erlang.erlang.«==/2» o (.atom "force") with
    | error e => simp [h₂]
    | ok fo =>
      cases h₃ : Lynx.Except.orElse (Except.ok rt) (Erlang.erlang.«not/1» fo) true with
      | error e => simp [h₂, h₃]
      | ok ov =>
        simp only [h₂, h₃, Lynx.Except.ok_bind, pure, Except.pure, foldl_fun]
        rw [foldl1_list_append]

/-- Accumulators of `map_update_get_domains/5`: the fold from a fresh accumulator, and from one with flags and lists,
over the same keys; their accumulated values may differ. -/
def GShift (f : Term) (v mi : List Term) (x y : Term) : Prop :=
  ∃ g V Mi a b, y = .tuple #[g, Term.list V, Term.list Mi, b] ∧
    ((g = .atom "true" ∧ x = .tuple #[.atom "true", Term.list (V ++ v), Term.list (Mi ++ mi), a]) ∨
     (g = .atom "false" ∧ x = .tuple #[f, Term.list (V ++ v), Term.list (Mi ++ mi), a])) ∧ (V ≠ [] → g = .atom "true")

theorem gd_step_shift (d : Dispatcher) (dnf rt cb₁ cb₂ key : Term) (hcb : d.pure cb₁ #[] = d.pure cb₂ #[])
    {f : Term} {v mi : List Term} {x y x' y' : Term} (hxy : GShift f v mi x y)
    (h₁ : Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₁ key x = .ok x')
    (h₂ : Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₂ key y = .ok y') :
    GShift f v mi x' y' := by
  obtain ⟨g, V, Mi, a, b, rfl, hx, hV⟩ := hxy
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5»] at h₁ h₂
    simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, pure, Except.pure,
      Lynx.Except.tryWith] at h₁ h₂
    generalize hc₁ : d.pure cb₁ #[] = c at h₁
    generalize hc₂ : d.pure cb₂ #[] = c₂ at h₂
    obtain rfl : c = c₂ := hc₁ ▸ hc₂ ▸ hcb
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
    all_goals (repeat' split at h₁) <;> (try (cases h₁; done))
    all_goals (repeat' split at h₂) <;> (try (simp at h₂; done))
    all_goals (try (simp only [Except.ok.injEq] at h₁ h₂; subst h₁ h₂))
  all_goals first
    | exact ⟨.atom "true", .atom "atom" :: V, Mi, _, _, rfl, Or.inl ⟨rfl, rfl⟩,
        fun _ => rfl⟩
    | exact ⟨.atom "true", key :: V, Mi, _, _, rfl, Or.inl ⟨rfl, rfl⟩, fun _ => rfl⟩
    | exact ⟨.atom "true", V, .atom "atom" :: Mi, _, _, rfl, Or.inl ⟨rfl, rfl⟩,
        fun _ => rfl⟩
    | exact ⟨.atom "false", V, .atom "atom" :: Mi, _, _, rfl, Or.inr ⟨rfl, rfl⟩, hV⟩
    | exact ⟨.atom "true", V, key :: Mi, _, _, rfl, Or.inl ⟨rfl, rfl⟩, hV⟩
    | exact ⟨.atom "false", V, key :: Mi, _, _, rfl, Or.inr ⟨rfl, rfl⟩, hV⟩
    | trace_state

theorem gd_fold_shift (m : Nat) (dnf rt cb₁ cb₂ : Term) (hcb : (D m).pure cb₁ #[] = (D m).pure cb₂ #[])
    {f : Term} {v mi : List Term} (l : Term) {x y x' y' : Term} (hxy : GShift f v mi x y)
    (h₁ : Erlang.lists.«foldl/3» (D (m + 1))
      (.function false "Elixir.Module.Types.Descr" "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₁]) x l = .ok x')
    (h₂ : Erlang.lists.«foldl/3» (D (m + 1))
      (.function false "Elixir.Module.Types.Descr" "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₂]) y l = .ok y') :
    GShift f v mi x' y' := by
  refine foldl_relP (GShift f v mi) _ (fun k a b a' b' hab e₁ e₂ => ?_) l x y hxy h₁ h₂
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure] at e₁ e₂
  exact gd_step_shift _ _ _ _ _ _ hcb hab e₁ e₂

/-- Fresh accumulators of `map_update_get_domains/5`, related to themselves. -/
theorem gshift_fresh (a b : Term) :
    GShift (.atom "false") [] [] (.tuple #[.atom "false", .nil, .nil, a]) (.tuple #[.atom "false", .nil, .nil, b]) :=
  ⟨_, [], [], a, b, rfl, Or.inr ⟨rfl, rfl⟩, fun h => absurd rfl h⟩

/-- A fold from a fresh accumulator and one from flags and lists. -/
theorem gshift_start (f : Term) (v mi : List Term) (a b : Term) :
    GShift f v mi (.tuple #[f, Term.list v, Term.list mi, a]) (.tuple #[.atom "false", .nil, .nil, b]) :=
  ⟨_, [], [], a, b, rfl, Or.inr ⟨rfl, rfl⟩, fun h => absurd rfl h⟩

/-- `map_update_get_domains/5` gives a boolean flag, set when some domain is valid, and lists of domains. -/
theorem gd_bool (m : Nat) (dnf ks acc rt cb : Term) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf ks acc rt cb = .ok r) :
    ∃ g V Mi a, r = .tuple #[g, Term.list V, Term.list Mi, a] ∧ (g = .atom "true" ∨ g = .atom "false") ∧
      (V ≠ [] → g = .atom "true") := by
  simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind] at h
  obtain ⟨g, V, Mi, a, b, rfl, hx, hV⟩ := gd_fold_shift m dnf rt cb cb rfl ks (gshift_fresh acc acc) h h
  refine ⟨g, V, Mi, b, rfl, ?_, hV⟩
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gd_step_congr (d : Dispatcher) (dnf rt cb₁ cb₂ key x : Term) (hcb : d.pure cb₁ #[] = d.pure cb₂ #[]) :
    Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₁ key x =
      Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₂ key x := by
  simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5»]
  generalize hc₁ : d.pure cb₁ #[] = c₁
  generalize hc₂ : d.pure cb₂ #[] = c₂
  rw [hc₁, hc₂] at hcb
  subst hcb
  rfl

/-- `map_update_get_domains/5` over appended domains: the second domains fold on from the first. -/
theorem gd_append_rel (m : Nat) (dnf acc rt cb₁ cb₂ : Term) (hcb : (D m).pure cb₁ #[] = (D m).pure cb₂ #[])
    (A B : List Term) {g a R Y : Term} {V Mi : List Term}
    (hR : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list (A ++ B)) acc rt cb₂ = .ok R)
    (hA : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list A) acc rt cb₁ =
      .ok (.tuple #[g, Term.list V, Term.list Mi, a]))
    (hB : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list B) a rt cb₁ = .ok Y) :
    GShift g V Mi R Y := by
  simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind,
    foldl_fun] at hR hA hB
  rw [foldl1_list_append] at hR
  have congr : ∀ (l : Term) (x : Term), Erlang.lists.«foldl_1/3» (D (m + 1))
      (.function false "Elixir.Module.Types.Descr" "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₂]) x l =
      Erlang.lists.«foldl_1/3» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₁]) x l :=
    foldl1_congr _ _ _ fun k x => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure]
      exact (gd_step_congr _ _ _ _ _ _ _ hcb).symm
  rw [congr, hA, Lynx.Except.ok_bind] at hR
  rw [← foldl_fun] at hR hB
  exact gd_fold_shift m dnf rt cb₂ cb₁ hcb.symm (Term.list B) (gshift_start g V Mi a a) hR hB

theorem minus_nil (l : List Term) : Erlang.erlang.«--/2» .nil (Term.list l) = .ok .nil := by
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have pn : Term.properList? .nil = some [] := Term.properList?_list []
  simp [Erlang.erlang.«--/2», Term.properList?_list, pn, e00]

theorem minus_nil0 : Erlang.erlang.«--/2» .nil .nil = .ok .nil := minus_nil []

theorem app_nil_l (l : List Term) : Erlang.erlang.«++/2» .nil (Term.list l) = .ok (Term.list l) := append_list [] l

theorem app_nil0 : Erlang.erlang.«++/2» .nil .nil = .ok .nil := append_list [] []

theorem app_nil_r (l : List Term) : Erlang.erlang.«++/2» (Term.list l) .nil = .ok (Term.list l) := by
  simp

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- A step of `map_update_named_keys/8` gives the maps of the key prepended to the accumulated ones. -/
theorem named_step_maps (d : Dispatcher) (dnf op req st bld ov fo key : Term) {v bd e f r : Term}
    (h : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req st bld ov fo key
      (.tuple #[v, bd, e, f]) = .ok r) :
    ∃ bds old B, Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov = .ok (.tuple #[bds, old]) ∧
      Erlang.erlang.«++/2» bds bd = .ok B ∧ ∃ a e' f', r = .tuple #[a, B, e', f'] := by
  simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»] at h
  cases hk : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov with
  | error e => simp [hk] at h
  | ok t =>
    simp only [hk, Lynx.Except.ok_bind] at h
    split at h
    · rename_i bds old
      cases hb : Erlang.erlang.«++/2» bds bd with
      | error e => simp [hb] at h
      | ok B =>
        refine ⟨bds, old, B, rfl, hb, ?_⟩
        simp only [hb, Lynx.Except.ok_bind] at h
        simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, pure, Except.pure,
          Lynx.Except.tryWith] at h
        repeat' split at h
        all_goals first
          | (simp at h; done)
          | (simp only [Except.ok.injEq] at h; subst h; exact ⟨_, _, _, rfl⟩)
    · simp at h

theorem orElse_boolT {g g' : Term} (hg : g = .atom "true" ∨ g = .atom "false")
    (hg' : g' = .atom "true" ∨ g' = .atom "false") :
    ∃ F, Lynx.Except.orElse (.ok g) (.ok g') true = .ok F ∧ (F = .atom "true" ∨ F = .atom "false") := by
  rcases hg with rfl | rfl
  · exact ⟨_, rfl, Or.inl rfl⟩
  · exact ⟨g', by simp [Lynx.Except.orElse], hg'⟩

@[simp] theorem orElse_true_l (x : Except Exception Term) : Lynx.Except.orElse (.ok (.atom "true")) x true = .ok (.atom "true") := rfl

@[simp] theorem orElse_false_l (x : Except Exception Term) : Lynx.Except.orElse (.ok (.atom "false")) x true = x := by
  simp [Lynx.Except.orElse]

end Elixir.STTDescrProofsTest.Nest
