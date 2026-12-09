module

public import Erlang.program
public import RecHash

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Node hashes stay bounded through the operations on types: the kind-level operations, and the cycle of `unfold/1`,
`expand_node/1`, `rec_eval/3` and the bare operations, by induction on the depth of the dispatcher and fixed-point
induction at each depth. -/

/-- Computations that return numbers. -/
theorem RetD.scalar {N : Nat} {Lf : Term → Prop} {e : Except Exception Term}
    (h : ∀ v, e = .ok v → (∃ i, v = .integer i) ∨ (∃ f, v = .float f)) : RetD N Lf e := by
  rw [retD_iff]; intro v e'
  rcases h v e' with ⟨i, rfl⟩ | ⟨f, rfl⟩
  · exact .integer i
  · exact .float f

theorem elim_float {e : Exception} {v : Term} : ∀ (o : Option FiniteFloat),
    o.elim (throw e : Except Exception Term) (fun value => Except.ok (Term.float value)) = Except.ok v →
      ∃ f, v = .float f
  | none, h => by cases h
  | some f, h => by cases h; exact ⟨f, rfl⟩

theorem RetD.minus {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«-/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«-/2» at h
  split at h
  · cases h; exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (elim_float _ h)
  · exact Or.inr (elim_float _ h)
  · exact Or.inr (elim_float _ h)
  · cases h

theorem hashD_tuple2 {N : Nat} {Lf : Term → Prop} {a b : Term} : HashD N Lf (.tuple #[a, b]) ↔ HashD N Lf a ∧ HashD N Lf b := by
  rw [show (#[a, b] : Array Term) = ⟨[a, b]⟩ from rfl, hashD_tuple]
  constructor
  · rintro ⟨all, -, -⟩; exact ⟨all _ (by simp), all _ (by simp)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun x mx => ?_, fun h' a' b' c' d' e => by simp at e, fun k x y e => by simp at e⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
    rcases mx with rfl | rfl <;> assumption

theorem RetD.plus {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«+/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«+/2» at h
  split at h
  · cases h; exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (elim_float _ h)
  · exact Or.inr (elim_float _ h)
  · exact Or.inr (elim_float _ h)
  · cases h

theorem RetD.bsl {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«bsl/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«bsl/2» at h
  split at h <;> first | (cases h; done) | (cases h; exact Or.inl ⟨_, rfl⟩)

theorem RetD.min {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) : RetD N Lf (Erlang.erlang.«min/2» a b) := by
  rw [retD_iff]; intro v h
  unfold Erlang.erlang.«min/2» at h
  cases h; split <;> assumption

theorem length_int {v : Term} : ∀ t, Erlang.erlang.«length/1» t = .ok v → ∃ i, v = .integer i
  | .nil, h => by cases h; exact ⟨0, rfl⟩
  | .cons _ tail, h => by
    unfold Erlang.erlang.«length/1» at h
    cases ht : Erlang.erlang.«length/1» tail with
    | error x => rw [ht] at h; cases h
    | ok w =>
      rw [ht] at h
      cases w <;> first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function _ _ _ _ _, h | .pid _, h
  | .tuple _, h | .map _, h | .bitstring _ _ _, h => by unfold Erlang.erlang.«length/1» at h; cases h

theorem RetD.length {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.erlang.«length/1» a) :=
  RetD.scalar fun v h => Or.inl (length_int a h)

theorem RetD.is_list {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.erlang.«is_list/1» a) := by
  rw [retD_iff]; intro v h
  unfold Erlang.erlang.«is_list/1» at h
  split at h <;> (cases h; exact .atom _)

theorem RetD.map_size {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.erlang.«map_size/1» a) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«map_size/1» at h
  split at h <;> first | (cases h; done) | (cases h; exact Or.inl ⟨_, rfl⟩)

theorem RetD.phash2 {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.erlang.«phash2/1» a) :=
  RetD.scalar fun v h => by cases h; exact Or.inl ⟨_, rfl⟩

theorem RetD.band {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«band/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«band/2» at h
  split at h <;> first | (cases h; done) | (cases h; exact Or.inl ⟨_, rfl⟩)

theorem RetD.bor {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«bor/2» a b) := by
  refine RetD.scalar fun v h => ?_
  unfold Erlang.erlang.«bor/2» at h
  split at h <;> first | (cases h; done) | (cases h; exact Or.inl ⟨_, rfl⟩)

/-- Computations of pairs whose components keep node hashes. -/
@[irreducible] def RetP (N : Nat) (Lf : Term → Prop) (e : Except Exception (Term × Term)) : Prop := ∀ v, e = .ok v → HashD N Lf v.1 ∧ HashD N Lf v.2

theorem retP_iff {N : Nat} {Lf : Term → Prop} {e : Except Exception (Term × Term)} :
    RetP N Lf e ↔ ∀ v, e = .ok v → HashD N Lf v.1 ∧ HashD N Lf v.2 := by unfold RetP; rfl

theorem RetD.bindP {N : Nat} {Lf : Term → Prop} {e : Except Exception (Term × Term)} {f : Term × Term → Except Exception Term}
    (he : RetP N Lf e) (hf : ∀ x y, HashD N Lf x → HashD N Lf y → RetD N Lf (f (x, y))) : RetD N Lf (e >>= f) := by
  rw [retD_iff]; rw [retP_iff] at he
  intro v h
  cases e with
  | error x => cases h
  | ok x => exact retD_iff.mp (hf x.1 x.2 (he x rfl).1 (he x rfl).2) v h

theorem RetP.bind {N : Nat} {Lf : Term → Prop} {e : Except Exception Term} {f : Term → Except Exception (Term × Term)}
    (he : RetD N Lf e) (hf : ∀ x, HashD N Lf x → RetP N Lf (f x)) : RetP N Lf (e >>= f) := by
  rw [retP_iff]; rw [retD_iff] at he
  intro v h
  cases e with
  | error x => cases h
  | ok x => exact retP_iff.mp (hf x (he x rfl)) v h

theorem RetP.pure {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) : RetP N Lf (pure (a, b)) := by
  rw [retP_iff]; intro v h; cases h; exact ⟨ha, hb⟩

theorem RetP.error {N : Nat} {Lf : Term → Prop} {x : Exception} : RetP N Lf (.error x) := by
  rw [retP_iff]; intro v h; cases h


theorem RetD.mupdate {N : Nat} {Lf : Term → Prop} {k v m : Term} (hk : HashD N Lf k) (hv : HashD N Lf v) (hm : HashD N Lf m) :
    RetD N Lf (Erlang.maps.«update/3» k v m) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«update/3» at e
  split at e
  · split at e
    · rename_i hf; cases e; exact hashD_map.mpr (hashDE_mapPut_present hv _ hf (hashD_map.mp hm))
    · cases e
  · cases e

theorem optionMapM_mem {α β : Type} {f : α → Option β} :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by simp [List.mapM_nil, pure] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases fx : f x with
    | none => rw [fx] at h; cases h
    | some y =>
      rw [fx] at h
      cases fxs : xs.mapM f with
      | none => rw [fxs] at h; cases h
      | some ys' =>
        rw [fxs] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        intro z mz
        rcases List.mem_cons.mp mz with rfl | mz
        · exact ⟨x, List.mem_cons_self, fx⟩
        · obtain ⟨x', mx', e⟩ := optionMapM_mem xs ys' fxs z mz
          exact ⟨x', List.mem_cons_of_mem _ mx', e⟩

theorem hashD_getMapKeys {N : Nat} {Lf : Term → Prop} {ks : List Term} {m : Term} (hm : HashD N Lf m) :
    ∀ x ∈ Term.getMapKeys ks m, HashD N Lf x := by
  intro x mx
  unfold Term.getMapKeys at mx
  split at mx
  · rename_i es
    have he := hashD_map.mp hm
    cases hk : ks.mapM (fun key => (es.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).map Prod.snd) with
    | none => rw [hk] at mx; simp at mx
    | some l =>
      rw [hk] at mx
      simp only [Option.getD_some] at mx
      obtain ⟨k, -, hkx⟩ := optionMapM_mem ks l hk x mx
      exact hashD_lookup he hkx
  · simp at mx

/-- Entries whose keys and values keep node hashes, with keys of any size. -/
def HashDP (N : Nat) (Lf : Term → Prop) (es : List (Term × Term)) : Prop := ∀ e ∈ es, HashD N Lf e.1 ∧ HashD N Lf e.2

theorem HashDE.pairs {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} (h : HashDE N Lf es) : HashDP N Lf es :=
  fun e me => ⟨(h e me).1, (h e me).2.1⟩

theorem pairList_hashDE {N : Nat} {Lf : Term → Prop} : ∀ t : Term, HashD N Lf t → ∀ ps, Term.pairList? t = some ps → HashDP N Lf ps
  | .nil, _, ps, h => by simp [Term.pairList?] at h; subst h; intro e me; simp at me
  | .cons (.tuple ⟨[k, v]⟩) tail, ht, ps, h => by
    cases ht with
    | cons _ _ hh htl =>
      simp only [Term.pairList?] at h
      cases hp : Term.pairList? tail with
      | none => rw [hp] at h; cases h
      | some ps' =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        intro e me
        rcases List.mem_cons.mp me with rfl | me
        · exact hashD_tuple2.mp hh
        · exact pairList_hashDE tail htl ps' hp e me
  | .cons (.tuple ⟨[]⟩) _, _, _, h | .cons (.tuple ⟨[_]⟩) _, _, _, h
  | .cons (.tuple ⟨_ :: _ :: _ :: _⟩) _, _, _, h => by simp [Term.pairList?] at h
  | .cons (.integer _) _, _, _, h | .cons (.float _) _, _, _, h | .cons (.atom _) _, _, _, h
  | .cons (.reference _) _, _, _, h | .cons (.function _ _ _ _ _) _, _, _, h | .cons (.pid _) _, _, _, h
  | .cons (.map _) _, _, _, h | .cons .nil _, _, _, h | .cons (.cons _ _) _, _, _, h
  | .cons (.bitstring _ _ _) _, _, _, h => by simp [Term.pairList?] at h
  | .integer _, _, _, h | .float _, _, _, h | .atom _, _, _, h | .reference _, _, _, h
  | .function _ _ _ _ _, _, _, h | .pid _, _, _, h | .tuple _, _, _, h | .map _, _, _, h
  | .bitstring _ _ _, _, _, h => by simp [Term.pairList?] at h

theorem RetD.mfold {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {f init m : Term}
    (hc : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf (d.pure f #[a, b, c])) (hi : HashD N Lf init)
    (hm : HashD N Lf m) : RetD N Lf (Erlang.maps.«fold/3» d f init m : Except Exception Term) := by
  have fold : ∀ (ps : List (Term × Term)) (acc : Term), HashDP N Lf ps → HashD N Lf acc →
      RetD N Lf (ps.foldlM (fun acc entry => (Dispatch.dispatch d f #[entry.1, entry.2, acc] : Except Exception Term)) acc) := by
    intro ps
    induction ps with
    | nil => intro acc _ ha; simpa using RetD.pure ha
    | cons p ps ih =>
      intro acc hp ha
      simp only [List.foldlM_cons]
      exact RetD.bind (hc _ _ _ (hp p List.mem_cons_self).1 (hp p List.mem_cons_self).2 ha)
        fun x hx => ih x (fun e me => hp e (List.mem_cons_of_mem _ me)) hx
  unfold Erlang.maps.«fold/3»
  split
  · split
    · exact fold _ _ (hashDE_mapEntries (hashD_map.mp ‹_›)).pairs hi
    · exact RetD.pure hi
    · rename_i k v rest
      have h3 := hashD_tuple3.mp ‹HashD N Lf (.tuple #[k, v, rest])›
      split
      · rename_i ps hps
        exact fold _ _ (fun e me => by
          rcases List.mem_cons.mp me with rfl | me
          · exact ⟨h3.1, h3.2.1⟩
          · exact pairList_hashDE rest h3.2.2.1 ps hps e me) hi
      · exact RetD.error
    · split
      · rename_i ps hps
        exact fold _ _ (pairList_hashDE _ hm ps hps) hi
      · exact RetD.error
  · exact RetD.error


theorem filter_kept {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {p : Term} :
    ∀ (ps : List (Term × Term)) (ks : List (Term × Term)), HashDE N Lf ps →
      (do
        let kept ← ps.mapM fun entry => do
          match ← (Dispatch.dispatch d p #[entry.1, entry.2] : Except Exception Term) with
          | .atom "true" => pure (some entry)
          | .atom "false" => pure none
          | other => throw (Exception.error (.tuple #[.atom "case_clause", other]))
        pure kept.reduceOption : Except Exception (List (Term × Term))) = .ok ks → HashDE N Lf ks := by
  intro ps ks hp h
  obtain ⟨ys, mm, e⟩ := bind_ok_inv h
  cases e
  have all := mapM_all (fun (q : Term × Term) => HashD N Lf q.1 ∧ HashD N Lf q.2 ∧ KeyB N q.1)
    (fun (o : Option (Term × Term)) => ∀ q, o = some q → HashD N Lf q.1 ∧ HashD N Lf q.2 ∧ KeyB N q.1)
    (fun x hx y fy => by
      obtain ⟨w, -, fy⟩ := bind_ok_inv fy
      split at fy
      · cases fy; intro q hq; cases hq; exact hx
      · cases fy; intro q hq; cases hq
      · cases fy)
    _ ys hp mm
  intro q mq
  obtain ⟨o, mo, eo⟩ := List.mem_filterMap.mp (show q ∈ ys.filterMap id from mq)
  exact all o mo q eo

theorem RetD.mfilter {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {p : Term} {es : List (Term × Term)}
    (hm : HashD N Lf (.map es)) : RetD N Lf (Erlang.maps.«filter/2» d p (.map es) : Except Exception Term) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«filter/2» at e
  split at e
  · dsimp only at e
    obtain ⟨ks, hk, e⟩ := bind_ok_inv e
    cases e
    exact hashD_map.mpr (filter_kept _ ks (hashDE_mapEntries (hashD_map.mp hm)) hk)
  · cases e

theorem intersectWith_map {d : Dispatcher} {f l r x : Term}
    (e : (Erlang.maps.«intersect_with/3» d f l r : Except Exception Term) = .ok x) : ∃ es, x = .map es := by
  unfold Erlang.maps.«intersect_with/3» at e
  split at e
  · obtain ⟨ys, -, e⟩ := bind_ok_inv e
    cases e; exact ⟨_, rfl⟩
  all_goals cases e

/-- Intersections of maps filtered afterwards, as `symmetrical_intersection/3` computes them. -/
theorem RetD.interFilter {N : Nat} {Lf : Term → Prop} {d d' : Dispatcher} {f l r p : Term}
    (hc : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf (d.pure f #[a, b, c])) (hl : HashD N Lf l)
    (hr : HashD N Lf r) :
    RetD N Lf ((Erlang.maps.«intersect_with/3» d f l r : Except Exception Term) >>= fun x =>
      (Erlang.maps.«filter/2» d' p x : Except Exception Term)) := by
  rw [retD_iff]
  intro w hw
  obtain ⟨x, hx, hw⟩ := bind_ok_inv hw
  obtain ⟨es, rfl⟩ := intersectWith_map hx
  exact retD_iff.mp (RetD.mfilter (retD_iff.mp (RetD.intersectWith hc hl hr) _ hx)) w hw

theorem hashD_isMember {N : Nat} {Lf : Term → Prop} {x : Term} : ∀ l : List Term, HashD N Lf (Term.isMember x l)
  | [] => .atom _
  | c :: rest => by unfold Term.isMember; split; exact .atom _; exact hashD_isMember rest

theorem hashD_of_getMapKeys_eq {N : Nat} {Lf : Term → Prop} {ks : List Term} {m : Term} {l : List Term} {x : Term}
    (h : Term.getMapKeys ks m = l) (hm : HashD N Lf m) (mx : x ∈ l) : HashD N Lf x :=
  hashD_getMapKeys hm x (h ▸ mx)


theorem table_sorted : Lynx.Dispatcher.sorted Erlang.program.fun_table = Bool.true := by decide +kernel

theorem entry_bare_union :
    Lynx.Dispatcher.find Erlang.program.fun_table "Elixir.Module.Types.Descr" "bare_union" 3 =
      some
        (Lynx.Term.FunEntry.apply fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [], [varg1, varg2, varg3] =>
            Elixir.Module.Types.Descr.«bare_union/3» lynxDispatch varg1 varg2 varg3
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 169) table_sorted rfl

theorem RetD.bare_union_zero {N : Nat} {Lf : Term → Prop} {ext : Bool} {a b c : Term} :
    RetD N Lf ((D 0).pure (.function ext "Elixir.Module.Types.Descr" "bare_union" 3 #[]) #[a, b, c]) := by
  rw [Lynx.Dispatcher.pure_apply_zero entry_bare_union rfl]; exact RetD.error

theorem entry_bare_intersection :
    Lynx.Dispatcher.find Erlang.program.fun_table "Elixir.Module.Types.Descr" "bare_intersection" 3 =
      some
        (Lynx.Term.FunEntry.apply fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [], [varg1, varg2, varg3] =>
            Elixir.Module.Types.Descr.«bare_intersection/3» lynxDispatch varg1 varg2 varg3
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 168) table_sorted rfl

theorem RetD.bare_intersection_zero {N : Nat} {Lf : Term → Prop} {ext : Bool} {a b c : Term} :
    RetD N Lf ((D 0).pure (.function ext "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) #[a, b, c]) := by
  rw [Lynx.Dispatcher.pure_apply_zero entry_bare_intersection rfl]; exact RetD.error

theorem entry_bare_difference :
    Lynx.Dispatcher.find Erlang.program.fun_table "Elixir.Module.Types.Descr" "bare_difference" 3 =
      some
        (Lynx.Term.FunEntry.apply fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [], [varg1, varg2, varg3] =>
            Elixir.Module.Types.Descr.«bare_difference/3» lynxDispatch varg1 varg2 varg3
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 167) table_sorted rfl

theorem RetD.bare_difference_zero {N : Nat} {Lf : Term → Prop} {ext : Bool} {a b c : Term} :
    RetD N Lf ((D 0).pure (.function ext "Elixir.Module.Types.Descr" "bare_difference" 3 #[]) #[a, b, c]) := by
  rw [Lynx.Dispatcher.pure_apply_zero entry_bare_difference rfl]; exact RetD.error

theorem entry_dyndiff :
    Lynx.Dispatcher.find Erlang.program.fun_table "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3 =
      some
        (Lynx.Term.FunEntry.apply fun lynxDispatch => fun captures args =>
          match (captures).toList, (args).toList with
          | [vcap1], [varg1, varg2, varg3] =>
            Elixir.Module.Types.Descr.«-dynamic_difference/3-fun-0-/4» lynxDispatch vcap1 varg1
              varg2 varg3
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 147) table_sorted rfl

theorem RetD.bind_pure {N : Nat} {Lf : Term → Prop} {v : Term} {f : Term → Except Exception Term} (h : RetD N Lf (f v)) :
    RetD N Lf (Pure.pure v >>= f) := by simpa using h

/-- Pushes `RetD` through bodies, with the lemmas on types and library functions. -/
macro "retd2" : tactic => `(tactic| repeat' (first
  | with_reducible exact RetD.error
  | with_reducible exact RetD.lt | with_reducible exact RetD.gt | with_reducible exact RetD.eqv
  | with_reducible exact RetD.exact | with_reducible exact RetD.minus | with_reducible exact RetD.band
  | with_reducible exact RetD.bor | with_reducible exact RetD.ssize | with_reducible exact RetD.plus
  | with_reducible exact RetD.bsl | with_reducible exact RetD.length | with_reducible exact RetD.is_list
  | with_reducible exact RetD.phash2 | with_reducible exact RetD.map_size
  | (with_reducible apply RetD.min)
  | (with_reducible apply RetD.andAlso)
  | (with_reducible apply RetD.orElse)
  | (with_reducible apply RetD.guard)
  | (with_reducible apply RetD.bind_pure)
  | (with_reducible apply RetD.interFilter (by assumption))
  | (with_reducible apply RetD.bind)
  | (with_reducible apply RetD.bindP)
  | (with_reducible apply RetP.bind)
  | (with_reducible apply RetP.pure)
  | with_reducible exact RetP.error
  | (intro _ _ _ _)
  | (intro _ _)
  | (with_reducible apply RetD.ok)
  | (with_reducible apply RetD.pure)
  | assumption
  | (exact .atom _) | (exact .integer _) | (exact .nil)
  | (apply HashD.cons)
  | (exact hashD_isMember _)
  | (exact HashD.function _ _ _ _ _ (by simp))
  | (refine hashD_of_getMapKeys_eq ‹Term.getMapKeys _ _ = _› ?_ (List.mem_singleton.mpr rfl); assumption)
  | (rw [hashD_tuple3]; refine ⟨?_, ?_, ?_, fun _ h => by cases h⟩)
  | (rw [hashD_tuple2]; refine ⟨?_, ?_⟩)
  | (rw [hashD_tuple5]; refine ⟨by omega, ?_, ?_, ?_, ?_⟩)
  | (with_reducible apply node_new_hashD (by assumption))
  | (with_reducible apply RetD.post2 (by assumption))
  | (with_reducible apply RetD.post1 (by assumption))
  | (with_reducible apply RetD.post3 (by assumption))
  | (with_reducible apply RetD.post4 (by assumption))
  | (with_reducible apply RetD.mergeWith (by assumption))
  | (with_reducible apply RetD.intersectWith (by assumption))
  | (with_reducible apply RetD.mput)
  | (exact keyB_atom)
  | contradiction
  | (with_reducible apply RetD.mupdate)
  | (with_reducible apply RetD.mremove)
  | (with_reducible apply RetD.mget)
  | (with_reducible apply RetD.sunion)
  | (with_reducible apply RetD.sintersection)
  | (with_reducible apply RetD.ssubtract)
  | (refine (?_ : HashD _ _ _); simp_all only [hashD_tuple, List.forall_mem_cons, List.forall_mem_nil, and_true]; done)
  | split))

section
variable {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N)
  (hLeaf : ∀ v, Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.atom "term"]) = .ok v → Lf v)
include hN hLeaf

theorem kind_ops_hashD :
    Post2 N Lf Elixir.Module.Types.Descr.«tuple_union/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«list_union/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«map_union/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«tuple_intersection/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«list_intersection/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«map_intersection/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«list_difference/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«map_difference/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«atom_union/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«atom_intersection/2» ∧
    Post2 N Lf Elixir.Module.Types.Descr.«atom_difference/2» := by
  have hu := (union_hashD (Lf := Lf) hN).1
  have hi := (inter_hashD (Lf := Lf) hN).1
  have hd := (diff_hashD (Lf := Lf) hN).1
  have hn := neg_hashD (Lf := Lf) hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    clear run
    first
    | unfold Elixir.Module.Types.Descr.«tuple_union/2»
    | unfold Elixir.Module.Types.Descr.«list_union/2»
    | unfold Elixir.Module.Types.Descr.«map_union/2»
    | unfold Elixir.Module.Types.Descr.«tuple_intersection/2»
    | unfold Elixir.Module.Types.Descr.«list_intersection/2»
    | unfold Elixir.Module.Types.Descr.«map_intersection/2»
    | unfold Elixir.Module.Types.Descr.«list_difference/2»
    | unfold Elixir.Module.Types.Descr.«map_difference/2»
    | unfold Elixir.Module.Types.Descr.«atom_union/2»
    | unfold Elixir.Module.Types.Descr.«atom_intersection/2»
    | unfold Elixir.Module.Types.Descr.«atom_difference/2»
    retd2

theorem leaf_new_hashD :
    RetD N Lf (Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.atom "term"])) := by
  rw [retD_iff]
  intro v hv
  obtain ⟨h, run⟩ := leaf_new_term
  have lf := hLeaf _ run
  rw [run] at hv
  cases hv
  rw [hashD_tuple3]
  exact ⟨.integer _, .atom _, .cons _ _ (.atom _) .nil, fun _ _ => lf⟩

theorem tuple_difference_hashD : Post2 N Lf Elixir.Module.Types.Descr.«tuple_difference/2» := by
  have hd := (diff_hashD (Lf := Lf) hN).1
  have hn := neg_hashD (Lf := Lf) hN
  have hl := leaf_new_hashD hN hLeaf
  intro a b v run ha hb
  refine retD_iff.mp ?_ v run
  clear run
  unfold Elixir.Module.Types.Descr.«tuple_difference/2»
  retd2

theorem fun_ops_hashD (n : Nat) :
    Post2 N Lf (Elixir.Module.Types.Descr.«fun_union/2» (D n)) ∧
    Post2 N Lf (Elixir.Module.Types.Descr.«fun_intersection/2» (D n)) ∧
    Post2 N Lf (Elixir.Module.Types.Descr.«fun_difference/2» (D n)) := by
  have hu := (union_hashD (Lf := Lf) hN).1
  have hi := (inter_hashD (Lf := Lf) hN).1
  have hd := (diff_hashD (Lf := Lf) hN).1
  have cbU : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
      (.function false "Elixir.Module.Types.Descr" "-fun_repr_union/2-fun-0-" 3 #[]) #[a, b, c]) := by
    intro a b c ha hb hc
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_union/2-fun-0-/3».pure]
    unfold Elixir.Module.Types.Descr.«-fun_repr_union/2-fun-0-/3»
    exact RetD.post2 hu hb hc
  have cbI : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
      (.function false "Elixir.Module.Types.Descr" "-fun_repr_intersection/2-fun-0-" 3 #[]) #[a, b, c]) := by
    intro a b c ha hb hc
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_intersection/2-fun-0-/3».pure]
    unfold Elixir.Module.Types.Descr.«-fun_repr_intersection/2-fun-0-/3»
    retd2
  have cbD : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
      (.function false "Elixir.Module.Types.Descr" "-fun_repr_difference/2-fun-0-" 3 #[]) #[a, b, c]) := by
    intro a b c ha hb hc
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_difference/2-fun-0-/3».pure]
    unfold Elixir.Module.Types.Descr.«-fun_repr_difference/2-fun-0-/3»
    retd2
    all_goals trace_state
    all_goals sorry
  have reprU : Post2 N Lf (Elixir.Module.Types.Descr.«fun_repr_union/2» (D n)) := by
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    unfold Elixir.Module.Types.Descr.«fun_repr_union/2» Elixir.Module.Types.Descr.«symmetrical_merge/3»
    simp only [pure_bind]
    exact RetD.mergeWith cbU ha hb
  have reprI : Post2 N Lf (Elixir.Module.Types.Descr.«fun_repr_intersection/2» (D n)) := by
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    unfold Elixir.Module.Types.Descr.«fun_repr_intersection/2» Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    simp only [pure_bind]
    rw [retD_iff]
    intro w hw
    obtain ⟨x, hx, hw⟩ := bind_ok_inv hw
    obtain ⟨es, rfl⟩ := intersectWith_map hx
    exact retD_iff.mp (RetD.mfilter (retD_iff.mp (RetD.intersectWith cbI ha hb) _ hx)) w hw
  have reprD : Post2 N Lf (Elixir.Module.Types.Descr.«fun_repr_difference/2» (D n)) := by
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    unfold Elixir.Module.Types.Descr.«fun_repr_difference/2»
    simp only [pure_bind]
    exact RetD.mfold cbD ha hb
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    clear run
    first
    | unfold Elixir.Module.Types.Descr.«fun_union/2»
    | unfold Elixir.Module.Types.Descr.«fun_intersection/2»
    | unfold Elixir.Module.Types.Descr.«fun_difference/2»
    retd2
theorem kind3_step (k : Nat)
    (cbU : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D k).pure
      (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) #[a, b, c]))
    (cbI : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D k).pure
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) #[a, b, c])) :
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_union/3» (D k)) ∧
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_intersection/3» (D k)) ∧
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_difference/3» (D k)) := by
  obtain ⟨tu, lu, mu, ti, li, mi, ld, md, au, ai, ad⟩ := kind_ops_hashD hN hLeaf
  have td := tuple_difference_hashD hN hLeaf
  obtain ⟨fu, fi, fd⟩ := fun_ops_hashD hN hLeaf k
  have dynU : ∀ a b, HashD N Lf a → HashD N Lf b → RetD N Lf (Elixir.Module.Types.Descr.«dynamic_union/3» (D k) a b
      (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[])) := by
    intro a b ha hb
    unfold Elixir.Module.Types.Descr.«dynamic_union/3» Elixir.Module.Types.Descr.«symmetrical_merge/3»
    retd2
  have dynI : ∀ a b, HashD N Lf a → HashD N Lf b → RetD N Lf (Elixir.Module.Types.Descr.«dynamic_intersection/3» (D k) a b
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[])) := by
    intro a b ha hb
    unfold Elixir.Module.Types.Descr.«dynamic_intersection/3» Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    retd2
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro x a b v run hx ha hb
    refine retD_iff.mp ?_ v run
    clear run
    first
    | unfold Elixir.Module.Types.Descr.«bare_union/3»
    | unfold Elixir.Module.Types.Descr.«bare_intersection/3»
    | unfold Elixir.Module.Types.Descr.«bare_difference/3»
    retd2
  all_goals first | exact dynU _ _ ‹_› ‹_› | exact dynI _ _ ‹_› ‹_›

theorem kind3_hashD : ∀ k,
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_union/3» (D k)) ∧
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_intersection/3» (D k)) ∧
    Post3 N Lf (Elixir.Module.Types.Descr.«bare_difference/3» (D k)) := by
  intro k
  induction k with
  | zero =>
    exact kind3_step hN hLeaf 0 (fun _ _ _ _ _ _ => RetD.bare_union_zero) (fun _ _ _ _ _ _ => RetD.bare_intersection_zero)
  | succ k ih =>
    refine kind3_step hN hLeaf (k + 1) (fun a b c ha hb hc => ?_) (fun a b c ha hb hc => ?_)
    · rw [Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure]; exact RetD.post3 ih.1 ha hb hc
    · rw [Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure]; exact RetD.post3 ih.2.1 ha hb hc

theorem cb_union (n : Nat) : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
    (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) #[a, b, c]) := by
  intro a b c ha hb hc
  cases n with
  | zero => exact RetD.bare_union_zero
  | succ k =>
    rw [Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure]
    exact RetD.post3 (kind3_hashD hN hLeaf k).1 ha hb hc

theorem cb_intersection (n : Nat) : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
    (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) #[a, b, c]) := by
  intro a b c ha hb hc
  cases n with
  | zero => exact RetD.bare_intersection_zero
  | succ k =>
    rw [Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure]
    exact RetD.post3 (kind3_hashD hN hLeaf k).2.1 ha hb hc

theorem cb_difference (n : Nat) : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
    (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[]) #[a, b, c]) := by
  intro a b c ha hb hc
  cases n with
  | zero => exact RetD.bare_difference_zero
  | succ k =>
    rw [Erlang.program.«Elixir.Module.Types.Descr:bare_difference/3».pure]
    exact RetD.post3 (kind3_hashD hN hLeaf k).2.2 ha hb hc

theorem cb_dyndiff (n : Nat) : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf ((D n).pure
    (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3
      #[.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[]]) #[a, b, c]) := by
  intro a b c ha hb hc
  cases n with
  | zero => rw [Lynx.Dispatcher.pure_apply_zero entry_dyndiff rfl]; exact RetD.error
  | succ k =>
    rw [Erlang.program.«Elixir.Module.Types.Descr:-dynamic_difference/3-fun-0-/3».pure]
    have cbD := cb_difference hN hLeaf k
    unfold Elixir.Module.Types.Descr.«-dynamic_difference/3-fun-0-/4»
    retd2
    all_goals
      apply cbD <;> first | assumption | (refine hashD_of_getMapKeys_eq ‹Term.getMapKeys _ _ = _› ?_ (List.mem_singleton.mpr rfl); assumption)


set_option maxHeartbeats 4000000 in
theorem bare_maps_hashD (n : Nat) {L R : List (Term × Term)} (hL : HashD N Lf (.map L)) (hR : HashD N Lf (.map R)) :
    RetD N Lf (Elixir.Module.Types.Descr.«bare_union/2» (D n) (.map L) (.map R)) ∧
    RetD N Lf (Elixir.Module.Types.Descr.«bare_intersection/2» (D n) (.map L) (.map R)) ∧
    RetD N Lf (Elixir.Module.Types.Descr.«dynamic_difference/3» (D n) (.map L) (.map R)
      (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[])) := by
  have cbU := cb_union hN hLeaf n
  have cbI := cb_intersection hN hLeaf n
  have cbDD := cb_dyndiff hN hLeaf n
  refine ⟨?_, ?_, ?_⟩
  · unfold Elixir.Module.Types.Descr.«bare_union/2» Elixir.Module.Types.Descr.«symmetrical_merge/3»
    retd2
  · unfold Elixir.Module.Types.Descr.«bare_intersection/2» Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    retd2
  · unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    retd2
    all_goals exact RetD.mfold cbDD hL hR

theorem bare_diff_maps_hashD (n : Nat) {L R : List (Term × Term)} (sL : mapLookup L (.atom "dynamic") = Option.none)
    (sR : mapLookup R (.atom "dynamic") = Option.none) (hL : HashD N Lf (.map L)) (hR : HashD N Lf (.map R)) :
    RetD N Lf (Elixir.Module.Types.Descr.«bare_difference/2» (D n) (.map L) (.map R)) := by
  by_cases emptyR : R = []
  · subst emptyR
    unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2»]
    exact RetD.pure hL
  · unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2», unfold_map, static_map sL, static_map sR, emptyR]
    exact (bare_maps_hashD hN hLeaf n hL hR).2.2

end

end Elixir.STTDescrProofsTest.Nest
