module

public import Erlang.program
public import RecSound

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Emptiness checks of a recursive group are complete at seen sets whose keys hold no values: the walk of an empty
type only puts keys of empty types, under which elements are exact. Valuations of the walks become values of the
group; map valuations first keep only finitely many keys. -/

/-- BDDs read finitely many of their literals. -/
theorem bdd_finite {ok : Term → Prop} {x : Term} (wx : Bdd ok x) :
    ∃ Ts : List Term, (∀ t ∈ Ts, ok t) ∧ ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → eval ρ x = eval ρ' x := by
  refine Bdd.induction (P := fun ok x => ∃ Ts : List Term, (∀ t ∈ Ts, ok t) ∧
    ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → eval ρ x = eval ρ' x) ?_ ?_ ?_ ?_ ok x wx
  · intro ok; exact ⟨[], by simp, fun _ _ _ => rfl⟩
  · intro ok; exact ⟨[], by simp, fun _ _ _ => rfl⟩
  · intro ok k x y okl
    exact ⟨[.tuple #[.integer k, x, y]], by simpa using okl, fun ρ ρ' h => by simp [eval_leaf, h]⟩
  · intro ok h lit c u d isl okl hc hu hd ic iu idd
    obtain ⟨Tc, oc, ec⟩ := ic
    obtain ⟨Tu, ou, eu⟩ := iu
    obtain ⟨Td, od, ed⟩ := idd
    refine ⟨lit :: Tc ++ Tu ++ Td, fun t mt => ?_, fun ρ ρ' e => ?_⟩
    · simp only [List.mem_append, List.mem_cons] at mt
      rcases mt with ((rfl | m) | m) | m
      · exact okl
      · exact (oc t m).1
      · exact (ou t m).1
      · exact (od t m).1
    · rw [eval_node, eval_node, e lit (by simp), ec ρ ρ' fun t m => e t (by simp [m]),
        eu ρ ρ' fun t m => e t (by simp [m]), ed ρ ρ' fun t m => e t (by simp [m])]

section
variable {V : Type} {den : Term → V → Prop}

/-- A map valuation keeping only the given keys. -/
def restrictMW (w : MW V) (Q : List MKey) : MW V := fun q => if q ∈ Q then w q else Option.none

/-- Map literals hold, of a map, what they hold of its restriction to finitely many keys: the keys of their fields and
one key where each literal it misses fails. -/
theorem finite_nsem {E : Term → Prop} (Ts : List Term) (hT : ∀ t ∈ Ts, MapLitV E t) (w : MW V) :
    ∃ Q : List MKey, ∀ t ∈ Ts, NSem den t (restrictMW w Q) ↔ NSem den t w := by
  classical
  have keyOf : ∀ t ∈ Ts, ∃ Qt : List MKey, ∀ (k : Int) (tag : Term) (l : List (Term × Term)),
      t = .tuple #[.integer k, tag, fieldsTerm l] →
      (∀ s, (mapLookup l (.atom s)).isSome → MKey.atom s ∈ Qt) ∧
      (¬MSem den tag l w → ∃ q ∈ Qt, ¬KeyAllow den tag l q (w q)) := by
    intro t mt
    obtain ⟨k, tag, l, rfl, -, sl⟩ := hT t mt
    have keys : ∃ Ql : List MKey, ∀ s, (mapLookup l (.atom s)).isSome → MKey.atom s ∈ Ql := by
      refine ⟨l.filterMap fun e => match e.1 with | .atom s => some (MKey.atom s) | _ => Option.none, fun s h => ?_⟩
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨e, me, ek, -⟩ := lookup_mem_key hf
      have es : e.1 = .atom s := (atom_compareExact_eq s e.1).mp ek
      exact List.mem_filterMap.mpr ⟨e, me, by rw [es]⟩
    obtain ⟨Ql, hQl⟩ := keys
    by_cases ms : MSem den tag l w
    · refine ⟨Ql, fun k' tag' l' e => ?_⟩
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at e
      obtain ⟨rfl, rfl, el⟩ := e
      obtain rfl := fieldsTerm_inj el
      exact ⟨hQl, fun h => absurd ms h⟩
    · obtain ⟨q, hq⟩ : ∃ q, ¬KeyAllow den tag l q (w q) := by
        refine Classical.byContradiction fun h => ms (msem_keys.mpr fun q => ?_)
        exact Classical.byContradiction fun h' => h ⟨q, h'⟩
      refine ⟨q :: Ql, fun k' tag' l' e => ?_⟩
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at e
      obtain ⟨rfl, rfl, el⟩ := e
      obtain rfl := fieldsTerm_inj el
      exact ⟨fun s h => List.mem_cons_of_mem _ (hQl s h), fun _ => ⟨q, List.mem_cons_self, hq⟩⟩
  let Q : List MKey := Ts.attach.flatMap fun t => Classical.choose (keyOf t.1 t.2)
  have sub : ∀ t (mt : t ∈ Ts), ∀ q ∈ Classical.choose (keyOf t mt), q ∈ Q := fun t mt q mq =>
    List.mem_flatMap.mpr ⟨⟨t, mt⟩, List.mem_attach _ _, mq⟩
  refine ⟨Q, fun t mt => ?_⟩
  obtain ⟨k, tag, l, rfl, -, -⟩ := hT t mt
  obtain ⟨fields, miss⟩ := Classical.choose_spec (keyOf _ mt) k tag l rfl
  rw [nsem_lit, nsem_lit, msem_keys, msem_keys]
  constructor
  · intro h
    refine msem_keys.mp (Classical.byContradiction fun ms => ?_)
    obtain ⟨q, mq, nq⟩ := miss ms
    have := h q
    simp only [restrictMW, sub _ mt q mq, ite_true] at this
    exact nq this
  · intro h q
    by_cases mq : q ∈ Q
    · simp only [restrictMW, mq, ite_true]; exact h q
    · simp only [restrictMW, mq, ite_false]
      cases q with
      | atom s =>
        cases hl : mapLookup l (.atom s) with
        | none => simp only [KeyAllow, FSem, hl]; exact tagSem_none _ _
        | some f => exact absurd (sub _ mt _ (fields s (by rw [hl]; rfl))) mq
      | dom k i => exact tagSem_none _ _

end


theorem GVal.wf_of {v : GVal} (hl : GVal.Local v) (hc : ∀ c, GVal.Comp c v → GVal.WF c) : GVal.WF v := by
  intro u r
  cases r with
  | refl => exact hl
  | step r c => exact hc _ c u r

theorem toW_sub (w : GW) : toW w.1 = w := by
  obtain ⟨v, hv⟩ := w
  simp [toW, hv]

theorem map_toW_val : ∀ vs : List GW, (vs.map Subtype.val).map toW = vs
  | [] => rfl
  | w :: ws => by rw [List.map_cons, List.map_cons, toW_sub, map_toW_val ws]

/-- The tuple of well-formed values. -/
def gwTup (vs : List GW) : GW :=
  ⟨.tup (vs.map Subtype.val), GVal.wf_of trivial fun c hc => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp (show c ∈ vs.map Subtype.val from hc); exact w.2⟩

/-- The non-empty list of well-formed values ending in a well-formed value that is not a list. -/
def gwLst (xs : List GW) (last : GW) (ne : xs ≠ []) (nl : ¬tlw last) : GW :=
  ⟨.lst (xs.map Subtype.val) last.1, GVal.wf_of ⟨fun h => ne (List.map_eq_nil_iff.mp h), nl⟩ fun c hc => by
    rcases (show c ∈ xs.map Subtype.val ∨ c = last.1 from hc) with hc | rfl
    · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hc; exact w.2
    · exact last.2⟩

/-- The map of well-formed values at finitely many keys. -/
def gwMp (fs : List (MKey × GW)) : GW :=
  ⟨.mp (fs.map fun e => (e.1, e.2.1)), GVal.wf_of trivial fun c hc => by
    obtain ⟨k, hk⟩ := (show ∃ k, (k, c) ∈ fs.map fun e => (e.1, e.2.1) from hc)
    obtain ⟨e, -, he⟩ := List.mem_map.mp hk
    simp only [Prod.mk.injEq] at he
    rw [← he.2]; exact e.2.2⟩

/-- The function of no arguments and no rows. -/
def gwFn : GW := ⟨.fn 0 [], GVal.wf_of (by simp [GVal.Local]) fun _ hc => by
  obtain ⟨r, mr, -⟩ := (show ∃ r ∈ ([] : List (List (Option GVal) × Option GVal)), _ from hc); simp at mr⟩

def gwBit (i : Nat) (h : i < 8) : GW := ⟨.bit i, GVal.wf_of h fun _ hc => hc.elim⟩

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term}

theorem gptW_tup (vs : List GW) :
    (gptW (E0 Nd L N) Nd exp (gwTup vs)).1 = ("tuple", (0, .nil, valT (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) vs)) := by
  simp only [gptW, gwTup, gpoint]
  congr 3
  conv => rhs; rw [← map_toW_val vs, valT_map]
  exact valT_congr fun x mx a => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp mx
    rw [gdw, toW_sub]

theorem gptW_lst (xs : List GW) (last : GW) (ne : xs ≠ []) (nl : ¬tlw last) :
    (gptW (E0 Nd L N) Nd exp (gwLst xs last ne nl)).1 =
      ("list", (0, .nil, valL (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs, last⟩)) := by
  simp only [gptW, gwLst, gpoint]
  congr 3
  conv => rhs; rw [← map_toW_val xs, ← toW_sub last, valL_map]
  exact valL_congr fun x mx a => by
    rcases mx with mx | rfl
    · obtain ⟨w, -, rfl⟩ := List.mem_map.mp mx
      rw [gdw, toW_sub]
    · rw [gdw, toW_sub]

theorem gptW_fn : (gptW (E0 Nd L N) Nd exp gwFn).1.1 = "fun" := rfl

theorem gptW_atm (q : Term) : (gptW (E0 Nd L N) Nd exp ⟨.atm q, wf_atm q⟩).1 = ("atom", (0, q, fun _ => Bool.false)) :=
  rfl

theorem gptW_bit (i : Nat) (h : i < 8) :
    (gptW (E0 Nd L N) Nd exp (gwBit i h)).1 = ("bitmap", (i, .nil, fun _ => Bool.false)) := rfl

end


/-- Map valuations of finitely many keys. -/
def gmwW (fs : List (MKey × GW)) : MW GW := fun q => (fs.find? fun e => decide (e.1 = q)).map Prod.snd

/-- The keys of a valuation kept by a finite list. -/
def keepMW (w : MW GW) (Q : List MKey) : List (MKey × GW) := Q.filterMap fun q => (w q).map fun v => (q, v)

theorem gmwW_keep (w : MW GW) : ∀ Q : List MKey, gmwW (keepMW w Q) = restrictMW w Q
  | [] => by funext q; simp [gmwW, keepMW, restrictMW]
  | q₀ :: Q => by
    funext q
    have ih := congrFun (gmwW_keep w Q) q
    simp only [gmwW, keepMW, restrictMW] at ih ⊢
    cases hq₀ : w q₀ with
    | none =>
      simp only [List.filterMap_cons, hq₀, Option.map_none]
      rw [ih]
      by_cases e : q = q₀
      · subst e; simp [hq₀]
      · simp [e]
    | some v =>
      simp only [List.filterMap_cons, hq₀, Option.map_some, List.find?_cons]
      by_cases e : q₀ = q
      · subst e; simp [hq₀]
      · simp only [e, decide_false]
        rw [ih]
        simp [Ne.symm e]

theorem gmw_gwMp (fs : List (MKey × GW)) (q : MKey) :
    gmw (fs.map fun e => (e.1, e.2.1)) q = (gmwW fs q).map Subtype.val := by
  simp only [gmw, gmwW, List.find?_map, Option.map_map]
  rfl

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term}

theorem gptW_mp (fs : List (MKey × GW)) :
    (gptW (E0 Nd L N) Nd exp (gwMp fs)).1 =
      ("map", (0, .nil, valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (gmwW fs))) := by
  simp only [gptW, gwMp, gpoint]
  congr 3
  have e : gmwW fs = fun q => ((gmwW fs q).map Subtype.val).map toW := by
    funext q; cases gmwW fs q <;> simp [toW_sub]
  rw [e, valM_map]
  have e' : (fun q => (gmwW fs q).map Subtype.val) = gmw (fs.map fun e => (e.1, e.2.1)) := by
    funext q; rw [gmw_gwMp]
  rw [e']
  exact valM_congr fun k x hx a => by
    rw [gmw_gwMp] at hx
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [gdw, toW_sub]

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

variable (Nd L N exp) in
/-- Seen sets whose keys hold no values. -/
def AllEmpty (S : List (Term × Term)) : Prop := ∀ n, GoodB FunTop Nd L N exp S n

omit g no in
theorem allEmpty_nil : AllEmpty Nd L N exp [] := fun _ e me => by simp at me

omit g in
theorem allEmpty_put {S : List (Term × Term)} (hS : AllEmpty Nd L N exp S) {k : Term} (gk : GrpKey FunTop Nd L N k)
    (hk : ∀ w, ¬keyDen Nd L N exp k w) : AllEmpty Nd L N exp (S ++ [(k, .atom "true")]) :=
  fun n => goodB_put no (hS n) (Nat.le_refl _) gk fun w h => absurd h (hk w)

variable (Nd L N exp) in
/-- The checks of the group at a seen set answer true on empty types, inclusions, and disjoint types. -/
def CompAt (K' : Nat) (S : List (Term × Term)) : Prop :=
  (∀ a m, ELd FunTop Nd L N a → K' ≤ m → (∀ w, ¬gdw (E0 Nd L N) Nd exp a w) →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true")) ∧
  (∀ a b m, ELd FunTop Nd L N a → ELd FunTop Nd L N b → K' ≤ m →
    (∀ w, gdw (E0 Nd L N) Nd exp a w → gdw (E0 Nd L N) Nd exp b w) →
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (.atom "true")) ∧
  (∀ a b m, ELd FunTop Nd L N a → ELd FunTop Nd L N b → K' ≤ m →
    (∀ w, gdw (E0 Nd L N) Nd exp a w → gdw (E0 Nd L N) Nd exp b w → False) →
    Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (.atom "true"))

/-- At a seen set whose keys hold no values and whose checks are complete, the element checks are exact. -/
theorem exactAt {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S) (hc : CompAt Nd L N exp (K' + 12) S) :
    ElemSemS (ELd FunTop Nd L N) (K' + 12) GW (gdw (E0 Nd L N) Nd exp) (· = S) ∧
      ElemDisjSem (ELd FunTop Nd L N) (K' + 12) GW (gdw (E0 Nd L N) Nd exp) (· = S) := by
  have gw := semGW g no hK
  refine ⟨⟨⟨⟨gw.term, fun ha hb hm run v => gw.inter ha hb (by omega) run v,
      fun ha hb hm run v => gw.diff ha hb (by omega) run v, gw.resp⟩, ?_, ⟨⟨.atm .nil, wf_atm _⟩⟩⟩, ?_⟩, ?_⟩
  · intro a S' m b ha e hm run
    subst e
    constructor
    · intro hb w hw
      subst hb
      exact (sound_all g no hK ops dops jops (sz w + 1) S' (hS _)).1 a m ha (by omega) run w (by omega) hw
    · intro none
      rw [hc.1 a m ha hm none] at run
      cases b <;> simp_all [boolAtom]
  · intro a b S' m s ha hb e hm run
    subst e
    constructor
    · intro hs w hw
      subst hs
      exact (sound_all g no hK ops dops jops (sz w + 1) S' (hS _)).2 a b m ha hb (by omega) run w (by omega) hw
    · intro incl
      rw [hc.2.1 a b m ha hb hm incl] at run
      cases s <;> simp_all [boolAtom]
  · refine ⟨fun {a b S' m s} ha hb e hm run => ?_⟩
    subst e
    constructor
    · intro hs w hwa hwb
      subst hs
      obtain ⟨s', rs⟩ := jops.disj ha hb S'
      have e := (rs m (by omega)).symm.trans run
      have run' := rs (m + 11) (by omega)
      rw [show s' = Bool.true by cases s' <;> simp_all [boolAtom]] at run'
      exact disj_sound g no hK ops dops jops ha hb (hS (sz w + 1)) (m := m + 11) (by omega) run' w (by omega) hwa hwb
    · intro disj
      rw [hc.2.2 a b m ha hb hm disj] at run
      cases s <;> simp_all [boolAtom]

end


theorem tuple_empty_seen {d : Dispatcher} {x : Term} {S : List (Term × Term)}
    (seen : seenK S (.cons (.atom "tuple") x) = Bool.true) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» d x (.map S) = .ok (.atom "true") := by
  simp only [seenK] at seen
  unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», seen, Term.true]

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- A tuple field without values is found empty, when the checks below the seen set are complete. -/
theorem tuple_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S)
    (IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
      CompAt Nd L N exp (K' + 12) S')
    {x : Term} (fx : TField (E0 Nd L N) x) (hU : .cons (.atom "tuple") x ∈ univ Nd L N)
    (none : ∀ w, ¬keyDen Nd L N exp (.cons (.atom "tuple") x) w) {m : Nat} (hm : K' + 13 ≤ m) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (.atom "true") := by
  cases seen : seenK S (.cons (.atom "tuple") x)
  case true => exact tuple_empty_seen seen
  have gk : GrpKey FunTop Nd L N (.cons (.atom "tuple") x) :=
    Or.inr (Or.inl ⟨"tuple", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fx⟩))))⟩)
  have put : Erlang.maps.«put/3» (.cons (.atom "tuple") x) (.atom "true") (.map S) =
      .ok (.map (S ++ [(.cons (.atom "tuple") x, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh seen]
  have hS₂ := allEmpty_put no hS gk none
  obtain ⟨semS, -⟩ := exactAt g no hK ops dops jops hS₂ (IH _ hS₂ (put_left hU seen put))
  rw [tuple_empty_step seen]
  have nv : ∀ v : List GW, eval (valT (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v) x = Bool.false := by
    intro v
    cases e : eval (valT (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v) x
    · rfl
    · exfalso
      refine none (gwTup v) (Or.inr (Or.inl ⟨"tuple", x, rfl, by rw [gptW_tup], ?_⟩))
      rw [gptW_tup, dn_tuple]
      rcases fx with ⟨k, rfl⟩ | wx
      · exact denO_top _ _
      · rw [denO_bdd tlit_not wx]
        rw [← e]
        refine eval_ext wx fun t ht => ?_
        have resp : ∀ (a a' : Term) (y : GW), ELd FunTop Nd L N a → ELd FunTop Nd L N a' →
            Term.compare (Term.fuel a a') a a' = .eq → gdw (E0 Nd L N) Nd exp a' y → gdw (E0 Nd L N) Nd exp a y :=
          fun a a' y ha ha' c d => gdw_resp no ha ha' c y d
        have ht' : TupleLit (ELd FunTop Nd L N) t := by
          obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, -⟩, -⟩ := ht
          exact ⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩
        have i₁ := valT_iffR resp ht' (v := v)
        have i₂ := valT_iffR (E := E0 Nd L N) (fun a a' y ha ha' c d => resp a a' y (e0_eld ha) (e0_eld ha') c d)
          ht.1.1 (v := v)
        cases h₁ : valT (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v t <;>
          cases h₂ : valT (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) v t <;> simp_all
  rcases fx with ⟨k, rfl⟩ | wx
  · exfalso
    have := nv []
    rw [eval_leaf, vT_top] at this; cases this
  have okLit : ∀ t, TLit (E0 Nd L N) t → TupleOk (ELd FunTop Nd L N) t := fun t ht => by
    obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
    exact ⟨⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩, nt⟩
  have := tuple_bdd_val (ops.mono (by omega)) (dops.mono (by omega)) semS.toElemSem (m := m) (by omega) _ rfl wx okLit
    _ [] ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp) fun v _ _ => nv v
  simpa [Term.list] using this

end


theorem list_empty_seen {d : Dispatcher} {x : Term} {S : List (Term × Term)}
    (nt : x ≠ .tuple #[.integer 46675407, .atom "term", .atom "term"])
    (seen : seenK S (.cons (.atom "list") x) = Bool.true) :
    Elixir.Module.Types.Descr.«list_empty?/2» d x (.map S) = .ok (.atom "true") := by
  simp only [seenK] at seen
  unfold Elixir.Module.Types.Descr.«list_empty?/2»
  split
  · exact absurd rfl nt
  · unfold Elixir.Module.Types.Descr.«bdd_empty?/3»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», seen, Term.true]

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- A list field without values is found empty, when the checks below the seen set are complete. -/
theorem list_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S)
    (IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
      CompAt Nd L N exp (K' + 12) S')
    {x : Term} (fx : LF (E0 Nd L N) x) (hU : .cons (.atom "list") x ∈ univ Nd L N)
    (none : ∀ w, ¬keyDen Nd L N exp (.cons (.atom "list") x) w) {m : Nat} (hm : K' + 14 ≤ m) :
    Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) = .ok (.atom "true") := by
  have nt : x ≠ .tuple #[.integer 46675407, .atom "term", .atom "term"] := by
    rintro rfl
    refine none (gwLst [⟨.atm .nil, wf_atm _⟩] ⟨.atm .nil, wf_atm _⟩ (by simp) (by simp [tlw, GVal.IsList]))
      (Or.inr (Or.inl ⟨"list", _, rfl, by simp [gptW, gwLst, gpoint], ?_⟩))
    simp [gptW, gwLst, gpoint, dn, denL, isListTop]
  cases seen : seenK S (.cons (.atom "list") x)
  case true => exact list_empty_seen nt seen
  have gk : GrpKey FunTop Nd L N (.cons (.atom "list") x) :=
    Or.inr (Or.inl ⟨"list", x, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fx⟩)))⟩)
  have put : Erlang.maps.«put/3» (.cons (.atom "list") x) (.atom "true") (.map S) =
      .ok (.map (S ++ [(.cons (.atom "list") x, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh seen]
  have hS₂ := allEmpty_put no hS gk none
  obtain ⟨semS, -⟩ := exactAt g no hK ops dops jops hS₂ (IH _ hS₂ (put_left hU seen put))
  have wx : Bdd (LLit (ELd FunTop Nd L N)) x := fx.mono fun t ht => by
    obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
    exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
  have tsem : TailSem (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) tlw :=
    ⟨fun he => eld_tail g no he⟩
  refine list_empty_val (ops.mono (by omega)) (dops.mono (by omega)) semS tsem
    ⟨⟨.atm .nil, wf_atm _⟩, by simp [tlw, GVal.IsList]⟩ (m := m) (by omega) wx S
    (fun S' put' => by rw [put] at put'; cases put'; rfl) fun v ne nl => ?_
  cases e : eval (valL (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v) x
  · rfl
  · exfalso
    obtain ⟨xs, last⟩ := v
    refine none (gwLst xs last ne nl) (Or.inr (Or.inl ⟨"list", x, rfl, by rw [gptW_lst], ?_⟩))
    rw [gptW_lst, dn_listL (e0Base no) fx rfl, dL, ← e]
    refine eval_ext fx fun t ht => ?_
    have resp : ∀ (a a' : Term) (y : GW), ELd FunTop Nd L N a → ELd FunTop Nd L N a' →
        Term.compare (Term.fuel a a') a a' = .eq → gdw (E0 Nd L N) Nd exp a' y → gdw (E0 Nd L N) Nd exp a y :=
      fun a a' y ha ha' c d => gdw_resp no ha ha' c y d
    have ht' : LLit (ELd FunTop Nd L N) t := by
      obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
      exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
    have i₁ := valL_iffR resp ht' (v := ⟨xs, last⟩)
    have i₂ := valL_iffR (E := E0 Nd L N) (fun a a' y ha ha' c d => resp a a' y (e0_eld ha) (e0_eld ha') c d) ht
      (v := ⟨xs, last⟩)
    cases h₁ : valL (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs, last⟩ t <;>
      cases h₂ : valL (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs, last⟩ t <;> simp_all

end


theorem map_empty_seen {d : Dispatcher} {x : Term} {S : List (Term × Term)}
    (seen : seenK S (.cons (.atom "map") x) = Bool.true) :
    Elixir.Module.Types.Descr.«map_empty?/2» d x (.map S) = .ok (.atom "true") := by
  simp only [seenK] at seen
  unfold Elixir.Module.Types.Descr.«map_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», seen, Term.true]

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- Map literals of the group hold a map of values under both classes of element types alike. -/
theorem valM_cross {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (w : MW GW) {t : Term} (ht : MapLitV (E0 Nd L N) t) :
    valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w t = valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) w t := by
  have sGW := semGW g no hK
  cases h₁ : valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w t <;>
    cases h₂ : valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) w t <;> try rfl
  · exfalso
    simp only [valM, decide_eq_true_eq] at h₂
    obtain ⟨t', c, lt', hn⟩ := h₂
    have : valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w t = Bool.true := by
      simp only [valM, decide_eq_true_eq]
      exact ⟨t', c, mapLitV_mono (fun e he => e0_eld he) lt', hn⟩
    rw [h₁] at this; cases this
  · exfalso
    have hn := valM_lit ops dops sGW (mapLitV_mono (fun e he => e0_eld he) ht) h₁
    rw [valM_true ht hn] at h₂; cases h₂

/-- A map field without values is found empty, when the checks below the seen set are complete. -/
theorem map_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S)
    (IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
      CompAt Nd L N exp (K' + 12) S')
    {x : Term} (fx : MField (E0 Nd L N) x) (hU : .cons (.atom "map") x ∈ univ Nd L N)
    (none : ∀ w, ¬keyDen Nd L N exp (.cons (.atom "map") x) w) {m : Nat} (hm : K' + 16 ≤ m) :
    Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) = .ok (.atom "true") := by
  cases seen : seenK S (.cons (.atom "map") x)
  case true => exact map_empty_seen seen
  have gk : GrpKey FunTop Nd L N (.cons (.atom "map") x) :=
    Or.inr (Or.inl ⟨"map", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fx⟩))))⟩)
  have put : Erlang.maps.«put/3» (.cons (.atom "map") x) (.atom "true") (.map S) =
      .ok (.map (S ++ [(.cons (.atom "map") x, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh seen]
  have hS₂ := allEmpty_put no hS gk none
  obtain ⟨semS, jsem⟩ := exactAt g no hK ops dops jops hS₂ (IH _ hS₂ (put_left hU seen put))
  rw [map_empty_step seen]
  -- the field holds no map of values
  have nv : ∀ w : MW GW, eval (valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w) x = Bool.false := by
    intro w
    cases e : eval (valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w) x
    · rfl
    · exfalso
      rcases fx with ⟨k, rfl⟩ | wx
      · refine none (gwMp []) (Or.inr (Or.inl ⟨"map", _, rfl, by rw [gptW_mp], ?_⟩))
        rw [gptW_mp, dn_map]; exact denO_top _ _
      obtain ⟨Ts, oT, eT⟩ := bdd_finite wx
      obtain ⟨Q, hQ⟩ := finite_nsem (den := gdw (E0 Nd L N) Nd exp) Ts (fun t mt => (oT t mt).1) w
      have agree : ∀ t ∈ Ts, valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) (restrictMW w Q) t =
          valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w t := fun t mt => by
        rw [valM_cross g no hK ops dops _ (oT t mt).1, valM_cross g no hK ops dops _ (oT t mt).1]
        have i := hQ t mt
        cases h₁ : valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (restrictMW w Q) t <;>
          cases h₂ : valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) w t <;> try rfl
        · exfalso
          have := valM_lit (ops.mono (by omega)) (dops.mono (by omega)) (semGW g no hK)
            (mapLitV_mono (fun e he => e0_eld he) (oT t mt).1)
            (by rw [valM_cross g no hK ops dops _ (oT t mt).1]; exact h₂)
          rw [valM_true (oT t mt).1 (i.mpr this)] at h₁; cases h₁
        · exfalso
          have := valM_lit (ops.mono (by omega)) (dops.mono (by omega)) (semGW g no hK)
            (mapLitV_mono (fun e he => e0_eld he) (oT t mt).1)
            (by rw [valM_cross g no hK ops dops _ (oT t mt).1]; exact h₁)
          rw [valM_true (oT t mt).1 (i.mp this)] at h₂; cases h₂
      refine none (gwMp (keepMW w Q)) (Or.inr (Or.inl ⟨"map", x, rfl, by rw [gptW_mp], ?_⟩))
      rw [gptW_mp, dn_map]
      dsimp only
      rw [gmwW_keep, denO_bdd mlit_not wx, ← e]
      refine eT _ _ fun t mt => ?_
      rw [← valM_cross g no hK ops dops _ (oT t mt).1]
      exact agree t mt
  rcases fx with ⟨k, rfl⟩ | wx
  · exfalso
    have := nv fun _ => Option.none
    rw [eval_leaf] at this
    have h := valM_true (E := ELd FunTop Nd L N) (den := gdw (E0 Nd L N) Nd exp) (w := fun _ => Option.none)
      (t := .tuple #[.integer k, .atom "open", .nil]) ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      (by rw [show (Term.nil) = fieldsTerm [] by simp [fieldsTerm, Term.list], nsem_lit]; exact msem_open_top _)
    rw [h] at this; cases this
  have okLit : ∀ t, MLit (E0 Nd L N) t → MapLitV (ELd FunTop Nd L N) t := fun t ht =>
    mapLitV_mono (fun e he => e0_eld he) ht.1
  have := map_bdd_val (ops.mono (by omega)) (dops.mono (by omega)) semS (jops.mono (by omega)) jsem (m := m)
    (by omega) _ rfl wx okLit _ [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
    fun w _ _ => nv w
  simpa [Term.list, fieldsTerm] using this

end


section
variable {Nd L : List Term} {N : Nat}

/-- Lazily checked fields are BDDs. -/
theorem lazy_bdd {name : String} {x : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") : ∃ ok : Term → Prop, Bdd ok x := by
  have oleaf : ∀ {ok : Term → Prop} {w : Term}, OField ok w → ∃ ok' : Term → Prop, Bdd ok' w := by
    intro ok w f
    rcases f with ⟨k, rfl⟩ | wb
    · exact ⟨fun _ => True, Bdd.leaf_iff.mpr trivial⟩
    · exact ⟨ok, wb⟩
  rcases lz with rfl | rfl | rfl
  · exact oleaf (fieldC_tuple fx)
  · exact oleaf (fieldC_map fx)
  · exact ⟨_, fieldC_list fx⟩

theorem lazy_univ {name : String} {x : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") (hx : HashD N (· ∈ L) x) :
    .cons (.atom name) x ∈ univ Nd L N :=
  let ⟨_, wb⟩ := lazy_bdd fx lz
  univ_kind lz (mem_bdds_of_hashD wb hx)

theorem lazy_disj_univ {name : String} {x y : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (fy : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name y)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") (hx : HashD N (· ∈ L) x) (hy : HashD N (· ∈ L) y) :
    disjKey name x y ∈ univ Nd L N :=
  let ⟨_, wx⟩ := lazy_bdd fx lz
  let ⟨_, wy⟩ := lazy_bdd fy lz
  univ_disj (by rcases lz with h | h | h <;> simp [h]) (mem_bdds_of_hashD wx hx) (mem_bdds_of_hashD wy hy)

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- A field without values is found empty, when the checks below the seen set are complete. -/
theorem kind_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S)
    (IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
      CompAt Nd L N exp (K' + 12) S')
    {name : String} {x : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (hx : HashD N (· ∈ L) x) (none : ∀ w, ¬keyDen Nd L N exp (.cons (.atom name) x) w) {m : Nat}
    (hm : K' + 16 ≤ m) :
    Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (.atom "true") := by
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    obtain ⟨i, lt, hi⟩ := bit_point (fieldC_bitmap fx)
    exact none (gwBit i lt) (Or.inr (Or.inl ⟨"bitmap", x, rfl, by rw [gptW_bit], by rw [gptW_bit, dn_bitmap]; exact hi⟩))
  · exfalso
    obtain ⟨⟨p₀, S₀, -, -⟩, q, hq⟩ := fieldC_atom fx
    exact none ⟨.atm q, wf_atm q⟩ (Or.inr (Or.inl ⟨"atom", x, rfl, by rw [gptW_atm], by
      rw [gptW_atm, dn_atom]; simpa using hq⟩))
  · exfalso
    have := fieldC_fun fx
    subst this
    exact none gwFn (Or.inr (Or.inl ⟨"fun", funTopT, rfl, gptW_fn, by
      simp [gptW, gwFn, gpoint, dn, arityOf, funTopT, mapLookup]⟩))
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      list_comp g no hK ops dops jops hS IH (fieldC_list fx) (lazy_univ fx (by simp) hx) none (m := m) (by omega)
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      tuple_comp g no hK ops dops jops hS IH (fieldC_tuple fx) (lazy_univ fx (by simp) hx) none (m := m) (by omega)
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      map_comp g no hK ops dops jops hS IH (fieldC_map fx) (lazy_univ fx (by simp) hx) none (m := m) hm

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

omit g in
/-- Tuple fields hold the tuple of values that their walks' valuation satisfies. -/
theorem tuple_point_eval (v : List GW) {x : Term} (fx : TField (E0 Nd L N) x) :
    dn "tuple" (some x) (gptW (E0 Nd L N) Nd exp (gwTup v)).1.2 =
      eval (valT (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v) x := by
  rw [gptW_tup, dn_tuple]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [denO_top, eval_leaf, vT_top]
  · rw [denO_bdd tlit_not wx]
    refine eval_ext wx fun t ht => ?_
    have resp : ∀ (a a' : Term) (y : GW), ELd FunTop Nd L N a → ELd FunTop Nd L N a' →
        Term.compare (Term.fuel a a') a a' = .eq → gdw (E0 Nd L N) Nd exp a' y → gdw (E0 Nd L N) Nd exp a y :=
      fun a a' y ha ha' c d => gdw_resp no ha ha' c y d
    have ht' : TupleLit (ELd FunTop Nd L N) t := by
      obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, -⟩, -⟩ := ht
      exact ⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩
    have i₁ := valT_iffR resp ht' (v := v)
    have i₂ := valT_iffR (E := E0 Nd L N) (fun a a' y ha ha' c d => resp a a' y (e0_eld ha) (e0_eld ha') c d)
      ht.1.1 (v := v)
    cases h₁ : valT (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v t <;>
      cases h₂ : valT (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) v t <;> simp_all

omit g in
/-- List fields hold the list of values that their walks' valuation satisfies. -/
theorem list_point_eval (xs : List GW) (last : GW) (ne : xs ≠ []) (nl : ¬tlw last) {x : Term}
    (fx : LF (E0 Nd L N) x) :
    dn "list" (some x) (gptW (E0 Nd L N) Nd exp (gwLst xs last ne nl)).1.2 =
      eval (valL (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs, last⟩) x := by
  rw [gptW_lst, dn_listL (e0Base no) fx rfl, dL]
  refine eval_ext fx fun t ht => ?_
  have resp : ∀ (a a' : Term) (y : GW), ELd FunTop Nd L N a → ELd FunTop Nd L N a' →
      Term.compare (Term.fuel a a') a a' = .eq → gdw (E0 Nd L N) Nd exp a' y → gdw (E0 Nd L N) Nd exp a y :=
    fun a a' y ha ha' c d => gdw_resp no ha ha' c y d
  have ht' : LLit (ELd FunTop Nd L N) t := by
    obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
    exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
  have i₁ := valL_iffR resp ht' (v := ⟨xs, last⟩)
  have i₂ := valL_iffR (E := E0 Nd L N) (fun a a' y ha ha' c d => resp a a' y (e0_eld ha) (e0_eld ha') c d) ht
    (v := ⟨xs, last⟩)
  cases h₁ : valL (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs, last⟩ t <;>
    cases h₂ : valL (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs, last⟩ t <;> simp_all

/-- Map fields hold some finite map of values exactly when their walks' valuation satisfies them. -/
theorem map_point_eval {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (w : MW GW) (xs : List Term) (hxs : ∀ x ∈ xs, MField (E0 Nd L N) x) :
    ∃ fs, ∀ x ∈ xs, dn "map" (some x) (gptW (E0 Nd L N) Nd exp (gwMp fs)).1.2 =
      eval (valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w) x := by
  classical
  have fin : ∀ x ∈ xs, ∃ Ts : List Term, (∀ t ∈ Ts, MapLitV (E0 Nd L N) t) ∧
      ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → denO x ρ = denO x ρ' := by
    intro x mx
    rcases hxs x mx with ⟨k, rfl⟩ | wx
    · exact ⟨[], by simp, fun ρ ρ' _ => by rw [denO_top, denO_top]⟩
    · obtain ⟨Ts, oT, eT⟩ := bdd_finite wx
      exact ⟨Ts, fun t mt => (oT t mt).1, fun ρ ρ' h => by rw [denO_bdd mlit_not wx, denO_bdd mlit_not wx]; exact eT ρ ρ' h⟩
  let Ts : List Term := xs.attach.flatMap fun x => Classical.choose (fin x.1 x.2)
  have sub : ∀ x (mx : x ∈ xs), ∀ t ∈ Classical.choose (fin x mx), t ∈ Ts := fun x mx t mt =>
    List.mem_flatMap.mpr ⟨⟨x, mx⟩, List.mem_attach _ _, mt⟩
  have oT : ∀ t ∈ Ts, MapLitV (E0 Nd L N) t := fun t mt => by
    obtain ⟨⟨x, mx⟩, -, mt⟩ := List.mem_flatMap.mp mt
    exact (Classical.choose_spec (fin x mx)).1 t mt
  obtain ⟨Q, hQ⟩ := finite_nsem (den := gdw (E0 Nd L N) Nd exp) Ts oT w
  refine ⟨keepMW w Q, fun x mx => ?_⟩
  rw [gptW_mp, dn_map]
  dsimp only
  rw [gmwW_keep]
  have agree : ∀ t ∈ Ts, valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (restrictMW w Q) t =
      valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) w t := fun t mt => by
    have i := hQ t mt
    have sGW := semGW g no hK
    have v₁ : ∀ w' : MW GW, valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) w' t = Bool.true →
        NSem (gdw (E0 Nd L N) Nd exp) t w' := fun w' h =>
      valM_lit ops dops sGW (mapLitV_mono (fun e he => e0_eld he) (oT t mt))
        (by rw [valM_cross g no hK ops dops _ (oT t mt)]; exact h)
    cases h₁ : valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (restrictMW w Q) t <;>
      cases h₂ : valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) w t <;> try rfl
    · rw [valM_true (oT t mt) (i.mpr (v₁ _ h₂))] at h₁; cases h₁
    · rw [valM_true (oT t mt) (i.mp (v₁ _ h₁))] at h₂; cases h₂
  rw [(Classical.choose_spec (fin x mx)).2 _ _ fun t mt => agree t (sub x mx t mt)]
  rcases hxs x mx with ⟨k, rfl⟩ | wx
  · rw [denO_top, eval_leaf]
    exact (valM_true (E := ELd FunTop Nd L N) ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      (by rw [nsem_lit]; exact msem_open_top _)).symm
  · rw [denO_bdd mlit_not wx]
    exact eval_ext wx fun t ht => (valM_cross g no hK ops dops w ht.1).symm

end


theorem disj_seen_true {d : Dispatcher} {kind : String} {x y : Term} {S : List (Term × Term)}
    (xb : x ≠ .atom "bdd_bot") (yb : y ≠ .atom "bdd_bot") (ne : Term.compareExact (Term.fuel y x) y x ≠ .eq)
    (seen : seenK S (disjKey kind x y) = Bool.true) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» d (.atom kind) x y (.map S) = .ok (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
  split
  · exact absurd rfl xb
  · exact absurd rfl yb
  · simp only [seenK, disjKey] at seen
    have seen' : (S.any fun entry => Term.equalExact (Term.fuel ((Term.tuple #[.atom "disjoint", .atom kind]).cons
        (x.cons y)) entry.fst) ((Term.tuple #[.atom "disjoint", .atom kind]).cons (x.cons y)) entry.fst) = Bool.true := by
      obtain ⟨e, me, he⟩ := List.any_eq_true.mp seen
      exact List.any_eq_true.mpr ⟨e, me, by simpa [Term.equalExact_eq_decide] using of_decide_eq_true he⟩
    simp [Erlang.erlang.«=:=/2», ne, Term.false, Erlang.erlang.«is_map_key/2»]
    rw [ite_eq_left_of_eq_true (c := _ = _) _ _ (eq_true seen')]
    rfl

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- Lazily checked fields sharing no value are found disjoint, when the checks below the seen set are complete. -/
theorem lazy_disj_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S)
    (IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
      CompAt Nd L N exp (K' + 12) S')
    {name : String} {x y : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (fy : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name y)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") (hx : HashD N (· ∈ L) x) (hy : HashD N (· ∈ L) y)
    (none : ∀ w, ¬keyDen Nd L N exp (disjKey name x y) w) {m : Nat} (hm : K' + 16 ≤ m) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (.atom "true") := by
  by_cases xb : x = .atom "bdd_bot"
  · subst xb; unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; rfl
  by_cases yb : y = .atom "bdd_bot"
  · subst yb; unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; split <;> simp_all
  have both : ∀ w, keyDen Nd L N exp (.cons (.atom name) x) w → keyDen Nd L N exp (.cons (.atom name) y) w → False :=
    fun w hwx hwy => by
      obtain ⟨hn, dx⟩ := keyDen_kind no hwx
      obtain ⟨-, dy⟩ := keyDen_kind no hwy
      exact none w (Or.inr (Or.inr ⟨name, x, y, rfl, hn, dx, dy⟩))
  by_cases same : Term.compareExact (Term.fuel y x) y x = .eq
  · rw [disjoint_same _ _ _ _ _ same xb yb]
    refine kind_comp g no hK ops dops jops hS IH fx hx (fun w hw => both w hw ?_) hm
    have c : Term.compareExact (Term.fuel (.cons (.atom name) x) (.cons (.atom name) y)) (.cons (.atom name) x)
        (.cons (.atom name) y) = .eq := by
      rw [Term.compareExact_cons, Lynx.Term.compareExact_eq_symm same]; simp [Term.compareExact_self]
    exact keyDen_congr no (Or.inr (Or.inl ⟨name, x, rfl, fx⟩)) (Or.inr (Or.inl ⟨name, y, rfl, fy⟩)) c hw
  cases seen : seenK S (disjKey name x y)
  case true => exact disj_seen_true xb yb same seen
  have gk : GrpKey FunTop Nd L N (disjKey name x y) := Or.inr (Or.inr ⟨name, x, y, rfl, fx, fy⟩)
  have put : Erlang.maps.«put/3» (disjKey name x y) (.atom "true") (.map S) =
      .ok (.map (S ++ [(disjKey name x y, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh seen]
  have hS₂ := allEmpty_put no hS gk none
  obtain ⟨semS, jsem⟩ := exactAt g no hK ops dops jops hS₂ (IH _ hS₂ (put_left (lazy_disj_univ fx fy lz hx hy) seen put))
  have ops' := ops.mono (show K' ≤ K' + 12 by omega)
  have dops' := dops.mono (show K' ≤ K' + 12 by omega)
  rcases lz with rfl | rfl | rfl
  · rw [disj_step rfl xb yb same seen]
    have tf : ∀ {z}, TField (E0 Nd L N) z → Bdd (TupleLit (ELd FunTop Nd L N)) z := fun {z} f => by
      rcases f with ⟨k, rfl⟩ | wz
      · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
      · exact wz.mono fun t ht => by
          obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, -⟩, -⟩ := ht
          exact ⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩
    obtain ⟨b, run, ex⟩ := tuple_walk_exact ops' dops' semS.toElemSem rfl (m := m) (by omega)
      (tf (fieldC_tuple fx)) (fun _ h => h) (tf (fieldC_tuple fy)) (fun _ h => h)
    have : b = Bool.true := ex.mpr fun v => by
      cases ex₁ : eval (valT (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v) x <;>
        cases ex₂ : eval (valT (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v) y <;> try rfl
      exfalso
      refine both (gwTup v) (Or.inr (Or.inl ⟨"tuple", x, rfl, by rw [gptW_tup], ?_⟩))
        (Or.inr (Or.inl ⟨"tuple", y, rfl, by rw [gptW_tup], ?_⟩))
      · rw [tuple_point_eval no v (fieldC_tuple fx)]; exact ex₁
      · rw [tuple_point_eval no v (fieldC_tuple fy)]; exact ex₂
    subst this; simpa using run
  · rw [disj_step rfl xb yb same seen]
    have mf : ∀ {z}, MField (E0 Nd L N) z → Bdd (MapLitV (ELd FunTop Nd L N)) z := fun {z} f => by
      rcases f with ⟨k, rfl⟩ | wz
      · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      · exact wz.mono fun t ht => mapLitV_mono (fun e he => e0_eld he) ht.1
    obtain ⟨b, run, ex⟩ := map_walk_exact ops' dops' semS (jops.mono (by omega)) jsem rfl (m := m) (by omega)
      (mf (fieldC_map fx)) (fun _ h => h) (mf (fieldC_map fy)) (fun _ h => h)
    have : b = Bool.true := ex.mpr fun w => by
      cases ex₁ : eval (valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w) x <;>
        cases ex₂ : eval (valM (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) w) y <;> try rfl
      exfalso
      obtain ⟨fs, hfs⟩ := map_point_eval g no hK ops dops w [x, y] (by simp [fieldC_map fx, fieldC_map fy])
      refine both (gwMp fs) (Or.inr (Or.inl ⟨"map", x, rfl, by rw [gptW_mp], ?_⟩))
        (Or.inr (Or.inl ⟨"map", y, rfl, by rw [gptW_mp], ?_⟩))
      · rw [hfs x (by simp)]; exact ex₁
      · rw [hfs y (by simp)]; exact ex₂
    subst this; simpa using run
  · rw [disj_step rfl xb yb same seen]
    have lf : ∀ {z}, LF (E0 Nd L N) z → Bdd (LLit (ELd FunTop Nd L N)) z := fun f => f.mono fun t ht => by
      obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
      exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
    have tsem : TailSem (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) tlw := ⟨fun he => eld_tail g no he⟩
    obtain ⟨b, run, ex⟩ := nl_walk_exact ops' dops' semS tsem rfl (m := m) (by omega)
      (lf (fieldC_list fx)) (fun _ h => h) (lf (fieldC_list fy)) (fun _ h => h)
    have : b = Bool.true := ex.mpr fun v ne nl => by
      cases ex₁ : eval (valL (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v) x <;>
        cases ex₂ : eval (valL (ELd FunTop Nd L N) (gdw (E0 Nd L N) Nd exp) v) y <;> try rfl
      exfalso
      obtain ⟨xs, last⟩ := v
      refine both (gwLst xs last ne nl) (Or.inr (Or.inl ⟨"list", x, rfl, by rw [gptW_lst], ?_⟩))
        (Or.inr (Or.inl ⟨"list", y, rfl, by rw [gptW_lst], ?_⟩))
      · rw [list_point_eval no xs last ne nl (fieldC_list fx)]; exact ex₁
      · rw [list_point_eval no xs last ne nl (fieldC_list fy)]; exact ex₂
    subst this; simpa using run

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- Fields of the semantic types are fields of nested types. -/
theorem nfield_of {name : String} {x : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x) :
    NField (EL Nd L N) name x := by
  have h : NField (E0 Nd L N) name x := by
    rcases fx with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
    · exact Or.inl ⟨by simp, by simp, by simp, by simp, Or.inl ⟨rfl, b⟩⟩
    · exact Or.inl ⟨by simp, by simp, by simp, by simp, Or.inr (Or.inl ⟨rfl, a⟩)⟩
    · obtain ⟨pos, R, e, -, bR, -⟩ := no.fn.funA f
      exact Or.inr (Or.inl ⟨rfl, pos, R, e, fun q v hv => (bR q v hv).mono fun t ⟨n, eq, lit⟩ => ⟨n, eq, lit⟩⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, l⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      rcases t with top | wb
      · exact Or.inl top
      · exact Or.inr (wb.mono fun _ h => h.1)
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
      rcases m with top | wb
      · exact Or.inl top
      · exact Or.inr (wb.mono fun _ h => mlit_ok h)
  exact NField.mono (fun e he => e0_el g he) h

/-- Semantic types unfold, the top type included, to map types holding the same values and keeping node hashes. -/
theorem eld_unfH {a : Term} (ha : ELd FunTop Nd L N a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) A ∧
      (∀ w, gdw (E0 Nd L N) Nd exp a w ↔ gdw (E0 Nd L N) Nd exp (.map A) w) ∧ HashD N (· ∈ L) (.map A) := by
  obtain ⟨A, uA, sA, eA⟩ := eld_unfT no ha
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    have e : A = T := by
      rcases uA 3 (Nat.le_refl _) with ⟨-, t⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
      · rw [term] at t; cases t; rfl
      · cases h
      · cases h
    subst e
    exact ⟨A, uA, sA, eA, g.term A term⟩
  obtain ⟨A', uA', -, hA⟩ := unfEL g (eld_el no.fn.funA ha) ta
  obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA' 3 (Nat.le_refl _))
  exact ⟨A, uA, sA, eA, hA⟩

/-- Fields of the semantic types are fields over the universe of the group. -/
theorem fu_of {name : String} {x : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (hx : HashD N (· ∈ L) x) : FU (EL Nd L N) (univ Nd L N) (fun _ w => HashD N (· ∈ L) w) name x :=
  ⟨nfield_of g no fx, fieldKeys_of (nfield_of g no fx) hx, hx⟩

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- Field keys of map types hold values of the map types. -/
theorem keyDen_map {A : List (Term × Term)} {name : String} {x : Term} (hx : mapLookup A (.atom name) = some x)
    {w : GW} (h : keyDen Nd L N exp (.cons (.atom name) x) w) : gdw (E0 Nd L N) Nd exp (.map A) w := by
  obtain ⟨hn, hd⟩ := keyDen_kind no h
  rw [gdw_map_iff g no, hn, hx]
  exact hd

omit g no in
/-- The runs of the checks after a given depth from their totality. -/
theorem empty_transfer {K' : Nat} (ops : ElemOk (ELd FunTop Nd L N) K') {a : Term} (ha : ELd FunTop Nd L N a)
    (S : List (Term × Term)) {M : Nat} (hM : K' ≤ M)
    (big : Elixir.Module.Types.Descr.«empty_seen?/2» (D M) a (.map S) = .ok (.atom "true")) {m : Nat} (hm : K' ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true") := by
  obtain ⟨b, rb⟩ := ops.empty ha S
  have e := (rb M hM).symm.trans big
  rw [rb m hm]
  cases b <;> simp_all [boolAtom]

/-- Emptiness checks answer true on the empty semantic types, when the checks below the seen set are complete. -/
theorem empty_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S)
    (IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
      CompAt Nd L N exp (K' + 12) S')
    {a : Term} (ha : ELd FunTop Nd L N a) {M : Nat} (hM : K' + 16 ≤ M) (none : ∀ w, ¬gdw (E0 Nd L N) Nd exp a w) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D M) a (.map S) = .ok (.atom "true") := by
  rcases ha.2 with rfl | mn | ⟨A, rfl, sA⟩
  · exact absurd (gden_term (term_notin no) (GVal.atm .nil)) (none ⟨.atm .nil, wf_atm _⟩)
  · have tr : IsTriple a := let ⟨k, x, S, e⟩ := no.shape a mn; ⟨_, _, _, e⟩
    cases seen : seenK S a
    case true => exact empty_node_seen (D M) tr seen
    have put : Erlang.maps.«put/3» a (.atom "true") (.map S) = .ok (.map (S ++ [(a, .atom "true")])) := by
      simp [Erlang.maps.«put/3», mapPut_fresh seen]
    obtain ⟨he, ne⟩ := no.expd a mn
    have hS₁ := allEmpty_put no hS (Or.inl mn) fun w h => by
      rcases h with ⟨-, h⟩ | ⟨K₀, x, e, -⟩ | ⟨K₀, x, y, e, -⟩
      · exact none w h
      · obtain ⟨k, y, S', e'⟩ := no.shape a mn; rw [e'] at e; cases e
      · obtain ⟨k, y', S', e'⟩ := no.shape a mn; rw [e'] at e; simp [disjKey] at e
    rw [empty_node_fresh (D M) tr seen put (no.run a mn M (by omega))]
    exact (IH _ hS₁ (put_left (univ_node mn) seen put)).1 (exp a) M he (by omega) fun w h =>
      none w (by rw [gdw, gden_node mn ne]; exact h)
  · by_cases e : A = []
    · subst e; exact empty_none_seen _ _
    have hA := hashD_map.mp ha.1
    have nf : ∀ name x, mapLookup A (.atom name) = some x → ∀ w, ¬keyDen Nd L N exp (.cons (.atom name) x) w :=
      fun name x hx w h => none w (keyDen_map g no hx h)
    have kc : ∀ name x, mapLookup A (.atom name) = some x →
        Elixir.Module.Types.Descr.«empty_key?/3» (D M) (.atom name) x (.map S) = .ok (.atom "true") :=
      fun name x hx => kind_comp g no hK ops dops jops hS IH (sA.fields name x hx) (hashD_mapLookup hA hx)
        (nf name x hx) hM
    have noA : mapLookup A (.atom "atom") = Option.none := by
      cases hx : mapLookup A (.atom "atom") with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨⟨p₀, S₀, -, -⟩, q, hq⟩ := fieldC_atom (sA.fields "atom" x hx)
        exact nf "atom" x hx ⟨.atm q, wf_atm q⟩ (Or.inr (Or.inl ⟨"atom", x, rfl, by rw [gptW_atm], by
          rw [gptW_atm, dn_atom]; simpa using hq⟩))
    have noB : mapLookup A (.atom "bitmap") = Option.none := by
      cases hx : mapLookup A (.atom "bitmap") with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨i, lt, hi⟩ := bit_point (fieldC_bitmap (sA.fields "bitmap" x hx))
        exact nf "bitmap" x hx (gwBit i lt) (Or.inr (Or.inl ⟨"bitmap", x, rfl, by rw [gptW_bit], by
          rw [gptW_bit, dn_bitmap]; exact hi⟩))
    rw [descr_empty_run (D M) sA.static e (bt := Bool.true) (bm := Bool.true) (bl := Bool.true) (bf := Bool.true)
      (fun x hx => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using kc "tuple" x hx)
      (fun x hx => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using kc "map" x hx)
      (fun x hx => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using kc "list" x hx)
      (fun x hx => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using kc "fun" x hx)]
    simp [noA, noB, boolAtom]

end


theorem edsub_node_term (d : Dispatcher) {k x y : Term} (Sm : Term) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d (.tuple #[k, x, y]) (.atom "term") Sm =
      .ok (.atom "true") := by
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  simp [getMapKeys]

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The field of a difference keeps node hashes. -/
theorem diff_hash {name : String} {x y w : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (fy : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name y)
    (hx : HashD N (· ∈ L) x) (hy : HashD N (· ∈ L) y) {M : Nat} (hM : 1 ≤ M)
    (run : Elixir.Module.Types.Descr.«bare_difference/3» (D M) (.atom name) x y = .ok w)
    (kw : kept (.atom name, w) = Bool.true) : HashD N (· ∈ L) w := by
  obtain ⟨r, rr, kr⟩ := (group_totOk g).fdiff name x y (fu_of g no fx hx) (fu_of g no fy hy)
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [rr n] at run; cases run
  exact (kr kw).2.2

/-- The field of an intersection keeps node hashes. -/
theorem inter_hash {name : String} {x y w : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (fy : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name y)
    (hx : HashD N (· ∈ L) x) (hy : HashD N (· ∈ L) y) {M : Nat} (hM : 1 ≤ M)
    (run : Elixir.Module.Types.Descr.«bare_intersection/3» (D M) (.atom name) x y = .ok w)
    (kw : kept (.atom name, w) = Bool.true) : HashD N (· ∈ L) w := by
  obtain ⟨r, rr, kr⟩ := (group_totOk g).finter name x y (fu_of g no fx hx) (fu_of g no fy hy)
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [rr n] at run; cases run
  exact (kr kw).2.2

/-- Inclusion checks answer true on included semantic types, when the checks below the seen set are complete. -/
theorem edsub_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S)
    (IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
      CompAt Nd L N exp (K' + 12) S')
    {a b : Term} (ha : ELd FunTop Nd L N a) (hb : ELd FunTop Nd L N b) {M : Nat} (hM : K' + 16 ≤ M)
    (incl : ∀ w, gdw (E0 Nd L N) Nd exp a w → gdw (E0 Nd L N) Nd exp b w) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D M) a b (.map S) = .ok (.atom "true") := by
  by_cases tb : b = .atom "term"
  · subst tb
    rcases ha.2 with rfl | mn | ⟨A, rfl, sA⟩
    · exact edsub_term_right _ _ (Or.inl rfl)
    · obtain ⟨k, x, S', e⟩ := no.shape a mn; rw [e]; exact edsub_node_term _ _
    · exact edsub_term_right _ _ (Or.inr ⟨A, rfl, sA.static⟩)
  obtain ⟨A, uA, sA, eA, hA⟩ := eld_unfH g no ha
  obtain ⟨B, uB, sB, eB, hB⟩ := eld_unfH g no hb
  rw [unf_edsub _ (uA M (by omega)) (uB M (by omega)) tb sA.static sB.static, edsub_walk _ A B _ sA.static]
  refine iterator_subS (D M) B (.map S) (mapEntries A) fun e me => ?_
  have hx := mapLookup_of_mem_mapEntries me
  obtain ⟨name, -, key⟩ := sA.keys e.1 (by simp [hx])
  rw [key] at hx ⊢
  have fx := sA.fields name e.2 hx
  have hxH := hashD_mapLookup (hashD_map.mp hA) hx
  cases hy : mapLookup B (.atom name) with
  | none =>
    refine Or.inr ⟨hy, kind_comp g no hK ops dops jops hS IH fx hxH (fun w h => ?_) hM⟩
    have := (eB w).mp (incl w ((eA w).mpr (keyDen_map g no hx h)))
    rw [gdw_map_iff g no, (keyDen_kind no h).1, hy, dn_none] at this
    cases this
  | some y =>
    have fy := sB.fields name y hy
    have hyH := hashD_mapLookup (hashD_map.mp hB) hy
    obtain ⟨w', run, k, sem⟩ := fieldC_diff (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (groupOps no 1)
      no.fn.ops (m := M) (by omega) fx fy
    refine Or.inl ⟨y, w', hy, run, ?_⟩
    cases kw : kept (.atom name, w')
    · rcases kept_of_ne kw with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (kind_comp g no hK ops dops jops hS IH (k kw).1
        (diff_hash g no fx fy hxH hyH (by omega) run kw) (fun v h => ?_) hM))
      obtain ⟨hn, hd⟩ := keyDen_kind no h
      have hs := sem (gptW (E0 Nd L N) Nd exp v).1.2 (by rw [← hn]; exact (gptW (E0 Nd L N) Nd exp v).2.2)
      rw [keptO_true kw, hd] at hs
      have dx : dn name (some e.2) (gptW (E0 Nd L N) Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some e.2) (gptW (E0 Nd L N) Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      have inA : gdw (E0 Nd L N) Nd exp a v := (eA v).mpr (by rw [gdw_map_iff g no, hn, hx]; exact dx)
      have := (eB v).mp (incl v inA)
      rw [gdw_map_iff g no, hn, hy] at this
      rw [this] at hs
      simp at hs

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- Disjointness checks answer true on disjoint semantic types, when the checks below the seen set are complete. -/
theorem disj_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S)
    (IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
      CompAt Nd L N exp (K' + 12) S')
    {a b : Term} (ha : ELd FunTop Nd L N a) (hb : ELd FunTop Nd L N b) {M : Nat} (hM : K' + 22 ≤ M)
    (disj : ∀ w, gdw (E0 Nd L N) Nd exp a w → gdw (E0 Nd L N) Nd exp b w → False) :
    Elixir.Module.Types.Descr.«disjoint_seen?/3» (D M) a b (.map S) = .ok (.atom "true") := by
  have viaInter : (Elixir.Module.Types.Descr.«bare_intersection/2» (D M) a b).bind
      (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D M) c (.map S)) = .ok (.atom "true") := by
    obtain ⟨c, hc, runc, semc⟩ := eld_inter g no ha hb
    rw [runc M (by omega)]
    exact empty_comp g no hK ops dops jops hS IH hc (by omega) fun w h => disj w ((semc w).mp h).1 ((semc w).mp h).2
  rcases ha.2 with rfl | mn | ⟨A, rfl, sA⟩
  · rw [disj_seen_nonmap_l _ _ _ (fun X h => by cases h)]; exact viaInter
  · obtain ⟨k, x, S', e⟩ := no.shape _ mn
    rw [disj_seen_nonmap_l _ _ _ (fun X h => by rw [e] at h; cases h)]; exact viaInter
  rcases hb.2 with rfl | mn | ⟨B, rfl, sB⟩
  · rw [disj_seen_nonmap_r _ _ _ (fun X h => by cases h)]; exact viaInter
  · obtain ⟨k, x, S', e⟩ := no.shape _ mn
    rw [disj_seen_nonmap_r _ _ _ (fun X h => by rw [e] at h; cases h)]; exact viaInter
  have hA := hashD_map.mp ha.1
  have hB := hashD_map.mp hb.1
  have calls : ∀ {X Y : List (Term × Term)}, DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N))
      (MField (E0 Nd L N)) X → DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) Y →
      HashDE N (· ∈ L) X → HashDE N (· ∈ L) Y →
      (∀ w, gdw (E0 Nd L N) Nd exp (.map X) w → gdw (E0 Nd L N) Nd exp (.map Y) w → False) →
      ∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y → ∀ d', K' + 16 ≤ d' → DisjAll d' (.map S) e.1 e.2 y := by
    intro X Y sX sY hX hY dXY e me y hy d' hd
    have hx := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, key⟩ := sX.keys e.1 (by simp [hx])
    rw [key] at hx hy ⊢
    have fx := sX.fields name e.2 hx
    have fy := sY.fields name y hy
    have hxH := hashD_mapLookup hX hx
    have hyH := hashD_mapLookup hY hy
    refine ⟨fun lz => ?_, fun lz => ?_⟩
    · refine lazy_disj_comp g no hK ops dops jops hS IH fx fy (by rcases lz with h | h | h <;>
        simp only [Term.atom.injEq] at h <;> simp [h]) hxH hyH (fun v h => ?_) hd
      rcases h with ⟨mk, -⟩ | ⟨K₁, z, e', -⟩ | ⟨K₁, x₁, y₁, e', hn, dx, dy⟩
      · obtain ⟨k, z, S', e''⟩ := no.shape _ mk; simp [disjKey] at e''
      · simp [disjKey] at e'
      · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
          and_true, true_and] at e'
        obtain ⟨rfl, rfl, rfl⟩ := e'
        exact dXY v (keyDen_map g no hx (Or.inr (Or.inl ⟨_, _, rfl, hn, dx⟩)))
          (keyDen_map g no hy (Or.inr (Or.inl ⟨_, _, rfl, hn, dy⟩)))
    · obtain ⟨w', run, k, sem⟩ := fieldC_inter (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (groupOps no 1)
        no.fn.ops (m := d') (by omega) fx fy
      refine ⟨w', run, ?_⟩
      cases kw : kept (.atom name, w')
      · exact Or.inl rfl
      · refine Or.inr (kind_comp g no hK ops dops jops hS IH (k kw).1
          (inter_hash g no fx fy hxH hyH (by omega) run kw) (fun v h => ?_) (by omega))
        obtain ⟨hn, hd⟩ := keyDen_kind no h
        have hs := sem (gptW (E0 Nd L N) Nd exp v).1.2 (by rw [← hn]; exact (gptW (E0 Nd L N) Nd exp v).2.2)
        rw [keptO_true kw, hd] at hs
        have dx : dn name (some e.2) (gptW (E0 Nd L N) Nd exp v).1.2 = Bool.true := by
          cases h₁ : dn name (some e.2) (gptW (E0 Nd L N) Nd exp v).1.2
          · rw [h₁] at hs; simp at hs
          · rfl
        have dy : dn name (some y) (gptW (E0 Nd L N) Nd exp v).1.2 = Bool.true := by
          cases h₁ : dn name (some y) (gptW (E0 Nd L N) Nd exp v).1.2
          · rw [h₁] at hs; simp at hs
          · rfl
        exact dXY v (by rw [gdw_map_iff g no, hn, hx]; exact dx) (by rw [gdw_map_iff g no, hn, hy]; exact dy)
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  rw [disj_seen_maps _ _ _ _ sA.static sB.static, Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def]
  by_cases gt : sa > sb
  · have walk := iter_disj_false_seen (K' + 16) A (.map S) (mapEntries B) (descrC_keys sB)
      (calls sB sA hB hA fun w h₁ h₂ => disj w h₂ h₁) M (by have := descrC_six sB; omega)
    simp [hsa, hsb, gt, Erlang.maps.«iterator/1»]
    rw [walk]
    rfl
  · have walk := iter_disj_false_seen (K' + 16) B (.map S) (mapEntries A) (descrC_keys sA) (calls sA sB hA hB disj) M
      (by have := descrC_six sA; omega)
    simp [hsa, hsb, gt, Erlang.maps.«iterator/1»]
    rw [walk]
    rfl

/-- The checks of the semantic types of a group are complete at seen sets whose keys hold no values. -/
theorem comp_all {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') :
    ∀ S, AllEmpty Nd L N exp S → CompAt Nd L N exp (K' + 12) S := by
  suffices h : ∀ n S, left (univ Nd L N) S ≤ n → AllEmpty Nd L N exp S → CompAt Nd L N exp (K' + 12) S from
    fun S hS => h _ S (Nat.le_refl _) hS
  intro n
  induction n with
  | zero =>
    intro S hl hS
    have IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
        CompAt Nd L N exp (K' + 12) S' := fun S' _ lt => absurd lt (by omega)
    exact ⟨fun a m ha hm none => empty_transfer ops ha S (M := m + 22) (by omega)
        (empty_comp g no hK ops dops jops hS IH ha (by omega) none) (by omega),
      fun a b m ha hb hm incl => by
        obtain ⟨s, rs⟩ := ops.sub ha hb S
        have e := (rs (m + 22) (by omega)).symm.trans (edsub_comp g no hK ops dops jops hS IH ha hb (by omega) incl)
        rw [rs m (by omega)]; cases s <;> simp_all [boolAtom],
      fun a b m ha hb hm d => by
        obtain ⟨s, rs⟩ := jops.disj ha hb S
        have e := (rs (m + 22) (by omega)).symm.trans (disj_comp g no hK ops dops jops hS IH ha hb (by omega) d)
        have r := rs m (by omega)
        dsimp only at r
        rw [r]; cases s <;> simp_all [boolAtom]⟩
  | succ n ih =>
    intro S hl hS
    have IH : ∀ S', AllEmpty Nd L N exp S' → left (univ Nd L N) S' < left (univ Nd L N) S →
        CompAt Nd L N exp (K' + 12) S' := fun S' hS' lt => ih S' (by omega) hS'
    exact ⟨fun a m ha hm none => empty_transfer ops ha S (M := m + 22) (by omega)
        (empty_comp g no hK ops dops jops hS IH ha (by omega) none) (by omega),
      fun a b m ha hb hm incl => by
        obtain ⟨s, rs⟩ := ops.sub ha hb S
        have e := (rs (m + 22) (by omega)).symm.trans (edsub_comp g no hK ops dops jops hS IH ha hb (by omega) incl)
        rw [rs m (by omega)]; cases s <;> simp_all [boolAtom],
      fun a b m ha hb hm d => by
        obtain ⟨s, rs⟩ := jops.disj ha hb S
        have e := (rs (m + 22) (by omega)).symm.trans (disj_comp g no hK ops dops jops hS IH ha hb (by omega) d)
        have r := rs m (by omega)
        dsimp only at r
        rw [r]; cases s <;> simp_all [boolAtom]⟩

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The emptiness, inclusion, and disjointness checks of the semantic types of a group are exact at every seen set
whose keys hold no values, the empty one included: the element types of a group are exact element types. -/
theorem group_exact {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S) :
    ElemSemS (ELd FunTop Nd L N) (K' + 12) GW (gdw (E0 Nd L N) Nd exp) (· = S) ∧
      ElemDisjSem (ELd FunTop Nd L N) (K' + 12) GW (gdw (E0 Nd L N) Nd exp) (· = S) :=
  exactAt g no hK ops dops jops hS (comp_all g no hK ops dops jops S hS)

/-- With no seen set, the checks of the semantic types of a group are exact. -/
theorem group_exact_nil {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') :
    ElemSemS (ELd FunTop Nd L N) (K' + 12) GW (gdw (E0 Nd L N) Nd exp) (· = []) ∧
      ElemDisjSem (ELd FunTop Nd L N) (K' + 12) GW (gdw (E0 Nd L N) Nd exp) (· = []) :=
  group_exact g no hK ops dops jops allEmpty_nil

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- `subtype?/3` decides inclusion of the semantic types of a group at seen sets whose keys hold no values. -/
theorem gsub_exact {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {S : List (Term × Term)}
    (hS : AllEmpty Nd L N exp S) {a b : Term} (ha : ELd FunTop Nd L N a) (hb : ELd FunTop Nd L N b) {m : Nat}
    (hm : K' + 12 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw (E0 Nd L N) Nd exp a w → gdw (E0 Nd L N) Nd exp b w := by
  obtain ⟨A, uA, sA, eA, hA⟩ := eld_unfH g no ha
  obtain ⟨B, uB, sB, eB, hB⟩ := eld_unfH g no hb
  rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) sA.static sB.static] at run
  have semS := (group_exact g no hK ops dops jops hS).1
  rw [semS.static_sub (a := .map A) (b := .map B) ⟨hA, Or.inr (Or.inr ⟨A, rfl, sA⟩)⟩
    ⟨hB, Or.inr (Or.inr ⟨B, rfl, sB⟩)⟩ rfl hm run]
  exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩

end

end Elixir.STTDescrProofsTest.Nest
