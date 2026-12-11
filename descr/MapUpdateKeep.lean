module

public import Erlang.program
public import FunctionApply
public import MapPutDomainBase

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The operation of `:keep` and `:reject` of a constant. -/
abbrev keepOp (v : Term) (keep : Bool) : Term := .tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep]

/-- Keys some map of the lines lacks. -/
def Lacking (den : Term → V → Prop) (lines : List Term) (a : String) : Prop := ∃ L ∈ lines, LongM den L a none

/-- The maps of an update at a key with `:keep` or `:reject`: those whose key held a value, with a value of the type,
and with `:keep`, those without the key. -/
def KeepSem (den : Term → V → Prop) (v : Term) (keep : Bool) (lines : List Term) (a : String) (w : MW V) : Prop :=
  (PutAt den v a w ∧ ∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
    (keep = Bool.true ∧ w (.atom a) = none ∧ ∃ L ∈ lines, InMLine den L w)

-- end dnf_keep_old

end


section
variable {t : Term} {n : Nat}

/-- The required atoms of the split of a static key type are distinct. -/
theorem split_nodup {Y : List (Term × Term)} (hY : DE (level t n).E (.map Y)) {m : Nat} {rs : List Term} {neg : Term}
    {ds : List Term}
    (h : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.map Y) = .ok (splitT rs neg ds)) :
    rs.Nodup := by
  have st := (de_map hY).static
  rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def] at h
  cases ha : mapLookup Y (.atom "atom") with
  | none =>
    simp [getMapKeys_single, st, ha, splitT] at h
    cases hd : Elixir.Module.Types.Descr.«to_domain_keys/1» (D (m + 1)) (.map Y) with
    | error e => rw [hd] at h; cases h
    | ok x =>
      rw [hd] at h
      simp only [Lynx.Except.ok_bind, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h
      have e := list_inj (show Term.list [] = Term.list rs from h.1)
      subst e; simp
  | some x =>
    obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom ((de_map hY).fields _ _ ha)
    cases pos
    · simp [getMapKeys_single, st, ha, splitT] at h
      cases hd : Elixir.Module.Types.Descr.«to_domain_keys/1» (D (m + 1)) (.map Y) with
      | error e => rw [hd] at h; cases h
      | ok x =>
        rw [hd] at h
        simp only [Lynx.Except.ok_bind, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h
        have e := list_inj (show Term.list [] = Term.list rs from h.1)
        subst e; simp
    · simp [getMapKeys_single, st, ha, splitT, Erlang.sets.«to_list/1», Erlang.maps.«keys/1»] at h
      cases hd : Elixir.Module.Types.Descr.«to_domain_keys/1» (D (m + 1)) (.map Y) with
      | error e => rw [hd] at h; cases h
      | ok x =>
        rw [hd] at h
        simp only [Lynx.Except.ok_bind, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h
        have e := list_inj h.1
        subst e
        refine List.Pairwise.map _ (fun a b ne eq => ne ?_) (mapEntries_distinct S)
        rw [eq]; exact Lynx.Term.compareExact_self _

end


section
variable {t : Term} {n : Nat}

theorem atoms_compare_eq : ∀ (A B : List String),
    Term.compare (Term.fuel (Term.list (A.map Term.atom)) (Term.list (B.map Term.atom))) (Term.list (A.map Term.atom))
      (Term.list (B.map Term.atom)) = .eq → A = B
  | [], [] => fun _ => rfl
  | [], b :: B => fun h => by rw [Lynx.Term.compare_step] at h; simp [Term.list, Lynx.Term.Compare.compareStep] at h
  | a :: A, [] => fun h => by rw [Lynx.Term.compare_step] at h; simp [Term.list, Lynx.Term.Compare.compareStep] at h
  | a :: A, b :: B => fun h => by
    rw [Lynx.Term.compare_step] at h
    simp [Term.list, Lynx.Term.Compare.compareStep] at h
    rw [h.1, atoms_compare_eq A B h.2]

theorem member_true {x : Term} : ∀ {ys : List Term}, x ∈ ys → Erlang.lists.«member/2» x (Term.list ys) = .ok Term.true
  | y :: ys, h => by
    rw [Erlang.lists.«member/2».eq_def]
    simp only
    by_cases e : Term.compareExact (Term.fuel x y) x y = .eq
    · simp [e]
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd (Lynx.Term.compareExact_self _) e
      · simp [e, member_true h]

theorem all_in_true {xs ys : List Term} (h : ∀ x ∈ xs, x ∈ ys) :
    Elixir.STTDescrProofsTest.«all_in?/2» (Term.list xs) (Term.list ys) = .ok (.atom "true") := by
  induction xs with
  | nil => simp [Elixir.STTDescrProofsTest.«all_in?/2»]
  | cons x xs ih =>
    rw [Elixir.STTDescrProofsTest.«all_in?/2».eq_def]
    simp [member_true (h x List.mem_cons_self), Term.true] at ih ⊢
    exact ih fun y my => h y (List.mem_cons_of_mem _ my)

/-- Permutations are `permutation?/2`. -/
theorem permutation_true {xs ys : List Term} (h : xs.Perm ys) :
    Elixir.STTDescrProofsTest.«permutation?/2» (Term.list xs) (Term.list ys) = .ok (.atom "true") := by
  simp [Elixir.STTDescrProofsTest.«permutation?/2», h.length_eq, Erlang.erlang.«==/2»,
    all_in_true fun x mx => h.mem_iff.mp mx, all_in_true fun x mx => h.mem_iff.mpr mx, Lynx.Except.andAlso]

theorem mt_of_pt (q : PN t n) (hq : q.1.1 = "map") :
    ∃ w, (∀ Z' : List (Term × Term), denD (.map Z') q ↔ MT t n Z' w) := pt_map q hq

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- Updates with a constant field: a type, whether it is optional, and what to do with absent keys. -/
abbrev cOp (nt : Term) (nopt : Bool) (md : String) : Term :=
  .tuple #[.tuple #[.atom "constant", .tuple #[nt, boolAtom nopt]], .atom md]

/-- The modes of updates. -/
def Mode (md : String) : Prop := md = "force" ∨ md = "keep" ∨ md = "reject"

section
variable {nd : Term} {E E' Ty C : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The new field of an update of a key whose old field allows `Old`: the new field where the key held a value,
and where it was absent, the new field when forcing or absence when keeping. -/
def NewF (den : Term → V → Prop) (nt : Term) (nopt : Bool) (md : String) (Old : Option V → Prop) (o : Option V) : Prop :=
  ((∃ x, Old (some x)) ∧ ((o = none ∧ nopt = Bool.true) ∨ ∃ x, o = some x ∧ den nt x)) ∨
    (Old none ∧ ((md = "force" ∧ ((o = none ∧ nopt = Bool.true) ∨ ∃ x, o = some x ∧ den nt x)) ∨
      (md = "keep" ∧ o = none)))

theorem update_field_gen (ef : LC E E' Ty V den K) {m : Nat} (hm : K ≤ m) {nt : Term} (hnt : E nt) (nopt : Bool)
    {md : String} (hmd : Mode md) {old : Term} (ho : FieldValue E old) :
    ∃ F, Elixir.Module.Types.Descr.«map_update_field/2» (D m) old (cOp nt nopt md) = .ok F ∧ FieldValue E' F ∧
      ∀ o, FieldSem den F o ↔ NewF den nt nopt md (FieldSem den old) o := by
  obtain ⟨t, opt, rfl, ht⟩ := ho
  obtain ⟨e, re, se⟩ := ef.empty1 (m := m) hm ht
  have nn : ∀ x, ¬den (.map []) x := fun x h => ef.den_none x h
  -- The present part and the absent part.
  let pt : Term := if e then .map [] else nt
  let po : Bool := if e then Bool.false else nopt
  let at' : Term := if opt ∧ md = "force" then nt else .map []
  let ao : Bool := if opt ∧ md = "force" then nopt else if opt ∧ md = "keep" then Bool.true else Bool.false
  have hpt : E pt := by by_cases h : e = Bool.true <;> simp [pt, h, ef.none, hnt]
  have hat : E at' := by by_cases h : opt = Bool.true ∧ md = "force" <;> simp only [at', h] <;> simp [ef.none, hnt]
  obtain ⟨F, hF, rF, sF⟩ := field_opt_union_val (den := den) (oa := ef.optAt _) (m := m) hm (f₁ := .tuple #[pt, boolAtom po])
    (f₂ := .tuple #[at', boolAtom ao]) rfl rfl hpt hat []
  refine ⟨_, ?_, ⟨F, po || ao, rfl, hF⟩, fun o => ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_update_field/2»
    simp only [Elixir.Module.Types.Descr.«map_update_apply_callback/3», re, Lynx.Except.ok_bind]
    rcases hmd with rfl | rfl | rfl <;> cases e <;> cases opt <;> cases nopt <;>
      simp [Lynx.Term.isMember, boolAtom, Erlang.program.«Elixir.Module.Types.Descr:-map_update_field/2-fun-0-/2».pure,
        Elixir.Module.Types.Descr.«-map_update_field/2-fun-0-/3», pt, at', po, ao] at rF ⊢ <;> exact rF
  · have ne : (∃ x, FieldSem den (.tuple #[t, boolAtom opt]) (some x)) ↔ e = Bool.false := by
      simp only [fieldSem_mk, reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or]
      constructor
      · rintro ⟨x, hx⟩; cases e; rfl; exact absurd hx (se.mp rfl x)
      · intro h; subst h
        exact Classical.byContradiction fun nx => by
          have := se.mpr fun y hy => nx ⟨y, hy⟩; cases this
    have abs : FieldSem den (.tuple #[t, boolAtom opt]) none ↔ opt = Bool.true := by simp [fieldSem_mk]
    rw [sF, NewF, ne, abs]
    simp only [fieldSem_mk]
    rcases hmd with rfl | rfl | rfl <;> cases e <;> cases opt <;> cases nopt <;>
      simp [pt, po, at', ao, nn]

/-- The values an update puts at the keys of a kind: the new type, when forcing or when some line's tag gives the
kind a value. -/
def NewDom (den : Term → V → Prop) (lines : List Term) (nt : Term) (md : String) (kind : String) (x : V) : Prop :=
  den nt x ∧ (md = "force" ∨ ∃ L ∈ lines, ∃ y, LineTag den L kind y)

/-- What the tag of the box allows at the keys of a kind, for any constant update. -/
def BoxTagG (den : Term → V → Prop) (lines : List Term) (nt : Term) (md : String) (Ds : List String) (kind : String)
    (x : V) : Prop :=
  (∃ L ∈ lines, LineTag den L kind x) ∨ (kind ∈ Ds ∧ NewDom den lines nt md kind x)

/-- Kinds whose update field is not empty. -/
def DomNE (den : Term → V → Prop) (lines : List Term) (nt : Term) (nopt : Bool) (md : String) (kind : String) : Prop :=
  md = "keep" ∨ ((md = "force" ∨ ∃ L ∈ lines, ∃ y, LineTag den L kind y) ∧ (nopt = Bool.true ∨ ∃ x, den nt x))

/-- A domain update of `map_update_box/6`: an updated kind whose new field is not empty, the type the lines give it,
and the new type. -/
def DomUpdG (E : Term → Prop) (den : Term → V → Prop) (lines : List Term) (nt : Term) (nopt : Bool) (md : String)
    (Ds : List String) (u : Term) : Prop :=
  ∃ d o t, u = .tuple #[.atom d, o, t] ∧ d ∈ Ds ∧ DomNE den lines nt nopt md d ∧ E o ∧ E t ∧
    (∀ x, den o x ↔ ∃ L ∈ lines, LineTag den L d x) ∧ ∀ x, den t x ↔ NewDom den lines nt md d x

/-- An updated named key, for any constant update: the old field, as the lines hold it, and the new one. -/
def KeyUpdG (E : Term → Prop) (den : Term → V → Prop) (lines : List Term) (nt : Term) (nopt : Bool) (md : String)
    (s : String) (q : Term) : Prop :=
  ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldValue E old ∧ (∀ o, FieldSem den old o ↔ ∃ L ∈ lines, LongM den L s o) ∧
    FieldValue E new ∧ ∀ o, FieldSem den new o ↔ NewF den nt nopt md (FieldSem den old) o

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E E' Ty C : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem req_fields_any {l : List (Term × Term)} (hl : ∀ e ∈ l, FieldValue E e.2) (m : Nat) :
    ∃ b : Bool, Erlang.lists.«any/2» (D m) (.function false "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-1-" 1 #[])
      (fieldsTerm l) = .ok (boolAtom b) ∧ (b = Bool.true ↔ ¬OptFields l) := by
  classical
  let res : Term → Bool := fun x => decide (∃ k t, x = .tuple #[k, .tuple #[t, .atom "false"]])
  have := any_list (D m) "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-1-" #[] res
    (l.map fun e => .tuple #[e.1, e.2]) (fun x mx => by
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
      obtain ⟨t, o, he, -⟩ := hl e me
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_present?/3-fun-1-/1».pure]
      cases o <;> simp [Elixir.Module.Types.Descr.«-map_update_present?/3-fun-1-/1», he, boolAtom,
        Erlang.erlang.«not/1», res])
  refine ⟨_, this, ?_⟩
  simp only [List.any_eq_true, List.mem_map, OptFields, Classical.not_forall, res, decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨e, me, rfl⟩, k, t, he⟩
    simp only [Term.tuple.injEq] at he
    refine ⟨e, me, fun ⟨ty, h⟩ => ?_⟩
    have := congrArg (fun a : Array Term => a[1]?) he
    simp [h] at this
  · rintro ⟨e, me, h⟩
    obtain ⟨t, o, he, -⟩ := hl e me
    cases o
    · exact ⟨_, ⟨e, me, rfl⟩, e.1, t, by rw [he]; rfl⟩
    · exact absurd ⟨t, he⟩ h

/-- The check of `map_update_present?/3` keeping absent keys: whether no line holds the empty map. -/
theorem allNE_gen {m : Nat} (lines : List Term) (hl : ∀ L ∈ lines, MLine E L) :
    ∃ b : Bool, Erlang.lists.«all/2» (D (m + 3)) (.function false "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-4-" 1 #[])
      (Term.list lines) = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∀ L ∈ lines, ¬InMLine den L wNone) := by
  · obtain ⟨b, rb, sb⟩ := all_sem (K' := 2) "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-4-" #[] lines
      (m := m + 3) (by omega) (fun L => ¬InMLine den L wNone)
      (fun m x => Elixir.Module.Types.Descr.«-map_update_present?/3-fun-4-/1» (D m) x)
      (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_present?/3-fun-4-/1».pure])
      (fun L mL => by
        obtain ⟨tag, l, negs, rfl, -, sl, sn⟩ := hl L mL
        -- Literals of optional fields hold the empty map.
        have optAll : ∀ (l' : List (Term × Term)), FieldsV E l' → ∀ m, ∃ c : Bool,
            Erlang.lists.«all/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr"
              "-map_update_present?/3-fun-2-" 1 #[]) (fieldsTerm l') = .ok (boolAtom c) ∧ (c = Bool.true ↔ OptFields l') := by
          intro l' sl' m
          obtain ⟨c, rc, sc⟩ := all_sem (K' := 0) "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-2-" #[]
            (l'.map fun e => .tuple #[e.1, e.2]) (m := m + 1) (by omega)
            (fun x => ∃ k ty, x = .tuple #[k, .tuple #[ty, .atom "true"]])
            (fun _ x => Elixir.Module.Types.Descr.«-map_update_present?/3-fun-2-/1» x)
            (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_present?/3-fun-2-/1».pure])
            (fun x mx => by
              obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
              obtain ⟨ty, o, he, -⟩ := (sl'.1 e me).2
              refine ⟨o, fun _ _ => by simp [Elixir.Module.Types.Descr.«-map_update_present?/3-fun-2-/1», he], ?_⟩
              cases o <;> simp [he, boolAtom])
          refine ⟨c, rc, ?_⟩
          rw [sc]
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OptFields]
          constructor
          · intro h e me
            obtain ⟨k, ty, he⟩ := h e me
            simp only [Term.tuple.injEq] at he
            have := congrArg (fun a : Array Term => a[1]?) he
            simp at this
            exact ⟨ty, this⟩
          · intro h e me
            obtain ⟨ty, he⟩ := h e me
            exact ⟨e.1, ty, by rw [he]⟩
        classical
        refine ⟨decide (¬InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) wNone), fun m hm1 => ?_,
          by simp⟩
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        obtain ⟨c, rc, sc⟩ := any_sem (m := m + 2) "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-3-" #[]
          (fun N => NSem den N wNone) negs (fun N mN => by
            obtain ⟨k, tag', l', rfl, -, sl'⟩ := sn N mN
            obtain ⟨c, rc, sc⟩ := optAll l' sl' m
            refine ⟨c, ?_, sc.trans ?_⟩
            · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_present?/3-fun-3-/1».pure]
              simpa [Elixir.Module.Types.Descr.«-map_update_present?/3-fun-3-/1»] using rc
            · rw [← msem_none (den := den) (tag := tag') sl']
              exact ⟨fun h => ⟨k, tag', l', rfl, h⟩, fun ⟨k', t', l'', e, h⟩ => by
                obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
                cases e₂; rw [fieldsTerm_inj e₃]; exact h⟩)
        obtain ⟨r, rr, sr⟩ := req_fields_any (fun e me => (sl.1 e me).2) (m + 2)
        have eq : (r || c) = decide (¬InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) wNone) := by
          rw [inMLine_iff, msem_none (den := den) (tag := tag) sl]
          cases r <;> cases c <;> simp_all
        rw [← eq]
        simp only [Elixir.Module.Types.Descr.«-map_update_present?/3-fun-4-/1», Lynx.Except.orElse, pure_bind]
        erw [rr]
        cases r
        · simp only [boolAtom, Bool.false_eq_true, ↓reduceIte]
          erw [rc]
          cases c <;> rfl
        · rfl)
    exact ⟨b, rb, sb⟩

/-- `map_update_present?/3` for any constant update: when keeping, whether no update removes all values and no line
holds the empty map; otherwise, whether some update gives a value. -/
theorem present_gen (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine C L) (nt : Term) (nopt : Bool) {md : String} (hmd : Mode md) (ups : List Term)
    (hu : ∀ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ E o ∧ E n) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«map_update_present?/3» (D (m + 3)) (cOp nt nopt md) (Term.list lines)
        (Term.list ups) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ (md = "keep" → (¬∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ (∀ x, ¬den n x) ∧ ∃ x, den o x) ∧
          ∀ L ∈ lines, ¬InMLine den L wNone) ∧ (md ≠ "keep" → ∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ ∃ x, den n x)) := by
  by_cases mk : md = "keep"
  · subst mk
    obtain ⟨a, ra, sa⟩ := any_sem (m := m + 3) "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-0-" #[]
      (fun p => ∃ o n, p = .tuple #[o, n] ∧ (∀ x, ¬den n x) ∧ ∃ x, den o x) ups (fun p mp => by
        obtain ⟨o, n, rfl, ho, hn⟩ := hu p mp
        obtain ⟨en, ren, sen⟩ := ef.empty1 (m := m + 2) (by omega) hn
        obtain ⟨eo, reo, seo⟩ := ef.empty1 (m := m + 2) (by omega) ho
        have neo : eo = Bool.false ↔ ∃ x, den o x := by
          constructor
          · intro h; subst h
            exact Classical.byContradiction fun nx => by have := seo.mpr fun y hy => nx ⟨y, hy⟩; cases this
          · rintro ⟨x, hx⟩; cases eo; rfl; exact absurd hx (seo.mp rfl x)
        refine ⟨en && !eo, ?_, ?_⟩
        · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_present?/3-fun-0-/1».pure]
          cases en <;> cases eo <;>
            simp [Elixir.Module.Types.Descr.«-map_update_present?/3-fun-0-/1», ren, reo, Lynx.Except.andAlso,
              Erlang.erlang.«not/1», boolAtom]
        · rw [Bool.and_eq_true, Bool.not_eq_true', neo, sen]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨o, n, rfl, h1, h2⟩
          · rintro ⟨o', n', e', h1, h2⟩
            obtain ⟨rfl, rfl⟩ : o' = o ∧ n' = n := by simp at e'; exact ⟨e'.1.symm, e'.2.symm⟩
            exact ⟨h1, h2⟩)
    obtain ⟨b, rb, sb⟩ := allNE_gen (den := den) (m := m) lines hl
    cases a
    · refine ⟨b, ?_, ?_⟩
      · simp [Elixir.Module.Types.Descr.«map_update_present?/3», ra, boolAtom, rb]
      · rw [sb]
        have : ¬∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ (∀ x, ¬den n x) ∧ ∃ x, den o x := fun h => by
          have := sa.mpr h; cases this
        simp [this]
    · refine ⟨Bool.false, ?_, ?_⟩
      · simp [Elixir.Module.Types.Descr.«map_update_present?/3», ra, boolAtom]
      · constructor
        · intro h; cases h
        · intro h; exact absurd (sa.mp rfl) (h.1 rfl).1
  · have hmd' : md = "force" ∨ md = "reject" := by
      rcases hmd with h | h | h
      · exact Or.inl h
      · exact absurd h mk
      · exact Or.inr h
    obtain ⟨b, rb, sb⟩ := present_any ef (m := m + 2) (by omega)
      (.tuple #[.atom "constant", .tuple #[nt, boolAtom nopt]]) md hmd' (Term.list lines) ups
      (fun p mp => let ⟨o, n, e, _, hn⟩ := hu p mp; ⟨o, n, e, hn⟩)
    refine ⟨b, rb, ?_⟩
    rw [sb]
    simp [mk]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E E' Ty C : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem box_filter_gen (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) {lines : List Term} {nt : Term} {nopt : Bool} {md : String} {ks : List String}
    (Q : List Term) (uQ : ∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpdG E den lines nt nopt md s q) :
    ∃ Q', Erlang.lists.«filter/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-5-" 1 #[])
        (Term.list Q) = .ok (Term.list Q') ∧ Q'.Sublist Q ∧
      (∀ q ∈ Q, (∃ o, FieldSem den (updNew q) o) → q ∈ Q') ∧ ∀ q ∈ Q', ∃ o, FieldSem den (updNew q) o := by
  classical
  let res : Term → Bool := fun q => decide (∃ o, FieldSem den (updNew q) o)
  refine ⟨Q.filter res, filter_list _ _ _ _ res Q fun q mq => ?_, List.filter_sublist,
    fun q mq h => List.mem_filter.mpr ⟨mq, by simp [res, h]⟩, fun q mq => by
      have := (List.mem_filter.mp mq).2; simpa [res] using this⟩
  obtain ⟨s, -, old, new, rfl, -, -, hnew, -⟩ := uQ q mq
  obtain ⟨b, rb, sb⟩ := field_empty_valB ef hnew
  have rb := rb _ hm
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-5-/1».pure]
  simp only [Elixir.Module.Types.Descr.«-map_update_box/6-fun-5-/1», rb, Lynx.Except.ok_bind]
  cases b
  · have : ∃ o, FieldSem den new o := Classical.byContradiction fun h => by
      have := sb.mpr fun o ho => h ⟨o, ho⟩; cases this
    simp [Erlang.erlang.«not/1», boolAtom, res, updNew, this]
  · have : ¬∃ o, FieldSem den new o := fun ⟨o, ho⟩ => sb.mp rfl o ho
    simp [Erlang.erlang.«not/1», boolAtom, res, updNew, this]

/-- The fold of `map_update_box/6` storing a single update, when replacing: the new field. -/
theorem box_store_rep {m : Nat} {P : List (Term × Term)} (sP : FieldsV E P) {s : String} {old new : Term}
    (fnew : FieldValue E new) :
    ∃ P2, Erlang.lists.«foldl/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-11-" 2
        #[.atom "true"]) (fieldsTerm P) (Term.list [.tuple #[.atom s, old, new]]) = .ok (fieldsTerm P2) ∧ FieldsV E P2 ∧
      mapLookup P2 (.atom s) = some new ∧ ∀ s', s' ≠ s → mapLookup P2 (.atom s') = mapLookup P (.atom s') := by
  obtain ⟨P3, rP3, sP3, -, look3⟩ := store_val s fnew sP
  refine ⟨P3, ?_, sP3, by rw [look3]; simp, fun s' ne => by rw [look3]; simp [Ne.symm ne]⟩
  simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Erlang.lists.«foldl_1/3»,
    Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-11-/2».pure,
    Elixir.Module.Types.Descr.«-map_update_box/6-fun-11-/3», Lynx.Term.isMember, rP3]


/-- The maps of the box of an update, for any constant update: at each named key its old values, unless replaced,
or the new field of the updated keys, and at other keys what the tag of the box allows. -/
def BoxSynG (den : Term → V → Prop) (lines : List Term) (ks NK : List String) (R : String → Prop) (nt : Term)
    (nopt : Bool) (md : String) (Ds : List String) (w : MW V) : Prop :=
  (∀ s ∈ NK, (¬R s ∧ ∃ L ∈ lines, LongM den L s (w (.atom s))) ∨
      (s ∈ ks ∧ NewF den nt nopt md (fun o => ∃ L ∈ lines, LongM den L s o) (w (.atom s)))) ∧
  (∀ s, s ∉ NK → w (.atom s) = none ∨ ∃ x, w (.atom s) = some x ∧ BoxTagG den lines nt md Ds "atom" x) ∧
  ∀ k i, w (.dom k i) = none ∨ ∃ x, w (.dom k i) = some x ∧ BoxTagG den lines nt md Ds (domKind k) x

/-- Named keys whose update gives some field. -/
def KeyNE (den : Term → V → Prop) (lines : List Term) (ks NK : List String) (nt : Term) (nopt : Bool) (md : String)
    (s : String) : Prop :=
  s ∈ NK ∧ s ∈ ks ∧ ∃ o, NewF den nt nopt md (fun o => ∃ L ∈ lines, LongM den L s o) o

/-- Whether an update has old values or new values at a named key or a kind, with `A` on whether each is held. -/
def UpdHas (den : Term → V → Prop) (lines : List Term) (ks NK : List String) (nt : Term) (nopt : Bool) (md : String)
    (Ds : List String) (A : Prop → Prop → Prop) : Prop :=
  (∃ s, KeyNE den lines ks NK nt nopt md s ∧ A (∃ x, ∃ L ∈ lines, LongM den L s (some x))
      (∃ x, NewF den nt nopt md (fun o => ∃ L ∈ lines, LongM den L s o) (some x))) ∨
    ∃ d ∈ Ds, DomNE den lines nt nopt md d ∧ A (∃ x, ∃ L ∈ lines, LineTag den L d x) (∃ x, NewDom den lines nt md d x)

/-- Whether the box is among the updated maps: when keeping, no update removes the values of a key and no line holds
the empty map; otherwise, some update gives a value. -/
def BoxPresent (den : Term → V → Prop) (lines : List Term) (ks NK : List String) (nt : Term) (nopt : Bool)
    (md : String) (Ds : List String) : Prop :=
  (md = "keep" → ¬UpdHas den lines ks NK nt nopt md Ds (fun o n => o ∧ ¬n) ∧ ∀ L ∈ lines, ¬InMLine den L wNone) ∧
    (md ≠ "keep" → UpdHas den lines ks NK nt nopt md Ds (fun _ n => n))

/-- Keeping absent keys with no key or kind holding old or new values: the maps are unchanged. -/
def BoxSame (den : Term → V → Prop) (lines : List Term) (ks NK : List String) (nt : Term) (nopt : Bool)
    (md : String) (Ds : List String) : Prop :=
  md = "keep" ∧ ¬UpdHas den lines ks NK nt nopt md Ds (fun o n => o ∨ n)

/-- The maps `map_update_box/6` gives, for any constant update. -/
def BoxRes (den : Term → V → Prop) (lines : List Term) (ks AK NK : List String) (R : String → Prop) (nt : Term)
    (nopt : Bool) (md : String) (Ds : List String) (w : MW V) : Prop :=
  ((∃ s, KeyNE den lines ks NK nt nopt md s) ∨ ∃ d ∈ Ds, DomNE den lines nt nopt md d) ∧
    (BoxSame den lines ks NK nt nopt md Ds → ∃ L ∈ lines, InMLine den L w) ∧
    (¬BoxSame den lines ks NK nt nopt md Ds → BoxSynG den lines ks NK R nt nopt md Ds w ∧
      (BoxPresent den lines ks NK nt nopt md Ds →
        ((nopt = Bool.false ∧ md ≠ "keep" ∧ Ds.length ≠ 12) → ¬UnsetSemD den ks AK Ds nt w) ∧
        (¬(nopt = Bool.false ∧ md ≠ "keep" ∧ Ds.length ≠ 12) → w ≠ wNone)))

/-! `map_update_box/6` for any constant update (`cOp nt nopt md`: keeping, rejecting, forcing or deleting) over the
leveled classes (`MapPutDomain`), with the class of each result named. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

/-- The fold of `map_update_box/6` over the kinds of keys, for any constant update: the tag, and the updated
domains. -/
theorem box_domains_gen {n : Nat} (hn : K + 3 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) {nt : Term} (hnt : B nt) (nopt : Bool) {md : String} (hmd : Mode md)
    (Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hM : lines.length + 2 ≤ M) :
    ∃ T U, Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-7-" 2
          #[Term.list lines, Term.list (Ds.map Term.atom), cOp nt nopt md])
        (.tuple #[.atom "closed", .nil]) (Term.list (domainKinds.map Term.atom)) = .ok (.tuple #[T, Term.list U]) ∧
      LowTag (F (lines.length + 2)) T (.atom "zzz") ∧
      (∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ BoxTagG den lines nt md Ds kind x) ∧
      (∀ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ F (lines.length + 2) t) ∧
      ((∃ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ ∃ x, den t x) ↔ ∃ d ∈ Ds, ∃ x, NewDom den lines nt md d x) ∧
      (U ≠ [] ↔ ∃ d ∈ Ds, DomNE den lines nt nopt md d) ∧ (∀ u ∈ U, DomUpdG (F (lines.length + 2)) den lines nt nopt md Ds u) ∧
      (∀ d ∈ Ds, DomNE den lines nt nopt md d → ∃ u ∈ U, ∃ o t, u = .tuple #[.atom d, o, t]) := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => obT.den_none x h
  let R : List Term → Term → Prop := fun pre a => ∃ T U, a = .tuple #[T, Term.list U] ∧
    (∀ d', (∀ p ∈ pre, Term.compare (Term.fuel p d') p d' = .lt) → LowTag (F (lines.length + 2)) T d') ∧
    (∀ kind x, den (tagType T kind) x ↔ .atom kind ∈ pre ∧ BoxTagG den lines nt md Ds kind x) ∧
    (∀ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ F (lines.length + 2) t) ∧
    ((∃ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ ∃ x, den t x) ↔
      ∃ d ∈ Ds, .atom d ∈ pre ∧ ∃ x, NewDom den lines nt md d x) ∧
    (U ≠ [] ↔ ∃ d ∈ Ds, .atom d ∈ pre ∧ DomNE den lines nt nopt md d) ∧
    (∀ u ∈ U, DomUpdG (F (lines.length + 2)) den lines nt nopt md Ds u) ∧
    (∀ d ∈ Ds, .atom d ∈ pre → DomNE den lines nt nopt md d → ∃ u ∈ U, ∃ o t, u = .tuple #[.atom d, o, t])
  obtain ⟨r, ⟨T, U, rfl, low, sem, du, pu, ne, dg, cv⟩, run⟩ := foldl_prefix_at (m := n + 1) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-7-" #[Term.list lines, Term.list (Ds.map Term.atom), cOp nt nopt md] R
    (domainKinds.map Term.atom)
    (fun pre x rest a e ⟨T, U, ha, low, sem, du, pu, ne, dg, cv⟩ => by
      subst ha
      have mx : x ∈ domainKinds.map Term.atom := by rw [← e]; simp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mx
      have before : ∀ p ∈ pre, Term.compare (Term.fuel p (.atom d)) p (.atom d) = .lt := by
        have := kinds_sorted; rw [← e, List.pairwise_append] at this
        exact fun p mp => this.2.2 p mp _ List.mem_cons_self
      have notPre : Term.atom d ∉ pre := fun m => by
        have := before _ m
        rw [Lynx.Term.compare_self] at this
        cases this
      obtain ⟨old, rold, hold, sold⟩ := get_domain1 obT mono
        (fun g s => tagType_valueP (fT 0) (fN 0) (TagV.mono (fun _ h => inB h) g) s) (fN 0) (fun i hi => (ops [] i hi).toU) lines hl (by omega) d
      have rold := rold n (by omega)
      have pureE : ∀ a, (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-7-" 2
          #[Term.list lines, Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.atom d, a] =
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5» (D n) (Term.list lines) (Term.list (Ds.map Term.atom))
            (cOp nt nopt md) (.atom d) a := fun a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-7-/2».pure]
      -- The kind's new type and the updates, then the tag.
      have finish : ∀ type U', F (lines.length + 2) type → (∀ x, den type x ↔ den old x ∨ (d ∈ Ds ∧ NewDom den lines nt md d x)) →
          (∀ u ∈ U', ∃ d o t, u = .tuple #[d, o, t] ∧ F (lines.length + 2) t) →
          ((∃ u ∈ U', ∃ d o t, u = .tuple #[d, o, t] ∧ ∃ x, den t x) ↔
            (∃ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ ∃ x, den t x) ∨ (d ∈ Ds ∧ ∃ x, NewDom den lines nt md d x)) →
          (U' ≠ [] ↔ U ≠ [] ∨ (d ∈ Ds ∧ DomNE den lines nt nopt md d)) →
          (∀ u ∈ U', DomUpdG (F (lines.length + 2)) den lines nt nopt md Ds u) →
          (∀ d' ∈ Ds, .atom d' ∈ pre ++ [.atom d] → DomNE den lines nt nopt md d' →
            ∃ u ∈ U', ∃ o t, u = .tuple #[.atom d', o, t]) →
          ∃ T', Elixir.Module.Types.Descr.«map_replace_domain/3» (D n) T (.atom d) type = .ok T' ∧
            R (pre ++ [.atom d]) (.tuple #[T', Term.list U']) := fun type U' hty stype du' pu' ne' dg' cv' => by
        obtain ⟨T', rT, low', sT'⟩ := replace_domain (lbF obT sub fT fN (lines.length + 2)) hd (low _ before) hty
        have rT := rT n
        refine ⟨T', rT, T', U', rfl, fun d' h => low' d' (h _ (by simp)), fun kind x => ?_, du', ?_, ?_, dg', cv'⟩
        · rw [sT']
          by_cases k : kind = d
          · subst k
            rw [ite_eq_left rfl, stype, sold]
            simp only [BoxTagG, List.mem_append, List.mem_singleton, or_true, true_and]
          · rw [ite_eq_right k, sem]
            simp [k]
        · rw [pu', pu]
          constructor
          · rintro (⟨d', md', hm, hx⟩ | ⟨md', hx⟩)
            · exact ⟨d', md', List.mem_append_left _ hm, hx⟩
            · exact ⟨d, md', by simp, hx⟩
          · rintro ⟨d', md', hm, hx⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact Or.inl ⟨d', md', hm, hx⟩
            · simp at hm; subst hm; exact Or.inr ⟨md', hx⟩
        · rw [ne', ne]
          constructor
          · rintro (⟨d', md', hm, hx⟩ | ⟨md', hx⟩)
            · exact ⟨d', md', List.mem_append_left _ hm, hx⟩
            · exact ⟨d, md', by simp, hx⟩
          · rintro ⟨d', md', hm, hx⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact Or.inl ⟨d', md', hm, hx⟩
            · simp at hm; subst hm; exact Or.inr ⟨md', hx⟩
      have mem := member_atoms d Ds
      by_cases up : d ∈ Ds
      · simp only [up, ↓reduceIte] at mem
        obtain ⟨F, rF, hF, sF⟩ := update_field_gen (lcF obT mono sub fT fN ops (i := lines.length) (by omega)) (m := n) (by omega) (lvl_le mono (Nat.zero_le _) (inB hnt)) nopt hmd
          (old := .tuple #[old, .atom "true"]) ⟨old, Bool.true, rfl, hold⟩
        obtain ⟨ft, fo, rfl, hft⟩ := hF
        have hn : FieldSem den (.tuple #[old, .atom "true"]) none := by
          rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
        have sOld : (∃ x, FieldSem den (.tuple #[old, .atom "true"]) (some x)) ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
          rw [show (Term.atom "true") = boolAtom Bool.true from rfl]
          simp only [fieldSem_mk, reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or]
          exact ⟨fun ⟨y, hy⟩ => let ⟨L, mL, h⟩ := (sold y).mp hy; ⟨L, mL, y, h⟩,
            fun ⟨L, mL, y, h⟩ => ⟨y, (sold y).mpr ⟨L, mL, h⟩⟩⟩
        have sft : ∀ x, den ft x ↔ NewDom den lines nt md d x := fun x => by
          have := sF (some x)
          rw [fieldSem_mk] at this
          simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or] at this
          rw [this, NewF, NewDom, sOld]
          simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or]
          constructor
          · rintro (⟨ho, hx⟩ | ⟨-, (⟨rfl, hx⟩ | ⟨-, h⟩)⟩)
            · exact ⟨hx, Or.inr ho⟩
            · exact ⟨hx, Or.inl rfl⟩
            · cases h
          · rintro ⟨hx, rfl | ho⟩
            · exact Or.inr ⟨hn, Or.inl ⟨rfl, hx⟩⟩
            · exact Or.inl ⟨ho, hx⟩
        obtain ⟨b, rb, sb⟩ := field_empty_valB (lbF obT sub fT fN (lines.length + 1)) ⟨ft, fo, rfl, hft⟩
        have rb := rb n (by omega)
        have neF : b = Bool.false ↔ DomNE den lines nt nopt md d := by
          rw [← Bool.not_eq_true, sb, DomNE]
          simp only [Classical.not_forall, Classical.not_not]
          constructor
          · rintro ⟨o, ho⟩
            rcases (sF o).mp ho with ⟨hold', hv'⟩ | ⟨-, (⟨rfl, hv'⟩ | ⟨rfl, -⟩)⟩
            · rcases hv' with ⟨-, h⟩ | ⟨x, -, hx⟩
              · exact Or.inr ⟨Or.inr (sOld.mp hold'), Or.inl h⟩
              · exact Or.inr ⟨Or.inr (sOld.mp hold'), Or.inr ⟨x, hx⟩⟩
            · rcases hv' with ⟨-, h⟩ | ⟨x, -, hx⟩
              · exact Or.inr ⟨Or.inl rfl, Or.inl h⟩
              · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨x, hx⟩⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hf, hv'⟩)
            · exact ⟨none, (sF none).mpr (Or.inr ⟨hn, Or.inr ⟨rfl, rfl⟩⟩)⟩
            · rcases hv' with h | ⟨x, hx⟩
              · rcases hf with rfl | ho
                · exact ⟨none, (sF none).mpr (Or.inr ⟨hn, Or.inl ⟨rfl, Or.inl ⟨rfl, h⟩⟩⟩)⟩
                · exact ⟨none, (sF none).mpr (Or.inl ⟨sOld.mpr ho, Or.inl ⟨rfl, h⟩⟩)⟩
              · rcases hf with rfl | ho
                · exact ⟨some x, (sF _).mpr (Or.inr ⟨hn, Or.inl ⟨rfl, Or.inr ⟨x, rfl, hx⟩⟩⟩)⟩
                · exact ⟨some x, (sF _).mpr (Or.inl ⟨sOld.mpr ho, Or.inr ⟨x, rfl, hx⟩⟩)⟩
        cases b
        · obtain ⟨c, hc, rc, sc⟩ := (lcF obT mono sub fT fN ops (i := lines.length + 1) (by omega)).opt_union [] (mono hold) hft (m := n) (by omega)
          obtain ⟨T', rT, hR⟩ := finish c (.tuple #[.atom d, old, ft] :: U) hc
            (fun x => by rw [sc, sft]; simp [up]) (fun u mu => by
              rcases List.mem_cons.mp mu with rfl | mu
              · exact ⟨_, _, _, rfl, mono hft⟩
              · exact du u mu)
            (by
              constructor
              · rintro ⟨u, mu, d', o, t, rfl, x, hx⟩
                rcases List.mem_cons.mp mu with e | mu
                · obtain ⟨-, -, rfl⟩ := tuple3_inj e; exact Or.inr ⟨up, x, (sft x).mp hx⟩
                · exact Or.inl ⟨_, mu, d', o, t, rfl, x, hx⟩
              · rintro (⟨u, mu, h⟩ | ⟨-, x, hx⟩)
                · exact ⟨u, List.mem_cons_of_mem _ mu, h⟩
                · exact ⟨_, List.mem_cons_self, _, _, _, rfl, x, (sft x).mpr hx⟩)
            (by simp [up, neF.mp rfl])
            (fun u mu => by
              rcases List.mem_cons.mp mu with rfl | mu
              · exact ⟨d, old, ft, rfl, up, neF.mp rfl, lvl_le mono (by omega) hold, mono hft, sold, sft⟩
              · exact dg u mu)
            (fun d' md' hp hne => by
              rcases List.mem_append.mp hp with hp | hp
              · obtain ⟨u, mu, h⟩ := cv d' md' hp hne; exact ⟨u, List.mem_cons_of_mem _ mu, h⟩
              · simp at hp; subst hp; exact ⟨_, List.mem_cons_self, _, _, rfl⟩)
          refine ⟨_, hR, ?_⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, mem, Term.true,
            rF, Elixir.Module.Types.Descr.«opt_union/2», rc]
          rw [rb]
          simp [boolAtom, rT]
        · have nF : ¬DomNE den lines nt nopt md d := fun h => by have := neF.mpr h; cases this
          have nNew : ∀ x, ¬NewDom den lines nt md d x := fun x hx => by
            have := (sb.mp rfl) (some x)
            exact this ((sF _).mpr (by
              rcases hx.2 with rfl | ho
              · exact Or.inr ⟨hn, Or.inl ⟨rfl, Or.inr ⟨x, rfl, hx.1⟩⟩⟩
              · exact Or.inl ⟨sOld.mpr ho, Or.inr ⟨x, rfl, hx.1⟩⟩))
          obtain ⟨T', rT, hR⟩ := finish old U (lvl_le mono (by omega) hold)
            (fun x => ⟨Or.inl, fun h => h.elim id fun ⟨_, hx⟩ => absurd hx (nNew x)⟩) du
            ⟨Or.inl, fun h => h.elim id fun ⟨_, x, hx⟩ => absurd hx (nNew x)⟩
            ⟨Or.inl, fun h => h.elim id fun ⟨_, hx⟩ => absurd hx nF⟩ dg
            (fun d' md' hp hne => by
              rcases List.mem_append.mp hp with hp | hp
              · exact cv d' md' hp hne
              · simp at hp; subst hp; exact absurd hne nF)
          refine ⟨_, hR, ?_⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, mem, Term.true, rF]
          rw [rb]
          simp [boolAtom, rT, Elixir.Module.Types.Descr.«-map_update_box/6-fun-6-/3»]
      · obtain ⟨T', rT, hR⟩ := finish old U (lvl_le mono (by omega) hold)
          (fun x => ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩) du
          ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩
          ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩ dg
          (fun d' md' hp hne => by
            rcases List.mem_append.mp hp with hp | hp
            · exact cv d' md' hp hne
            · simp at hp; subst hp; exact absurd md' up)
        refine ⟨_, hR, ?_⟩
        rw [pureE]
        have nm : Erlang.lists.«member/2» (.atom d) (Term.list (Ds.map Term.atom)) = .ok (.atom "false") := by
          simpa [up, Term.false] using mem
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, nm, rT,
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-6-/3»,
          Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-6-/1».pure])
    _ ⟨.atom "closed", [], rfl, fun _ _ => Or.inl rfl, fun kind x => by simp [tagType, nn], fun u mu => by simp at mu,
      by simp, by simp, by simp, by simp⟩
  have allIn : ∀ d ∈ Ds, Term.atom d ∈ domainKinds.map Term.atom := fun d md => List.mem_map_of_mem (hD d md)
  refine ⟨T, U, run, low _ fun p mp => ?_, fun kind mk x => (sem kind x).trans ?_, du, pu.trans ?_, ne.trans ?_, dg,
    fun d md h => cv d md (allIn d md) h⟩
  · simp only [domainKinds, List.map, List.mem_cons, List.not_mem_nil, or_false] at mp
    rcases mp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [List.mem_map, mk]
  · exact ⟨fun ⟨d, md, _, h⟩ => ⟨d, md, h⟩, fun ⟨d, md, h⟩ => ⟨d, md, allIn d md, h⟩⟩
  · exact ⟨fun ⟨d, md, _, h⟩ => ⟨d, md, h⟩, fun ⟨d, md, h⟩ => ⟨d, md, allIn d md, h⟩⟩


end


section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include ob mz obT mono sub fT fN ops inB

/-- The fold of `map_update_box/6` over the named keys: their fields over the lines, and the updates of those
among the updated keys, one level above the fields of the lines. -/
theorem box_fields_gen {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {nt : Term} (hnt : B nt) (nopt : Bool) {md : String} (hmd : Mode md) (ks NK : List String)
    (nd : NK.Nodup) (hM : fcost lines + 1 ≤ M) :
    ∃ P Q, Erlang.lists.«foldr/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-4-" 2
          #[Term.list lines, Term.list (ks.map Term.atom), cOp nt nopt md])
        (.tuple #[.nil, .nil]) (Term.list (NK.map Term.atom)) = .ok (.tuple #[fieldsTerm P, Term.list Q]) ∧
      P.map Prod.fst = NK.map Term.atom ∧
      (∀ e ∈ P, ∃ s, e.1 = .atom s ∧ FieldValue (F (fcost lines + 1)) e.2 ∧ ∀ o, FieldSem den e.2 o ↔ ∃ L ∈ lines, LongM den L s o) ∧
      (∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q) ∧
      (∀ s ∈ NK, s ∈ ks → ∃ q ∈ Q, KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q) ∧ (Q.map updKey).Nodup ∧
      ∀ q ∈ Q, updKey q ∈ NK.map Term.atom := by
  obtain ⟨r, ⟨P, Q, rfl, hP, fP, uQ, cQ, kQ, nQ⟩, run⟩ := foldr_rel_at (Q := (· = n + 4)) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-4-" #[Term.list lines, Term.list (ks.map Term.atom), cOp nt nopt md]
    (fun suf a => ∃ P Q, a = .tuple #[fieldsTerm P, Term.list Q] ∧ P.map Prod.fst = suf ∧
      (∀ e ∈ P, ∃ s, e.1 = .atom s ∧ FieldValue (F (fcost lines + 1)) e.2 ∧ ∀ o, FieldSem den e.2 o ↔ ∃ L ∈ lines, LongM den L s o) ∧
      (∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q) ∧
      (∀ s, .atom s ∈ suf → s ∈ ks → ∃ q ∈ Q, KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q) ∧ (∀ q ∈ Q, updKey q ∈ suf) ∧
      (Q.map updKey).Nodup) (NK.map Term.atom)
    (fun pre x suf a e ⟨P, Q, ha, hP, fP, uQ, cQ, kQ, nQ⟩ => by
      subst ha
      have mx : x ∈ NK.map Term.atom := by rw [← e]; simp
      have xs : x ∉ suf := by
        have : (NK.map Term.atom).Nodup := List.pairwise_map.mpr (nd.imp fun h e => h (Term.atom.inj e))
        rw [← e] at this
        exact (List.nodup_cons.mp (List.nodup_append.mp this).2.1).1
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨old, rold, hold0, sold⟩ := mdnf_fetch ob mz mono inB (fun i hi => (ops [] i hi).toU)
        (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) s lines hl (by omega)
      have rold := rold n hn
      have hold := fv_lvl mono (Nat.le_succ _) hold0
      have pureE : ∀ a, (D (n + 4)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-4-" 2
          #[Term.list lines, Term.list (ks.map Term.atom), cOp nt nopt md]) #[.atom s, a] =
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5» (D (n + 3)) (Term.list lines)
            (Term.list (ks.map Term.atom)) (cOp nt nopt md) (.atom s) a := fun a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-4-/2».pure]
      have mem := member_atoms s ks
      by_cases sk : s ∈ ks
      · obtain ⟨F, rF, hF, sF⟩ := update_field_gen (lcF obT mono sub fT fN ops (i := fcost lines) (by omega)) (m := n + 3) (by omega)
          (lvl_le mono (Nat.zero_le _) (inB hnt)) nopt hmd hold0
        obtain ⟨ft, fo, rfl, hft⟩ := hF
        refine ⟨_, ⟨(.atom s, old) :: P, .tuple #[.atom s, old, .tuple #[ft, boolAtom fo]] :: Q, rfl, by simp [hP],
          fun e me => ?_, fun q mq => ?_, fun s' ms' hs' => ?_, fun q mq => ?_, ?_⟩, ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨s, rfl, hold, sold⟩
          · exact fP e me
        · rcases List.mem_cons.mp mq with rfl | mq
          · exact ⟨s, sk, old, _, rfl, hold, sold, ⟨ft, fo, rfl, hft⟩, sF⟩
          · exact uQ q mq
        · rcases List.mem_cons.mp ms' with e | ms'
          · cases e; exact ⟨_, List.mem_cons_self, old, _, rfl, hold, sold, ⟨ft, fo, rfl, hft⟩, sF⟩
          · obtain ⟨q, mq, hq⟩ := cQ s' ms' hs'
            exact ⟨q, List.mem_cons_of_mem _ mq, hq⟩
        · rcases List.mem_cons.mp mq with rfl | mq
          · simp [updKey]
          · exact List.mem_cons_of_mem _ (kQ q mq)
        · refine List.nodup_cons.mpr ⟨fun m => ?_, nQ⟩
          obtain ⟨q, mq, eq⟩ := List.mem_map.mp m
          obtain ⟨s', -, old', new', rfl, -⟩ := uQ q mq
          have := kQ _ mq
          simp only [updKey] at eq this
          rw [eq] at this
          exact xs this
        · intro m e; obtain rfl : m = n + 4 := e
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5», rold, mem, sk, rF, Term.true, fieldsTerm_cons]
      · refine ⟨_, ⟨(.atom s, old) :: P, Q, rfl, by simp [hP], fun e me => ?_, uQ, fun s' ms' hs' => ?_,
          fun q mq => List.mem_cons_of_mem _ (kQ q mq), nQ⟩, ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨s, rfl, hold, sold⟩
          · exact fP e me
        · rcases List.mem_cons.mp ms' with e | ms'
          · cases e; exact absurd hs' sk
          · exact cQ s' ms' hs'
        · intro m e; obtain rfl : m = n + 4 := e
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5», rold, mem, sk, Term.false, fieldsTerm_cons])
    (.tuple #[.nil, .nil]) ⟨[], [], by simp [fieldsTerm, Term.list], rfl, by simp, by simp, by simp, by simp, by simp⟩
  exact ⟨P, Q, run _ rfl, hP, fP, uQ, fun s ms hs => cQ s (List.mem_map_of_mem ms) hs, nQ, kQ⟩


/-- The level of the results of `map_update_box/6` for any constant update. -/
noncomputable def boxGLvl (lines : List Term) : Nat := boxLvl lines + mapClimb 1 1 + mapClimb (2 + 1) 1 + 2

/-- `map_update_box/6` for any constant update, over the levels. -/
theorem box_runG {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (fbd : MField B bdd)
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {nt : Term} (hnt : B nt)
    (snt : nt = .atom "term" ∨ ∃ Z, nt = .map Z) (nopt : Bool) {md : String} (hmd : Mode md)
    (ks AK Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hM : boxGLvl lines ≤ M) :
    ∃ (NK : List String) (R : String → Prop) (res : Term), Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines)
        (Term.list (ks.map Term.atom)) (Term.list (Ds.map Term.atom)) (cOp nt nopt md) (Term.list (AK.map Term.atom)) =
        .ok res ∧ (∀ s ∈ AK, s ∈ NK) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧ (∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s) ∧
      (∀ s, R s ↔ md = "reject" ∧ (∀ d ∈ Ds, ¬DomNE den lines nt nopt md d) ∧ KeyNE den lines ks NK nt nopt md s ∧
        ∀ s', KeyNE den lines ks NK nt nopt md s' → s' = s) ∧
      ∃ X, res = .map X ∧ MapsD (F (boxGLvl lines)) Ty den X (BoxRes den lines ks AK NK R nt nopt md Ds) := by
  classical
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  obtain ⟨NK, ndNK, saNK, akNK, lnNK, orNK, rXN⟩ := box_named (E := B) lines hl' AK
  obtain ⟨X, rX, rNK⟩ := rXN (n + 1)
  obtain ⟨P, Q, rPQ, hP, fP, uQ, cQ, nQ, kQ⟩ := box_fields_gen ob mz obT mono sub fT fN ops inB hn lines hl hnt nopt hmd ks NK ndNK (by unfold boxGLvl boxLvl at hM; omega)
  obtain ⟨Q', rQ', subQ', supQ', neQ'⟩ := box_filter_gen (lbF obT sub fT fN (fcost lines + 1)) (m := n + 3) (by omega) Q uQ
  obtain ⟨T, U, rTU, lowT, semT, duU, puU, neU, dgU, cvU⟩ := box_domains_gen obT mono sub fT fN ops inB (n := n + 3) (by omega) lines hl' hnt nopt hmd Ds hD (by unfold boxGLvl boxLvl at hM; omega)
  have sP : FieldsV (F (fcost lines + 1)) P := by
    refine ⟨fun e me => ?_, ?_⟩
    · obtain ⟨s, e₁, fe, -⟩ := fP e me; exact ⟨⟨s, e₁⟩, fe⟩
    · have := saNK; rw [← hP] at this; exact List.pairwise_map.mp this
  -- The field of a named key over the lines.
  have lookP : ∀ s ∈ NK, ∃ f, mapLookup P (.atom s) = some f ∧ FieldValue (F (fcost lines + 1)) f ∧
      ∀ o, FieldSem den f o ↔ ∃ L ∈ lines, LongM den L s o := fun s ms => by
    have : Term.atom s ∈ P.map Prod.fst := by rw [hP]; exact List.mem_map_of_mem ms
    obtain ⟨e, me, e₁⟩ := List.mem_map.mp this
    obtain ⟨s', e₁', fe, se⟩ := fP e me
    rw [e₁] at e₁'; cases e₁'
    exact ⟨e.2, lookup_of_mem sP me e₁, fe, se⟩
  have noneP : ∀ s, s ∉ NK → mapLookup P (.atom s) = none := fun s ns => by
    cases h : mapLookup P (.atom s) with
    | none => rfl
    | some f =>
      obtain ⟨e, me, e₁, -⟩ := lookup_some_mem h
      have : Term.atom s ∈ NK.map Term.atom := by rw [← hP]; exact List.mem_map.mpr ⟨e, me, e₁⟩
      exact absurd (by simpa using this) ns
  -- The filtered updates are those of the keys whose update gives some field.
  have uQ' : ∀ q ∈ Q', ∃ s, s ∈ ks ∧ s ∈ NK ∧ KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q := fun q mq => by
    obtain ⟨s, sk, hq⟩ := uQ q (subQ'.subset mq)
    have := kQ q (subQ'.subset mq)
    obtain ⟨old, new, e, rest⟩ := hq
    subst e
    simp only [updKey, List.mem_map, Term.atom.injEq, exists_eq_right] at this
    exact ⟨s, sk, this, old, new, rfl, rest⟩
  have memQ' : ∀ s, (∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new]) ↔ KeyNE den lines ks NK nt nopt md s := by
    intro s
    constructor
    · rintro ⟨q, mq, old, new, rfl⟩
      obtain ⟨s', sk, ms, old', new', e', -, sold, -, snew⟩ := uQ' _ mq
      obtain ⟨e₁, e₂, e₃⟩ := tuple3_inj e'
      cases Term.atom.inj e₁
      subst e₂ e₃
      obtain ⟨o, ho⟩ := neQ' _ mq
      refine ⟨ms, sk, o, ?_⟩
      have := (snew o).mp ho
      have eqF : FieldSem den old = fun o => ∃ L ∈ lines, LongM den L s o := funext fun o => propext (sold o)
      rwa [eqF] at this
    · rintro ⟨ms, sk, o, ho⟩
      obtain ⟨q, mq, old, new, rfl, -, sold, -, snew⟩ := cQ s ms sk
      have eqF : FieldSem den old = fun o => ∃ L ∈ lines, LongM den L s o := funext fun o => propext (sold o)
      have hn : FieldSem den new o := (snew o).mpr (by rw [eqF]; exact ho)
      exact ⟨_, supQ' _ mq ⟨o, hn⟩, old, new, rfl⟩
  have ndQ' : (Q'.map updKey).Nodup := (subQ'.map updKey).nodup nQ
  -- Replacing: rejecting with a single key update and no domain update.
  let rep : Prop := md = "reject" ∧ U = [] ∧ ∃ q, Q' = [q]
  let R : String → Prop := fun s => rep ∧ ∃ old new, Q' = [.tuple #[.atom s, old, new]]
  have hR : ∀ s, R s ↔ md = "reject" ∧ (∀ d ∈ Ds, ¬DomNE den lines nt nopt md d) ∧
      KeyNE den lines ks NK nt nopt md s ∧ ∀ s', KeyNE den lines ks NK nt nopt md s' → s' = s := by
    intro s
    have eU : U = [] ↔ ∀ d ∈ Ds, ¬DomNE den lines nt nopt md d := by
      exact ⟨fun h d md hd => (neU.mpr ⟨d, md, hd⟩) h,
        fun h => Classical.byContradiction fun ne => let ⟨d, md, hd⟩ := neU.mp ne; h d md hd⟩
    constructor
    · rintro ⟨⟨hr, hU, -⟩, old, new, hq⟩
      refine ⟨hr, eU.mp hU, (memQ' s).mp ⟨_, by rw [hq]; simp, old, new, rfl⟩, fun s' h' => ?_⟩
      obtain ⟨q, mq, old', new', rfl⟩ := (memQ' s').mpr h'
      rw [hq, List.mem_singleton] at mq
      obtain ⟨e₁, -, -⟩ := tuple3_inj mq
      exact Term.atom.inj e₁
    · rintro ⟨hr, hU, hs, uniq⟩
      obtain ⟨q, mq, old, new, rfl⟩ := (memQ' s).mpr hs
      have single : Q' = [.tuple #[.atom s, old, new]] := by
        have all : ∀ q' ∈ Q', q' = .tuple #[.atom s, old, new] → True := fun _ _ _ => trivial
        clear all
        obtain ⟨pre, suf, rfl⟩ := List.append_of_mem mq
        have keyOf : ∀ q' ∈ pre ++ suf, updKey q' = .atom s := fun q' m' => by
          have m'' : q' ∈ pre ++ Term.tuple #[.atom s, old, new] :: suf := by
            rcases List.mem_append.mp m' with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
          obtain ⟨s', -, -, old', new', rfl, -⟩ := uQ' _ m''
          have := uniq s' ((memQ' s').mp ⟨_, m'', old', new', rfl⟩)
          simp [updKey, this]
        have nd := ndQ'
        simp only [List.map_append, List.map_cons] at nd
        have hpre : pre = [] := by
          cases pre with
          | nil => rfl
          | cons p ps =>
            exfalso
            have := (List.nodup_append.mp nd).2.2 (updKey p) (by simp) (updKey (.tuple #[.atom s, old, new]))
              List.mem_cons_self
            exact this (by rw [keyOf p (by simp)]; simp [updKey])
        have hsuf : suf = [] := by
          cases suf with
          | nil => rfl
          | cons p ps =>
            exfalso
            subst hpre
            have := (List.nodup_cons.mp nd).1
            exact this (by rw [show updKey (.tuple #[.atom s, old, new]) = updKey p by
              rw [keyOf p (by simp)]; simp [updKey]]; simp)
        subst hpre hsuf; rfl
      exact ⟨⟨hr, eU.mpr hU, _, single⟩, old, new, single⟩
  -- The fields of the box, with the updates.
  obtain ⟨P2, rP2, sP2, keysP2, lookP2⟩ : ∃ P2, Erlang.lists.«foldl/3» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-11-" 2 #[boolAtom (decide rep)])
      (fieldsTerm P) (Term.list Q') = .ok (fieldsTerm P2) ∧ FieldsV (F (fcost lines + 2)) P2 ∧
      (∀ s, mapLookup P2 (.atom s) = none ↔ mapLookup P (.atom s) = none) ∧
      ∀ s o, (∃ f, mapLookup P2 (.atom s) = some f ∧ FieldSem den f o) ↔
        ((¬R s ∧ ∃ f, mapLookup P (.atom s) = some f ∧ FieldSem den f o) ∨
          ∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) := by
    by_cases hrep : rep
    · have hrep' := hrep
      obtain ⟨-, -, q, hq⟩ := hrep
      obtain ⟨s₀, -, ms₀, old, new, rfl, -, sold, fnew, -⟩ := uQ' q (by rw [hq]; simp)
      obtain ⟨P2, rP2, sP2, l₀, lo⟩ := box_store_rep (m := n + 3) sP (s := s₀) (old := old) fnew
      refine ⟨P2, by rw [decide_eq_true hrep', hq]; exact rP2, FieldsV.mono (fun _ h => mono h) sP2, fun s => ?_,
        fun s o => ?_⟩
      · by_cases e : s = s₀
        · subst e; obtain ⟨f, lf, -⟩ := lookP s ms₀; simp [l₀, lf]
        · rw [lo s e]
      · have Rs : R s ↔ s = s₀ := ⟨fun ⟨_, old', new', h⟩ => by
            rw [hq] at h; simp at h; exact h.1.symm,
          fun e => ⟨hrep', old, new, by rw [hq, e]⟩⟩
        by_cases e : s = s₀
        · subst e
          rw [l₀]
          simp only [Option.some.injEq, exists_eq_left', hq, List.mem_singleton]
          constructor
          · intro h; exact Or.inr ⟨_, rfl, old, new, rfl, h⟩
          · rintro (⟨nr, -⟩ | ⟨q', rfl, old', new', e', h⟩)
            · exact absurd (Rs.mpr rfl) nr
            · obtain ⟨-, -, rfl⟩ := tuple3_inj e'; exact h
        · rw [lo s e, Rs]
          simp only [e, not_false_eq_true, true_and, hq, List.mem_singleton]
          constructor
          · exact Or.inl
          · rintro (h | ⟨q', rfl, old', new', e', -⟩)
            · exact h
            · obtain ⟨e₁, -, -⟩ := tuple3_inj e'; exact absurd (Term.atom.inj e₁).symm e
    · obtain ⟨P2, rP2, sP2, keysP2, lookP2⟩ := box_store (lcF obT mono sub fT fN ops (i := fcost lines + 1) (by unfold boxGLvl boxLvl at hM; omega)) sP Q' (fun q mq => by
          obtain ⟨s, -, ms, old, new, rfl, hold, sold, hnew, -⟩ := uQ' q mq
          obtain ⟨f, lf, -, sf⟩ := lookP s ms
          exact ⟨s, old, new, rfl, hold, hnew, f, lf, fun o => (sold o).trans (sf o).symm⟩) ndQ'
      have nR : ∀ s, ¬R s := fun s h => hrep h.1
      refine ⟨P2, by rw [decide_eq_false hrep]; exact rP2 (n + 3) (by omega), sP2, keysP2, fun s o => ?_⟩
      rw [lookP2]
      simp [nR s]
  -- The tag, open when every kind holds `term()`.
  have gT := lowTag_tagV lowT
  let T2 := if Term.compare (Term.fuel T allTerm) T allTerm = .eq then Term.atom "open" else T
  have gT2 : TagV (F (boxLvl lines)) T2 := by
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte]; exact Or.inl rfl
    · simp only [T2, e, ↓reduceIte]; exact TagV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) gT
  have semT2 : ∀ kind ∈ domainKinds, ∀ x, den (tagType T2 kind) x ↔ BoxTagG den lines nt md Ds kind x := by
    intro kind mk x
    rw [← semT kind mk x]
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte, tagType]
      exact ⟨fun _ => allTerm_full (lbF obT sub fT fN (lines.length + 2)) gT e kind mk x, fun _ => obT.den_term x⟩
    · simp only [T2, e, ↓reduceIte]
  obtain ⟨bo, rbo, fbo, lbo, sbo⟩ := map_new_leaf (lbF obT sub fT fN (boxLvl lines)) gT2
    (FieldsV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) sP2)
  have obo : OField (· ∈ [bo]) bo := by
    obtain ⟨kb, ebo⟩ := map_new_shape gT2 rbo
    rw [ebo]; exact Or.inr (Bdd.leaf_iff.mpr (List.mem_singleton_self _))
  have semNew : ∀ s ∈ NK, ∀ o, (∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) ↔
      s ∈ ks ∧ NewF den nt nopt md (fun o => ∃ L ∈ lines, LongM den L s o) o := fun s ms o => by
    constructor
    · rintro ⟨q, mq, old, new, rfl, hq⟩
      obtain ⟨s', ks', -, old', new', e', -, sold', -, snew'⟩ := uQ' _ mq
      obtain ⟨e₁, e₂, e₃⟩ := tuple3_inj e'
      cases Term.atom.inj e₁
      subst e₂ e₃
      have eqF : FieldSem den old = fun o => ∃ L ∈ lines, LongM den L s o := funext fun o => propext (sold' o)
      exact ⟨ks', by rw [← eqF]; exact (snew' o).mp hq⟩
    · rintro ⟨sk, ho⟩
      obtain ⟨q, mq, old, new, rfl, -, sold, -, snew⟩ := cQ s ms sk
      have eqF : FieldSem den old = fun o => ∃ L ∈ lines, LongM den L s o := funext fun o => propext (sold o)
      have hn : FieldSem den new o := (snew o).mpr (by rw [eqF]; exact ho)
      exact ⟨_, supQ' _ mq ⟨o, hn⟩, old, new, rfl, hn⟩
  have semBo : ∀ w, MSem den T2 P2 w ↔ BoxSynG den lines ks NK R nt nopt md Ds w := fun w => by
    rw [msem_keys]
    constructor
    · intro h
      refine ⟨fun s ms => ?_, fun s ns => ?_, fun k i => ?_⟩
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        obtain ⟨f, lf, -, sf⟩ := lookP s ms
        cases l2 : mapLookup P2 (.atom s) with
        | none => exact absurd ((keysP2 s).mp l2) (by simp [lf])
        | some f2 =>
          rw [l2] at this
          rcases (lookP2 s _).mp ⟨f2, l2, this⟩ with ⟨nr, f', lf', h'⟩ | h'
          · rw [lf] at lf'; cases lf'; exact Or.inl ⟨nr, (sf _).mp h'⟩
          · exact Or.inr ((semNew s ms _).mp h')
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        rw [(keysP2 s).mpr (noneP s ns)] at this
        rcases (tagSem_iff (lbF obT sub fT fN (boxLvl lines)) gT2 _ _).mp this with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 "atom" (by simp [domainKinds]) x).mp hx⟩
      · have := h (.dom k i)
        simp only [KeyAllow] at this
        rcases (tagSem_iff (lbF obT sub fT fN (boxLvl lines)) gT2 _ _).mp this with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 _ (domKind_mem k) x).mp hx⟩
    · rintro ⟨hn, hu, hd⟩ q
      cases q with
      | atom s =>
        simp only [KeyAllow, FSem]
        by_cases ms : s ∈ NK
        · obtain ⟨f, lf, -, sf⟩ := lookP s ms
          have hf : (¬R s ∧ ∃ f', mapLookup P (.atom s) = some f' ∧ FieldSem den f' (w (.atom s))) ∨
              ∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new (w (.atom s)) := by
            rcases hn s ms with ⟨nr, h'⟩ | h'
            · exact Or.inl ⟨nr, f, lf, (sf _).mpr h'⟩
            · exact Or.inr ((semNew s ms _).mpr h')
          obtain ⟨f2, l2, h2⟩ := (lookP2 s _).mpr hf
          rw [l2]; exact h2
        · rw [(keysP2 s).mpr (noneP s ms)]
          simp only
          rw [tagSem_iff (lbF obT sub fT fN (boxLvl lines)) gT2]
          rcases hu s ms with h' | ⟨x, h', hx⟩
          · exact Or.inl h'
          · exact Or.inr ⟨x, h', (semT2 "atom" (by simp [domainKinds]) x).mpr hx⟩
      | dom k i =>
        simp only [KeyAllow]
        rw [tagSem_iff (lbF obT sub fT fN (boxLvl lines)) gT2]
        rcases hd k i with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 _ (domKind_mem k) x).mpr hx⟩
  -- The pairs of old and new types of the updates.
  have shQ : ∀ q ∈ Q', ∃ s ot oo t' o', q = .tuple #[.atom s, .tuple #[ot, oo], .tuple #[t', o']] ∧
      KeyNE den lines ks NK nt nopt md s ∧ F (fcost lines + 1) ot ∧ F (fcost lines + 1) t' ∧ (∀ x, den ot x ↔ ∃ L ∈ lines, LongM den L s (some x)) ∧
      ∀ x, den t' x ↔ NewF den nt nopt md (fun o => ∃ L ∈ lines, LongM den L s o) (some x) := by
    intro q mq
    obtain ⟨s, -, -, old, new, rfl, ⟨ot, oo, rfl, hot⟩, sold, ⟨t', o', rfl, ht'⟩, snew⟩ := uQ' q mq
    have eqF : FieldSem den (.tuple #[ot, boolAtom oo]) = fun o => ∃ L ∈ lines, LongM den L s o :=
      funext fun o => propext (sold o)
    refine ⟨s, ot, boolAtom oo, t', boolAtom o', rfl, (memQ' s).mp ⟨_, mq, _, _, rfl⟩, hot, ht', fun x => ?_,
      fun x => ?_⟩
    · rw [← sold (some x), fieldSem_mk]; simp
    · have := snew (some x)
      rw [eqF] at this
      rw [← this, fieldSem_mk]; simp
  have rKP := keyPair_eval (n + 4) Q' fun q mq => by
    obtain ⟨s, ot, oo, t', o', e, -⟩ := shQ q mq; exact ⟨_, _, _, _, _, e⟩
  have rDP := domPair_eval (n + 4) U fun u mu => by
    obtain ⟨d, o, t, e, -⟩ := dgU u mu; exact ⟨_, _, _, e⟩
  have rAp := append_list (Q'.map keyPair) (U.map domPair)
  have upsE : ∀ p ∈ Q'.map keyPair ++ U.map domPair, ∃ o n', p = .tuple #[o, n'] ∧ F (boxLvl lines) o ∧ F (boxLvl lines) n' := by
    intro p mp
    rcases List.mem_append.mp mp with mp | mp
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
      obtain ⟨s, ot, oo, t', o', rfl, -, hot, ht', -⟩ := shQ q mq
      exact ⟨ot, t', by simp [keyPair], lvl_le mono (by unfold boxLvl; omega) hot,
        lvl_le mono (by unfold boxLvl; omega) ht'⟩
    · obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
      obtain ⟨d, o, t, rfl, -, -, ho, ht, -⟩ := dgU u mu
      exact ⟨o, t, by simp [domPair], lvl_le mono (by unfold boxLvl; omega) ho,
        lvl_le mono (by unfold boxLvl; omega) ht⟩
  -- The pairs hold what the named keys and kinds updated hold.
  have upsHas : ∀ A : Prop → Prop → Prop, (∃ p ∈ Q'.map keyPair ++ U.map domPair, ∃ o n', p = .tuple #[o, n'] ∧
      A (∃ x, den o x) (∃ x, den n' x)) ↔ UpdHas den lines ks NK nt nopt md Ds A := by
    intro A
    constructor
    · rintro ⟨p, mp, o, n', e, h⟩
      rcases List.mem_append.mp mp with mp | mp
      · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
        obtain ⟨s, ot, oo, t', o', rfl, hk, -, -, so, sn⟩ := shQ q mq
        simp only [keyPair, Term.tuple.injEq, List.cons.injEq, and_true, Array.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [propext (exists_congr so), propext (exists_congr sn)] at h
        exact Or.inl ⟨s, hk, h⟩
      · obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
        obtain ⟨d, o', t, rfl, md', hne, -, -, so, sn⟩ := dgU u mu
        simp only [domPair, Term.tuple.injEq, List.cons.injEq, and_true, Array.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [propext (exists_congr so), propext (exists_congr sn)] at h
        exact Or.inr ⟨d, md', hne, h⟩
    · rintro (⟨s, hk, h⟩ | ⟨d, md', hne, h⟩)
      · obtain ⟨q, mq, old, new, rfl⟩ := (memQ' s).mpr hk
        obtain ⟨s', ot, oo, t', o', e, -, -, -, so, sn⟩ := shQ _ mq
        obtain ⟨e1, rfl, rfl⟩ := tuple3_inj e
        cases Term.atom.inj e1
        rw [← propext (exists_congr so), ← propext (exists_congr sn)] at h
        exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem mq), ot, t', by simp [keyPair], h⟩
      · obtain ⟨u, mu, o, t, rfl⟩ := cvU d md' hne
        obtain ⟨d', o', t', e, -, -, -, -, so, sn⟩ := dgU _ mu
        obtain ⟨e1, rfl, rfl⟩ := tuple3_inj e
        cases Term.atom.inj e1
        rw [← propext (exists_congr so), ← propext (exists_congr sn)] at h
        exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem mu), o, t, by simp [domPair], h⟩
  -- Keeping with no old or new values: unchanged.
  obtain ⟨ba, ra, sa⟩ : ∃ ba : Bool, Erlang.lists.«all/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-10-" 1 #[])
      (Term.list (Q'.map keyPair ++ U.map domPair)) = .ok (boolAtom ba) ∧
      (ba = Bool.true ↔ ¬UpdHas den lines ks NK nt nopt md Ds (fun o n => o ∨ n)) := by
    classical
    let res : Term → Bool := fun p => decide (∃ o n', p = .tuple #[o, n'] ∧ ¬((∃ x, den o x) ∨ ∃ x, den n' x))
    refine ⟨_, all_list _ _ _ _ res _ fun p mp => ?_, ?_⟩
    · obtain ⟨o, n', rfl, ho, hn'⟩ := upsE p mp
      obtain ⟨eo, reo, seo⟩ := (lbF obT sub fT fN (boxLvl lines)).empty1 (m := n + 3) (by omega) ho
      obtain ⟨en, ren, sen⟩ := (lbF obT sub fT fN (boxLvl lines)).empty1 (m := n + 3) (by omega) hn'
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-10-/1».pure]
      have hP : (∃ o' n'', Term.tuple #[o, n'] = .tuple #[o', n''] ∧ ¬((∃ x, den o' x) ∨ ∃ x, den n'' x)) ↔
          (eo = Bool.true ∧ en = Bool.true) := by
        constructor
        · rintro ⟨o', n'', e, h⟩
          obtain ⟨rfl, rfl⟩ : o = o' ∧ n' = n'' := by simpa using e
          exact ⟨seo.mpr fun x hx => h (Or.inl ⟨x, hx⟩), sen.mpr fun x hx => h (Or.inr ⟨x, hx⟩)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨o, n', rfl, fun h => h.elim (fun ⟨x, hx⟩ => seo.mp h1 x hx) (fun ⟨x, hx⟩ => sen.mp h2 x hx)⟩
      have dec : res (.tuple #[o, n']) = (eo && en) := by
        cases h : (eo && en)
        · exact decide_eq_false fun hh => by
            have := hP.mp hh; rw [this.1, this.2] at h; cases h
        · exact decide_eq_true (hP.mpr (by cases eo <;> cases en <;> simp_all))
      rw [dec]
      cases eo <;> cases en <;>
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-10-/1», reo, ren, Lynx.Except.andAlso, boolAtom]
    · rw [List.all_eq_true, ← upsHas]
      constructor
      · rintro h ⟨p, mp, o, n', e, hh⟩
        obtain ⟨o', n'', e', hn⟩ := of_decide_eq_true (h p mp)
        rw [e] at e'
        obtain ⟨rfl, rfl⟩ : o = o' ∧ n' = n'' := by simpa using e'
        exact hn hh
      · intro h p mp
        apply decide_eq_true
        obtain ⟨o, n', rfl, -, -⟩ := upsE p mp
        exact ⟨o, n', rfl, fun hh => h ⟨_, mp, o, n', rfl, hh⟩⟩
  obtain ⟨bp, rbp, sbp⟩ := present_gen (lbF obT sub fT fN (boxLvl lines)) (m := n + 1) (by omega) lines hl' nt nopt hmd
    (Q'.map keyPair ++ U.map domPair) upsE
  have present : bp = Bool.true ↔ BoxPresent den lines ks NK nt nopt md Ds := by
    rw [sbp]
    unfold BoxPresent
    have k1 := upsHas (fun o n => o ∧ ¬n)
    have k2 := upsHas (fun _ n => n)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hk => ⟨fun hu => (h1 hk).1 ?_, (h1 hk).2⟩, fun hk => k2.mp (h2 hk)⟩
      obtain ⟨p, mp, o, n', e, ho, hn⟩ := k1.mpr hu
      exact ⟨p, mp, o, n', e, fun x hx => hn ⟨x, hx⟩, ho⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun hk => ⟨fun ⟨p, mp, o, n', e, hn, ho⟩ => (h1 hk).1 (k1.mp ⟨p, mp, o, n', e, ho, fun ⟨x, hx⟩ => hn x hx⟩),
        (h1 hk).2⟩, fun hk => k2.mpr (h2 hk)⟩
  obtain ⟨bu, rbu, fbu, lbu, sbu⟩ := box_unsetD (lcF obT mono sub fT fN ops (i := 0) (by unfold boxGLvl boxLvl at hM; omega)) ks AK Ds hD (inB hnt) snt
  have rbu := rbu (n + 2) (by omega)
  obtain ⟨r, rr, hr⟩ := map_opt_diff1 obT mono sub fT fN ops (J := boxLvl lines) (by unfold boxGLvl at hM; omega) fbo
    (OField.mono (fun _ h => MLit.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) h) fbu) lbo lbu
  have rr := rr (n + 2) (by omega)
  have rTU' := rTU
  simp only [domainKinds, List.map] at rTU'
  have rAll : Erlang.lists.«map/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-anonymous-0-" 1 #[])
      (Term.list (domainKinds.map Term.atom)) = .ok allTerm := by
    have := all_term_run _ (Or.inl rfl) (n + 3)
    rwa [usort_sorted _ kinds_sa, Lynx.Except.ok_bind] at this
  have uK := usort_sorted _ kinds_sa
  simp only [domainKinds, List.map] at rAll uK
  have rT2 : Erlang.erlang.«==/2» T allTerm = .ok (boolAtom (Term.compare (Term.fuel T allTerm) T allTerm == .eq)) :=
    eqq_val T allTerm
  have eQ := eqq_val (Term.list Q') .nil
  have eU := eqq_val (Term.list U) .nil
  have Q0 : Q' = [] ↔ ¬∃ s, KeyNE den lines ks NK nt nopt md s := by
    constructor
    · rintro e ⟨s, hs⟩
      obtain ⟨q, mq, -⟩ := (memQ' s).mpr hs
      rw [e] at mq; cases mq
    · intro h
      cases hq : Q' with
      | nil => rfl
      | cons q qs =>
        obtain ⟨s, -, -, old, new, rfl, -⟩ := uQ' q (by rw [hq]; simp)
        exact absurd ⟨s, (memQ' s).mp ⟨_, by rw [hq]; simp, old, new, rfl⟩⟩ h
  have U0 : U = [] ↔ ¬∃ d ∈ Ds, DomNE den lines nt nopt md d := by
    constructor
    · intro e h; exact (neU.mpr h) e
    · intro h; exact Classical.byContradiction fun ne => h (neU.mp ne)
  -- The run, given its result.
  have run : ∀ res, (Q' = [] ∧ U = [] → res = .map []) →
      (¬(Q' = [] ∧ U = []) → BoxSame den lines ks NK nt nopt md Ds → res = .map [(.atom "map", bdd)]) →
      (¬(Q' = [] ∧ U = []) → ¬BoxSame den lines ks NK nt nopt md Ds → ¬BoxPresent den lines ks NK nt nopt md Ds →
        res = .map [(.atom "map", bo)]) →
      (¬(Q' = [] ∧ U = []) → ¬BoxSame den lines ks NK nt nopt md Ds → BoxPresent den lines ks NK nt nopt md Ds →
        nopt = Bool.false ∧ md ≠ "keep" ∧ Ds.length ≠ 12 → .ok res = Elixir.Module.Types.Descr.«opt_difference/2» (D (n + 4))
          (.map [(.atom "map", bo)]) (.map [(.atom "map", bu)])) →
      (¬(Q' = [] ∧ U = []) → ¬BoxSame den lines ks NK nt nopt md Ds → BoxPresent den lines ks NK nt nopt md Ds →
        ¬(nopt = Bool.false ∧ md ≠ "keep" ∧ Ds.length ≠ 12) → .ok res = (do
          let a ← Elixir.Module.Types.Descr.«map_update_domains_add/3» (D (n + 4)) bo (fieldsTerm P2)
            (.tuple #[.nil, .nil])
          Elixir.Module.Types.Descr.«map_update_domains_result/1» (D (n + 4)) a)) →
      Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines) (Term.list (ks.map Term.atom))
        (Term.list (Ds.map Term.atom)) (cOp nt nopt md) (Term.list (AK.map Term.atom)) = .ok res := by
    intro res c0 cS c1 c2 c3
    have lenD : Erlang.erlang.«length/1» (Term.list (Ds.map Term.atom)) = .ok (.integer (Ds.length : Int)) := by
      simp
    have cmpNil : ∀ l : List Term, (Term.compare ((Term.list l).fuel .nil) (Term.list l) .nil == .eq) =
        decide (l = []) := fun l => by
      cases l with
      | nil => simp [Term.list, Lynx.Term.compare_self]
      | cons x xs => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
    unfold Elixir.Module.Types.Descr.«map_update_box/6»
    simp [rX, rNK, rPQ, rQ', rTU', rKP, rDP, rAp, Lynx.Except.andAlso, Erlang.erlang.«element/2», uK, rAll, rT2,
      cmpNil, eqq_val]
    have same : BoxSame den lines ks NK nt nopt md Ds ↔ md = "keep" ∧ ba = Bool.true := by
      rw [BoxSame, sa]
    by_cases h0 : Q' = [] ∧ U = []
    · rw [c0 h0]; obtain ⟨rfl, rfl⟩ := h0; simp [boolAtom]
    have hd : (decide (Q' = []) && decide (U = [])) = Bool.false := by
      cases h : (decide (Q' = []) && decide (U = []))
      · rfl
      · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        exact absurd h h0
    rw [hd]
    simp only [boolAtom, Bool.false_eq_true, ↓reduceIte]
    by_cases hS : BoxSame den lines ks NK nt nopt md Ds
    · rw [cS h0 hS]
      obtain ⟨rfl, rfl⟩ := same.mp hS
      simp [ra, boolAtom, Erlang.erlang.«/=/2»]
    · have ba_f : md = "keep" → ba = Bool.false := fun hk => by
        cases h : ba
        · rfl
        · exact absurd (same.mpr ⟨hk, h⟩) hS
      rcases hmd with rfl | rfl | rfl
      · simp [Erlang.erlang.«/=/2», Lynx.Except.tryWith]
        have dr : decide rep = Bool.false := decide_eq_false fun ⟨h, _⟩ => by simp at h
        rw [dr] at rP2
        simp only [boolAtom, Bool.false_eq_true, ↓reduceIte] at rP2
        by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
          simp only [T2, e, ↓reduceIte] at rbo <;>
          simp [e, rP2, rbo, rbp] <;> cases bp <;> simp [boolAtom, Erlang.erlang.«=:=/2»]
        all_goals first
          | exact (c1 h0 hS fun hp => by have := present.mpr hp; simp at this).symm
          | (have hp := present.mp (by simp)
             by_cases hu : nopt = Bool.false ∧ "force" ≠ "keep" ∧ Ds.length ≠ 12
             · have c2' := c2 h0 hS hp hu
               obtain ⟨rfl, hk, hL⟩ := hu
               first
                 | exact absurd rfl hk
                 | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                    simpa [cOp, boolAtom, Erlang.erlang.«/=/2», lenD, hL', rbu] using c2'.symm)
             · have c3' := c3 h0 hS hp hu
               cases nopt <;> simp [cOp, boolAtom] at hu ⊢ <;>
                 first | exact c3'.symm | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                                           simp [hL'] at hu) | simp [hu] <;> exact c3'.symm)
        all_goals done
      · rw [ba_f rfl] at ra
        simp [ra, boolAtom, Erlang.erlang.«/=/2», Lynx.Except.tryWith]
        have dr : decide rep = Bool.false := decide_eq_false fun ⟨h, _⟩ => by simp at h
        rw [dr] at rP2
        simp only [boolAtom, Bool.false_eq_true, ↓reduceIte] at rP2
        by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
          simp only [T2, e, ↓reduceIte] at rbo <;>
          simp [e, rP2, rbo, rbp] <;> cases bp <;> simp [boolAtom, Erlang.erlang.«=:=/2»]
        all_goals first
          | exact (c1 h0 hS fun hp => by have := present.mpr hp; simp at this).symm
          | (have hp := present.mp (by simp)
             by_cases hu : nopt = Bool.false ∧ "keep" ≠ "keep" ∧ Ds.length ≠ 12
             · have c2' := c2 h0 hS hp hu
               obtain ⟨rfl, hk, hL⟩ := hu
               first
                 | exact absurd rfl hk
                 | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                    simpa [cOp, boolAtom, Erlang.erlang.«/=/2», lenD, hL', rbu] using c2'.symm)
             · have c3' := c3 h0 hS hp hu
               cases nopt <;> simp [cOp, boolAtom] at hu ⊢ <;>
                 first | exact c3'.symm | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                                           simp [hL'] at hu) | simp [hu] <;> exact c3'.symm)
        all_goals done
      · simp [Erlang.erlang.«/=/2», Lynx.Except.tryWith]
        split
        · rename_i q₀ e₁ e₂ _
          have eQ1 : Q' = [q₀] := list_inj (e₁.trans rfl)
          have eU1 : U = [] := list_inj (e₂.trans rfl)
          have dr : decide rep = Bool.true := decide_eq_true ⟨rfl, eU1, q₀, eQ1⟩
          rw [dr] at rP2
          simp only [boolAtom, ↓reduceIte] at rP2
          by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
            simp only [T2, e, ↓reduceIte] at rbo <;>
            simp [e, rP2, rbo, rbp] <;> cases bp <;> simp [boolAtom, Erlang.erlang.«=:=/2»]
          all_goals first
            | exact (c1 h0 hS fun hp => by have := present.mpr hp; simp at this).symm
            | (have hp := present.mp (by simp)
               by_cases hu : nopt = Bool.false ∧ "reject" ≠ "keep" ∧ Ds.length ≠ 12
               · have c2' := c2 h0 hS hp hu
                 obtain ⟨rfl, hk, hL⟩ := hu
                 first
                   | exact absurd rfl hk
                   | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                      simpa [cOp, boolAtom, Erlang.erlang.«/=/2», lenD, hL', rbu] using c2'.symm)
               · have c3' := c3 h0 hS hp hu
                 cases nopt <;> simp [cOp, boolAtom] at hu ⊢ <;>
                   first | exact c3'.symm | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                                             simp [hL'] at hu) | simp [hu] <;> exact c3'.symm)
          all_goals done

        · rename_i hnot
          have dr : decide rep = Bool.false := decide_eq_false fun ⟨_, eU1, q, eQ1⟩ =>
            hnot q (by rw [eQ1]) (by rw [eU1]) rfl
          rw [dr] at rP2
          simp only [boolAtom, Bool.false_eq_true, ↓reduceIte] at rP2
          by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
            simp only [T2, e, ↓reduceIte] at rbo <;>
            simp [e, rP2, rbo, rbp] <;> cases bp <;> simp [boolAtom, Erlang.erlang.«=:=/2»]
          all_goals first
            | exact (c1 h0 hS fun hp => by have := present.mpr hp; simp at this).symm
            | (have hp := present.mp (by simp)
               by_cases hu : nopt = Bool.false ∧ "reject" ≠ "keep" ∧ Ds.length ≠ 12
               · have c2' := c2 h0 hS hp hu
                 obtain ⟨rfl, hk, hL⟩ := hu
                 first
                   | exact absurd rfl hk
                   | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                      simpa [cOp, boolAtom, Erlang.erlang.«/=/2», lenD, hL', rbu] using c2'.symm)
               · have c3' := c3 h0 hS hp hu
                 cases nopt <;> simp [cOp, boolAtom] at hu ⊢ <;>
                   first | exact c3'.symm | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                                             simp [hL'] at hu) | simp [hu] <;> exact c3'.symm)
          all_goals done
  have congr : ∀ {X : List (Term × Term)} {S S' : MW V → Prop}, MapsD (F (boxGLvl lines)) Ty den X S → (∀ w, S w ↔ S' w) →
      MapsD (F (boxGLvl lines)) Ty den X S' := fun h e => ⟨h.1, h.2.1, fun w => (h.2.2 w).trans (e w)⟩
  have upd : ¬(Q' = [] ∧ U = []) → ((∃ s, KeyNE den lines ks NK nt nopt md s) ∨ ∃ d ∈ Ds, DomNE den lines nt nopt md d) :=
    fun h0 => Classical.byContradiction fun h => h0 ⟨Q0.mpr fun e => h (Or.inl e), U0.mpr fun e => h (Or.inr e)⟩
  by_cases h0 : Q' = [] ∧ U = []
  · refine ⟨NK, R, .map [], run _ (fun _ => rfl) (fun h => absurd h0 h) (fun h => absurd h0 h) (fun h => absurd h0 h)
      (fun h => absurd h0 h), akNK, lnNK, orNK, hR, [], rfl, mapsD_nil fun w hw => ?_⟩
    rcases hw.1 with h | h
    · exact (Q0.mp h0.1) h
    · exact (U0.mp h0.2) h
  have up := upd h0
  by_cases hS : BoxSame den lines ks NK nt nopt md Ds
  · refine ⟨NK, R, _, run _ (fun h => absurd h h0) (fun _ _ => rfl) (fun _ h => absurd hS h) (fun _ h => absurd hS h)
      (fun _ h => absurd hS h), akNK, lnNK, orNK, hR, _, rfl, mapsD_field (OField.mono (fun _ h => MLit.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) h) fbd) fun w => ?_⟩
    rw [sbd]
    exact ⟨fun h => ⟨up, fun _ => h, fun h' => absurd hS h'⟩, fun h => h.2.1 hS⟩
  by_cases hp : BoxPresent den lines ks NK nt nopt md Ds
  · by_cases hu : nopt = Bool.false ∧ md ≠ "keep" ∧ Ds.length ≠ 12
    · obtain ⟨X', eX, mX⟩ := mapsD_box (E := F (boxLvl lines + mapClimb 1 1)) (Ty := Ty) (den := den) (res := r) (S := BoxRes den lines ks AK NK R nt nopt md Ds) (by
        rcases hr with ⟨rfl, emp⟩ | ⟨c, rfl, fc, sc⟩
        · refine Or.inl ⟨rfl, fun w ⟨_, _, hq⟩ => ?_⟩
          have := emp w
          rw [(sbo w).mpr ((semBo w).mpr (hq hS).1)] at this
          cases h : denMF Ty den bu w
          · rw [h] at this; cases this
          · exact ((hq hS).2 hp).1 hu ((sbu w).mp h)
        · refine Or.inr ⟨c, rfl, fc, fun w => ?_⟩
          rw [sc, Bool.and_eq_true, Bool.not_eq_true', sbo, semBo]
          constructor
          · rintro ⟨hb, hu'⟩
            refine ⟨up, fun h => absurd h hS, fun _ => ⟨hb, fun _ => ⟨fun _ h => ?_, fun h => absurd hu h⟩⟩⟩
            rw [(sbu w).mpr h] at hu'
            simp at hu'
          · rintro ⟨-, -, hq⟩
            refine ⟨(hq hS).1, ?_⟩
            cases h : denMF Ty den bu w
            · rfl
            · exact absurd ((sbu w).mp h) (((hq hS).2 hp).1 hu))
      exact ⟨NK, R, r, run r (fun h => absurd h h0) (fun _ h => absurd h hS) (fun _ _ h => absurd hp h)
        (fun _ _ _ _ => rr.symm) (fun _ _ _ h => absurd hu h), akNK, lnNK, orNK, hR, X', eX,
        MapsD.mono (fun h => lvl_le mono (by unfold boxGLvl; omega) h) mX⟩
    · rcases domains_add (n + 3) bo sP2 [] [] with ⟨rda, req⟩ | ⟨rda, nreq⟩
      · obtain ⟨oX, hX⟩ := domains_result obT mono sub fT fN ops (j := boxLvl lines) (nU := 1) (T := 2)
          (by unfold boxGLvl at hM; omega) [] [bo] (by simp) (by simpa using fbo) (by simp)
          (by simp) [bo] (by simp) (by simp)
        obtain ⟨X', rX', mX, -⟩ := hX (n + 2) (by omega)
        replace mX := MapsD.mono (E' := F (boxGLvl lines)) (fun h => lvl_le mono (by unfold boxGLvl; omega) h) mX
        refine ⟨NK, R, _, run _ (fun h => absurd h h0) (fun _ h => absurd h hS) (fun _ _ h => absurd hp h)
          (fun _ _ _ h => absurd h hu) (fun _ _ _ _ => by rw [rda]; simpa using rX'.symm), akNK, lnNK, orNK, hR, X',
          rfl, congr mX fun w => ?_⟩
        simp only [List.not_mem_nil, false_and, exists_false, false_or, List.mem_singleton, exists_eq_left]
        rw [sbo, semBo]
        exact ⟨fun hb => ⟨up, fun h => absurd h hS, fun _ => ⟨hb, fun _ => ⟨fun h => absurd h hu, fun _ =>
          msem_req_ne_none sP2 req ((semBo w).mpr hb)⟩⟩⟩, fun h => (h.2.2 hS).1⟩
      · obtain ⟨oX, hX⟩ := domains_result obT mono sub fT fN ops (j := boxLvl lines) (nU := 1) (T := 2)
          (by unfold boxGLvl at hM; omega) [bo] [] (by simpa using fbo) (by simp) (by simp)
          (by simp) [bo] (by simp) (fun b mb => by simp at mb; subst mb; exact obo)
        obtain ⟨X', rX', mX, -⟩ := hX (n + 2) (by omega)
        replace mX := MapsD.mono (E' := F (boxGLvl lines)) (fun h => lvl_le mono (by unfold boxGLvl; omega) h) mX
        refine ⟨NK, R, _, run _ (fun h => absurd h h0) (fun _ h => absurd h hS) (fun _ _ h => absurd hp h)
          (fun _ _ _ h => absurd h hu) (fun _ _ _ _ => by rw [rda]; simpa using rX'.symm), akNK, lnNK, orNK, hR, X',
          rfl, congr mX fun w => ?_⟩
        simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, false_and, exists_false, or_false]
        rw [sbo, semBo]
        exact ⟨fun ⟨hb, hn⟩ => ⟨up, fun h => absurd h hS, fun _ => ⟨hb, fun _ => ⟨fun h => absurd h hu, fun _ => hn⟩⟩⟩,
          fun ⟨_, _, hq⟩ => ⟨(hq hS).1, ((hq hS).2 hp).2 hu⟩⟩
  · refine ⟨NK, R, _, run _ (fun h => absurd h h0) (fun _ h => absurd h hS) (fun _ _ _ => rfl) (fun _ _ h => absurd h hp)
      (fun _ _ h => absurd h hp), akNK, lnNK, orNK, hR, _, rfl, mapsD_field (OField.mono (fun _ h => MLit.mono (fun _ h => lvl_le mono (by unfold boxGLvl; omega) h) h) fbo) fun w => ?_⟩
    rw [sbo, semBo]
    exact ⟨fun hb => ⟨up, fun h => absurd h hS, fun _ => ⟨hb, fun h => absurd h hp⟩⟩, fun h => (h.2.2 hS).1⟩

end


end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! `map_update_widen/3` for any constant update: the chain of `widen_line`, with the values a kind gets given by a
predicate `P` on kinds instead of a value. -/

/-- The values an update puts at the keys of a kind of a line: the new type, when forcing or when the line's tag gives
the kind a value. -/
def NewP (den : Term → V → Prop) (nt : Term) (md : String) (tag : Term) (d : String) (x : V) : Prop :=
  den nt x ∧ (md = "force" ∨ ∃ y, den (tagType tag d) y)

/-- Kinds whose update field is not empty, at a line's tag. -/
def UpdNE (den : Term → V → Prop) (nt : Term) (nopt : Bool) (md : String) (tag : Term) (d : String) : Prop :=
  md = "keep" ∨ ((md = "force" ∨ ∃ y, den (tagType tag d) y) ∧ (nopt = Bool.true ∨ ∃ x, den nt x))

theorem zip_cover {α β : Type} {A : List α} {B : List β} (h : B.length = A.length) :
    (∀ b ∈ B, ∃ a ∈ A, (a, b) ∈ A.zip B) ∧ ∀ a ∈ A, ∃ b ∈ B, (a, b) ∈ A.zip B := by
  constructor
  · intro b mb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mb
    exact ⟨A[i]'(by omega), List.getElem_mem _, List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩⟩
  · intro a ma
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
    exact ⟨B[i]'(by omega), List.getElem_mem _, List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩⟩

/-- Whether a widened line is among the updated maps: when keeping, no kind loses the values of the line's tag and the
line does not hold the empty map; otherwise, some kind gets a value. -/
def WPres (den : Term → V → Prop) (L tag : Term) (Ds : List String) (P : String → V → Prop) (md : String) : Prop :=
  (md = "keep" → (¬∃ d ∈ Ds, (∃ y, den (tagType tag d) y) ∧ ¬∃ x, P d x) ∧ ¬InMLine den L wNone) ∧
    (md ≠ "keep" → ∃ d ∈ Ds, ∃ x, P d x)

theorem wlineP_congr {L : Term} {A B : List String} (h : ∀ d, d ∈ A ↔ d ∈ B) {P : String → V → Prop} {w : MW V} :
    WLineP den L A P w ↔ WLineP den L B P w := by
  simp only [WLineP, WMSemP, WTagP, KeptNeg, NWideP, h]

theorem wPres_congr {L tag : Term} {A B : List String} (h : ∀ d, d ∈ A ↔ d ∈ B) {P : String → V → Prop}
    {md : String} : WPres den L tag A P md ↔ WPres den L tag B P md := by
  simp only [WPres, h]

/-- A literal with a required field holds no empty map. -/
theorem wmsemP_ne_none {tag : Term} {l : List (Term × Term)} (sl : FieldsV E l) (hr : HasReq l) {Ds : List String}
    {P : String → V → Prop} {w : MW V} (h : WMSemP den tag l Ds P w) : w ≠ wNone := by
  rintro rfl
  obtain ⟨e, me, t, he⟩ := hr
  obtain ⟨⟨s, es⟩, -⟩ := sl.1 e me
  have := h.1 s
  unfold FSem at this
  rw [lookup_of_mem sl me es] at this
  simp only at this
  rw [he, show (Term.atom "false") = boolAtom Bool.false from rfl, fieldSem_mk] at this
  simp [wNone] at this

/-- The maps `map_update_widen/3` gives from a line, for any constant update: the widened line, at the kinds whose
new field is not empty, without the empty map when the line is updated. -/
def WLG (den : Term → V → Prop) (nt : Term) (nopt : Bool) (md : String) (Ds : List String) (L : Term) (w : MW V) :
    Prop :=
  ∃ (tag : Term) (l : List (Term × Term)) (negs : List Term), L = .tuple #[tag, fieldsTerm l, Term.list negs] ∧
    ∃ Ds' : List String, (∀ d, d ∈ Ds' ↔ d ∈ Ds ∧ UpdNE den nt nopt md tag d) ∧ Ds' ≠ [] ∧
      WLineP den L Ds' (NewP den nt md tag) w ∧ (WPres den L tag Ds' (NewP den nt md tag) md → w ≠ wNone)

/-! `map_update_widen/3` for any constant update (`cOp nt nopt md`) over the leveled classes, with the class of each
result named (the new types one level above the lines, the widened tags and outputs two levels above, the union `wlev` levels above). -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (ob : OptBase B V den K)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include obT mono sub fT fN ops inB ob subcB

omit ob subcB in
/-- The update of one domain by `map_update_widen/3`, for any constant update: nothing when the new field is empty,
otherwise the kind, the tag's type there, and the new type. -/
theorem widen_update_gen (h0 : 0 < M) {m : Nat} (hm : K ≤ m) {nt : Term} (hnt : B nt) (nopt : Bool)
    {md : String} (hmd : Mode md) {tag : Term} (g : TagV B tag) (d : String) :
    ∃ r, Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3» (D m) (cOp nt nopt md) tag (.atom d) = .ok r ∧
      ((¬UpdNE den nt nopt md tag d ∧ r = .nil) ∨
        (UpdNE den nt nopt md tag d ∧ ∃ u, r = Term.list [u] ∧ DomUpdP (F 1) den tag (NewP den nt md tag) d u)) := by
  obtain ⟨Fv, rF, hF, sF⟩ := update_field_gen (lcF obT mono sub fT fN ops (i := 0) h0) hm (inB hnt) nopt hmd (old := .tuple #[tagType tag d, .atom "true"])
    ⟨_, Bool.true, rfl, tagType_valueP (fT 0) (fN 0) (TagV.mono (fun _ h => inB h) g) d⟩
  obtain ⟨t, o, rfl, ht⟩ := hF
  obtain ⟨b, rb, sb⟩ := field_empty_valB (lbF obT sub fT fN 1) ⟨t, o, rfl, ht⟩
  have rb := rb _ hm
  have o1 : ∀ x, FieldSem den (.tuple #[tagType tag d, .atom "true"]) (some x) ↔ den (tagType tag d) x := fun x => by
    rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
  have o0 : FieldSem den (.tuple #[tagType tag d, .atom "true"]) none := by
    rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
  have st : ∀ x, den t x ↔ NewP den nt md tag d x := fun x => by
    have := sF (some x)
    rw [fieldSem_mk, NewF] at this
    simp only [o1, o0, true_and] at this
    simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or] at this
    rw [this, NewP]
    grind
  have ne : (∃ o', NewF den nt nopt md (FieldSem den (.tuple #[tagType tag d, .atom "true"])) o') ↔
      UpdNE den nt nopt md tag d := by
    simp only [NewF, o1, o0, true_and, UpdNE]
    constructor
    · rintro ⟨o', h⟩
      grind
    · rintro (rfl | ⟨hf, hn⟩)
      · exact ⟨none, by simp⟩
      · have val : ∃ o', (o' = none ∧ nopt = Bool.true) ∨ ∃ x, o' = some x ∧ den nt x := by
          rcases hn with hn | ⟨x, hx⟩
          · exact ⟨none, Or.inl ⟨rfl, hn⟩⟩
          · exact ⟨some x, Or.inr ⟨x, rfl, hx⟩⟩
        obtain ⟨o', ho'⟩ := val
        exact ⟨o', by grind⟩
  have bI : b = Bool.true ↔ ¬UpdNE den nt nopt md tag d := by
    rw [sb, ← ne]
    simp only [sF, not_exists]
  have ev : Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3» (D m) (cOp nt nopt md) tag (.atom d) =
      .ok (if b = Bool.true then .nil else Term.list [.tuple #[.atom d, tagType tag d, t]]) := by
    rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
    · simp only [tagType, ↓reduceIte] at rF ⊢
      simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
      rw [rb]; cases b <;> simp [boolAtom, Term.list]
    · have tc : tagType (.atom "closed") d = .map [] := by simp [tagType]
      rw [tc] at rF ⊢
      simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
      rw [rb]; cases b <;> simp [boolAtom, Term.list]
    · have fd := find_dom d dv
      have ne := fieldsTerm_ne_atom dl
      have il := is_list_fieldsTerm dl
      have gt : Elixir.Module.Types.Descr.«fields_get/3» (fieldsTerm dl) (.atom d) (.map []) =
          .ok (tagType (fieldsTerm dl) d) := by
        rw [tagType_dom]
        simp [Elixir.Module.Types.Descr.«fields_get/3», fd]
        cases mapLookup dl (.atom d) <;> rfl
      generalize tagType (fieldsTerm dl) d = TT at gt rF ⊢
      generalize fieldsTerm dl = T at fd ne il gt
      rw [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3».eq_def]
      simp only
      split
      · exact absurd rfl (ne _)
      · exact absurd rfl (ne _)
      · simp [il, gt, rF]
        rw [rb]; cases b <;> simp [boolAtom, Term.list]
  refine ⟨_, ev, ?_⟩
  by_cases hb : b = Bool.true
  · exact Or.inl ⟨bI.mp hb, by simp [hb]⟩
  · refine Or.inr ⟨Classical.not_not.mp fun h => hb (bI.mpr h), _, by simp [hb], t, rfl, ht, st⟩

omit ob subcB in
/-- The domain updates of a line, by `lists:flatmap/2` over the domains, for any constant update: the kinds whose new
field is not empty. -/
theorem widen_updates_gen (h0 : 0 < M) {m : Nat} (hm : K ≤ m) {nt : Term} (hnt : B nt) (nopt : Bool)
    {md : String} (hmd : Mode md) {tag : Term} (g : TagV B tag) :
    ∀ Ds : List String, ∃ (Ds' : List String) (U : List Term), Erlang.lists.«flatmap_1/2» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[cOp nt nopt md, tag])
        (Term.list (Ds.map Term.atom)) = .ok (Term.list U) ∧ U.length = Ds'.length ∧
      (∀ p ∈ Ds'.zip U, DomUpdP (F 1) den tag (NewP den nt md tag) p.1 p.2) ∧
      ∀ d, d ∈ Ds' ↔ d ∈ Ds ∧ UpdNE den nt nopt md tag d
  | [] => ⟨[], [], by simp [Erlang.lists.«flatmap_1/2», Term.list], rfl, by simp, by simp⟩
  | d :: Ds => by
    obtain ⟨r, rr, hr⟩ := widen_update_gen obT mono sub fT fN ops inB h0 hm hnt nopt hmd g d
    obtain ⟨Ds', U, rU, lU, fU, mU⟩ := widen_updates_gen h0 hm hnt nopt hmd g Ds
    have step : ∀ r', (r' = [] ∨ ∃ u, r' = [u]) → r = Term.list r' → Erlang.lists.«flatmap_1/2» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[cOp nt nopt md, tag])
        (Term.list ((d :: Ds).map Term.atom)) = .ok (Term.list (r' ++ U)) := fun r' hr' e => by
      subst e
      rw [Erlang.lists.«flatmap_1/2».eq_def]
      rcases hr' with rfl | ⟨u, rfl⟩
      · simp only [Term.list, List.map] at rU rr ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure, rr, rU]
      · simp only [Term.list, List.map] at rU rr ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure, rr, rU]
    rcases hr with ⟨nu, rfl⟩ | ⟨hu, u, rfl, du⟩
    · refine ⟨Ds', U, by simpa using step [] (Or.inl rfl) rfl, lU, fU, fun d' => ?_⟩
      rw [mU d']
      constructor
      · rintro ⟨m', h⟩; exact ⟨List.mem_cons_of_mem _ m', h⟩
      · rintro ⟨m', h⟩
        rcases List.mem_cons.mp m' with rfl | m'
        · exact absurd h nu
        · exact ⟨m', h⟩
    · refine ⟨d :: Ds', u :: U, by simpa using step [u] (Or.inr ⟨u, rfl⟩) rfl, by simp [lU], fun p mp => ?_, fun d' => ?_⟩
      · rcases List.mem_cons.mp mp with rfl | mp
        · exact du
        · exact fU p mp
      · rw [List.mem_cons, mU d', List.mem_cons]
        constructor
        · rintro (rfl | ⟨m', h⟩)
          · exact ⟨Or.inl rfl, hu⟩
          · exact ⟨Or.inr m', h⟩
        · rintro ⟨rfl | m', h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m', h⟩

/-- A line of `map_update_widen/3`, for any constant update, over the levels: the output two levels up, with at most
`lineCost` literals. -/
theorem widen_line_gen (h1 : 1 < M) {n : Nat} (hn : K ≤ n) {nt : Term} (hnt : B nt) (nopt : Bool)
    {md : String} (hmd : Mode md) (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds)
    {tag : Term} {l : List (Term × Term)} {negs : List Term} (hL : MLine B (.tuple #[tag, fieldsTerm l, Term.list negs]))
    (Up Un : List Term) :
    ∃ Ds' : List String, (∀ d, d ∈ Ds' ↔ d ∈ Ds ∧ UpdNE den nt nopt md tag d) ∧
      ((Ds' = [] ∧ (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.tuple #[tag, fieldsTerm l, Term.list negs],
            .tuple #[Term.list Up, Term.list Un]] = .ok (.tuple #[Term.list Up, Term.list Un])) ∨
       (Ds' ≠ [] ∧ ∃ out, MField (F 2) out ∧
        (∃ Us : List Term, Us.length ≤ lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) ∧ OField (· ∈ Us) out) ∧
        (∀ w, denMF Ty den out w = Bool.true ↔
          WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w) ∧
        (((D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.tuple #[tag, fieldsTerm l, Term.list negs],
            .tuple #[Term.list Up, Term.list Un]] = .ok (.tuple #[Term.list Up, Term.list (out :: Un)]) ∧
          (¬WPres den (.tuple #[tag, fieldsTerm l, Term.list negs]) tag Ds' (NewP den nt md tag) md ∨ HasReq l)) ∨
         ((D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.tuple #[tag, fieldsTerm l, Term.list negs],
            .tuple #[Term.list Up, Term.list Un]] = .ok (.tuple #[Term.list (out :: Up), Term.list Un]) ∧
          WPres den (.tuple #[tag, fieldsTerm l, Term.list negs]) tag Ds' (NewP den nt md tag) md ∧ ¬HasReq l)))) := by
  have hL' := hL
  obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hL'
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  obtain ⟨Ds', U, rU, lU, fU, mU⟩ := widen_updates_gen obT mono sub fT fN ops inB (by omega) (m := n + 3)
    (by omega) hnt nopt hmd g Ds
  have hD' : ∀ d ∈ Ds', d ∈ domainKinds := fun d m' => hD d ((mU d).mp m').1
  have hA' : "atom" ∉ Ds' := fun m' => hA ((mU _).mp m').1
  have pureE : ∀ a, (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
      #[Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.tuple #[tag, fieldsTerm l, Term.list negs], a] =
      Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4» (D (n + 4)) (Term.list (Ds.map Term.atom))
        (cOp nt nopt md) (.tuple #[tag, fieldsTerm l, Term.list negs]) a := fun a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-3-/2».pure]
  have flat : Erlang.lists.«flatmap/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[cOp nt nopt md, tag])
      (Term.list (Ds.map Term.atom)) = .ok (Term.list U) := by
    simpa [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2»] using rU
  refine ⟨Ds', mU, ?_⟩
  by_cases e0 : Ds' = []
  · subst e0
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero lU
    refine Or.inl ⟨rfl, ?_⟩
    rw [pureE]
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, Term.list, Erlang.erlang.«==/2»]
  refine Or.inr ⟨e0, ?_⟩
  obtain ⟨T, rT, hT⟩ := widen_tag obT mono sub fT fN ops inB ob subcB h1 g g Bool.false Ds' U
    lU fU hD'
  have rT := rT (n + 2) (by omega)
  rcases hT with ⟨h, -⟩ | ⟨-, gT, sT⟩
  · cases h
  replace rT : Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 4)) tag (Term.list U) (.atom "false") = .ok T := rT
  obtain ⟨b0, rb0, fb0, ⟨k0, eb0⟩, sb0⟩ := map_new_leafW obT (E := F 2) (fun h => sub h) gT
    (FieldsV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) sl)
  obtain ⟨out, rout, fout, ⟨Us, lUs, oUs⟩, sout⟩ := widen_negs obT mono sub fT fN ops inB ob subcB h1 g Ds' hA' U lU fU hD' negs lits b0 fb0 [b0] (by rw [eb0]; exact ofield_leaf (by simp))
  have rout := rout (n + 1) (by omega)
  have semOut : ∀ w, denMF Ty den out w = Bool.true ↔
      WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w := by
    intro w
    rw [sout, sb0, msem_widen obT (TagV.mono (fun _ h => sub (inB h)) g) (TagV.mono (fun _ h => sub h) gT) hA' sT]
    constructor
    · rintro ⟨h, hn'⟩; exact ⟨tag, l, negs, rfl, h, hn'⟩
    · rintro ⟨tag', l', negs', e, h, hn'⟩
      obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
      obtain rfl := fieldsTerm_inj e₂
      obtain rfl := list_inj e₃
      exact ⟨h, hn'⟩
  have lit : ∃ Us : List Term, Us.length ≤ lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) ∧ OField (· ∈ Us) out :=
    ⟨Us, Nat.le_trans lUs (by rw [lineCost_eq]; have : [b0].length = 1 := rfl; have := Nat.zero_le (2 ^ negs.length); omega),
      oUs⟩
  -- Whether the line is among the updated maps.
  have rWP := widenPair_eval (n + 4) U fun u mu => by
    obtain ⟨d, -, mp⟩ := (zip_cover lU).1 u mu
    obtain ⟨nt', eu, -, -⟩ := fU _ mp
    exact ⟨_, _, _, eu⟩
  obtain ⟨bp, rbp, sbp⟩ := present_gen (lbF obT sub fT fN 1) (m := n + 1) (by omega)
    [.tuple #[tag, fieldsTerm l, Term.list negs]] (by simpa using hL) nt nopt hmd (U.map domPair) fun p mp => by
      obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
      obtain ⟨d, -, mpz⟩ := (zip_cover lU).1 u mu
      obtain ⟨nt', eu, hnt', -⟩ := fU _ mpz
      simp only at eu
      subst eu
      exact ⟨_, nt', by simp [domPair], mono (inB (tagType_value ob.mopsE g d)), hnt'⟩
  -- The pairs are the kinds' old types and new values.
  have pairsI : ∀ (A : Prop → Prop → Prop), (∃ p ∈ U.map domPair, ∃ o n', p = .tuple #[o, n'] ∧
      A (∃ x, den o x) (∃ x, den n' x)) ↔ ∃ d ∈ Ds', A (∃ y, den (tagType tag d) y) (∃ x, NewP den nt md tag d x) := by
    intro A
    constructor
    · rintro ⟨p, mp, o, n', e, h⟩
      obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
      obtain ⟨d, md', mpz⟩ := (zip_cover lU).1 u mu
      obtain ⟨nt', eu, -, snt⟩ := fU _ mpz
      simp only at eu
      subst eu
      simp only [domPair, Term.tuple.injEq, List.cons.injEq, and_true, Array.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [propext (exists_congr snt)] at h
      exact ⟨d, md', h⟩
    · rintro ⟨d, md', h⟩
      obtain ⟨u, mu, mpz⟩ := (zip_cover lU).2 d md'
      obtain ⟨nt', eu, -, snt⟩ := fU _ mpz
      simp only at eu
      subst eu
      rw [← propext (exists_congr snt)] at h
      exact ⟨_, List.mem_map_of_mem mu, _, nt', by simp [domPair], h⟩
  have presI : bp = Bool.true ↔
      WPres den (.tuple #[tag, fieldsTerm l, Term.list negs]) tag Ds' (NewP den nt md tag) md := by
    rw [sbp, WPres]
    have k1 := pairsI (fun o n => o ∧ ¬n)
    have k2 := pairsI (fun _ n => n)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hk => ⟨fun hu => (h1 hk).1 ?_, (h1 hk).2 _ (List.mem_singleton_self _)⟩, fun hk => k2.mp (h2 hk)⟩
      obtain ⟨p, mp, o, n', e, ho, hn⟩ := k1.mpr hu
      exact ⟨p, mp, o, n', e, fun x hx => hn ⟨x, hx⟩, ho⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun hk => ⟨fun ⟨p, mp, o, n', e, hn, ho⟩ => (h1 hk).1 (k1.mp ⟨p, mp, o, n', e, ho, fun ⟨x, hx⟩ => hn x hx⟩),
        fun L' mL' => by simp at mL'; subst mL'; exact (h1 hk).2⟩, fun hk => k2.mpr (h2 hk)⟩
  have neU : Erlang.erlang.«==/2» (Term.list U) .nil = .ok (.atom "false") := by
    cases U with
    | nil => cases Ds' with
      | nil => exact absurd rfl e0
      | cons _ _ => simp at lU
    | cons u U' => simp [Term.list, eqq_val, boolAtom]
  refine ⟨out, fout, lit, semOut, ?_⟩
  cases bp
  · refine Or.inl ⟨?_, Or.inl fun h => by have := presI.mpr h; cases this⟩
    rw [pureE]
    simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, neU, rT, rb0, rout, rWP, rbp,
      Lynx.Except.ok_bind, pure_bind]
    simp [boolAtom, Lynx.Term.isMember]
  · rcases domains_add (n + 3) out sl Up Un with ⟨ra, hr⟩ | ⟨ra, hr⟩
    · refine Or.inl ⟨?_, Or.inr hr⟩
      rw [pureE]
      simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, neU, rT, rb0, rout, rWP, rbp,
        Lynx.Except.ok_bind, pure_bind]
      simp [boolAtom, Lynx.Term.isMember, ra]
    · refine Or.inr ⟨?_, presI.mp rfl, hr⟩
      rw [pureE]
      simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, neU, rT, rb0, rout, rWP, rbp,
        Lynx.Except.ok_bind, pure_bind]
      simp [boolAtom, Lynx.Term.isMember, ra]

/-- `map_update_widen/3` for any constant update at kinds other than atoms, over the levels, at level `wlev lines`. -/
theorem widen_run_gen {n : Nat} (hn : K ≤ n) {nt : Term} (hnt : B nt) (nopt : Bool)
    {md : String} (hmd : Mode md) (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L) (hM : wlev lines ≤ M) :
    ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines) (Term.list (Ds.map Term.atom))
        (cOp nt nopt md) = .ok (.map R) ∧
      MapsD (F (wlev lines)) Ty den R (fun w => ∃ L ∈ lines, WLG den nt nopt md Ds L w) := by
  have hM' : 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1 ≤ M := hM
  obtain ⟨r, ⟨Up, Un, rfl, fUp, fUn, lUp, lUn, ⟨Us, lUs, oUs⟩, sU⟩, run⟩ := foldl_rel_at (m := n + 5)
    "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" #[Term.list (Ds.map Term.atom), cOp nt nopt md]
    (fun pre a => ∃ Up Un, a = .tuple #[Term.list Up, Term.list Un] ∧ (∀ b ∈ Up, MField (F 2) b) ∧
      (∀ b ∈ Un, MField (F 2) b) ∧ Up.length ≤ pre.length ∧ Un.length ≤ pre.length ∧
      (∃ Us : List Term, Us.length ≤ fcost pre ∧ ∀ b ∈ Up, OField (· ∈ Us) b) ∧
      ∀ w, (((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨ ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔
        ∃ L ∈ pre, WLG den nt nopt md Ds L w) lines
    (fun pre L a mL ⟨Up, Un, ea, fUp, fUn, lUp, lUn, ⟨Us, lUs, oUs⟩, sU⟩ => by
      subst ea
      obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
      obtain ⟨Ds', mD, h⟩ := widen_line_gen obT mono sub fT fN ops inB ob subcB (by unfold wlev at hM; omega) hn hnt
        nopt hmd Ds hA hD (hl _ mL) Up Un
      have fc : fcost (pre ++ [.tuple #[tag, fieldsTerm l, Term.list negs]]) =
          fcost pre + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) := by simp [fcost]
      have lp : (pre ++ [Term.tuple #[tag, fieldsTerm l, Term.list negs]]).length = pre.length + 1 := by simp
      -- The maps the new line gives.
      have wlg : ∀ w, WLG den nt nopt md Ds (.tuple #[tag, fieldsTerm l, Term.list negs]) w ↔
          Ds' ≠ [] ∧ WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w ∧
            (WPres den (.tuple #[tag, fieldsTerm l, Term.list negs]) tag Ds' (NewP den nt md tag) md → w ≠ wNone) := by
        intro w
        constructor
        · rintro ⟨tag', l', negs', e, Ds'', mD'', ne'', hw, hp⟩
          obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
          obtain rfl := fieldsTerm_inj e₂
          obtain rfl := list_inj e₃
          have eq : ∀ d, d ∈ Ds'' ↔ d ∈ Ds' := fun d => (mD'' d).trans (mD d).symm
          refine ⟨fun e0 => ne'' ?_, (wlineP_congr eq).mp hw, fun p => hp ((wPres_congr eq).mpr p)⟩
          cases Ds'' with
          | nil => rfl
          | cons d _ => exact absurd ((eq d).mp List.mem_cons_self) (by simp [e0])
        · rintro ⟨ne', hw, hp⟩
          exact ⟨tag, l, negs, rfl, Ds', mD, ne', hw, hp⟩
      have grow : ∀ (X : MW V → Prop), (∀ w, (((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨
          ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔ ∃ L ∈ pre, WLG den nt nopt md Ds L w) →
          (∀ w, X w ↔ WLG den nt nopt md Ds (.tuple #[tag, fieldsTerm l, Term.list negs]) w) →
          ∀ w, ((∃ L ∈ pre, WLG den nt nopt md Ds L w) ∨ X w) ↔
            ∃ L ∈ pre ++ [.tuple #[tag, fieldsTerm l, Term.list negs]], WLG den nt nopt md Ds L w := by
        intro X _ hX w
        rw [hX]
        constructor
        · rintro (⟨L', mL', h'⟩ | h')
          · exact ⟨L', List.mem_append_left _ mL', h'⟩
          · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h'⟩
        · rintro ⟨L', mL', h'⟩
          rcases List.mem_append.mp mL' with mL' | mL'
          · exact Or.inl ⟨L', mL', h'⟩
          · simp at mL'; subst mL'; exact Or.inr h'
      rcases h with ⟨rfl, run⟩ | ⟨ne', out, fout, ⟨UsL, lUsL, oUsL⟩, sout, ⟨run, hp⟩ | ⟨run, hp, hr⟩⟩
      · refine ⟨_, ⟨Up, Un, rfl, fUp, fUn, by omega, by omega, ⟨Us, by omega, oUs⟩, fun w => ?_⟩, run⟩
        rw [sU w, ← grow (fun _ => False) sU (fun w => by rw [wlg]; simp) w]
        simp
      · refine ⟨_, ⟨Up, out :: Un, rfl, fUp, fun b mb => ?_, by omega, by simp; omega, ⟨Us, by omega, oUs⟩,
          fun w => ?_⟩, run⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact fout
          · exact fUn b mb
        · rw [← grow (fun w => denMF Ty den out w = Bool.true) sU (fun w => by
            rw [wlg, sout]
            constructor
            · intro hw
              refine ⟨ne', hw, fun p => ?_⟩
              rcases hp with np | hr
              · exact absurd p np
              · obtain ⟨tag', l', negs', e, hm, -⟩ := hw
                obtain ⟨rfl, e₂, -⟩ := tuple3_inj e
                obtain rfl := fieldsTerm_inj e₂
                exact wmsemP_ne_none sl hr hm
            · rintro ⟨-, hw, -⟩; exact hw) w, ← sU w]
          simp only [List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro (h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
      · refine ⟨_, ⟨out :: Up, Un, rfl, fun b mb => ?_, fUn, by simp; omega, by omega,
          ⟨Us ++ UsL, by simp; omega, fun b mb => ?_⟩, fun w => ?_⟩, run⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact fout
          · exact fUp b mb
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact OField.mono (fun t h => List.mem_append_right _ h) oUsL
          · exact OField.mono (fun t h => List.mem_append_left _ h) (oUs b mb)
        · rw [← grow (fun w => denMF Ty den out w = Bool.true ∧ w ≠ wNone) sU (fun w => by
            rw [wlg, sout]
            constructor
            · rintro ⟨hw, nw⟩; exact ⟨ne', hw, fun _ => nw⟩
            · rintro ⟨-, hw, hn'⟩; exact ⟨hw, hn' hp⟩) w, ← sU w]
          simp only [List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro (⟨h | h, nw⟩ | h)
            · exact Or.inr ⟨h, nw⟩
            · exact Or.inl (Or.inl ⟨h, nw⟩)
            · exact Or.inl (Or.inr h)
          · rintro ((h | h) | h)
            · exact Or.inl ⟨Or.inr h.1, h.2⟩
            · exact Or.inr h
            · exact Or.inl ⟨Or.inl h.1, h.2⟩)
    (.tuple #[.nil, .nil]) ⟨[], [], rfl, by simp, by simp, by simp, by simp, ⟨[], by simp, by simp⟩, fun w => by simp⟩
  obtain ⟨oR, hR⟩ := domains_result obT mono sub fT fN ops (j := 2) (nU := lines.length)
    (T := fcost lines + lines.length) hM' Up Un fUp fUn lUp lUn Us (by omega) oUs
  obtain ⟨R, rR, mR, -⟩ := hR (n + 3) (by omega)
  refine ⟨R, ?_, mR.1, mR.2.1, fun w => (mR.2.2 w).trans (sU w)⟩
  simp [Elixir.Module.Types.Descr.«map_update_widen/3», run]
  simpa [Term.list] using rR

end


theorem AgreeP.mono {Ds : List String} {P : String → V → Prop} {F G : List MKey} {w u : MW V}
    (h : AgreeP Ds P G w u) (sub : ∀ κ ∈ F, κ ∈ G) : AgreeP Ds P F w u :=
  ⟨h.1, h.2.1, fun k i m dk => h.2.2 k i (sub _ m) dk⟩

/-- A map holds a key of a kind. -/
def HasKind (u : MW V) (d : String) : Prop := ∃ k i, domKind k = d ∧ u (.dom k i) ≠ none

/-- A value of a map of a line at a key of a kind is a value of the line's tag there. -/
theorem inline_tag (ob : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u) {k : Fin 11}
    {i : Nat} {x : V} (e : u (.dom k i) = some x) : den (tagType tag (domKind k)) x := by
  have t := (inMLine_iff.mp hu).1.doms k i
  rw [tagSem_iff ob.lb g, e] at t
  rcases t with t | ⟨y, t, hy⟩
  · cases t
  · cases t; exact hy

theorem inline_hasKind (ob : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u) {d : String}
    (h : HasKind u d) : ∃ y, den (tagType tag d) y := by
  obtain ⟨k, i, rfl, ne⟩ := h
  cases e : u (.dom k i) with
  | none => exact absurd e ne
  | some x => exact ⟨x, inline_tag ob g hu e⟩

/-- A map of a line gives one holding a key of each kind the tag gives a value, agreeing elsewhere and on a finite
set of keys. -/
theorem line_extend (ob : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u)
    (SK : Fin 11 → Prop) (hS : ∀ k, SK k → ∃ y, den (tagType tag (domKind k)) y) (F : List MKey) :
    ∃ u', InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u' ∧ (∀ s, u' (.atom s) = u (.atom s)) ∧
      (∀ κ ∈ F, u' κ = u κ) ∧ (∀ k i, ¬SK k → u' (.dom k i) = u (.dom k i)) ∧ ∀ k, SK k → ∃ i, u' (.dom k i) ≠ none := by
  classical
  let J := freshIdx F
  let u' : MW V := fun κ => match κ with
    | .atom s => u (.atom s)
    | .dom k i => if h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J then some (hS k h.1).choose else u (.dom k i)
  have uD : ∀ k i, ¬(SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J) → u' (.dom k i) = u (.dom k i) := fun k i h => by
    simp only [u']; rw [dite_eq_right h]
  have uS : ∀ k i (h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J), u' (.dom k i) = some (hS k h.1).choose :=
    fun k i h => by simp only [u']; rw [dite_eq_left h]
  obtain ⟨m, nn⟩ := inMLine_iff.mp hu
  refine ⟨u', inMLine_iff.mpr ⟨⟨fun s => m.atoms s, fun k i => ?_⟩, fun N mN hN => ?_⟩, fun s => rfl,
    fun κ mκ => ?_, fun k i nk => uD k i (fun h => nk h.1), fun k sk => ?_⟩
  · by_cases h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J
    · rw [uS k i h, tagSem_iff ob.lb g]; exact Or.inr ⟨_, rfl, (hS k h.1).choose_spec⟩
    · rw [uD k i h]; exact m.doms k i
  · obtain ⟨kN, tN, lN, rfl, hm⟩ := hN
    refine nn _ mN ⟨kN, tN, lN, rfl, ⟨fun s => hm.atoms s, fun k i => ?_⟩⟩
    by_cases h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J
    · rw [h.2.1 i]; exact tagSem_none _ _
    · rw [← uD k i h]; exact hm.doms k i
  · cases κ with
    | atom s => rfl
    | dom k i => exact uD k i fun h => freshIdx_not_mem (k := k) (Nat.le_of_eq h.2.2.symm) mκ
  · by_cases ex : ∃ i, u (.dom k i) ≠ none
    · obtain ⟨i, hi⟩ := ex
      refine ⟨i, ?_⟩
      rw [uD k i fun h => hi (h.2.1 i)]; exact hi
    · have h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ J = J :=
        ⟨sk, fun i' => Classical.not_not.mp fun hh => ex ⟨i', hh⟩, rfl⟩
      exact ⟨J, by rw [uS k J h]; simp⟩

/-- The maps of a line are maps of the widened line. -/
theorem inline_wline (ob : OptBase E V den K) {L : Term} (hL : MLine E L) {Ds : List String}
    {P : String → V → Prop} {u : MW V} (hu : InMLine den L u) : WLineP den L Ds P u :=
  wline_of_agree ob (fun h => h) hL fun _ => ⟨u, hu, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => Or.inr (Or.inl rfl)⟩

/-- A line whose tag gives no value at the widened kinds, widened by no value, is the line. -/
theorem wline_static (ob : OptBase E V den K) {tag : Term} {l : List (Term × Term)} {negs : List Term}
    (hL : MLine E (.tuple #[tag, fieldsTerm l, Term.list negs])) {Ds : List String}
    (hT : ∀ d ∈ Ds, ∀ y, ¬den (tagType tag d) y) {P : String → V → Prop} (hP : ∀ d ∈ Ds, ∀ x, ¬P d x) {w : MW V}
    (hw : WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds P w) :
    InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w := by
  obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hL
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  obtain ⟨tag', l', negs', e, hm, hn⟩ := hw
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  refine inMLine_iff.mpr ⟨⟨hm.1, fun k i => ?_⟩, fun N mN hN => ?_⟩
  · rw [tagSem_iff ob.lb g]
    rcases hm.2 k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, hx⟩
    · exact absurd hx (hP _ dk x)
  · obtain ⟨kN, tN, lN, rfl, gN, -⟩ := lits N mN
    obtain ⟨kN', tN', lN', e', hm'⟩ := hN
    obtain ⟨-, rfl, e₃⟩ := tuple3_inj e'
    obtain rfl := fieldsTerm_inj e₃
    refine hn _ mN ⟨kN, tN, lN, rfl, fun d md y hy => absurd hy (hT d md y)⟩
      ⟨kN, tN, lN, rfl, fun s => hm'.atoms s, fun k i => ?_⟩
    have := hm'.doms k i
    rw [tagSem_iff ob.lb gN] at this
    rcases this with h | ⟨x, h, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, Or.inl hx⟩

/-- On finitely many lines, a property every finite set of keys meets on some line, antitone in the set, holds for
every finite set on one line. -/
theorem pigeon_lines {lines : List Term} {Q : Term → List MKey → Prop}
    (mono : ∀ L F G, Q L G → (∀ κ ∈ F, κ ∈ G) → Q L F) (h : ∀ F, ∃ L ∈ lines, Q L F) :
    ∃ L ∈ lines, ∀ F, Q L F := by
  classical
  let FL : Term → List MKey := fun L => if hr : ∃ F, ¬Q L F then hr.choose else []
  obtain ⟨L, mL, hq⟩ := h (lines.flatMap FL)
  refine ⟨L, mL, Classical.byContradiction fun nq => ?_⟩
  have hr : ∃ F, ¬Q L F := Classical.not_forall.mp nq
  have hF : FL L = hr.choose := by simp only [FL, hr, ↓reduceDIte]
  exact hr.choose_spec (mono L _ _ hq fun κ m => List.mem_flatMap.mpr ⟨L, mL, hF ▸ m⟩)

/-- The values an update may put at the keys of a kind of a map: the new type, when forcing or when the map holds a
key of the kind. -/
def NewU (den : Term → V → Prop) (nt : Term) (md : String) (u : MW V) (d : String) (x : V) : Prop :=
  den nt x ∧ (md = "force" ∨ HasKind u d)

/-- The maps `map_update_widen/3` gives for a constant update, from the maps of a type: on every finite set of keys,
some map of the type, holding a key of an updated kind when rejecting, agrees as `AgreeP` requires. -/
def WSem (den : Term → V → Prop) (M : MW V → Prop) (nt : Term) (md : String) (Ds : List String) (w : MW V) : Prop :=
  ∀ F, ∃ u, M u ∧ (md = "reject" → ∃ d ∈ Ds, HasKind u d) ∧ AgreeP Ds (NewU den nt md u) F w u

/-- `WSem` without the empty map when keys get values, unless keeping and the type holds it. -/
def WRes (den : Term → V → Prop) (M : MW V → Prop) (nt : Term) (md : String) (Ds : List String) (w : MW V) : Prop :=
  WSem den M nt md Ds w ∧ ((∃ x, den nt x) → (md = "keep" → w = wNone → M wNone) ∧ (md ≠ "keep" → w ≠ wNone))

theorem updNE_iff {nt : Term} {nopt : Bool} (hne : nopt = Bool.true ∨ ∃ x, den nt x) {md : String} (hmd : Mode md)
    {tag : Term} {d : String} : UpdNE den nt nopt md tag d ↔ (md = "reject" → ∃ y, den (tagType tag d) y) := by
  unfold UpdNE
  rcases hmd with rfl | rfl | rfl
  · simp [hne]
  · simp
  · simp [hne]

/-- The widened lines of a type hold the maps `WRes` describes. -/
theorem wlg_sem (ob : OptBase E V den K) {lines : List Term} (hl : ∀ L ∈ lines, MLine E L) {nt : Term} (nopt : Bool)
    (hne : nopt = Bool.true ∨ ∃ x, den nt x) {md : String} (hmd : Mode md) {Ds : List String} (hA : "atom" ∉ Ds)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) (w : MW V) :
    (∃ L ∈ lines, WLG den nt nopt md Ds L w) ↔ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) nt md Ds w := by
  classical
  constructor
  · rintro ⟨L, mL, tag, l, negs, rfl, Ds', mD, ne', hw, hp⟩
    obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hl _ mL
    obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
    obtain rfl := fieldsTerm_inj e₂
    obtain rfl := list_inj e₃
    have hD' : ∀ d ∈ Ds', d ∈ domainKinds := fun d m' => hD d ((mD d).mp m').1
    have hA' : "atom" ∉ Ds' := fun m' => hA ((mD _).mp m').1
    refine ⟨fun F => ?_, fun hnt => ⟨?_, ?_⟩⟩
    · obtain ⟨u, hu, a1, a2, a3⟩ := wline_witness ob (fun h => h) (hl _ mL) hA' hD' hw F
      obtain ⟨u', hu', b1, bF, bS, bK⟩ := line_extend ob g hu
        (fun k => domKind k ∈ Ds' ∧ ∃ y, den (tagType tag (domKind k)) y) (fun _ h => h.2) F
      refine ⟨u', ⟨_, mL, hu'⟩, fun hr => ?_, fun s => (a1 s).trans (b1 s).symm, fun k i nk => ?_,
        fun k i mF dk => ?_⟩
      · obtain ⟨d, md'⟩ := List.exists_mem_of_ne_nil Ds' ne'
        obtain ⟨dD, up⟩ := (mD d).mp md'
        have tne := (updNE_iff hne hmd).mp up hr
        obtain ⟨k, rfl⟩ := domKind_of (hD _ dD) (fun h => hA (h ▸ dD))
        obtain ⟨i, hi⟩ := bK k ⟨md', tne⟩
        exact ⟨_, dD, k, i, rfl, hi⟩
      · have nk' : domKind k ∉ Ds' := fun m' => nk ((mD _).mp m').1
        rw [a2 k i nk', bS k i (fun h => nk' h.1)]
      · by_cases dk' : domKind k ∈ Ds'
        · rcases a3 k i mF dk' with h | h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (h.trans (bF _ mF).symm))
          · refine Or.inr (Or.inr ⟨x, h, hx.1, ?_⟩)
            rcases hx.2 with hf | tne
            · exact Or.inl hf
            · obtain ⟨i', hi'⟩ := bK k ⟨dk', tne⟩
              exact Or.inr ⟨k, i', rfl, hi'⟩
        · exact Or.inr (Or.inl ((a2 k i dk').trans (bF _ mF).symm))
    · rintro rfl rfl
      by_cases inL : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) wNone
      · exact ⟨_, mL, inL⟩
      obtain ⟨x, hx⟩ := hnt
      exact absurd rfl (hp ⟨fun _ => ⟨fun ⟨d, md', ⟨y, hy⟩, hn⟩ => hn ⟨x, hx, Or.inr ⟨y, hy⟩⟩, inL⟩,
        fun hk => absurd rfl hk⟩)
    · intro nk
      obtain ⟨d, md'⟩ := List.exists_mem_of_ne_nil Ds' ne'
      obtain ⟨x, hx⟩ := hnt
      refine hp ⟨fun hk => absurd hk nk, fun _ => ⟨d, md', x, hx, ?_⟩⟩
      rcases hmd with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl nk
      · exact Or.inr ((updNE_iff hne (Or.inr (Or.inr rfl))).mp ((mD d).mp md').2 rfl)
  · rintro ⟨hs, he⟩
    by_cases special : md = "keep" ∧ (∃ x, den nt x) ∧ w = wNone
    · obtain ⟨rfl, hnt, rfl⟩ := special
      obtain ⟨L, mL, hL⟩ := (he hnt).1 rfl rfl
      obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
      exact ⟨_, mL, tag, l, negs, rfl, Ds, fun d => ⟨fun m' => ⟨m', Or.inl rfl⟩, fun h => h.1⟩, neD,
        inline_wline ob (hl _ mL) hL, fun p => absurd hL (p.1 rfl).2⟩
    obtain ⟨L, mL, hQ⟩ := pigeon_lines (lines := lines)
      (Q := fun L F => ∃ u, InMLine den L u ∧ (md = "reject" → ∃ d ∈ Ds, HasKind u d) ∧
        AgreeP Ds (NewU den nt md u) F w u)
      (fun L F G ⟨u, hu, hr, a⟩ sub => ⟨u, hu, hr, a.mono sub⟩)
      (fun F => by
        obtain ⟨u, ⟨L, mL, hu⟩, hr, a⟩ := hs F
        exact ⟨L, mL, u, hu, hr, a⟩)
    obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
    let Ds' := Ds.filter (fun d => decide (UpdNE den nt nopt md tag d))
    have mD : ∀ d, d ∈ Ds' ↔ d ∈ Ds ∧ UpdNE den nt nopt md tag d := fun d => by simp [Ds']
    have hk : ∀ d, d ∈ Ds → d ∉ Ds' → md = "reject" ∧ ∀ y, ¬den (tagType tag d) y := fun d dD nD => by
      have : ¬UpdNE den nt nopt md tag d := fun h => nD ((mD d).mpr ⟨dD, h⟩)
      rw [updNE_iff hne hmd] at this
      obtain ⟨hr, hy⟩ := Classical.not_imp.mp this
      exact ⟨hr, fun y h => hy ⟨y, h⟩⟩
    have noKey : ∀ k i, domKind k ∈ Ds → domKind k ∉ Ds' → w (.dom k i) = none ∧
        ∀ u, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u → u (.dom k i) = none := by
      intro k i dD nD
      obtain ⟨hr, hy⟩ := hk _ dD nD
      have uN : ∀ u, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u → u (.dom k i) = none := by
        intro u hu
        cases e : u (.dom k i) with
        | none => rfl
        | some x => exact absurd (inline_tag ob g hu e) (hy x)
      refine ⟨?_, uN⟩
      obtain ⟨u, hu, -, a⟩ := hQ [.dom k i]
      rcases a.2.2 k i (List.mem_singleton_self _) dD with h | h | ⟨x, h, hx⟩
      · exact h
      · exact h.trans (uN u hu)
      · rcases hx.2 with hf | hK
        · rw [hr] at hf; simp at hf
        · obtain ⟨y, hy'⟩ := inline_hasKind ob g hu hK
          exact absurd hy' (hy y)
    have ne' : Ds' ≠ [] := by
      by_cases hr : md = "reject"
      · obtain ⟨u, hu, hk', -⟩ := hQ []
        obtain ⟨d, dD, hK⟩ := hk' hr
        have := inline_hasKind ob g hu hK
        intro e
        have m' := (mD d).mpr ⟨dD, (updNE_iff hne hmd).mpr fun _ => this⟩
        rw [e] at m'; cases m'
      · obtain ⟨d, dD⟩ := List.exists_mem_of_ne_nil Ds neD
        intro e
        have m' := (mD d).mpr ⟨dD, (updNE_iff hne hmd).mpr fun h => absurd h hr⟩
        rw [e] at m'; cases m'
    have hw : WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w :=
      wline_of_agree ob (fun h => h) (hl _ mL) fun F => by
        obtain ⟨u, hu, -, a⟩ := hQ F
        refine ⟨u, hu, a.1, fun k i nD => ?_, fun k i mF dk => ?_⟩
        · by_cases dD : domKind k ∈ Ds
          · obtain ⟨hw, hu'⟩ := noKey k i dD nD
            rw [hw, hu' u hu]
          · exact a.2.1 k i dD
        · rcases a.2.2 k i mF ((mD _).mp dk).1 with h | h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr ⟨x, h, hx.1, ?_⟩)
            rcases hx.2 with hf | hK
            · exact Or.inl hf
            · exact Or.inr (inline_hasKind ob g hu hK)
    refine ⟨_, mL, tag, l, negs, rfl, Ds', mD, ne', hw, fun p => ?_⟩
    rintro rfl
    by_cases mk : md = "keep"
    · subst mk
      by_cases hnt : ∃ x, den nt x
      · exact special ⟨rfl, hnt, rfl⟩
      · -- Deleting: no kind gets a value, so every updated kind lacks values and the line is unchanged.
        have tE : ∀ d ∈ Ds', ∀ y, ¬den (tagType tag d) y := fun d md' y hy =>
          (p.1 rfl).1 ⟨d, md', ⟨y, hy⟩, fun ⟨x, hx⟩ => hnt ⟨x, hx.1⟩⟩
        exact (p.1 rfl).2 (wline_static ob (hl _ mL) tE (fun d _ x hx => hnt ⟨x, hx.1⟩) hw)
    · obtain ⟨d, -, x, hx, -⟩ := p.2 mk
      exact (he ⟨x, hx⟩).2 mk rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! The maps of `map_update_box/6`, described from the maps of a type rather than its lines. -/

/-- The maps hold atom keys outside every finite set. -/
def AtomsInf (M : MW V → Prop) : Prop := ∀ F : List String, ∃ u, M u ∧ ∃ s, s ∉ F ∧ u (.atom s) ≠ none

/-- The maps hold keys of a kind: atoms outside every finite set, or keys of another kind. -/
def KindHeld (M : MW V → Prop) (d : String) : Prop :=
  (d = "atom" → AtomsInf M) ∧ (d ≠ "atom" → ∃ u, M u ∧ HasKind u d)

/-- A value the maps hold at a key of a kind other than atoms. -/
def KindVal (M : MW V → Prop) (d : String) (x : V) : Prop := ∃ u k j, M u ∧ domKind k = d ∧ u (.dom k j) = some x

/-- The values an update puts at the keys of a kind. -/
def NewDomS (den : Term → V → Prop) (M : MW V → Prop) (nt : Term) (md : String) (d : String) (x : V) : Prop :=
  den nt x ∧ (md = "force" ∨ KindHeld M d)

/-- Kinds whose update field is not empty. -/
def DomNES (den : Term → V → Prop) (M : MW V → Prop) (nt : Term) (nopt : Bool) (md : String) (d : String) : Prop :=
  md = "keep" ∨ ((md = "force" ∨ KindHeld M d) ∧ (nopt = Bool.true ∨ ∃ x, den nt x))

/-- Atom keys of the key type whose update field is not empty. -/
def KeyNES (den : Term → V → Prop) (M : MW V → Prop) (S : List String) (nt : Term) (nopt : Bool) (md : String)
    (s : String) : Prop :=
  s ∉ S ∧ ∃ o, NewF den nt nopt md (Old M (.atom s)) o

/-- Some updated key or kind of the key type has old values or new values as `A` asks. -/
def UpdHasS (den : Term → V → Prop) (M : MW V → Prop) (S : List String) (nt : Term) (nopt : Bool) (md : String)
    (Ds : List String) (A : Prop → Prop → Prop) : Prop :=
  (∃ s, KeyNES den M S nt nopt md s ∧ A (∃ x, Old M (.atom s) (some x))
      (∃ x, NewF den nt nopt md (Old M (.atom s)) (some x))) ∨
    ∃ d ∈ Ds, d ≠ "atom" ∧ DomNES den M nt nopt md d ∧ A (∃ x, KindVal M d x) (∃ x, NewDomS den M nt md d x)

/-- Rejecting with a single key of the key type held and no other kind: that key is replaced. -/
def RS (den : Term → V → Prop) (M : MW V → Prop) (S : List String) (nt : Term) (nopt : Bool) (md : String)
    (Ds : List String) (s : String) : Prop :=
  md = "reject" ∧ (∀ d ∈ Ds, d ≠ "atom" → ¬DomNES den M nt nopt md d) ∧ KeyNES den M S nt nopt md s ∧
    ∀ s', KeyNES den M S nt nopt md s' → s' = s

/-- The box: every key holds an old value, or, in the key type, a new one. -/
def SynS (den : Term → V → Prop) (M : MW V → Prop) (S : List String) (nt : Term) (nopt : Bool) (md : String)
    (Ds : List String) (w : MW V) : Prop :=
  (∀ s, (s ∈ S ∧ Old M (.atom s) (w (.atom s))) ∨ (s ∉ S ∧ ((¬RS den M S nt nopt md Ds s ∧ Old M (.atom s) (w (.atom s))) ∨
      NewF den nt nopt md (Old M (.atom s)) (w (.atom s))))) ∧
    ∀ k i, w (.dom k i) = none ∨ ∃ x, w (.dom k i) = some x ∧
      (KindVal M (domKind k) x ∨ (domKind k ∈ Ds ∧ NewDomS den M nt md (domKind k) x))

/-- No key of the key type holds a new value. -/
def UnsetS (den : Term → V → Prop) (S : List String) (Ds : List String) (nt : Term) (w : MW V) : Prop :=
  (∀ s, s ∉ S → OutV den nt (w (.atom s))) ∧ ∀ k i, domKind k ∈ Ds → OutV den nt (w (.dom k i))

/-- Whether the box is among the updated maps. -/
def PresentS (den : Term → V → Prop) (M : MW V → Prop) (S : List String) (nt : Term) (nopt : Bool) (md : String)
    (Ds : List String) : Prop :=
  (md = "keep" → ¬UpdHasS den M S nt nopt md Ds (fun o n => o ∧ ¬n) ∧ ¬M wNone) ∧
    (md ≠ "keep" → UpdHasS den M S nt nopt md Ds (fun _ n => n))

/-- Keeping absent keys, with no key of the key type holding old or new values. -/
def SameS (den : Term → V → Prop) (M : MW V → Prop) (S : List String) (nt : Term) (nopt : Bool) (md : String)
    (Ds : List String) : Prop :=
  md = "keep" ∧ ¬UpdHasS den M S nt nopt md Ds (fun o n => o ∨ n)

/-- The maps of `map_update_box/6`, from the maps of a type, the atoms outside the key type, and the kinds updated. -/
def BoxSem (den : Term → V → Prop) (M : MW V → Prop) (S : List String) (nt : Term) (nopt : Bool) (md : String)
    (Ds : List String) (w : MW V) : Prop :=
  UpdHasS den M S nt nopt md Ds (fun _ _ => True) ∧ (SameS den M S nt nopt md Ds → M w) ∧
    (¬SameS den M S nt nopt md Ds → SynS den M S nt nopt md Ds w ∧
      (PresentS den M S nt nopt md Ds →
        ((nopt = Bool.false ∧ md ≠ "keep" ∧ ¬∀ d ∈ domainKinds, d ∈ Ds) → ¬UnsetS den S Ds nt w) ∧
        (¬(nopt = Bool.false ∧ md ≠ "keep" ∧ ¬∀ d ∈ domainKinds, d ∈ Ds) → w ≠ wNone)))

/-- The new field of a key some map lacks, holding a value. -/
theorem newF_some {nt : Term} {nopt : Bool} {md : String} {Old : Option V → Prop} (h0 : Old none) (x : V) :
    NewF den nt nopt md Old (some x) ↔ den nt x ∧ (md = "force" ∨ ∃ y, Old (some y)) := by
  unfold NewF
  constructor
  · rintro (⟨ho, (⟨h, -⟩ | ⟨z, h, hz⟩)⟩ | ⟨-, (⟨rfl, (⟨h, -⟩ | ⟨z, h, hz⟩)⟩ | ⟨-, h⟩)⟩)
    · cases h
    · cases h; exact ⟨hz, Or.inr ho⟩
    · cases h
    · cases h; exact ⟨hz, Or.inl rfl⟩
    · cases h
  · rintro ⟨hx, rfl | ho⟩
    · exact Or.inr ⟨h0, Or.inl ⟨rfl, Or.inr ⟨x, rfl, hx⟩⟩⟩
    · exact Or.inl ⟨ho, Or.inr ⟨x, rfl, hx⟩⟩

/-- Whether the new field of a key some map lacks is not empty. -/
theorem newF_ex {nt : Term} {nopt : Bool} {md : String} {Old : Option V → Prop} (h0 : Old none) :
    (∃ o, NewF den nt nopt md Old o) ↔
      md = "keep" ∨ ((md = "force" ∨ ∃ y, Old (some y)) ∧ (nopt = Bool.true ∨ ∃ x, den nt x)) := by
  unfold NewF
  constructor
  · rintro ⟨o, (⟨ho, (⟨-, hn⟩ | ⟨z, -, hz⟩)⟩ | ⟨-, (⟨rfl, (⟨-, hn⟩ | ⟨z, -, hz⟩)⟩ | ⟨hk, -⟩)⟩)⟩
    · exact Or.inr ⟨Or.inr ho, Or.inl hn⟩
    · exact Or.inr ⟨Or.inr ho, Or.inr ⟨z, hz⟩⟩
    · exact Or.inr ⟨Or.inl rfl, Or.inl hn⟩
    · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨z, hz⟩⟩
    · exact Or.inl hk
  · rintro (hk | ⟨hf, hn⟩)
    · exact ⟨none, Or.inr ⟨h0, Or.inr ⟨hk, rfl⟩⟩⟩
    · have val : ∃ o, (o = none ∧ nopt = Bool.true) ∨ ∃ x, o = some x ∧ den nt x := by
        rcases hn with hn | ⟨x, hx⟩
        · exact ⟨none, Or.inl ⟨rfl, hn⟩⟩
        · exact ⟨some x, Or.inr ⟨x, rfl, hx⟩⟩
      obtain ⟨o, ho⟩ := val
      rcases hf with rfl | hy
      · exact ⟨o, Or.inr ⟨h0, Or.inl ⟨rfl, ho⟩⟩⟩
      · exact ⟨o, Or.inl ⟨hy, ho⟩⟩

section lines
variable (ob : OptBase E V den K) {lines : List Term} (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w)
include ob hl

/-- Atoms no line names hold absence or what the tags of the lines allow at atoms. -/
theorem unnamed_old (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK)
    {s : String} (ns : s ∉ NK) (o : Option V) :
    Old (fun u => ∃ L ∈ lines, InMLine den L u) (.atom s) o ↔
      o = none ∨ ∃ x, o = some x ∧ ∃ L ∈ lines, LineTag den L "atom" x := by
  have notIn : ∀ L ∈ lines, ¬LineNames L s := fun L mL h => ns (lnNK L mL s h)
  constructor
  · rintro ⟨u, ⟨L, mL, hu⟩, rfl⟩
    cases ho : u (.atom s) with
    | none => exact Or.inl rfl
    | some x =>
      refine Or.inr ⟨x, rfl, L, mL, ?_⟩
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := (hl L mL).1
      have sl : s ∉ keyStrs l := fun m => notIn _ mL ⟨tag, l, negs, rfl, Or.inl m⟩
      have := (inMLine_iff.mp hu).1.atoms s
      simp only [FSem, lookup_fresh' sl, ho] at this
      exact ⟨tag, l, negs, rfl, (tagSem_some ob g "atom" x).mp this⟩
  · intro h
    obtain ⟨L, mL, hx⟩ : ∃ L ∈ lines, (o = none ∨ ∃ x, o = some x ∧ LineTag den L "atom" x) := by
      rcases h with rfl | ⟨x, rfl, L, mL, hL⟩
      · obtain ⟨L, mL⟩ := List.exists_mem_of_ne_nil lines hne
        exact ⟨L, mL, Or.inl rfl⟩
      · exact ⟨L, mL, Or.inr ⟨x, rfl, hL⟩⟩
    obtain ⟨⟨tag, l, negs, rfl, g, -, lits⟩, w₀, h₀⟩ := hl L mL
    have sl : s ∉ keyStrs l := fun m => notIn _ mL ⟨tag, l, negs, rfl, Or.inl m⟩
    have sn : s ∉ negStrs negs := fun m => by
      obtain ⟨N, mN, ms⟩ := List.mem_flatMap.mp m
      obtain ⟨k, t, l', rfl, -, -⟩ := lits N mN
      simp only [litStrs, domFields_fieldsTerm] at ms
      exact notIn _ mL ⟨tag, l, negs, rfl, Or.inr ⟨_, mN, k, t, l', rfl, ms⟩⟩
    have ho : TagSem den tag "atom" o := by
      rcases hx with rfl | ⟨x, rfl, tag', l', negs', e, hx⟩
      · exact tagSem_none tag "atom"
      · obtain ⟨rfl, -, -⟩ := tuple3_inj e
        exact (tagSem_some ob g "atom" x).mpr hx
    obtain ⟨u, hu, e⟩ := line_at h₀ lits sl sn ho
    exact ⟨u, ⟨_, mL, hu⟩, e⟩

/-- Keys of kinds other than atoms hold what the tags of the lines allow at their kind. -/
theorem dom_val (k : Fin 11) (x : V) :
    (∃ L ∈ lines, LineTag den L (domKind k) x) ↔ KindVal (fun u => ∃ L ∈ lines, InMLine den L u) (domKind k) x := by
  constructor
  · rintro ⟨L, mL, hx⟩
    obtain ⟨u, hu, κ, hκ, e⟩ := tag_witness ob (hl L mL).1 (hl L mL).2 (domKind_mem k) hx []
    rcases hκ with ⟨h, -⟩ | ⟨k', j, ek, rfl⟩
    · exact absurd h (domKind_ne_atom k)
    · exact ⟨u, k', j, ⟨L, mL, hu⟩, ek.symm, e⟩
  · rintro ⟨u, k', j, ⟨L, mL, hu⟩, ek, e⟩
    obtain rfl : k' = k := domKind_inj ek
    obtain ⟨tag, l, negs, rfl, g, -, -⟩ := (hl L mL).1
    have := (inMLine_iff.mp hu).1.doms k' j
    rw [e] at this
    exact ⟨_, mL, tag, l, negs, rfl, (tagSem_some ob g _ x).mp this⟩

/-- The kinds other than atoms whose keys the maps hold are those some line's tag allows. -/
theorem kind_held_ne {d : String} (hd : d ∈ domainKinds) (da : d ≠ "atom") :
    KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
  obtain ⟨k, rfl⟩ := domKind_of hd da
  constructor
  · intro h
    obtain ⟨u, hu, k', i, ek, hi⟩ := h.2 da
    cases e : u (.dom k' i) with
    | none => exact absurd e hi
    | some x =>
      obtain rfl : k' = k := domKind_inj ek
      obtain ⟨L, mL, hL⟩ := (dom_val ob hl k' x).mpr ⟨u, k', i, hu, rfl, e⟩
      exact ⟨L, mL, x, hL⟩
  · rintro ⟨L, mL, y, hy⟩
    obtain ⟨u, k', j, hu, ek, e⟩ := (dom_val ob hl k y).mp ⟨L, mL, hy⟩
    exact ⟨fun h => absurd h da, fun _ => ⟨u, hu, k', j, ek, by rw [e]; simp⟩⟩

/-- The maps hold atom keys outside every finite set when some line's tag allows atoms. -/
theorem atoms_inf (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) :
    AtomsInf (fun u => ∃ L ∈ lines, InMLine den L u) ↔ ∃ L ∈ lines, ∃ x, LineTag den L "atom" x := by
  constructor
  · intro h
    obtain ⟨u, hu, s, ns, hs⟩ := h NK
    cases e : u (.atom s) with
    | none => exact absurd e hs
    | some x =>
      rcases (unnamed_old ob hl hne lnNK ns (some x)).mp ⟨u, hu, e⟩ with h | ⟨y, h, L, mL, hy⟩
      · cases h
      · obtain rfl : x = y := Option.some.inj h
        exact ⟨L, mL, x, hy⟩
  · rintro ⟨L, mL, x, hx⟩ F
    obtain ⟨s, hs⟩ := fresh_str (F ++ NK)
    obtain ⟨u, hu, e⟩ := (unnamed_old ob hl hne lnNK (fun m => hs (List.mem_append_right _ m)) (some x)).mpr
      (Or.inr ⟨x, rfl, L, mL, hx⟩)
    exact ⟨u, hu, s, fun m => hs (List.mem_append_left _ m), by rw [e]; simp⟩

/-- The kinds whose keys the maps hold are those some line's tag allows. -/
theorem kind_held (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK)
    {d : String} (hd : d ∈ domainKinds) :
    KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
  by_cases da : d = "atom"
  · subst da
    rw [← atoms_inf ob hl hne lnNK]
    exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h' => absurd rfl h'⟩⟩
  · obtain ⟨k, rfl⟩ := domKind_of hd da
    constructor
    · intro h
      obtain ⟨u, hu, k', i, ek, hi⟩ := h.2 da
      cases e : u (.dom k' i) with
      | none => exact absurd e hi
      | some x =>
        obtain rfl : k' = k := domKind_inj ek
        obtain ⟨L, mL, hL⟩ := (dom_val ob hl k' x).mpr ⟨u, k', i, hu, rfl, e⟩
        exact ⟨L, mL, x, hL⟩
    · rintro ⟨L, mL, y, hy⟩
      obtain ⟨u, k', j, hu, ek, e⟩ := (dom_val ob hl k y).mp ⟨L, mL, hy⟩
      exact ⟨fun h => absurd h da, fun _ => ⟨u, hu, k', j, ek, by rw [e]; simp⟩⟩

/-- `BoxRes` on the lines of a type is `BoxSem` on its maps. -/
theorem box_sem_iff (hne : lines ≠ []) {nt : Term} {nopt : Bool} {md : String}
    (S ks AK NK Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hks : ∀ s ∈ ks, s ∉ S)
    (hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ S) (akNK : ∀ s ∈ AK, s ∈ NK)
    (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) (orNK : ∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ S ∨ s ∈ ks)
    (hAt : "atom" ∈ Ds ∨ (md = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x))
    (hlen : Ds.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Ds)
    {R : String → Prop} (hR : ∀ s, R s ↔ md = "reject" ∧ (∀ d ∈ Ds, ¬DomNE den lines nt nopt md d) ∧
      KeyNE den lines ks NK nt nopt md s ∧ ∀ s', KeyNE den lines ks NK nt nopt md s' → s' = s) (w : MW V) :
    BoxRes den lines ks AK NK R nt nopt md Ds w ↔
      BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) S nt nopt md Ds w := by
  classical
  let M : MW V → Prop := fun u => ∃ L ∈ lines, InMLine den L u
  have named : ∀ s o, (∃ L ∈ lines, LongM den L s o) ↔ Old M (.atom s) o := fun s o =>
    ⟨fun ⟨L, mL, u, hu, e⟩ => ⟨u, ⟨L, mL, hu⟩, e⟩, fun ⟨u, ⟨L, mL, hu⟩, e⟩ => ⟨L, mL, u, hu, e⟩⟩
  have eOld : ∀ s, (fun o => ∃ L ∈ lines, LongM den L s o) = Old M (.atom s) := fun s =>
    funext fun o => propext (named s o)
  have eSome : ∀ s, (∃ x, ∃ L ∈ lines, LongM den L s (some x)) = ∃ x, Old M (.atom s) (some x) := fun s =>
    propext (exists_congr fun x => named s (some x))
  have ksS : ∀ s ∈ NK, (s ∈ ks ↔ s ∉ S) := fun s ms => ⟨hks s, fun nS => by
    rcases orNK s ms with h | ⟨L, mL, hL⟩
    · exact ((hAK s).mp h).resolve_right nS
    · exact (lnKS L mL s hL).resolve_left nS⟩
  have SNK : ∀ s ∈ S, s ∈ NK := fun s m => akNK s ((hAK s).mpr (Or.inr m))
  have kh : ∀ d ∈ domainKinds, KindHeld M d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y :=
    fun d hd => kind_held ob hl hne lnNK hd
  have newDom : ∀ d ∈ domainKinds, ∀ x, NewDom den lines nt md d x ↔ NewDomS den M nt md d x := by
    intro d hd x; simp only [NewDom, NewDomS, kh d hd]
  have domNE : ∀ d ∈ domainKinds, DomNE den lines nt nopt md d ↔ DomNES den M nt nopt md d := by
    intro d hd; simp only [DomNE, DomNES, kh d hd]
  have atomK : "atom" ∈ domainKinds := by simp [domainKinds]
  -- Atoms no line names.
  have un0 : ∀ s, s ∉ NK → Old M (.atom s) none := fun s ns =>
    (unnamed_old ob hl hne lnNK ns none).mpr (Or.inl rfl)
  have unNE : ∀ s, s ∉ NK → ((∃ x, Old M (.atom s) (some x)) ↔ ∃ L ∈ lines, ∃ x, LineTag den L "atom" x) := by
    intro s ns
    constructor
    · rintro ⟨x, h⟩
      rcases (unnamed_old ob hl hne lnNK ns (some x)).mp h with h | ⟨y, h, L, mL, hy⟩
      · cases h
      · exact ⟨L, mL, y, hy⟩
    · rintro ⟨L, mL, x, hx⟩
      exact ⟨x, (unnamed_old ob hl hne lnNK ns (some x)).mpr (Or.inr ⟨x, rfl, L, mL, hx⟩)⟩
  have unNew : ∀ s, s ∉ NK → ∀ x, NewF den nt nopt md (Old M (.atom s)) (some x) ↔ NewDom den lines nt md "atom" x := by
    intro s ns x
    rw [newF_some (un0 s ns), NewDom, unNE s ns]
  have unNewE : ∀ s, s ∉ NK → (∃ x, NewF den nt nopt md (Old M (.atom s)) (some x)) = ∃ x, NewDom den lines nt md "atom" x :=
    fun s ns => propext (exists_congr (unNew s ns))
  have unKey : ∀ s, s ∉ NK → (KeyNES den M S nt nopt md s ↔ "atom" ∈ Ds ∧ DomNE den lines nt nopt md "atom") := by
    intro s ns
    have nS : s ∉ S := fun m => ns (SNK s m)
    rw [KeyNES, newF_ex (un0 s ns), unNE s ns]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨?_, h⟩
      rcases hAt with h' | ⟨hr, nt'⟩
      · exact h'
      · exfalso
        rcases h with h | ⟨h | ⟨L, mL, y, hy⟩, -⟩
        · rw [hr] at h; simp at h
        · rw [hr] at h; simp at h
        · exact nt' L mL y hy
    · rintro ⟨-, h⟩
      exact ⟨nS, h⟩
  have nameKey : ∀ s ∈ NK, (KeyNE den lines ks NK nt nopt md s ↔ KeyNES den M S nt nopt md s) := by
    intro s ms
    rw [KeyNE, KeyNES, eOld s, ksS s ms]
    simp [ms]
  have two : ∃ s₁ s₂, s₁ ∉ NK ∧ s₂ ∉ NK ∧ s₁ ≠ s₂ := by
    obtain ⟨s₁, h₁⟩ := fresh_str NK
    obtain ⟨s₂, h₂⟩ := fresh_str (s₁ :: NK)
    exact ⟨s₁, s₂, h₁, fun m => h₂ (List.mem_cons_of_mem _ m), fun e => h₂ (e ▸ List.mem_cons_self)⟩
  have swapE : (∃ x, ∃ L ∈ lines, LineTag den L "atom" x) = (∃ L ∈ lines, ∃ x, LineTag den L "atom" x) :=
    propext ⟨fun ⟨x, L, mL, h⟩ => ⟨L, mL, x, h⟩, fun ⟨L, mL, x, h⟩ => ⟨x, L, mL, h⟩⟩
  -- The updated keys and kinds.
  have updHas : ∀ A, UpdHas den lines ks NK nt nopt md Ds A ↔ UpdHasS den M S nt nopt md Ds A := by
    intro A
    constructor
    · rintro (⟨s, hk, h⟩ | ⟨d, md', hne', h⟩)
      · rw [eSome s, eOld s] at h
        exact Or.inl ⟨s, (nameKey s hk.1).mp hk, h⟩
      · by_cases da : d = "atom"
        · subst da
          obtain ⟨s, ns⟩ := fresh_str NK
          rw [swapE, ← propext (unNE s ns), ← unNewE s ns] at h
          exact Or.inl ⟨s, (unKey s ns).mpr ⟨md', hne'⟩, h⟩
        · obtain ⟨k, rfl⟩ := domKind_of (hD _ md') da
          rw [propext (exists_congr (dom_val ob hl k)), propext (exists_congr (newDom _ (domKind_mem k)))] at h
          exact Or.inr ⟨_, md', da, (domNE _ (domKind_mem k)).mp hne', h⟩
    · rintro (⟨s, hk, h⟩ | ⟨d, md', da, hne', h⟩)
      · by_cases ms : s ∈ NK
        · rw [← eSome s, ← eOld s] at h
          exact Or.inl ⟨s, (nameKey s ms).mpr hk, h⟩
        · obtain ⟨ha, hd⟩ := (unKey s ms).mp hk
          rw [propext (unNE s ms), unNewE s ms, ← swapE] at h
          exact Or.inr ⟨"atom", ha, hd, h⟩
      · obtain ⟨k, rfl⟩ := domKind_of (hD _ md') da
        rw [← propext (exists_congr (dom_val ob hl k)), ← propext (exists_congr (newDom _ (domKind_mem k)))] at h
        exact Or.inr ⟨_, md', (domNE _ (domKind_mem k)).mpr hne', h⟩
  -- Replacing.
  have noA : ∀ {s}, RS den M S nt nopt md Ds s → ¬("atom" ∈ Ds ∧ DomNE den lines nt nopt md "atom") := by
    rintro s ⟨-, -, -, uq⟩ h
    obtain ⟨s₁, s₂, n₁, n₂, ne⟩ := two
    exact ne ((uq s₁ ((unKey s₁ n₁).mpr h)).trans (uq s₂ ((unKey s₂ n₂).mpr h)).symm)
  have rIff : ∀ s, R s ↔ RS den M S nt nopt md Ds s := by
    intro s
    rw [hR]
    constructor
    · rintro ⟨hr, nd, hk, uq⟩
      refine ⟨hr, fun d md' _ h => nd d md' ((domNE d (hD d md')).mpr h), (nameKey s hk.1).mp hk, fun s' hk' => ?_⟩
      by_cases ms' : s' ∈ NK
      · exact uq s' ((nameKey s' ms').mpr hk')
      · obtain ⟨ha, hd⟩ := (unKey s' ms').mp hk'
        exact absurd hd (nd _ ha)
    · intro h
      have nA := noA h
      obtain ⟨hr, nd, hk, uq⟩ := h
      have ms : s ∈ NK := Classical.byContradiction fun ns => nA ((unKey s ns).mp hk)
      refine ⟨hr, fun d md' hd => ?_, (nameKey s ms).mpr hk, fun s' hk' => uq s' ((nameKey s' hk'.1).mp hk')⟩
      by_cases da : d = "atom"
      · subst da; exact nA ⟨md', hd⟩
      · exact nd d md' da ((domNE d (hD d md')).mp hd)
  have unR : ∀ s, s ∉ NK → ¬RS den M S nt nopt md Ds s := fun s ns h =>
    noA h ((unKey s ns).mp h.2.2.1)
  have atomIn : ∀ x, NewDom den lines nt md "atom" x → "atom" ∈ Ds := fun x hx => by
    rcases hAt with h | ⟨hr, nt'⟩
    · exact h
    · exfalso
      rcases hx.2 with h | ⟨L, mL, y, hy⟩
      · rw [hr] at h; simp at h
      · exact nt' L mL y hy
  -- The box.
  have syn : BoxSynG den lines ks NK R nt nopt md Ds w ↔ SynS den M S nt nopt md Ds w := by
    constructor
    · rintro ⟨hn, hu, hd⟩
      refine ⟨fun s => ?_, fun k i => ?_⟩
      · by_cases ms : s ∈ NK
        · by_cases sS : s ∈ S
          · refine Or.inl ⟨sS, ?_⟩
            rcases hn s ms with ⟨-, h⟩ | ⟨sk, -⟩
            · exact (named s _).mp h
            · exact absurd sS (hks s sk)
          · refine Or.inr ⟨sS, ?_⟩
            rcases hn s ms with ⟨nr, h⟩ | ⟨-, h⟩
            · exact Or.inl ⟨fun h' => nr ((rIff s).mpr h'), (named s _).mp h⟩
            · rw [eOld s] at h; exact Or.inr h
        · have sS : s ∉ S := fun m => ms (SNK s m)
          refine Or.inr ⟨sS, ?_⟩
          rcases hu s ms with h | ⟨x, h, hx | ⟨-, hx⟩⟩
          · exact Or.inl ⟨unR s ms, by rw [h]; exact un0 s ms⟩
          · exact Or.inl ⟨unR s ms, (unnamed_old ob hl hne lnNK ms _).mpr (Or.inr ⟨x, h, hx⟩)⟩
          · rw [h]; exact Or.inr ((unNew s ms x).mpr hx)
      · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, Or.inl ((dom_val ob hl k x).mp hx)⟩
        · exact Or.inr ⟨x, h, Or.inr ⟨dk, (newDom _ (domKind_mem k) x).mp hx⟩⟩
    · rintro ⟨ha, hd⟩
      refine ⟨fun s ms => ?_, fun s ms => ?_, fun k i => ?_⟩
      · rcases ha s with ⟨sS, h⟩ | ⟨sS, ⟨nr, h⟩ | h⟩
        · refine Or.inl ⟨fun hr => ?_, (named s _).mpr h⟩
          obtain ⟨-, -, hk, -⟩ := (hR s).mp hr
          exact hks s hk.2.1 sS
        · exact Or.inl ⟨fun hr => nr ((rIff s).mp hr), (named s _).mpr h⟩
        · refine Or.inr ⟨(ksS s ms).mpr sS, ?_⟩
          rw [eOld s]; exact h
      · rcases ha s with ⟨sS, -⟩ | ⟨-, ⟨-, h⟩ | h⟩
        · exact absurd (SNK s sS) ms
        · rcases (unnamed_old ob hl hne lnNK ms _).mp h with h' | ⟨x, h', hx⟩
          · exact Or.inl h'
          · exact Or.inr ⟨x, h', Or.inl hx⟩
        · cases e : w (.atom s) with
          | none => exact Or.inl rfl
          | some x =>
            rw [e] at h
            have hx := (unNew s ms x).mp h
            exact Or.inr ⟨x, rfl, Or.inr ⟨atomIn x hx, hx⟩⟩
      · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, Or.inl ((dom_val ob hl k x).mpr hx)⟩
        · exact Or.inr ⟨x, h, Or.inr ⟨dk, (newDom _ (domKind_mem k) x).mpr hx⟩⟩
  have unset : SynS den M S nt nopt md Ds w → (UnsetSemD den ks AK Ds nt w ↔ UnsetS den S Ds nt w) := by
    intro hs
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun s sS => ?_, h2⟩
      by_cases sk : s ∈ ks
      · exact h1 s (Or.inl sk)
      have sAK : s ∉ AK := fun m => ((hAK s).mp m).elim sk sS
      by_cases ha : "atom" ∈ Ds
      · exact h1 s (Or.inr ⟨ha, sk, sAK⟩)
      have ms : s ∉ NK := fun ms => sk ((ksS s ms).mpr sS)
      obtain ⟨hr, nt'⟩ := hAt.resolve_left ha
      rcases hs.1 s with ⟨sS', -⟩ | ⟨-, ⟨-, h⟩ | h⟩
      · exact absurd sS' sS
      · rcases (unnamed_old ob hl hne lnNK ms _).mp h with h' | ⟨x, -, L, mL, hx⟩
        · exact Or.inl h'
        · exact absurd hx (nt' L mL x)
      · cases e : w (.atom s) with
        | none => exact Or.inl rfl
        | some x =>
          rw [e] at h
          exact absurd (atomIn x ((unNew s ms x).mp h)) ha
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs' => ?_, h2⟩
      rcases hs' with sk | ⟨-, -, sAK⟩
      · exact h1 s (hks s sk)
      · exact h1 s fun m => sAK ((hAK s).mpr (Or.inr m))
  have eM : (∀ L ∈ lines, ¬InMLine den L wNone) ↔ ¬M wNone :=
    ⟨fun h ⟨L, mL, hL⟩ => h L mL hL, fun h L mL hL => h ⟨L, mL, hL⟩⟩
  have present : BoxPresent den lines ks NK nt nopt md Ds ↔ PresentS den M S nt nopt md Ds := by
    unfold BoxPresent PresentS
    rw [updHas, updHas, eM]
  have same : BoxSame den lines ks NK nt nopt md Ds ↔ SameS den M S nt nopt md Ds := by
    unfold BoxSame SameS
    rw [updHas]
  have pre : ((∃ s, KeyNE den lines ks NK nt nopt md s) ∨ ∃ d ∈ Ds, DomNE den lines nt nopt md d) ↔
      UpdHasS den M S nt nopt md Ds (fun _ _ => True) := by
    rw [← updHas]
    simp [UpdHas]
  have hlen' : (Ds.length ≠ 12) ↔ ¬∀ d ∈ domainKinds, d ∈ Ds := not_congr hlen
  unfold BoxRes BoxSem
  rw [pre, same, present, hlen']
  constructor
  · rintro ⟨hp, hs, hn⟩
    refine ⟨hp, hs, fun ns => ?_⟩
    obtain ⟨hb, hq⟩ := hn ns
    have hb' := syn.mp hb
    exact ⟨hb', fun hpr => ⟨fun hc hu => (hq hpr).1 hc ((unset hb').mpr hu), (hq hpr).2⟩⟩
  · rintro ⟨hp, hs, hn⟩
    refine ⟨hp, hs, fun ns => ?_⟩
    obtain ⟨hb, hq⟩ := hn ns
    exact ⟨syn.mpr hb, fun hpr => ⟨fun hc hu => (hq hpr).1 hc ((unset hb).mp hu), (hq hpr).2⟩⟩

end lines

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The maps of an update at a key with `:keep` or `:reject`, from the maps of a type. -/
def KeepSemM (den : Term → V → Prop) (M : MW V → Prop) (v : Term) (keep : Bool) (a : String) (w : MW V) : Prop :=
  (PutAt den v a w ∧ ∃ x, M (setK a (some x) w)) ∨ (keep = Bool.true ∧ w (.atom a) = none ∧ M w)

/-- A type given by no map field or a single one, holding the maps of a set. -/
def MapsY (E : Term → Prop) (den : Term → V → Prop) (Y : Term) (S : MW V → Prop) : Prop :=
  (Y = .map [] ∧ ∀ w, ¬S w) ∨
    ∃ r, Y = .map [(.atom "map", r)] ∧ MField E r ∧ ∀ w, denMF E den r w = Bool.true ↔ S w

/-- `MapsY`, with the map field in the class `E` and the semantics over `Ty`. -/
def MapsYL (E Ty : Term → Prop) (den : Term → V → Prop) (Y : Term) (S : MW V → Prop) : Prop :=
  (Y = .map [] ∧ ∀ w, ¬S w) ∨
    ∃ r, Y = .map [(.atom "map", r)] ∧ MField E r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ S w

theorem MapsYL.toMapsY {E Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S : MW V → Prop}
    (h : MapsYL E Ty den Y S) (inc : ∀ {a}, E a → Ty a) : MapsY Ty den Y S := by
  rcases h with h | ⟨r, e, fr, sr⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, e, OField.mono (fun _ h => MLit.mono (fun _ h => inc h) h) fr, sr⟩

theorem MapsYL.congr {E Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S S' : MW V → Prop}
    (h : MapsYL E Ty den Y S) (hS : ∀ w, S w ↔ S' w) : MapsYL E Ty den Y S' := by
  rcases h with ⟨e, emp⟩ | ⟨r, e, fr, sr⟩
  · exact Or.inl ⟨e, fun w h => emp w ((hS w).mpr h)⟩
  · exact Or.inr ⟨r, e, fr, fun w => (sr w).trans (hS w)⟩

/-- The mode of `:keep` or `:reject`. -/
def modeS (keep : Bool) : String := if keep then "keep" else "reject"

theorem keepOp_cOp (v : Term) (keep : Bool) : keepOp v keep = cOp v Bool.false (modeS keep) := by
  cases keep <;> rfl

theorem mode_modeS (keep : Bool) : Mode (modeS keep) := by
  cases keep
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

/-- Every kind of key is in a list. -/
def FullK (Ds : List String) : Prop := ∀ d ∈ domainKinds, d ∈ Ds

/-- The maps of `map_update_static_dnf/6` for `:keep` and `:reject` of a value, from the maps of a type: the updates
at the atoms of the split, or the box and the widened kinds, at the kinds `Dm` updated. -/
def UpdSemKR (den : Term → V → Prop) (M : MW V → Prop) (rs : List String) (neg : Term) (Dm : List String) (v : Term)
    (keep : Bool) (w : MW V) : Prop :=
  (neg = .atom "nil" ∧ ((∃ a ∈ rs, KeepSemM den M v keep a w) ∨ (Dm ≠ [] ∧ WRes den M v (modeS keep) Dm w))) ∨
  ∃ N, neg = .map N ∧
    ((keep = Bool.false ∧ FullK Dm ∧ BoxSem den M (setStrs N) v Bool.false (modeS keep) Dm w) ∨
     (¬(keep = Bool.false ∧ FullK Dm) ∧
       (BoxSem den M (setStrs N) v Bool.false (modeS keep) (Dm.filter (· = "atom")) w ∨
        (Dm.filter (· ≠ "atom") ≠ [] ∧ WRes den M v (modeS keep) (Dm.filter (· ≠ "atom")) w))))

theorem keepSem_iff {v : Term} {keep : Bool} {lines : List Term} {a : String} {w : MW V} :
    KeepSem den v keep lines a w ↔ KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v keep a w := by
  unfold KeepSem KeepSemM
  constructor
  · rintro (⟨p, L, mL, x, h⟩ | ⟨hk, hn, L, mL, h⟩)
    · exact Or.inl ⟨p, x, L, mL, h⟩
    · exact Or.inr ⟨hk, hn, L, mL, h⟩
  · rintro (⟨p, x, L, mL, h⟩ | ⟨hk, hn, L, mL, h⟩)
    · exact Or.inl ⟨p, L, mL, x, h⟩
    · exact Or.inr ⟨hk, hn, L, mL, h⟩

/-- The union of the maps of `map_update_static_dnf/6`. -/
theorem union_Y (ef : LEF E V den tl K) {m : Nat} (hm : K + 2 ≤ m) (B : List Term) (fB : ∀ b ∈ B, MField E b)
    {S : MW V → Prop} (sB : ∀ w, (∃ b ∈ B, denMF E den b w = Bool.true) ↔ S w) :
    ∃ r, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list B) = .ok r ∧
      ((r = .atom "bdd_bot" ∧ ∀ w, ¬S w) ∨ (r ≠ .atom "bdd_bot" ∧ MField E r ∧ ∀ w, denMF E den r w = Bool.true ↔ S w)) := by
  obtain ⟨r, rrU, fr, -, sr⟩ := munion_all ef.optBase (F := fun _ => E) (fun h => h) (fun h => h) (fun S _ _ => (ef.opt S).toU) (j := 0) (ok := fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) _ B (Nat.le_refl _) (Nat.le_refl _) fun b mb => ⟨fB b mb, by
      rcases fB b mb with ⟨k, rfl⟩ | wb
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr (wb.mono fun _ _ => trivial)⟩
  have rr := rrU (m) hm
  refine ⟨r, rr, ?_⟩
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    exact Or.inl ⟨rfl, fun w h => by have := (sr w).mpr ((sB w).mpr h); simp [denMF_bot] at this⟩
  · exact Or.inr ⟨bot, fr, fun w => (sr w).trans (sB w)⟩

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

/-- `map_update_get_domains/5` asking for the type, over the levels, also giving the domains found: the kinds some
line's tag allows. -/
theorem upd_domains2 {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (cb : Term) (hcb : ∃ c : Bool, (D (n + 3)).pure cb #[] = .ok (boolAtom c))
    (Ds : List String) {acc : Term} {c : Nat} (ha : F c acc) (hc : lines.length ≤ c) (hM : c + Ds.length ≤ M) :
    ∃ (f : Bool) (val mis : List Term) (T : Term),
      Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 4)) (Term.list lines) (Term.list (Ds.map Term.atom))
        acc (.atom "true") cb = .ok (.tuple #[boolAtom f, Term.list val, Term.list mis, T]) ∧ F (c + Ds.length) T ∧
      (∀ x, den T x ↔ den acc x ∨ ∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∧ (Ds = [] → f = Bool.false) ∧
      (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ d, d ∈ val ↔ ∃ s ∈ Ds, d = .atom s ∧ ∃ L ∈ lines, ∃ x, LineTag den L s x) ∧ (val ≠ [] → f = Bool.true) := by
  obtain ⟨c₀, hc₀⟩ := hcb
  obtain ⟨r, ⟨f, val, mis, T, rfl, hT, sT, fD, mD, vD, vf⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_get_domains/5-fun-0-" #[Term.list lines, .atom "true", cb]
    (fun pre a => ∃ (f : Bool) (val mis : List Term) (T : Term), a = .tuple #[boolAtom f, Term.list val, Term.list mis, T] ∧
      F (c + pre.length) T ∧ (∀ x, den T x ↔ den acc x ∨ ∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, LineTag den L s x) ∧
      (pre = [] → f = Bool.false) ∧ (∀ d ∈ mis, d ∈ pre) ∧
      (∀ d, d ∈ val ↔ ∃ s, .atom s ∈ pre ∧ d = .atom s ∧ ∃ L ∈ lines, ∃ x, LineTag den L s x) ∧
      (val ≠ [] → f = Bool.true))
    (Ds.map Term.atom) (fun pre x a ⟨rst, ex⟩ ⟨f, val, mis, T, ea, hT, sT, fD, mD, vD, vf⟩ => by
      subst ea
      have mx : x ∈ Ds.map Term.atom := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Ds.length := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨g, rg, hg, sg⟩ := get_domain1 obT mono
        (fun g s => tagType_valueP (fT 0) (fN 0) (TagV.mono (fun _ h => inB h) g) s) (fN 0) (fun i hi => (ops [] i hi).toU) lines hl (by omega) s
      have rg := rg (n + 3) (by omega)
      obtain ⟨b, rb, sb⟩ := (lbF obT sub fT fN lines.length).empty1 (m := n + 3) (by omega) hg
      obtain ⟨u, hu, ru, su⟩ := (ops [] (c + pre.length) (by omega)).opt_union hT (lvl_le mono (by omega) hg)
        (m := n + 3) (by omega)
      have lu : F (c + (pre ++ [Term.atom s]).length) u := by simpa [Nat.add_assoc] using hu
      have lT : F (c + (pre ++ [Term.atom s]).length) T := by simpa [Nat.add_assoc] using mono hT
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure]
      simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5», rg, rb, Lynx.Except.ok_bind,
        Elixir.Module.Types.Descr.«opt_union/2», ru, Erlang.erlang.«==/2», equal_eq_decide]
      have semU : ∀ x, den u x ↔ den acc x ∨ ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ ∃ L ∈ lines, LineTag den L s' x :=
        fun x => by
          rw [su, sT, sg]
          simp only [List.mem_append, List.mem_singleton, Term.atom.injEq]
          constructor
          · rintro ((h | ⟨s', m', h⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨s', Or.inl m', h⟩
            · exact Or.inr ⟨s, Or.inr rfl, h⟩
          · rintro (h | ⟨s', m' | rfl, h⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨s', m', h⟩)
            · exact Or.inr h
      have semT : b = Bool.true → ∀ x, den T x ↔ den acc x ∨ ∃ s', .atom s' ∈ pre ++ [.atom s] ∧
          ∃ L ∈ lines, LineTag den L s' x := fun eb x => by
        rw [sT]
        simp only [List.mem_append, List.mem_singleton, Term.atom.injEq]
        constructor
        · rintro (h | ⟨s', m', h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨s', Or.inl m', h⟩
        · rintro (h | ⟨s', m' | rfl, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨s', m', h⟩
          · exact absurd ((sg x).mpr h) (sb.mp eb x)
      have heldI : b = Bool.false ↔ ∃ L ∈ lines, ∃ x, LineTag den L s x := by
        constructor
        · intro hb
          subst hb
          obtain ⟨x, hx⟩ : ∃ x, den g x := Classical.byContradiction fun h => by
            have := sb.mpr fun y hy => h ⟨y, hy⟩; cases this
          obtain ⟨L, mL, hL⟩ := (sg x).mp hx
          exact ⟨L, mL, x, hL⟩
        · rintro ⟨L, mL, x, hx⟩
          cases b
          · rfl
          · exact absurd ((sg x).mpr ⟨L, mL, hx⟩) (sb.mp rfl x)
      have vAdd : (∃ L ∈ lines, ∃ x, LineTag den L s x) → ∀ d, d ∈ Term.atom s :: val ↔
          ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ d = .atom s' ∧ ∃ L ∈ lines, ∃ x, LineTag den L s' x := by
        intro hs d
        rw [List.mem_cons, vD]
        constructor
        · rintro (rfl | ⟨s', m', e, h⟩)
          · exact ⟨s, by simp, rfl, hs⟩
          · exact ⟨s', List.mem_append_left _ m', e, h⟩
        · rintro ⟨s', m', rfl, h⟩
          rcases List.mem_append.mp m' with m' | m'
          · exact Or.inr ⟨s', m', rfl, h⟩
          · simp at m'; subst m'; exact Or.inl rfl
      have vKeep : (¬∃ L ∈ lines, ∃ x, LineTag den L s x) → ∀ d, d ∈ val ↔
          ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ d = .atom s' ∧ ∃ L ∈ lines, ∃ x, LineTag den L s' x := by
        intro hs d
        rw [vD]
        constructor
        · rintro ⟨s', m', e, h⟩
          exact ⟨s', List.mem_append_left _ m', e, h⟩
        · rintro ⟨s', m', rfl, h⟩
          rcases List.mem_append.mp m' with m' | m'
          · exact ⟨s', m', rfl, h⟩
          · simp at m'; subst m'; exact absurd h hs
      by_cases sa : s = "atom"
      · subst sa
        cases b
        · refine ⟨_, ⟨Bool.true, .atom "atom" :: val, mis, u, rfl, lu, semU, by simp, fun d md => by simp [mD d md],
            vAdd (heldI.mp rfl), fun _ => rfl⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list]
        · have mis' : ∀ d ∈ Term.atom "atom" :: mis, d ∈ pre ++ [.atom "atom"] := fun d md => by
            rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          cases c₀
          · refine ⟨_, ⟨f, val, .atom "atom" :: mis, T, rfl, lT, semT rfl, by simp, mis',
              vKeep (fun h => by have := heldI.mpr h; cases this), vf⟩, ?_⟩
            simp [boolAtom, Term.list, hc₀, Erlang.erlang.«/=/2»]
          · refine ⟨_, ⟨Bool.true, val, .atom "atom" :: mis, T, rfl, lT, semT rfl, by simp, mis',
              vKeep (fun h => by have := heldI.mpr h; cases this), fun _ => rfl⟩, ?_⟩
            simp [boolAtom, Term.list, hc₀, Erlang.erlang.«/=/2»]
      · have ne : Term.compare (Term.fuel (.atom s) (.atom "atom")) (.atom s) (.atom "atom") ≠ .eq := by
          rw [atoms_cmp]; exact fun e => sa (Std.compare_eq_iff_eq.mp e)
        cases b
        · refine ⟨_, ⟨Bool.true, .atom s :: val, mis, u, rfl, lu, semU, by simp, fun d md => by simp [mD d md],
            vAdd (heldI.mp rfl), fun _ => rfl⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list, ne]
        · refine ⟨_, ⟨f, val, .atom s :: mis, T, rfl, lT, semT rfl, by simp, fun d md => ?_,
            vKeep (fun h => by have := heldI.mpr h; cases this), vf⟩, ?_⟩
          · rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          · simp [boolAtom, Term.list, ne])
    (.tuple #[.atom "false", .nil, .nil, acc])
    ⟨Bool.false, [], [], acc, rfl, by simpa using ha, fun x => by simp, fun _ => rfl, by simp, by simp,
      fun h => absurd rfl h⟩
  refine ⟨f, val, mis, T, ?_, by simpa using hT, fun x => by rw [sT]; simp, fun e => fD (by simp [e]), fun d md => ?_,
    fun d => ?_, vf⟩
  · simpa [Elixir.Module.Types.Descr.«map_update_get_domains/5», boolAtom, Term.list] using run
  · obtain ⟨s, ms, rfl⟩ := List.mem_map.mp (mD d md); exact ⟨s, ms, rfl⟩
  · rw [vD]; simp

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include ob mz obT mono sub fT fN ops inB cv subcB

omit cv subcB in
/-- `map_update_box/6` for a constant update, as the maps `BoxSem` gives, over the levels. -/
theorem box_part (lines : List Term) (hM : boxGLvl lines ≤ M) {n : Nat} (hn : K + 4 ≤ n) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) (fbd : MField B bdd)
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {nt : Term} (hnt : B nt)
    (snt : nt = .atom "term" ∨ ∃ Z, nt = .map Z) (nopt : Bool) {md : String} (hmd : Mode md)
    (S ks AK : List String) (hks : ∀ s ∈ ks, s ∉ S) (hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ S)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ S ∨ s ∈ ks) (Bx : List String) (hBx : ∀ d ∈ Bx, d ∈ domainKinds)
    (hAt : "atom" ∈ Bx ∨ (md = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x))
    (hlen : Bx.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Bx) :
    ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines) (Term.list (ks.map Term.atom))
        (Term.list (Bx.map Term.atom)) (cOp nt nopt md) (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
      MapsD (F (boxGLvl lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) S nt nopt md Bx) := by
  obtain ⟨NK, R, res, run, akNK, lnNK, orNK, hR, X, rfl, mX⟩ := box_runG ob mz obT mono sub fT fN ops inB hn lines bdd
    hl fbd sbd hnt snt nopt hmd ks AK Bx hBx hM
  exact ⟨X, run, mX.1, mX.2.1, fun w => (mX.2.2 w).trans (box_sem_iff ob hl hne S ks AK NK Bx hBx hks hAK akNK lnNK
    orNK lnKS hAt hlen hR w)⟩

omit mz cv in
/-- `map_update_widen/3` for a constant update at kinds other than atoms, as the maps `WRes` gives, over the levels. -/
theorem widen_part (lines : List Term) (hM : wlev lines ≤ M) {n : Nat} (hn : K ≤ n) {nt : Term} (hnt : B nt)
    (nopt : Bool) (hne : nopt = Bool.true ∨ ∃ x, den nt x) {md : String} (hmd : Mode md) (Ws : List String)
    (hA : "atom" ∉ Ws) (hD : ∀ d ∈ Ws, d ∈ domainKinds) (neW : Ws ≠ []) (hl : ∀ L ∈ lines, MLine B L) :
    ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines) (Term.list (Ws.map Term.atom))
        (cOp nt nopt md) = .ok (.map R) ∧
      MapsD (F (wlev lines)) Ty den R (WRes den (fun u => ∃ L ∈ lines, InMLine den L u) nt md Ws) := by
  obtain ⟨R, rW, mR⟩ := widen_run_gen obT mono sub fT fN ops inB ob subcB hn hnt nopt hmd Ws hA hD lines hl hM
  exact ⟨R, rW, mR.1, mR.2.1, fun w => (mR.2.2 w).trans (wlg_sem ob hl nopt hne hmd hA hD neW w)⟩

end

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
section
variable {V : Type} {den : Term → V → Prop}

/-! Monotonicity of the maps of `map_update/5` for `:keep` and `:reject` of a value. -/

theorem old_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {κ : MKey} {o : Option V} (h : Old M₁ κ o) :
    Old M₂ κ o :=
  let ⟨u, hu, e⟩ := h; ⟨u, hM u hu, e⟩

theorem newF_mono {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) {nopt : Bool} {md : String}
    {O₁ O₂ : Option V → Prop} (hO : ∀ o, O₁ o → O₂ o) {o : Option V} (h : NewF den nt₁ nopt md O₁ o) :
    NewF den nt₂ nopt md O₂ o := by
  unfold NewF at *
  rcases h with ⟨⟨x, hx⟩, h⟩ | ⟨h0, h⟩
  · refine Or.inl ⟨⟨x, hO _ hx⟩, ?_⟩
    rcases h with h | ⟨y, e, hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, e, hv y hy⟩
  · refine Or.inr ⟨hO _ h0, ?_⟩
    rcases h with ⟨hf, h | ⟨y, e, hy⟩⟩ | hk
    · exact Or.inl ⟨hf, Or.inl h⟩
    · exact Or.inl ⟨hf, Or.inr ⟨y, e, hv y hy⟩⟩
    · exact Or.inr hk

theorem kindHeld_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {d : String} (h : KindHeld M₁ d) :
    KindHeld M₂ d :=
  ⟨fun e F => let ⟨u, hu, s, ns, hs⟩ := h.1 e F; ⟨u, hM u hu, s, ns, hs⟩,
    fun e => let ⟨u, hu, hk⟩ := h.2 e; ⟨u, hM u hu, hk⟩⟩

theorem kindVal_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {d : String} {x : V} (h : KindVal M₁ d x) :
    KindVal M₂ d x :=
  let ⟨u, k, j, hu, e, hx⟩ := h; ⟨u, k, j, hM u hu, e, hx⟩

theorem newDomS_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x)
    {md d : String} {x : V} (h : NewDomS den M₁ nt₁ md d x) : NewDomS den M₂ nt₂ md d x :=
  ⟨hv x h.1, h.2.imp id (kindHeld_mono hM)⟩

theorem domNES_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x)
    {nopt : Bool} {md d : String} (h : DomNES den M₁ nt₁ nopt md d) : DomNES den M₂ nt₂ nopt md d :=
  h.imp id fun ⟨hf, hn⟩ => ⟨hf.imp id (kindHeld_mono hM), hn.imp id fun ⟨x, hx⟩ => ⟨x, hv x hx⟩⟩

theorem keyNES_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {S₁ S₂ : List String} (hS : ∀ s, s ∈ S₂ → s ∈ S₁)
    {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) {nopt : Bool} {md s : String}
    (h : KeyNES den M₁ S₁ nt₁ nopt md s) : KeyNES den M₂ S₂ nt₂ nopt md s :=
  ⟨fun m => h.1 (hS s m), let ⟨o, ho⟩ := h.2; ⟨o, newF_mono hv (fun _ => old_mono hM) ho⟩⟩

theorem updHasS_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {S₁ S₂ : List String} (hS : ∀ s, s ∈ S₂ → s ∈ S₁)
    {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) {nopt : Bool} {md : String} {Ds₁ Ds₂ : List String}
    (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {A₁ A₂ : Prop → Prop → Prop}
    (hA : ∀ (o₁ n₁ o₂ n₂ : Prop), (o₁ → o₂) → (n₁ → n₂) → A₁ o₁ n₁ → A₂ o₂ n₂)
    (h : UpdHasS den M₁ S₁ nt₁ nopt md Ds₁ A₁) : UpdHasS den M₂ S₂ nt₂ nopt md Ds₂ A₂ := by
  rcases h with ⟨s, hk, h⟩ | ⟨d, md', da, hne, h⟩
  · exact Or.inl ⟨s, keyNES_mono hM hS hv hk, hA _ _ _ _ (fun ⟨x, hx⟩ => ⟨x, old_mono hM hx⟩)
      (fun ⟨x, hx⟩ => ⟨x, newF_mono hv (fun _ => old_mono hM) hx⟩) h⟩
  · exact Or.inr ⟨d, hD d md', da, domNES_mono hM hv hne, hA _ _ _ _ (fun ⟨x, hx⟩ => ⟨x, kindVal_mono hM hx⟩)
      (fun ⟨x, hx⟩ => ⟨x, newDomS_mono hM hv hx⟩) h⟩

/-- Not keeping, with a value: some update gives a value as soon as some update is not empty. -/
theorem upd_present {M : MW V → Prop} {S : List String} {nt : Term} {md : String} {Ds : List String}
    (hmd : md = "force" ∨ md = "reject") (vne : ∃ x, den nt x)
    (h : UpdHasS den M S nt Bool.false md Ds (fun _ _ => True)) :
    UpdHasS den M S nt Bool.false md Ds (fun _ n => n) := by
  obtain ⟨x, hx⟩ := vne
  rcases h with ⟨s, hk, -⟩ | ⟨d, md', da, hne, -⟩
  · refine Or.inl ⟨s, hk, x, ?_⟩
    obtain ⟨o, ho⟩ := hk.2
    unfold NewF at ho ⊢
    rcases ho with ⟨ho, -⟩ | ⟨h0, h⟩
    · exact Or.inl ⟨ho, Or.inr ⟨x, rfl, hx⟩⟩
    · rcases h with ⟨hf, -⟩ | ⟨hk', -⟩
      · exact Or.inr ⟨h0, Or.inl ⟨hf, Or.inr ⟨x, rfl, hx⟩⟩⟩
      · rcases hmd with rfl | rfl <;> simp at hk'
  · refine Or.inr ⟨d, md', da, hne, x, hx, ?_⟩
    rcases hne with hk | ⟨hf, -⟩
    · rcases hmd with rfl | rfl <;> simp at hk
    · exact hf

/-- Keeping a value, no update removes the values of a key or a kind. -/
theorem keep_noLoss {M : MW V → Prop} {S : List String} {nt : Term} {Ds : List String} (vne : ∃ x, den nt x) :
    ¬UpdHasS den M S nt Bool.false "keep" Ds (fun o n => o ∧ ¬n) := by
  obtain ⟨x, hx⟩ := vne
  rintro (⟨s, -, ho, hn⟩ | ⟨d, -, da, -, ⟨y, u, k, j, hu, e, hy⟩, hn⟩)
  · obtain ⟨y, hy⟩ := ho
    exact hn ⟨x, Or.inl ⟨⟨y, hy⟩, Or.inr ⟨x, rfl, hx⟩⟩⟩
  · exact hn ⟨x, hx, Or.inr ⟨fun h => absurd h da, fun _ => ⟨u, hu, k, j, e, by rw [hy]; simp⟩⟩⟩

theorem outV_mono {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) {o : Option V} (h : OutV den nt₂ o) :
    OutV den nt₁ o :=
  h.imp id fun ⟨x, e, hx⟩ => ⟨x, e, fun h' => hx (hv x h')⟩

/-- The box is monotone in the type, the atoms of the key type, the kinds and the value. -/
theorem boxSem_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {S₁ S₂ : List String}
    (hS : ∀ s, s ∈ S₂ → s ∈ S₁) {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) (vne : ∃ x, den nt₁ x)
    {md : String} (hmd : Mode md) {Ds₁ Ds₂ : List String} (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {w : MW V}
    (h : BoxSem den M₁ S₁ nt₁ Bool.false md Ds₁ w) : BoxSem den M₂ S₂ nt₂ Bool.false md Ds₂ w := by
  obtain ⟨pre₁, hs₁, hn₁⟩ := h
  have pre₂ := updHasS_mono hM hS hv hD (A₁ := fun _ _ => True) (A₂ := fun _ _ => True) (fun _ _ _ _ _ _ h => h) pre₁
  have rs : ∀ s, RS den M₂ S₂ nt₂ Bool.false md Ds₂ s → RS den M₁ S₁ nt₁ Bool.false md Ds₁ s := by
    rintro s ⟨hr, nd, hk, uq⟩
    have nd₁ : ∀ d ∈ Ds₁, d ≠ "atom" → ¬DomNES den M₁ nt₁ Bool.false md d := fun d md' da h' =>
      nd d (hD d md') da (domNES_mono hM hv h')
    rcases pre₁ with ⟨s', hk', -⟩ | ⟨d, md', da, hne, -⟩
    · have := uq s' (keyNES_mono hM hS hv hk')
      subst this
      exact ⟨hr, nd₁, hk', fun s'' h'' => uq s'' (keyNES_mono hM hS hv h'')⟩
    · exact absurd hne (nd₁ d md' da)
  have fullD : (∀ d ∈ domainKinds, d ∈ Ds₁) → ∀ d ∈ domainKinds, d ∈ Ds₂ := fun h d m => hD d (h d m)
  have pres : md ≠ "keep" → PresentS den M₁ S₁ nt₁ Bool.false md Ds₁ := fun nk =>
    ⟨fun hk => absurd hk nk, fun _ => upd_present (by rcases hmd with h | h | h <;> simp_all) vne pre₁⟩
  refine ⟨pre₂, fun hs₂ => ?_, fun ns₂ => ?_⟩
  · have hs₁' : SameS den M₁ S₁ nt₁ Bool.false md Ds₁ := ⟨hs₂.1, fun h' => hs₂.2 (updHasS_mono hM hS hv hD
      (A₁ := fun o n => o ∨ n) (A₂ := fun o n => o ∨ n) (fun _ _ _ _ ho hn h => h.imp ho hn) h')⟩
    exact hM w (hs₁ hs₁')
  by_cases sm₁ : SameS den M₁ S₁ nt₁ Bool.false md Ds₁
  · have wM := hM w (hs₁ sm₁)
    have hk : md = "keep" := sm₁.1
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => absurd hk hc.2.1, fun _ => ?_⟩⟩
    · by_cases sS : s ∈ S₂
      · exact Or.inl ⟨sS, w, wM, rfl⟩
      · refine Or.inr ⟨sS, Or.inl ⟨fun r => ?_, w, wM, rfl⟩⟩
        have := r.1; rw [hk] at this; simp at this
    · cases e : w (.dom k i) with
      | none => exact Or.inl rfl
      | some x => exact Or.inr ⟨x, rfl, Or.inl ⟨w, k, i, wM, rfl, e⟩⟩
    · rintro rfl; exact (hp.1 hk).2 wM
  obtain ⟨⟨ha, hd⟩, hq⟩ := hn₁ sm₁
  refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => ?_, fun nc => ?_⟩⟩
  · rcases ha s with ⟨sS1, h⟩ | ⟨nS1, ⟨nr, h⟩ | h⟩
    · by_cases sS : s ∈ S₂
      · exact Or.inl ⟨sS, old_mono hM h⟩
      · exact Or.inr ⟨sS, Or.inl ⟨fun r => (rs s r).2.2.1.1 sS1, old_mono hM h⟩⟩
    · exact Or.inr ⟨fun m => nS1 (hS s m), Or.inl ⟨fun r => nr (rs s r), old_mono hM h⟩⟩
    · exact Or.inr ⟨fun m => nS1 (hS s m), Or.inr (newF_mono hv (fun _ => old_mono hM) h)⟩
  · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, Or.inl (kindVal_mono hM hx)⟩
    · exact Or.inr ⟨x, h, Or.inr ⟨hD _ dk, newDomS_mono hM hv hx⟩⟩
  · have hc₁ : Bool.false = Bool.false ∧ md ≠ "keep" ∧ ¬∀ d ∈ domainKinds, d ∈ Ds₁ :=
      ⟨rfl, hc.2.1, fun f => hc.2.2 (fullD f)⟩
    intro hu
    exact (hq (pres hc.2.1)).1 hc₁ ⟨fun s nS1 => outV_mono hv (hu.1 s fun m => nS1 (hS s m)),
      fun k i dk => outV_mono hv (hu.2 k i (hD _ dk))⟩
  · by_cases hk : md = "keep"
    · subst hk
      have p₁ : PresentS den M₁ S₁ nt₁ Bool.false "keep" Ds₁ :=
        ⟨fun _ => ⟨keep_noLoss vne, fun h0 => (hp.1 rfl).2 (hM _ h0)⟩, fun h => absurd rfl h⟩
      exact (hq p₁).2 fun c => c.2.1 rfl
    · by_cases c₁ : Bool.false = Bool.false ∧ md ≠ "keep" ∧ ¬∀ d ∈ domainKinds, d ∈ Ds₁
      · rintro rfl
        exact (hq (pres hk)).1 c₁ ⟨fun s _ => Or.inl rfl, fun k i _ => Or.inl rfl⟩
      · exact (hq (pres hk)).2 c₁

theorem keepSemM_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    {keep : Bool} {a : String} {w : MW V} (h : KeepSemM den M₁ v₁ keep a w) : KeepSemM den M₂ v₂ keep a w := by
  rcases h with ⟨⟨x, e, hx⟩, y, hy⟩ | ⟨hk, hn, hw⟩
  · exact Or.inl ⟨⟨x, e, hv x hx⟩, y, hM _ hy⟩
  · exact Or.inr ⟨hk, hn, hM _ hw⟩

theorem agreeP_mono {Ds₁ Ds₂ : List String} (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {P₁ P₂ : String → V → Prop}
    (hP : ∀ d x, P₁ d x → P₂ d x) {F : List MKey} {w u : MW V} (h : AgreeP Ds₁ P₁ F w u) : AgreeP Ds₂ P₂ F w u := by
  refine ⟨h.1, fun k i nk => h.2.1 k i fun m => nk (hD _ m), fun k i mF dk => ?_⟩
  by_cases d₁ : domKind k ∈ Ds₁
  · rcases h.2.2 k i mF d₁ with e | e | ⟨x, e, hx⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨x, e, hP _ x hx⟩)
  · exact Or.inr (Or.inl (h.2.1 k i d₁))

theorem wres_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    (vne : ∃ x, den v₁ x) {md : String} {Ds₁ Ds₂ : List String} (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {w : MW V} (h : WRes den M₁ v₁ md Ds₁ w) :
    WRes den M₂ v₂ md Ds₂ w := by
  obtain ⟨hs, he⟩ := h
  refine ⟨fun F => ?_, fun _ => ⟨fun hk h0 => hM _ ((he vne).1 hk h0), (he vne).2⟩⟩
  obtain ⟨u, hu, hr, a⟩ := hs F
  exact ⟨u, hM u hu, fun r => let ⟨d, md', hk⟩ := hr r; ⟨d, hD d md', hk⟩,
    agreeP_mono hD (fun d x h => ⟨hv x h.1, h.2⟩) a⟩

/-- An update at a named atom of the key type gives maps of the box. -/
theorem keep_box {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    {keep : Bool} {S : List String} {Ds : List String} {a : String} (ha : a ∉ S) {w : MW V}
    (h : KeepSemM den M₁ v₁ keep a w) : BoxSem den M₂ S v₂ Bool.false (modeS keep) Ds w := by
  -- The key's old field and its update.
  have keyA : KeyNES den M₂ S v₂ Bool.false (modeS keep) a := by
    refine ⟨ha, ?_⟩
    rcases h with ⟨⟨x, e, hx⟩, y, hy⟩ | ⟨rfl, hn, hw⟩
    · exact ⟨some x, Or.inl ⟨⟨y, _, hM _ hy, by simp [setK]⟩, Or.inr ⟨x, rfl, hv x hx⟩⟩⟩
    · exact ⟨none, Or.inr ⟨⟨w, hM _ hw, hn⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
  have notR : ∀ s, s ≠ a → ¬RS den M₂ S v₂ Bool.false (modeS keep) Ds s := fun s ne r => ne (r.2.2.2 a keyA).symm
  refine ⟨Or.inl ⟨a, keyA, trivial⟩, fun hs => ?_, fun ns => ?_⟩
  · rcases h with ⟨⟨x, e, hx⟩, y, hy⟩ | ⟨-, -, hw⟩
    · exact absurd (Or.inl ⟨a, keyA, Or.inl ⟨y, _, hM _ hy, by simp [setK]⟩⟩) hs.2
    · exact hM _ hw
  rcases h with ⟨⟨x, e, hx⟩, y, hy⟩ | ⟨hk, hn, hw⟩
  · -- The key holds a value of the type.
    have u₀ := hM _ hy
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun _ => ⟨fun _ hu => ?_, fun _ => ?_⟩⟩
    · by_cases sa : s = a
      · subst sa
        refine Or.inr ⟨ha, Or.inr ?_⟩
        rw [e]
        exact Or.inl ⟨⟨y, _, u₀, by simp [setK]⟩, Or.inr ⟨x, rfl, hv x hx⟩⟩
      · have ew : w (.atom s) = setK a (some y) w (.atom s) := by simp [setK, sa]
        by_cases sS : s ∈ S
        · exact Or.inl ⟨sS, _, u₀, ew.symm⟩
        · exact Or.inr ⟨sS, Or.inl ⟨notR s sa, _, u₀, ew.symm⟩⟩
    · cases e' : w (.dom k i) with
      | none => exact Or.inl rfl
      | some z => exact Or.inr ⟨z, rfl, Or.inl ⟨_, k, i, u₀, rfl, by simp [setK, e']⟩⟩
    · rcases hu.1 a ha with h' | ⟨z, h', hz⟩
      · rw [e] at h'; cases h'
      · rw [e] at h'; cases h'; exact hz (hv x hx)
    · intro e0; rw [e0] at e; simp [wNone] at e
  · -- Keeping a map lacking the key.
    have wM := hM _ hw
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => ?_, fun _ => ?_⟩⟩
    · by_cases sS : s ∈ S
      · exact Or.inl ⟨sS, w, wM, rfl⟩
      · refine Or.inr ⟨sS, Or.inl ⟨fun r => ?_, w, wM, rfl⟩⟩
        have := r.1; rw [hk] at this; simp [modeS] at this
    · cases e' : w (.dom k i) with
      | none => exact Or.inl rfl
      | some z => exact Or.inr ⟨z, rfl, Or.inl ⟨w, k, i, wM, rfl, e'⟩⟩
    · exact absurd (by rw [hk]; rfl) hc.2.1
    · rintro rfl
      exact (hp.1 (by rw [hk]; rfl)).2 wM

/-- Rejecting with every kind in the box: the widened kinds give maps of the box. -/
theorem widen_box {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    (vne : ∃ x, den v₁ x) {S Ws Ds : List String} (hA : "atom" ∉ Ws) (hD : ∀ d ∈ Ws, d ∈ Ds)
    (hfull : ∀ d ∈ domainKinds, d ∈ Ds) {w : MW V}
    (h : WRes den M₁ v₁ "reject" Ws w) : BoxSem den M₂ S v₂ Bool.false "reject" Ds w := by
  obtain ⟨hs, he⟩ := h
  obtain ⟨u₀, hu₀, hr₀, a₀⟩ := hs []
  obtain ⟨d₀, md₀, hk₀⟩ := hr₀ rfl
  have da : d₀ ≠ "atom" := fun e => hA (e ▸ md₀)
  obtain ⟨x₀, hx₀⟩ := vne
  have dne : DomNES den M₂ v₂ Bool.false "reject" d₀ :=
    Or.inr ⟨Or.inr ⟨fun e => absurd e da, fun _ => ⟨u₀, hM _ hu₀, hk₀⟩⟩, Or.inr ⟨x₀, hv x₀ hx₀⟩⟩
  refine ⟨Or.inr ⟨d₀, hD d₀ md₀, da, dne, trivial⟩, fun hs' => absurd hs'.1 (by simp), fun _ => ?_⟩
  refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun _ => ⟨fun hc _ => hc.2.2 hfull, fun _ => (he ⟨x₀, hx₀⟩).2 (by simp)⟩⟩
  · by_cases sS : s ∈ S
    · exact Or.inl ⟨sS, u₀, hM _ hu₀, (a₀.1 s).symm⟩
    · exact Or.inr ⟨sS, Or.inl ⟨fun r => r.2.1 d₀ (hD d₀ md₀) da dne, u₀, hM _ hu₀, (a₀.1 s).symm⟩⟩
  · obtain ⟨u, hu, -, a⟩ := hs [.dom k i]
    by_cases dk : domKind k ∈ Ws
    · rcases a.2.2 k i (List.mem_singleton_self _) dk with e | e | ⟨x, e, hx, hK⟩
      · exact Or.inl e
      · cases e' : u (.dom k i) with
        | none => exact Or.inl (e.trans e')
        | some z => exact Or.inr ⟨z, e.trans e', Or.inl ⟨u, k, i, hM _ hu, rfl, e'⟩⟩
      · have hK' : HasKind u (domKind k) := hK.resolve_left (by simp)
        exact Or.inr ⟨x, e, Or.inr ⟨hD _ dk, hv x hx, Or.inr ⟨fun e => absurd e (domKind_ne_atom k), fun _ =>
          ⟨u, hM _ hu, hK'⟩⟩⟩⟩
    · rw [a.2.1 k i dk]
      cases e' : u (.dom k i) with
      | none => exact Or.inl rfl
      | some z => exact Or.inr ⟨z, rfl, Or.inl ⟨u, k, i, hM _ hu, rfl, e'⟩⟩

/-- `map_update/5` for `:keep` and `:reject` of a value is monotone in the type, the keys and the value. -/
theorem upd_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    (vne : ∃ x, den v₁ x) {keep : Bool} {rs₁ rs₂ Ds₁ Ds₂ Dm₁ Dm₂ : List String} {neg₁ neg₂ : Term}
    (ok₁ : SplitOk (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom)) (ok₂ : SplitOk (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N, neg₂ = .map N → rs₂ = [])
    (hK : ∀ κ, SplitKey (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    (hDm₁ : ∀ d, d ∈ Dm₁ ↔ d ∈ Ds₁ ∧ (keep = Bool.true ∨ KindHeld M₁ d))
    (hDm₂ : ∀ d, d ∈ Dm₂ ↔ d ∈ Ds₂ ∧ (keep = Bool.true ∨ KindHeld M₂ d)) {w : MW V}
    (h : UpdSemKR den M₁ rs₁ neg₁ Dm₁ v₁ keep w) : UpdSemKR den M₂ rs₂ neg₂ Dm₂ v₂ keep w := by
  classical
  have hD₁ : ∀ s ∈ Ds₁, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok₁.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  -- The kinds of the small split are kinds of the large one.
  have dsub : ∀ d ∈ Ds₁, d ∈ Ds₂ := by
    intro d md
    by_cases da : d = "atom"
    · subst da
      obtain ⟨N₁, e₁⟩ := ok₁.hatom.mp (List.mem_map_of_mem md)
      subst e₁
      obtain ⟨c, hc⟩ := fresh_str (keyStrs N₁ ++ rs₂)
      have k₂ := hK (.atom c) (Or.inr ⟨N₁, rfl, lookup_fresh' fun m => hc (List.mem_append_left _ m)⟩)
      rcases k₂ with m | ⟨N₂, e₂, -⟩
      · obtain ⟨c', mc', e⟩ := List.mem_map.mp m
        cases e; exact absurd (List.mem_append_right _ mc') hc
      · have := ok₂.hatom.mpr ⟨N₂, e₂⟩
        obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    · obtain ⟨k, rfl⟩ := domKind_of (hD₁ _ md) da
      have := hK (.dom k 0) (List.mem_map_of_mem md)
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
  have dmsub : ∀ d ∈ Dm₁, d ∈ Dm₂ := fun d m => by
    obtain ⟨md, h'⟩ := (hDm₁ d).mp m
    exact (hDm₂ d).mpr ⟨dsub d md, h'.imp id (kindHeld_mono hM)⟩
  have fullM : FullK Dm₁ → FullK Dm₂ := fun f d m => dmsub d (f d m)
  have filt : ∀ (p : String → Bool) d, d ∈ Dm₁.filter p → d ∈ Dm₂.filter p := fun p d m => by
    rw [List.mem_filter] at m ⊢; exact ⟨dmsub d m.1, m.2⟩
  have rmode : keep = Bool.false → modeS keep = "reject" := fun e => by subst e; rfl
  -- The atoms of the small split are atoms of the large one.
  have named : ∀ a ∈ rs₁, (neg₂ = .atom "nil" → a ∈ rs₂) ∧ ∀ N₂, neg₂ = .map N₂ → a ∉ setStrs N₂ := by
    intro a ma
    have k₂ := hK (.atom a) (Or.inl (List.mem_map_of_mem ma))
    refine ⟨fun e => ?_, fun N₂ e => ?_⟩
    · rcases k₂ with m | ⟨N, e', -⟩
      · obtain ⟨a', ma', e⟩ := List.mem_map.mp m; cases e; exact ma'
      · rw [e] at e'; cases e'
    · rcases k₂ with m | ⟨N, e', hN⟩
      · rw [nr₂ N₂ e] at m; simp at m
      · rw [e] at e'; cases e'; exact fun m => setStrs_mem.mp m hN
  rcases h with ⟨rfl, hn | ⟨dne, hw⟩⟩ | ⟨N₁, rfl, h⟩
  · -- An atom of the small split.
    obtain ⟨a, ma, ha⟩ := hn
    rcases ok₂.hneg with rfl | ⟨N₂, rfl⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨a, (named a ma).1 rfl, keepSemM_mono hM hv ha⟩⟩
    · have hb := fun Ds => keep_box (Ds := Ds) hM hv ((named a ma).2 N₂ rfl) ha
      by_cases f : keep = Bool.false ∧ FullK Dm₂
      · exact Or.inr ⟨N₂, rfl, Or.inl ⟨f.1, f.2, hb Dm₂⟩⟩
      · exact Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inl (hb _)⟩⟩
  · -- The widened kinds of the small split.
    have nA : "atom" ∉ Dm₁ := fun m => by
      obtain ⟨N, e⟩ := ok₁.hatom.mp (List.mem_map_of_mem ((hDm₁ _).mp m).1); cases e
    rcases ok₂.hneg with rfl | ⟨N₂, rfl⟩
    · refine Or.inl ⟨rfl, Or.inr ⟨fun e => dne ?_, wres_mono hM hv vne dmsub hw⟩⟩
      cases Dm₁ with
      | nil => rfl
      | cons d _ => have := dmsub d List.mem_cons_self; rw [e] at this; cases this
    · by_cases f : keep = Bool.false ∧ FullK Dm₂
      · obtain ⟨kf, full⟩ := f
        rw [rmode kf] at hw
        refine Or.inr ⟨N₂, rfl, Or.inl ⟨kf, full, ?_⟩⟩
        rw [rmode kf]
        exact widen_box hM hv vne nA dmsub full hw
      · refine Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inr ⟨fun e => dne ?_, wres_mono hM hv vne (fun d m => ?_) hw⟩⟩⟩
        · cases Dm₁ with
          | nil => rfl
          | cons d _ =>
            have := filt (fun x => decide (x ≠ "atom")) d (by
              simp only [List.mem_filter, List.mem_cons_self, true_and, decide_eq_true_eq]
              exact fun e' => nA (e' ▸ List.mem_cons_self))
            rw [e] at this; cases this
        · exact filt (fun x => decide (x ≠ "atom")) d (List.mem_filter.mpr ⟨m, by
            simp only [decide_eq_true_eq]; exact fun e' => nA (e' ▸ m)⟩)
  · -- The box and the widened kinds of a negated set.
    have at₁ : "atom" ∈ Ds₁ := by
      have := ok₁.hatom.mpr ⟨N₁, rfl⟩
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    obtain ⟨N₂, e₂⟩ : ∃ N₂, neg₂ = .map N₂ := ok₂.hatom.mp (List.mem_map_of_mem (dsub _ at₁))
    subst e₂
    have hS : ∀ s, s ∈ setStrs N₂ → s ∈ setStrs N₁ := fun s m => Classical.byContradiction fun nm => by
      have hN₁ : mapLookup N₁ (.atom s) = none := by
        cases e : mapLookup N₁ (.atom s) with
        | none => rfl
        | some _ => exact absurd (setStrs_mem.mpr (by rw [e]; simp)) nm
      have k₂ := hK (.atom s) (Or.inr ⟨N₁, rfl, hN₁⟩)
      rcases k₂ with m' | ⟨N, e, hN⟩
      · rw [nr₂ N₂ rfl] at m'; simp at m'
      · cases e; exact setStrs_mem.mp m hN
    have bm := fun {Ds₁' Ds₂' : List String} (hD : ∀ d ∈ Ds₁', d ∈ Ds₂') {w : MW V}
      (h : BoxSem den M₁ (setStrs N₁) v₁ Bool.false (modeS keep) Ds₁' w) =>
      boxSem_mono hM hS hv vne (mode_modeS keep) hD h
    rcases h with ⟨kf, full, hb⟩ | ⟨nf, hb | ⟨wne, hw⟩⟩
    · exact Or.inr ⟨N₂, rfl, Or.inl ⟨kf, fullM full, bm dmsub hb⟩⟩
    · by_cases f : keep = Bool.false ∧ FullK Dm₂
      · exact Or.inr ⟨N₂, rfl, Or.inl ⟨f.1, f.2, bm (fun d m => dmsub d (List.mem_filter.mp m).1) hb⟩⟩
      · exact Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inl (bm (filt _) hb)⟩⟩
    · have nA : "atom" ∉ Dm₁.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
      by_cases f : keep = Bool.false ∧ FullK Dm₂
      · obtain ⟨kf, full⟩ := f
        rw [rmode kf] at hw
        refine Or.inr ⟨N₂, rfl, Or.inl ⟨kf, full, ?_⟩⟩
        rw [rmode kf]
        exact widen_box hM hv vne nA (fun d m => dmsub d (List.mem_filter.mp m).1) full hw
      · refine Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inr ⟨fun e => wne ?_, wres_mono hM hv vne (filt _) hw⟩⟩⟩
        cases h' : Dm₁.filter (· ≠ "atom") with
        | nil => rfl
        | cons d _ =>
          have := filt _ d (by rw [h']; exact List.mem_cons_self)
          rw [e] at this; cases this

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- The level of the map fields `map_update_static_dnf/6` unites: the box, the widened kinds, their union and the maps
of the named keys. -/
noncomputable def updMapsLvlBW (lines : List Term) : Nat := boxGLvl lines + wlev lines + 1 + 2 * fcost lines

/-- The levels of `map_update_static_dnf/6` for a constant update, with `a` named keys, `d` kinds and `k` keys outside
a negated set. -/
noncomputable def updLvlBW (lines : List Term) (a d k : Nat) : Nat := updMapsLvlBW lines + 2 * a + 2 + d + k

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include ob mz obT mono sub fT fN ops inB cv subcB

omit ob mz inB cv subcB fT fN in
/-- The union of the maps of `map_update_static_dnf/6`, over the levels, at the top level. -/
theorem union_Y2BW {j : Nat} {m : Nat} (hm : K + 2 ≤ m) (Bs : List Term)
    (fB : (∀ b ∈ Bs, MField (F j) b) ∧ j + Bs.length ≤ M) {S : MW V → Prop}
    (sB : ∀ w, (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ↔ S w) :
    ∃ r, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r ∧
      ((r = .atom "bdd_bot" ∧ ∀ w, ¬S w) ∨
        (r ≠ .atom "bdd_bot" ∧ MField (F M) r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ S w)) := by
  obtain ⟨r, rr, fr, -, sr⟩ := munion_all obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    mergeOk_true Bs.length j Bs (Nat.le_refl _) fB.2
    (fun b mb => ⟨fB.1 b mb, OField.mono (fun _ _ => trivial) (fB.1 b mb)⟩)
  refine ⟨r, rr m hm, ?_⟩
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    exact Or.inl ⟨rfl, fun w h => by have := (sr w).mpr ((sB w).mpr h); simp [denMF_bot] at this⟩
  · exact Or.inr ⟨bot, mfield_lvl mono fB.2 fr, fun w => (sr w).trans (sB w)⟩

end
end Elixir.STTDescrProofsTest.Nest
