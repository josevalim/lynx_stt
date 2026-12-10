module

public import Erlang.program
public import RecGroupDelNamed

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Whether `map_update/5` deleting a key finds the keys it updates, and the domains it reports missing, on the static
map types of a recursive group (the port of `named_flag`, `dnf_flag`, `dnf_flag_sem`, `flag_static` and `flag_update`
of `MapUpdateKr` to leveled classes). -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- Keys of kinds other than atoms hold what the tags of the lines allow at their kind. -/
theorem dg_dom_val (ob : OptBase E V den K) {lines : List Term} (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w)
    (k : Fin 11) (x : V) :
    (∃ L ∈ lines, LineTag den L (domKind k) x) ↔ KindVal (fun u => ∃ L ∈ lines, InMLine den L u) (domKind k) x := by
  constructor
  · rintro ⟨L, mL, hx⟩
    obtain ⟨u, hu, κ, hκ, e⟩ := tag_witnessO ob (hl L mL).1 (hl L mL).2 (domKind_mem k) hx []
    rcases hκ with ⟨h, -⟩ | ⟨k', j, ek, rfl⟩
    · exact absurd h (domKind_ne_atom k)
    · exact ⟨u, k', j, ⟨L, mL, hu⟩, ek.symm, e⟩
  · rintro ⟨u, k', j, ⟨L, mL, hu⟩, ek, e⟩
    obtain rfl : k' = k := domKind_inj ek
    obtain ⟨tag, l, negs, rfl, g, -, -⟩ := (hl L mL).1
    have := (inMLine_iff.mp hu).1.doms k' j
    rw [e] at this
    exact ⟨_, mL, tag, l, negs, rfl, (tagSem_someO ob g _ x).mp this⟩

/-- The kinds other than atoms whose keys the maps hold are those some line's tag allows. -/
theorem dg_kind_held_ne (ob : OptBase E V den K) {lines : List Term}
    (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w) {d : String} (hd : d ∈ domainKinds) (da : d ≠ "atom") :
    KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
  obtain ⟨k, rfl⟩ := domKind_of hd da
  constructor
  · intro h
    obtain ⟨u, hu, k', i, ek, hi⟩ := h.2 da
    cases e : u (.dom k' i) with
    | none => exact absurd e hi
    | some x =>
      obtain rfl : k' = k := domKind_inj ek
      obtain ⟨L, mL, hL⟩ := (dg_dom_val ob hl k' x).mpr ⟨u, k', i, hu, rfl, e⟩
      exact ⟨L, mL, x, hL⟩
  · rintro ⟨L, mL, y, hy⟩
    obtain ⟨u, k', j, hu, ek, e⟩ := (dg_dom_val ob hl k y).mp ⟨L, mL, hy⟩
    exact ⟨fun h => absurd h da, fun _ => ⟨u, hu, k', j, ek, by rw [e]; simp⟩⟩

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp

omit ob inB mz subB cv resp in
/-- `map_update_named_keys/8` for a constant, asking for the old values on a static type: the errors it adds are
`badkey` errors, and it finds a key when forcing, or when some map holds a value there and no map lacks it. -/
theorem dg_named_flag {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (fld : Term) {md : String}
    (hmd : Mode md) (req st : Bool) (bd : Term) {cl : Nat}
    (hk : ∀ a, ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) bd (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F cl) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) :
    ∀ (ks : List String) (T Bs : Term) (Er : List Term) (f : Bool) (j : Nat), F j T → cl ≤ j → j + ks.length ≤ M →
      ∃ (T' B' : Term) (extra : List Term) (f' : Bool),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T, Bs, Term.list Er, boolAtom f])
          (Term.list lines) (Term.list (ks.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
          (boolAtom req) (boolAtom st) (.atom "true") bd =
          .ok (.tuple #[T', B', Term.list (extra ++ Er), boolAtom f']) ∧ F (j + ks.length) T' ∧
        (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧
        (f' = Bool.true ↔ f = Bool.true ∨ (md = "force" ∧ ks ≠ []) ∨
          ∃ a ∈ ks, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
  have loop : ∀ (ks : List String) (T Bs : Term) (Er : List Term) (f : Bool) (j : Nat), F j T → cl ≤ j →
      j + ks.length ≤ M →
      ∃ (T' B' : Term) (extra : List Term) (f' : Bool),
        Erlang.lists.«foldl_1/3» (D (n + 4))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, .tuple #[.tuple #[.atom "constant", fld], .atom md], boolAtom req, boolAtom st, bd,
              .atom "true", boolAtom (decide (md = "force"))])
          (.tuple #[T, Bs, Term.list Er, boolAtom f]) (Term.list (ks.map Term.atom)) =
          .ok (.tuple #[T', B', Term.list (extra ++ Er), boolAtom f']) ∧ F (j + ks.length) T' ∧
        (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧
        (f' = Bool.true ↔ f = Bool.true ∨ (md = "force" ∧ ks ≠ []) ∨
          ∃ a ∈ ks, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
    intro ks
    induction ks with
    | nil =>
      intro T Bs Er f j hT _ _
      exact ⟨T, Bs, [], f, by simp [Erlang.lists.«foldl_1/3», Term.list], by simpa using hT, by simp, by simp⟩
    | cons a rest ih =>
      intro T Bs Er f j hT hcj hj
      simp only [List.length_cons] at hj
      obtain ⟨ba, Fo, rb, hF, sF⟩ := hk a
      obtain ⟨t, o, rfl, ht⟩ := hF
      obtain ⟨e, re, se⟩ := obT.empty1 (m := n + 3) (by omega) (sub ht)
      obtain ⟨u, hu, ru, su⟩ := (ops [] j (by omega)).opt_unionU (lvl_le mono hcj ht) hT
      have ru := ru (n + 3) (by omega)
      have someE : (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ↔ e = Bool.false := by
        constructor
        · rintro ⟨L, mL, x, hx⟩
          cases e
          · rfl
          · exact absurd ((sF (some x)).mpr ⟨L, mL, hx⟩ |> (fieldSem_mk.mp) |>.elim (fun h => by cases h.1)
              (fun ⟨y, ey, hy⟩ => by cases ey; exact hy)) (se.mp rfl x)
        · intro he
          subst he
          obtain ⟨x, hx⟩ : ∃ x, den t x := Classical.byContradiction fun h => by
            have := se.mpr fun y hy => h ⟨y, hy⟩; cases this
          obtain ⟨L, mL, hL⟩ := (sF (some x)).mp (fieldSem_mk.mpr (Or.inr ⟨x, rfl, hx⟩))
          exact ⟨L, mL, x, hL⟩
      have noneE : (∃ L ∈ lines, LongM den L a none) ↔ o = Bool.true := by
        rw [← sF, fieldSem_mk]; simp
      -- One step of the fold.
      let T₁ := if md ≠ "force" ∧ e = Bool.true then T else u
      let e₁ : List Term := if md ≠ "force" ∧ req = Bool.true ∧ (e = Bool.true ∨ (st = Bool.true ∧ o = Bool.true)) then
        [.tuple #[.atom "badkey", .atom a]] else []
      let f₁ : Bool := if md = "force" then Bool.true else if e then f else f || !(st && o)
      have hT₁ : F (j + 1) T₁ := by simp only [T₁]; split; exact mono hT; exact hu
      have step : (D (n + 4)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, .tuple #[.tuple #[.atom "constant", fld], .atom md], boolAtom req, boolAtom st, bd,
              .atom "true", boolAtom (decide (md = "force"))]) #[.atom a, .tuple #[T, Bs, Term.list Er, boolAtom f]] =
          .ok (.tuple #[T₁, ba.foldr Term.cons Bs, Term.list (e₁ ++ Er), boolAtom f₁]) := by
        have rb' : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
            (.tuple #[.tuple #[.atom "constant", fld], .atom md]) bd (.atom "true") =
            .ok (.tuple #[Term.list ba, .tuple #[t, boolAtom o]]) := rb
        simp only [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»]
        rw [rb']
        rcases hmd with rfl | rfl | rfl <;> cases e <;> cases o <;> cases req <;> cases f <;> cases st <;>
          simp [T₁, e₁, f₁, re, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2», ru, boolAtom,
            Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«not/1», append_any, Term.list]
      obtain ⟨T', B', extra, f', r₁, hT', hx, hf⟩ := ih T₁ (ba.foldr Term.cons Bs) (e₁ ++ Er) f₁ (j + 1) hT₁ (by omega)
        (by omega)
      refine ⟨T', B', extra ++ e₁, f', ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hT', fun x mx => ?_, ?_⟩
      · rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at r₁ ⊢
        simp at step
        simp [step, r₁, List.append_assoc]
      · rcases List.mem_append.mp mx with mx | mx
        · exact hx x mx
        · simp only [e₁] at mx; split at mx
          · rw [List.mem_singleton] at mx; exact ⟨a, mx⟩
          · cases mx
      · rw [hf]
        have f₁E : f₁ = Bool.true ↔ f = Bool.true ∨ md = "force" ∨
            ((∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
          rw [someE, noneE]
          simp only [f₁]
          by_cases hf : md = "force" <;> cases e <;> cases o <;> cases f <;> cases st <;> simp
        rw [f₁E]
        constructor
        · rintro ((h | h | h) | ⟨h₁, -⟩ | ⟨a', ma, h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h, by simp⟩)
          · exact Or.inr (Or.inr ⟨a, List.mem_cons_self, h⟩)
          · exact Or.inr (Or.inl ⟨h₁, by simp⟩)
          · exact Or.inr (Or.inr ⟨a', List.mem_cons_of_mem _ ma, h⟩)
        · rintro (h | ⟨h, -⟩ | ⟨a', ma, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · rcases List.mem_cons.mp ma with rfl | ma
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr ⟨a', ma, h⟩)
  intro ks T Bs Er f j hT hcj hj
  obtain ⟨T', B', extra, f', r₁, hT', hx, hf⟩ := loop ks T Bs Er f j hT hcj hj
  refine ⟨T', B', extra, f', ?_, hT', hx, hf⟩
  rcases hmd with rfl | rfl | rfl
  all_goals
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse, boolAtom]
    rcases ks with _ | ⟨k, t⟩
    · simp [Term.list, Erlang.lists.«foldl_1/3»] at r₁ ⊢
      simpa [boolAtom] using r₁
    · simp only [Term.list, List.map] at r₁ ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at r₁; simpa [boolAtom] using r₁

omit subB cv in
/-- `map_update_any_named_key?/2` finds a named key some map holds a value at. -/
theorem dg_any_named_sem {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) (ks : List String) :
    ∃ c : Bool, Elixir.Module.Types.Descr.«map_update_any_named_key?/2» (D (n + 4)) (Term.list lines)
      (Term.list (ks.map Term.atom)) = .ok (boolAtom c) ∧
      (c = Bool.true ↔ ∃ a ∈ ks, ∃ L ∈ lines, ∃ x, LongM den L a (some x)) := by
  classical
  let res : Term → Bool := fun k => match k with
    | .atom a => decide (∃ L ∈ lines, ∃ x, LongM den L a (some x))
    | _ => Bool.false
  refine ⟨(ks.map Term.atom).any res, ?_, ?_⟩
  · simp only [Elixir.Module.Types.Descr.«map_update_any_named_key?/2»]
    refine any_list _ _ _ _ res _ fun x mx => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp mx
    obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB (fun i hi => ops [] i hi) resp hn a lines hl hc
    obtain ⟨ty, o, rfl, hty⟩ := hF
    obtain ⟨b, rb, sb⟩ := obT.empty1 (m := n + 3) (by omega) (sub hty)
    have e : res (.atom a) = !b := by
      simp only [res]
      cases b
      · obtain ⟨x, hx⟩ : ∃ x, den ty x := Classical.byContradiction fun h => by
          have := sb.mpr fun y hy => h ⟨y, hy⟩; cases this
        obtain ⟨L, mL, hL⟩ := (sF (some x)).mp (fieldSem_mk.mpr (Or.inr ⟨x, rfl, hx⟩))
        simp only [Bool.not_false, decide_eq_true_eq]
        exact ⟨L, mL, x, hL⟩
      · simp only [Bool.not_true, decide_eq_false_iff_not]
        rintro ⟨L, mL, x, hL⟩
        have := (sF (some x)).mpr ⟨L, mL, hL⟩
        rw [fieldSem_mk] at this
        rcases this with ⟨h, -⟩ | ⟨y, ey, hy⟩
        · cases h
        · cases ey; exact sb.mp rfl _ hy
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_any_named_key?/2-fun-0-/1».pure, e]
    cases b <;> simp [Elixir.Module.Types.Descr.«-map_update_any_named_key?/2-fun-0-/2», rF, rb,
      Erlang.erlang.«not/1», boolAtom]
  · simp [res]

omit mz subB cv resp in
/-- `map_update_get_domains/5` finds a domain some line holds, or the atom domain when the callback finds a named atom
key, and reports the domains no line holds missing; the values climb one level per domain above the lines. -/
theorem dg_upd_found {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (cb : Term) (c : Bool) (hc : (D (n + 3)).pure cb #[] = .ok (boolAtom c))
    (Ds : List String) {acc : Term} {j : Nat} (ha : F j acc) (hlj : lines.length ≤ j) (hj : j + Ds.length ≤ M) :
    ∃ (f : Bool) (val mis : List Term) (T : Term),
      Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 4)) (Term.list lines) (Term.list (Ds.map Term.atom))
        acc (.atom "true") cb = .ok (.tuple #[boolAtom f, Term.list val, Term.list mis, T]) ∧ F (j + Ds.length) T ∧
      (f = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨ ("atom" ∈ Ds ∧ c = Bool.true)) ∧
      ∀ d, d ∈ mis ↔ ∃ s ∈ Ds, d = .atom s ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s x := by
  obtain ⟨r, ⟨f, val, mis, T, rfl, hT, fD, mD⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_get_domains/5-fun-0-" #[Term.list lines, .atom "true", cb]
    (fun pre a => ∃ (f : Bool) (val mis : List Term) (T : Term), a = .tuple #[boolAtom f, Term.list val, Term.list mis, T] ∧
      F (j + pre.length) T ∧ (f = Bool.true ↔ (∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        (.atom "atom" ∈ pre ∧ c = Bool.true)) ∧
      (∀ d, d ∈ mis ↔ ∃ s, .atom s ∈ pre ∧ d = .atom s ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s x))
    (Ds.map Term.atom) (fun pre x a ⟨rst, ex⟩ ⟨f, val, mis, T, ea, hT, fD, mD⟩ => by
      subst ea
      have mx : x ∈ Ds.map Term.atom := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Ds.length := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨g, rg, hg, sg⟩ := dg_get_domain1 ob mono inB ops (n := n + 3) (by omega) lines hl (by omega) s
      obtain ⟨b, rb, sb⟩ := obT.empty1 (m := n + 3) (by omega) (sub hg)
      obtain ⟨u, hu, ru, su⟩ := (ops [] (j + pre.length) (by omega)).opt_unionU hT (lvl_le mono (by omega) hg)
      have ru := ru (n + 3) (by omega)
      have hu' : F (j + (pre ++ [Term.atom s]).length) u := by simpa [Nat.add_assoc] using hu
      have hT' : F (j + (pre ++ [Term.atom s]).length) T := by simpa [Nat.add_assoc] using mono hT
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure]
      simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5», rg, rb, Lynx.Except.ok_bind,
        Elixir.Module.Types.Descr.«opt_union/2», ru, Erlang.erlang.«==/2», equal_eq_decide]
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
      have memA : ∀ s', .atom s' ∈ pre ++ [Term.atom s] ↔ .atom s' ∈ pre ∨ s' = s := fun s' => by simp
      have fTrue : (∃ L ∈ lines, ∃ x, LineTag den L s x) → ((∃ s', .atom s' ∈ pre ++ [Term.atom s] ∧
          ∃ L ∈ lines, ∃ x, LineTag den L s' x) ∨ (.atom "atom" ∈ pre ++ [Term.atom s] ∧ c = Bool.true)) :=
        fun h => Or.inl ⟨s, by simp, h⟩
      have fSame : (¬∃ L ∈ lines, ∃ x, LineTag den L s x) → (s ≠ "atom" ∨ c = Bool.false) →
          ((f = Bool.true) ↔ ((∃ s', .atom s' ∈ pre ++ [Term.atom s] ∧ ∃ L ∈ lines, ∃ x, LineTag den L s' x) ∨
            (.atom "atom" ∈ pre ++ [Term.atom s] ∧ c = Bool.true))) := fun nh hc' => by
        rw [fD]
        constructor
        · rintro (⟨s', m', h⟩ | ⟨m', hc''⟩)
          · exact Or.inl ⟨s', by simp [m'], h⟩
          · exact Or.inr ⟨by simp [m'], hc''⟩
        · rintro (⟨s', m', h⟩ | ⟨m', hc''⟩)
          · rcases (memA s').mp m' with m' | rfl
            · exact Or.inl ⟨s', m', h⟩
            · exact absurd h nh
          · rcases (memA "atom").mp m' with m' | e
            · exact Or.inr ⟨m', hc''⟩
            · rcases hc' with h | h
              · exact absurd e.symm h
              · rw [h] at hc''; cases hc''
      have misAdd : (¬∃ L ∈ lines, ∃ x, LineTag den L s x) → ∀ d, d ∈ Term.atom s :: mis ↔
          ∃ s', .atom s' ∈ pre ++ [Term.atom s] ∧ d = .atom s' ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s' x := by
        intro nh d
        rw [List.mem_cons, mD]
        constructor
        · rintro (rfl | ⟨s', m', e, h⟩)
          · exact ⟨s, by simp, rfl, nh⟩
          · exact ⟨s', by simp [m'], e, h⟩
        · rintro ⟨s', m', rfl, h⟩
          rcases (memA s').mp m' with m' | rfl
          · exact Or.inr ⟨s', m', rfl, h⟩
          · exact Or.inl rfl
      have misKeep : (∃ L ∈ lines, ∃ x, LineTag den L s x) → ∀ d, d ∈ mis ↔
          ∃ s', .atom s' ∈ pre ++ [Term.atom s] ∧ d = .atom s' ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s' x := by
        intro hh d
        rw [mD]
        constructor
        · rintro ⟨s', m', e, h⟩
          exact ⟨s', by simp [m'], e, h⟩
        · rintro ⟨s', m', rfl, h⟩
          rcases (memA s').mp m' with m' | rfl
          · exact ⟨s', m', rfl, h⟩
          · exact absurd hh h
      by_cases sa : s = "atom"
      · subst sa
        cases b
        · refine ⟨_, ⟨Bool.true, .atom "atom" :: val, mis, u, rfl, hu', ⟨fun _ => fTrue (heldI.mp rfl), fun _ => rfl⟩,
            misKeep (heldI.mp rfl)⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list]
        · have nh : ¬∃ L ∈ lines, ∃ x, LineTag den L "atom" x := fun h => by have := heldI.mpr h; cases this
          cases c
          · refine ⟨_, ⟨f, val, .atom "atom" :: mis, T, rfl, hT', fSame nh (Or.inr rfl), misAdd nh⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
          · refine ⟨_, ⟨Bool.true, val, .atom "atom" :: mis, T, rfl, hT',
              ⟨fun _ => Or.inr ⟨by simp, rfl⟩, fun _ => rfl⟩, misAdd nh⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
      · have ne : Term.compare (Term.fuel (.atom s) (.atom "atom")) (.atom s) (.atom "atom") ≠ .eq := by
          rw [atoms_cmp]; exact fun e => sa (Std.compare_eq_iff_eq.mp e)
        cases b
        · refine ⟨_, ⟨Bool.true, .atom s :: val, mis, u, rfl, hu', ⟨fun _ => fTrue (heldI.mp rfl), fun _ => rfl⟩,
            misKeep (heldI.mp rfl)⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list, ne]
        · have nh : ¬∃ L ∈ lines, ∃ x, LineTag den L s x := fun h => by have := heldI.mpr h; cases this
          refine ⟨_, ⟨f, val, .atom s :: mis, T, rfl, hT', fSame nh (Or.inl sa), misAdd nh⟩, ?_⟩
          simp [boolAtom, Term.list, ne])
    (.tuple #[.atom "false", .nil, .nil, acc]) ⟨Bool.false, [], [], acc, rfl, by simpa using ha, by simp, by simp⟩
  refine ⟨f, val, mis, T, ?_, by simpa using hT, ?_, fun d => ?_⟩
  · simpa [Elixir.Module.Types.Descr.«map_update_get_domains/5», boolAtom, Term.list] using run
  · rw [fD]; simp
  · rw [mD]; simp

omit subB cv in
/-- `map_update_static_dnf/6` for a constant, asking for the old values: the errors are `badkey` errors and the
missing domains, which are those no line holds, and except when forcing, it finds a domain some line holds, a named
atom key some map holds a value at when updating atoms outside a set, or a named key every map holds a value at. -/
theorem dg_dnf_flag {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {cl : Nat}
    (hc : fcost lines ≤ cl) (hlc : lines.length ≤ cl) (rk : List String)
    (neg : Term) (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (R : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hRk : R = [] ∨ rk = []) (hM : cl + Ds.length + rk.length + R.length ≤ M)
    (hk : ∀ (bd : Bool) a, ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F cl) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
      (.atom "true") (boolAtom st) = .ok r) :
    ∃ (T Y : Term) (extra mis : List Term) (f : Bool), r = .tuple #[T, Y, Term.list (extra ++ mis.map bdErr), boolAtom f] ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧
      (∀ d, d ∈ mis ↔ ∃ s ∈ Ds, d = .atom s ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s x) ∧
      (md ≠ "force" → (f = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        ("atom" ∈ Ds ∧ ∃ a ∈ rk ++ R, ∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∨
        ∃ a ∈ rk ++ R, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none))) ∧
      (md = "force" → (f = Bool.true ↔ Ds ≠ [] ∨ rk ≠ [] ∨ R ≠ [])) := by
  classical
  have m₀ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have m₁ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) (Term.list (rk.map Term.atom)) =
      .ok (Term.list (R.map Term.atom)) := by
    rcases hRk with rfl | rfl
    · have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
          ([] : List Term) L = [] := fun L => by induction L <;> simp_all
      simp [Erlang.erlang.«--/2», e0, Term.properList?, Term.list]
    · simp [Erlang.erlang.«--/2», Term.properList?, Term.list]
  have m₂ : Erlang.erlang.«++/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simpa using append_list (R.map Term.atom) []
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  obtain ⟨c, hc', sc⟩ := dg_any_named_sem ob mz obT mono inB sub ops resp (n := n) (by omega) lines hl (by omega) (rk ++ R)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc'
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, fD₁, mD₁⟩ := dg_upd_found ob obT mono inB sub ops (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ c hcb Ds (lvl_le mono (Nat.zero_le cl) (inB ob.none)) hlc (by omega)
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list (mis₁.map bdErr)) := by
    refine map_list _ _ _ _ bdErr _ fun x mx => ?_
    obtain ⟨s, ms, rfl, -⟩ := (mD₁ x).mp mx
    obtain ⟨y, hy⟩ := domain_descr_ok (hDs s ms)
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-1-/1».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-1-/1», hy, bdErr, domDescr]
  have r₁'' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  -- The found flag of the named keys, from the domains.
  have fSem : ∀ f₀ f₂ f₃ : Bool, (f₀ = Bool.true ↔ f₁ = Bool.true) →
      (f₂ = Bool.true ↔ f₀ = Bool.true ∨ (md = "force" ∧ rk ≠ []) ∨
        ∃ a ∈ rk, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) →
      (f₃ = Bool.true ↔ f₂ = Bool.true ∨ (md = "force" ∧ R ≠ []) ∨
        ∃ a ∈ R, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) →
      md ≠ "force" → (f₃ = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        ("atom" ∈ Ds ∧ ∃ a ∈ rk ++ R, ∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∨
        ∃ a ∈ rk ++ R, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
    intro f₀ f₂ f₃ e₀ e₂ e₃ nf
    rw [e₃, e₂, e₀, fD₁, sc]
    simp only [nf, false_and, false_or, List.mem_append]
    constructor
    · rintro (((h | ⟨ha, a, ma, hh⟩) | ⟨a, ma, hh⟩) | ⟨a, ma, hh⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨ha, a, ma, hh⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inl ma, hh⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inr ma, hh⟩)
    · rintro (h | ⟨ha, a, ma, hh⟩ | ⟨a, ma | ma, hh⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr ⟨ha, a, ma, hh⟩))
      · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
      · exact Or.inr ⟨a, ma, hh⟩
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h
  simp only [splitT] at h
  have hmd₀ := hmd
  obtain ⟨md', hmd'⟩ : ∃ m, m = md := ⟨md, rfl⟩
  rcases hmd with rfl | rfl | rfl <;>
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂, m₃, mv,
      r₁'', r₂', rE', Lynx.Except.andAlso] at h
  all_goals
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨v44, h44, h⟩ := bind_ok h
    obtain ⟨v51, h51, h⟩ := bind_ok h
    -- The found flag the named keys start with.
    obtain ⟨f₀, rfl, ef₀⟩ : ∃ f₀ : Bool, v51 = boolAtom f₀ ∧ (md' ≠ "force" → (f₀ = Bool.true ↔ f₁ = Bool.true)) := by
      subst hmd'
      cases f₁ <;> simp [Lynx.Except.orElse, boolAtom] at hx <;> subst hx <;>
        (split at h51 <;> simp [Lynx.Except.orElse] at h51 <;> subst h51 <;>
          first
          | exact ⟨Bool.true, rfl, by simp⟩
          | exact ⟨Bool.false, rfl, by simp⟩
          | (split at h51 <;> simp at h51 <;> subst h51 <;>
              first | exact ⟨Bool.true, rfl, by simp⟩ | exact ⟨Bool.false, rfl, by simp⟩))
    have ff₀ : md' = "force" → (f₀ = Bool.true ↔ Ds ≠ [] ∨ f₁ = Bool.true) := by
      intro hf
      subst hmd'
      first
      | (simp at hf; done)
      | (clear h hk hcb hc' r₁'' r₂' rE'
         cases f₁ <;> simp [Lynx.Except.orElse, boolAtom] at hx <;> subst hx <;>
           rcases Ds with _ | ⟨d, Ds⟩ <;> simp [Term.list, Lynx.Except.orElse] at h44 <;> subst h44 <;>
           cases f₀ <;> simp [boolAtom, Lynx.Except.orElse] at h51 ⊢)
    obtain ⟨X, hX, h⟩ := bind_ok h
    have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
      clear h
      simp only [bind, Except.bind, Except.tryWith] at hX
      repeat' split at hX
      all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
      all_goals done
    obtain ⟨B96, -, h⟩ := bind_ok h
    obtain ⟨r97, h97, h⟩ := bind_ok h
    obtain ⟨T', B', extra, f₂, e97, hT', hx₁, hf₂⟩ := dg_named_flag obT mono sub ops (n := n + 2) (by omega) lines
      fld hmd₀ Bool.true st (.atom "true") (fun a => hk Bool.true a) rk T₁ B96 (mis₁.map bdErr) f₀ _ hT₁ (by omega)
      (by omega)
    have e₁ := h97.symm.trans e97
    cases e₁
    obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
      rcases hb with hb | hb
      · exact ⟨Bool.false, hb⟩
      · exact ⟨Bool.true, hb⟩
    rw [ebd] at h
    obtain ⟨r5, h5, h⟩ := bind_ok h
    obtain ⟨T'', B'', extra', f₃, e5, -, hx₂, hf₃⟩ := dg_named_flag obT mono sub ops (n := n + 2) (by omega) lines
      fld hmd₀ Bool.false st (boolAtom bd) (fun a => hk bd a) R T' B' (extra ++ mis₁.map bdErr) f₂ _ hT' (by omega)
      (by omega)
    have e₂ := h5.symm.trans e5
    cases e₂
    obtain ⟨u, -, h⟩ := bind_ok h
    have fin : md' ≠ "force" → (f₃ = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        ("atom" ∈ Ds ∧ ∃ a ∈ rk ++ R, ∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∨
        ∃ a ∈ rk ++ R, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
      subst hmd'
      exact fun nf => fSem f₀ f₂ f₃ (ef₀ nf) hf₂ hf₃ nf
    have bk : ∀ e ∈ extra' ++ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a] := fun e me => by
      rcases List.mem_append.mp me with me | me
      · exact hx₂ e me
      · exact hx₁ e me
    have fin2 : md' = "force" → (f₃ = Bool.true ↔ Ds ≠ [] ∨ rk ≠ [] ∨ R ≠ []) := by
      intro hf
      have f₁D : f₁ = Bool.true → Ds ≠ [] := fun h1 => by
        rcases fD₁.mp h1 with ⟨s, ms, -⟩ | ⟨ms, -⟩ <;> exact List.ne_nil_of_mem ms
      rw [hf₃, hf₂, ff₀ hf]
      subst hmd'
      first
      | (simp at hf; done)
      | (constructor
         · rintro (((h0 | h1) | ⟨-, h2⟩ | ⟨a, ma, -⟩) | ⟨-, h3⟩ | ⟨a, ma, -⟩)
           · exact Or.inl h0
           · exact Or.inl (f₁D h1)
           · exact Or.inr (Or.inl h2)
           · exact Or.inr (Or.inl (List.ne_nil_of_mem ma))
           · exact Or.inr (Or.inr h3)
           · exact Or.inr (Or.inr (List.ne_nil_of_mem ma))
         · rintro (h0 | h2 | h3)
           · exact Or.inl (Or.inl (Or.inl h0))
           · exact Or.inl (Or.inr (Or.inl ⟨rfl, h2⟩))
           · exact Or.inr (Or.inl ⟨rfl, h3⟩))
    subst hmd'
    split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, extra' ++ extra, mis₁, f₃, by rw [List.append_assoc], bk, mD₁, fin, fin2⟩)

/-- `dg_dnf_flag` deleting a key on the lines of a map field: the missing domains other than atoms are the kinds no
map holds, and with no named atoms, except when forcing, it finds a key exactly when some map holds a value at a key of
the split. -/
theorem dg_dnf_flag_sem {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md)
    {b : Term} (fb : MField B b) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String}
    {neg : Term} (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {cl : Nat} (hc : fcost lines ≤ cl) (hlc : lines.length ≤ cl)
    (hM : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      2 * cl + Ds.length + rk.length + R.length ≤ M) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
      (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md])
      (.atom "true") (.atom "true") = .ok r) :
    ∃ (T Y : Term) (extra mis : List Term) (f : Bool), r = .tuple #[T, Y, Term.list (extra ++ mis.map bdErr), boolAtom f] ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ s ∈ Ds, s ≠ "atom" → (.atom s ∈ mis ↔ ¬∃ w, denMF B den b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rk = [] → (f = Bool.true ↔ ∃ x w, denMF B den b w = Bool.true ∧
        ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x)) := by
  have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  obtain ⟨R, rR, hR, swR⟩ := neg_keys_splitU (den := den) ob fb ok
  have hMR := hM R rR
  obtain ⟨R', rfl⟩ := atoms_of fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩
  have hRk : R' = [] ∨ rk = [] := by
    cases R' with
    | nil => exact Or.inl rfl
    | cons r rs =>
      obtain ⟨s, -, N, eN, -⟩ := hR _ List.mem_cons_self
      exact Or.inr (nr N eN)
  simp only [List.length_map] at hMR
  obtain ⟨T, Y, extra, mis, f, rfl, hx, hmis, hf, -⟩ := dg_dnf_flag ob mz obT mono inB sub ops resp hn _ hmd Bool.true b
    lines hl hc hlc rk neg Ds hDs R' (rR (n + 5)) hRk (by omega) (fun bd a => by
      obtain ⟨ba, Fo, rb, hF, sF⟩ := dg_hk_del ob mz obT mono inB subB sub ops cv resp (n := n + 2) (by omega) hmd lines hl
        (by omega) bd a
      exact ⟨ba, Fo, rb, dg_fv_le mono hc hF, sF⟩) r h
  have heldE : ∀ s ∈ Ds, s ≠ "atom" → ((∃ L ∈ lines, ∃ x, LineTag den L s x) ↔
      ∃ w, denMF B den b w = Bool.true ∧ HasKind w s) := fun s ms sa => by
    rw [← dg_kind_held_ne ob hl (hDs s ms) sa]
    exact ⟨fun h => let ⟨u, hu, hk⟩ := h.2 sa; ⟨u, (sl u).mpr hu, hk⟩,
      fun ⟨u, hu, hk⟩ => ⟨fun e => absurd e sa, fun _ => ⟨u, (sl u).mp hu, hk⟩⟩⟩
  refine ⟨T, Y, extra, mis, f, rfl, hx, fun d md' => ?_, fun s ms sa => ?_, fun nf rk0 => ?_⟩
  · obtain ⟨s, ms, e, -⟩ := (hmis d).mp md'; exact ⟨s, ms, e⟩
  · rw [hmis, ← heldE s ms sa]
    constructor
    · rintro ⟨s', ms', e, h⟩; cases e; exact h
    · intro h; exact ⟨s, ms, rfl, h⟩
  · subst rk0
    rw [hf nf]
    have atomR : ∀ a ∈ R', "atom" ∈ Ds := fun a ma => by
      obtain ⟨s, -, N, eN, -⟩ := hR _ (List.mem_map_of_mem ma)
      obtain ⟨s', ms', e⟩ := List.mem_map.mp (ok.hatom.mpr ⟨N, eN⟩)
      cases e; exact ms'
    have pe := fun x => pieces_semO ob lines hl sl ok hR swR x
    simp only [List.map_nil, List.nil_append, List.not_mem_nil, false_and, exists_false, false_or] at pe ⊢
    constructor
    · rintro (⟨s, ms, L, mL, x, hx'⟩ | ⟨-, a, ma, L, mL, x, hx'⟩ | ⟨a, ma, ⟨L, mL, x, hx'⟩, -⟩)
      · exact ⟨x, (pe x).mp (Or.inr ⟨s, List.mem_map_of_mem ms, L, mL, hx'⟩)⟩
      · exact ⟨x, (pe x).mp (Or.inl ⟨a, List.mem_map_of_mem ma, L, mL, hx'⟩)⟩
      · exact ⟨x, (pe x).mp (Or.inl ⟨a, List.mem_map_of_mem ma, L, mL, hx'⟩)⟩
    · rintro ⟨x, hw⟩
      rcases (pe x).mpr hw with ⟨a, ma, L, mL, hx'⟩ | ⟨s, ms, L, mL, hx'⟩
      · obtain ⟨a', ma', e⟩ := List.mem_map.mp ma
        injection e with e; subst e
        exact Or.inr (Or.inl ⟨atomR a' ma', a', ma', L, mL, x, hx'⟩)
      · obtain ⟨s', ms', e⟩ := List.mem_map.mp ms
        injection e with e; subst e
        exact Or.inl ⟨s', ms', L, mL, x, hx'⟩

/-- `map_update_static/5` deleting a key at a split of static keys, asking for the old values: `:badmap`, or the errors
and found flag `dg_dnf_flag_sem` gives. -/
theorem dg_flag_static (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md)
    {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R.length ≤ M) (res : Term)
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
      (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") (.atom "true") =
      .ok res) :
    res = .atom "badmap" ∨ ∃ (T Y : Term) (extra mis : List Term) (f : Bool),
      res = .tuple #[T, Y, Term.list (extra ++ mis.map bdErr), boolAtom f] ∧ (∃ w, denMF B den b w = Bool.true) ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ s ∈ Ds, s ≠ "atom" → (.atom s ∈ mis ↔ ¬∃ w, denMF B den b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rk = [] → (f = Bool.true ↔ ∃ x w, denMF B den b w = Bool.true ∧
        ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x)) := by
  have szle : sizeOf b ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) := by
    have := Nat.mul_le_mul_left (sizeOf b) (Nat.le_add_left 1 (sizeOf b + 2 ^ sizeOf b))
    simpa using this
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, ri⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have ri : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := ri (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := ri.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inBd : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
          (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]]) (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true")
            (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      have cost : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤
          sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) *
            (sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) +
              2 ^ sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) + 1) + 2 := by
        rw [fcost_cons, lineCost_eq]; simp [fcost]
      obtain ⟨T, Y, extra, mis, f, e, hx, hm, hmk, hf⟩ := dg_dnf_flag_sem ob mz obT mono inB subB sub ops cv resp hn hmd fb
        _ hl inBd ok nr cost (by simp) hM res run
      exact Or.inr ⟨T, Y, extra, mis, f, e, ⟨w₀, (sem w₀).mpr h₀⟩, hx, hm, hmk, hf⟩
    · left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom] at run
      exact run.symm
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
      (m := n + 6) (by omega) wb
    have inBd : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
    | cons L rest =>
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
          (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true")
            (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      rw [unf] at run
      obtain ⟨cost, clen⟩ := dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6)
        (by omega) wb rl
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      obtain ⟨T, Y, extra, mis, f, e, hx, hm, hmk, hf⟩ := dg_dnf_flag_sem ob mz obT mono inB subB sub ops cv resp hn hmd fb
        _ hl inBd ok nr (cl := sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (by omega) (by omega) hM res run
      exact Or.inr ⟨T, Y, extra, mis, f, e, ⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hx, hm, hmk, hf⟩

end

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
include pl sp sp' up tr mapC mono inF sub ops lift obT

/-- `map_update/5` deleting a key at a static key type split into `rs`, `neg` and `ds`, asking for the old values, on a
static map type of a group: when it succeeds, `:badmap`, or the errors and found flag of the deletion: an error exactly
when nothing is found, `badkey` errors and the missing domains, the kinds no map holds, and without named atoms, except
when forcing, something is found exactly when some map holds a value at a key of the split. -/
theorem g_flagDG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key : Term} {rs : List Term} {neg : Term} {ds : List Term}
    (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = []) {md : String} (hmd : Mode md)
    (hM : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + delCostDG rs ds R b ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) {r : Term}
    (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.atom "delete") (.atom md) (.atom "true") =
      .ok r) :
    r = .atom "badmap" ∨ ∃ (er : Term) (extra mis : List Term) (f : Bool) (b : Term), MOnlyT Nd Tp X ∧
      mapLookup X (.atom "map") = some b ∧ er = Term.list (extra ++ mis.map bdErr) ∧
      ((f = Bool.false ∧ r = .tuple #[.atom "error", er]) ∨ (f = Bool.true ∧ ∃ T Y, r = .tuple #[T, Y, er])) ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, d ∈ ds) ∧
      (∀ s, Term.atom s ∈ ds → s ≠ "atom" →
        (.atom s ∈ mis ↔ ¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rs = [] → (f = Bool.true ↔ ∃ x w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧
        ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  obtain ⟨ob, -, -, -, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have ops' : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  obtain ⟨rk, rfl⟩ := atoms_of ok.hrs
  obtain ⟨ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk = [] := fun N' e => by have := nr N' e; cases rk <;> simp_all
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D (k + 8)) (.map X) key (.atom "delete") (.atom md)
      (.atom "true") = Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 8)) (.map X)
        (splitT (rk.map Term.atom) neg (ds'.map Term.atom))
        (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases hmd with rfl | rfl | rfl <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk]
  rw [upd] at run
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», sD] at run
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    left
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
    exact run.symm
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 8) (by omega)
    have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
        TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    have only : MOnlyT Nd Tp X ↔ (∀ w, ¬TDen Nd Tp (.map (rmM X)) w) ∧
        ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
      constructor
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => ((sR v).mp hv).2 (h₁ v ((sR v).mp hv).1), ?_⟩
        have hn := h₁ w hw
        obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hw
        exact ⟨w', hw⟩
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => Classical.byContradiction fun ne => h₁ v ((sR v).mpr ⟨hv, ne⟩), ?_⟩
        obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
        refine ⟨gwMp fs, ?_⟩
        have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
        exact hw
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 8)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 8)) (.map X)
          (splitT (rk.map Term.atom) neg (ds'.map Term.atom))
          (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true")
          (.atom "true") with
      | error e => simp [key, mo, hs, Lynx.Except.andAlso] at run
      | ok res =>
        rcases dg_flag_static ob' mz obT' mono inB subB sub ops' cv resp esem jops jsem (n := k + 2) (by omega) hmd
          ok nr' hb fb (fun R hR => by have := hM b R hb hR; simp only [delCostDG, List.length_map] at this; omega) res hs
          with rfl | ⟨T, Y, extra, mis, f, rfl, ⟨w₀, hw₀⟩, hx, hm', hmk, hf⟩
        · left
          simp [key, mo, hs, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
          exact run.symm
        · right
          refine ⟨_, extra, mis, f, b, only.mpr ⟨restE, w₀, hw₀⟩, rfl, rfl, ?_, hx, fun d md' => ?_,
            fun s ms sa => hmk s (by simpa using ms) sa, fun nf h0 => hf nf (List.map_eq_nil_iff.mp h0)⟩
          · cases f
            · left; refine ⟨rfl, ?_⟩
              simp [key, mo, hs, Lynx.Except.andAlso, boolAtom, Lynx.Term.isMember] at run; exact run.symm
            · right; refine ⟨rfl, T, Y, ?_⟩
              simp [key, mo, hs, Lynx.Except.andAlso, boolAtom, Lynx.Term.isMember] at run; exact run.symm
          · obtain ⟨s, ms, rfl⟩ := hm' d md'
            exact List.mem_map_of_mem ms
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm

end

end Elixir.STTDescrProofsTest.Nest
