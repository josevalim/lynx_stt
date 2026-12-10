module

public import Erlang.program
public import RecGroupUpdOldK

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Whether `map_update/5` finds the keys it updates at any static key type of a static map type of a recursive
group, and the domains it reports missing (the phase-1 `upd_found`, `named_flag`, `any_named_sem`, `dnf_flag`,
`dnf_flag_sem`, `flag_static`, `flag_update` over leveled classes). -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- Keys of kinds other than atoms hold what the tags of the lines allow at their kind. -/
theorem dom_valUG (ob : OptBase E V den K) {lines : List Term}
    (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w) (k : Fin 11) (x : V) :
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
theorem kind_held_neUG (ob : OptBase E V den K) {lines : List Term}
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
      obtain ⟨L, mL, hL⟩ := (dom_valUG ob hl k' x).mpr ⟨u, k', i, hu, rfl, e⟩
      exact ⟨L, mL, x, hL⟩
  · rintro ⟨L, mL, y, hy⟩
    obtain ⟨u, k', j, hu, ek, e⟩ := (dom_valUG ob hl k y).mp ⟨L, mL, hy⟩
    exact ⟨fun h => absurd h da, fun _ => ⟨u, hu, k', j, ek, by rw [e]; simp⟩⟩

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

/-- `map_update_get_domains/5` finds a domain some line holds, or the atom domain when the callback finds a named atom
key, and reports the domains no line holds missing. -/
theorem upd_foundUG {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (cb : Term) (c : Bool) (hc : (D (n + 3)).pure cb #[] = .ok (boolAtom c))
    (Ds : List String) {acc : Term} {j : Nat} (ha : F j acc) (hj : lines.length ≤ j) (hM : j + Ds.length ≤ M) :
    ∃ (f : Bool) (val mis : List Term) (T : Term),
      Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 4)) (Term.list lines) (Term.list (Ds.map Term.atom))
        acc (.atom "true") cb = .ok (.tuple #[boolAtom f, Term.list val, Term.list mis, T]) ∧
      (f = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨ ("atom" ∈ Ds ∧ c = Bool.true)) ∧
      ∀ d, d ∈ mis ↔ ∃ s ∈ Ds, d = .atom s ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s x := by
  obtain ⟨r, ⟨f, val, mis, T, rfl, lT, fD, mD⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr"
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
      obtain ⟨g, rg, hg, sg⟩ := get_domain1L obT mono sub fT fN ops inB (n := n + 3) (by omega) lines hl (by omega) s
      obtain ⟨b, rb, sb⟩ := (lbF obT sub fT fN lines.length).empty1 (m := n + 3) (by omega) hg
      obtain ⟨u, hu, ru, su⟩ := (ops [] (j + pre.length) (by omega)).opt_union hT (lvl_le mono (by omega) hg)
        (m := n + 3) (by omega)
      have lu : F (j + (pre ++ [Term.atom s]).length) u := by simpa [Nat.add_assoc] using hu
      have lT : F (j + (pre ++ [Term.atom s]).length) T := by simpa [Nat.add_assoc] using mono hT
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
      -- The facts on the extended prefix.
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
        · refine ⟨_, ⟨Bool.true, .atom "atom" :: val, mis, u, rfl, lu, ⟨fun _ => fTrue (heldI.mp rfl), fun _ => rfl⟩,
            misKeep (heldI.mp rfl)⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list]
        · have nh : ¬∃ L ∈ lines, ∃ x, LineTag den L "atom" x := fun h => by have := heldI.mpr h; cases this
          cases c
          · refine ⟨_, ⟨f, val, .atom "atom" :: mis, T, rfl, lT, fSame nh (Or.inr rfl), misAdd nh⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
          · refine ⟨_, ⟨Bool.true, val, .atom "atom" :: mis, T, rfl, lT,
              ⟨fun _ => Or.inr ⟨by simp, rfl⟩, fun _ => rfl⟩, misAdd nh⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
      · have ne : Term.compare (Term.fuel (.atom s) (.atom "atom")) (.atom s) (.atom "atom") ≠ .eq := by
          rw [atoms_cmp]; exact fun e => sa (Std.compare_eq_iff_eq.mp e)
        cases b
        · refine ⟨_, ⟨Bool.true, .atom s :: val, mis, u, rfl, lu, ⟨fun _ => fTrue (heldI.mp rfl), fun _ => rfl⟩,
            misKeep (heldI.mp rfl)⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list, ne]
        · have nh : ¬∃ L ∈ lines, ∃ x, LineTag den L s x := fun h => by have := heldI.mpr h; cases this
          refine ⟨_, ⟨f, val, .atom s :: mis, T, rfl, lT, fSame nh (Or.inl sa), misAdd nh⟩, ?_⟩
          simp [boolAtom, Term.list, ne])
    (.tuple #[.atom "false", .nil, .nil, acc]) ⟨Bool.false, [], [], acc, rfl, by simpa using ha, by simp, by simp⟩
  refine ⟨f, val, mis, T, ?_, ?_, fun d => ?_⟩
  · simpa [Elixir.Module.Types.Descr.«map_update_get_domains/5», boolAtom, Term.list] using run
  · rw [fD]; simp
  · rw [mD]; simp

omit inB in
/-- `map_update_named_keys/8` for a constant, asking for the old values on a static type: the errors it adds are
`badkey` errors, and it finds a key when forcing, or when some map holds a value there and no map lacks it. -/
theorem named_flagUG {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (fld : Term) {md : String}
    (hmd : Mode md) (req st : Bool) (bd : Term)
    (hk : ∀ a, ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) bd (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) :
    ∀ (ks : List String) (T B : Term) (Er : List Term) (f : Bool) (j : Nat), F j T → fcost lines ≤ j →
      j + ks.length ≤ M →
      ∃ (T' B' : Term) (extra : List Term) (f' : Bool),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T, B, Term.list Er, boolAtom f])
          (Term.list lines) (Term.list (ks.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
          (boolAtom req) (boolAtom st) (.atom "true") bd =
          .ok (.tuple #[T', B', Term.list (extra ++ Er), boolAtom f']) ∧ F (j + ks.length) T' ∧
        (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧
        (f' = Bool.true ↔ f = Bool.true ∨ (md = "force" ∧ ks ≠ []) ∨
          ∃ a ∈ ks, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
  have loop : ∀ (ks : List String) (T B : Term) (Er : List Term) (f : Bool) (j : Nat), F j T → fcost lines ≤ j →
      j + ks.length ≤ M →
      ∃ (T' B' : Term) (extra : List Term) (f' : Bool),
        Erlang.lists.«foldl_1/3» (D (n + 4))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, .tuple #[.tuple #[.atom "constant", fld], .atom md], boolAtom req, boolAtom st, bd,
              .atom "true", boolAtom (decide (md = "force"))])
          (.tuple #[T, B, Term.list Er, boolAtom f]) (Term.list (ks.map Term.atom)) =
          .ok (.tuple #[T', B', Term.list (extra ++ Er), boolAtom f']) ∧ F (j + ks.length) T' ∧
        (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧
        (f' = Bool.true ↔ f = Bool.true ∨ (md = "force" ∧ ks ≠ []) ∨
          ∃ a ∈ ks, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
    intro ks
    induction ks with
    | nil =>
      intro T B Er f j hT _ _
      exact ⟨T, B, [], f, by simp [Erlang.lists.«foldl_1/3», Term.list], by simpa using hT, by simp, by simp⟩
    | cons a rest ih =>
      intro T B Er f j hT hjl hjM
      have hlen : j + (a :: rest).length = j + 1 + rest.length := by simp; omega
      obtain ⟨ba, Fo, rb, hF, sF⟩ := hk a
      obtain ⟨t, o, rfl, ht⟩ := hF
      obtain ⟨e, re, se⟩ := (lbF obT sub fT fN (fcost lines)).empty1 (m := n + 3) (by omega) ht
      obtain ⟨u, hu, ru, su⟩ := (ops [] j (by simp at hjM; omega)).opt_union (lvl_le mono hjl ht) hT (m := n + 3) (by omega)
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
              .atom "true", boolAtom (decide (md = "force"))]) #[.atom a, .tuple #[T, B, Term.list Er, boolAtom f]] =
          .ok (.tuple #[T₁, ba.foldr Term.cons B, Term.list (e₁ ++ Er), boolAtom f₁]) := by
        have rb' : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
            (.tuple #[.tuple #[.atom "constant", fld], .atom md]) bd (.atom "true") =
            .ok (.tuple #[Term.list ba, .tuple #[t, boolAtom o]]) := rb
        simp only [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»]
        rw [rb']
        rcases hmd with rfl | rfl | rfl <;> cases e <;> cases o <;> cases req <;> cases f <;> cases st <;>
          simp [T₁, e₁, f₁, re, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2», ru, boolAtom,
            Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«not/1», append_any, Term.list]
      obtain ⟨T', B', extra, f', r₁, hT', hx, hf⟩ := ih T₁ (ba.foldr Term.cons B) (e₁ ++ Er) f₁ (j + 1) hT₁ (by omega)
        (by simp at hjM; omega)
      refine ⟨T', B', extra ++ e₁, f', ?_, by rw [hlen]; exact hT', fun x mx => ?_, ?_⟩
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
  intro ks T B Er f j hT hjl hjM
  obtain ⟨T', B', extra, f', r₁, hT', hx, hf⟩ := loop ks T B Er f j hT hjl hjM
  refine ⟨T', B', extra, f', ?_, hT', hx, hf⟩
  rcases hmd with rfl | rfl | rfl
  all_goals
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse, boolAtom]
    rcases ks with _ | ⟨k, t⟩
    · simp [Term.list, Erlang.lists.«foldl_1/3»] at r₁ ⊢
      simpa [boolAtom] using r₁
    · simp only [Term.list, List.map] at r₁ ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at r₁; simpa [boolAtom] using r₁

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB cv

omit cv in
/-- `map_update_any_named_key?/2` finds a named key some map holds a value at. -/
theorem any_named_semUG {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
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
    obtain ⟨F, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB (fun i hi => (ops [] i hi).toU)
      (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a lines hl hc
    obtain ⟨ty, o, rfl, hty⟩ := hF
    obtain ⟨b, rb, sb⟩ := (lbF obT sub fT fN (fcost lines)).empty1 (m := n + 3) (by omega) hty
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

omit cv in
/-- `map_update_static_dnf/6` for a constant, asking for the old values: the errors are `badkey` errors and the
missing domains, which are those no line holds, and except when forcing, it finds a domain some line holds, a named
atom key some map holds a value at when updating atoms outside a set, or a named key every map holds a value at. -/
theorem dnf_flagUG {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (rk : List String)
    (neg : Term) (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (R : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hRk : R = [] ∨ rk = []) (hM : fcost lines + Ds.length + rk.length + R.length ≤ M)
    (hk : ∀ (bd : Bool) a, ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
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
  have hlen : lines.length ≤ fcost lines := len_le_fcost fun L mL => (hl L mL).1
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
  obtain ⟨c, hc, sc⟩ := any_named_semUG ob mz obT mono sub fT fN ops inB (n := n) (by omega) lines hl (by omega) (rk ++ R)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, fD₁, mD₁⟩ := upd_foundUG obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ c hcb Ds (fN (fcost lines)) hlen (by omega)
  obtain ⟨f₁', val₁', mis₁', T₁', r₁', hT₁, -, -, -⟩ := upd_domainsUG obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) hlen (by omega)
  have eT : T₁' = T₁ := by
    have := r₁.symm.trans r₁'
    simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at this
    exact this.2.2.2.1.symm
  rw [eT] at hT₁
  clear r₁' eT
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
      | (clear h hk hcb hc r₁'' r₂' rE'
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
    obtain ⟨T', B', extra, f₂, e97, hT', hx₁, hf₂⟩ := named_flagUG obT mono sub fT fN ops (n := n + 2) (by omega) lines fld hmd₀ Bool.true st
      (.atom "true") (fun a => hk Bool.true a) rk T₁ B96 (mis₁.map bdErr) f₀ _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
    have e₁ := h97.symm.trans e97
    cases e₁
    obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
      rcases hb with hb | hb
      · exact ⟨Bool.false, hb⟩
      · exact ⟨Bool.true, hb⟩
    rw [ebd] at h
    obtain ⟨r5, h5, h⟩ := bind_ok h
    obtain ⟨T'', B'', extra', f₃, e5, -, hx₂, hf₃⟩ := named_flagUG obT mono sub fT fN ops (n := n + 2) (by omega) lines fld hmd₀ Bool.false st
      (boolAtom bd) (fun a => hk bd a) R T' B' (extra ++ mis₁.map bdErr) f₂ _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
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

omit cv in
/-- `dnf_flag` on the lines of a map field: the missing domains other than atoms are the kinds no map holds, and with
no named atoms, except when forcing, it finds a key exactly when some map holds a value at a key of the split. -/
theorem dnf_flag_semUG {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md)
    (hkL : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → 2 * fcost lines ≤ M →
      ∀ (bd : Bool) a,
      ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
        (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    {b : Term} (fb : MField B b) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String}
    {neg : Term} (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → 2 * fcost lines + Ds.length + rk.length + R.length ≤ M) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
      (.atom "true") (.atom "true") = .ok r) :
    ∃ (T Y : Term) (extra mis : List Term) (f : Bool), r = .tuple #[T, Y, Term.list (extra ++ mis.map bdErr), boolAtom f] ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ s ∈ Ds, s ≠ "atom" → (.atom s ∈ mis ↔ ¬∃ w, denMF B den b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rk = [] → (f = Bool.true ↔ ∃ x w, denMF B den b w = Bool.true ∧
        ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x)) := by
  have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  obtain ⟨R, rR, hR, swR⟩ := neg_keys_splitU ob fb ok
  have hMR := hM R rR
  obtain ⟨R', rfl⟩ := atoms_of fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩
  have hRk : R' = [] ∨ rk = [] := by
    cases R' with
    | nil => exact Or.inl rfl
    | cons r rs =>
      obtain ⟨s, -, N, eN, -⟩ := hR _ List.mem_cons_self
      exact Or.inr (nr N eN)
  obtain ⟨T, Y, extra, mis, f, rfl, hx, hmis, hf, -⟩ := dnf_flagUG ob mz obT mono sub fT fN ops inB hn fld hmd Bool.true b lines hl rk neg Ds hDs R' (rR (n + 5)) hRk
    (by simp at hMR; omega) (hkL lines hl (by simp at hMR; omega)) r h
  have heldE : ∀ s ∈ Ds, s ≠ "atom" → ((∃ L ∈ lines, ∃ x, LineTag den L s x) ↔
      ∃ w, denMF B den b w = Bool.true ∧ HasKind w s) := fun s ms sa => by
    rw [← kind_held_neUG ob hl (hDs s ms) sa]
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

omit cv in
/-- `map_update_static/5` for a constant at a split of static keys, asking for the old values: `:badmap`, or the
errors and found flag `dnf_flag_sem` gives. -/
theorem flag_staticUG (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md)
    (hkL : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → 2 * fcost lines ≤ M →
      ∀ (bd : Bool) a,
      ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
        (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → 2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R.length ≤ M)
    (res : Term)
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") = .ok res) :
    res = .atom "badmap" ∨ ∃ (T Y : Term) (extra mis : List Term) (f : Bool),
      res = .tuple #[T, Y, Term.list (extra ++ mis.map bdErr), boolAtom f] ∧ (∃ w, denMF B den b w = Bool.true) ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ s ∈ Ds, s ≠ "atom" → (.atom s ∈ mis ↔ ¬∃ w, denMF B den b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rk = [] → (f = Bool.true ↔ ∃ x w, denMF B den b w = Bool.true ∧
        ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x)) := by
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
      have inB' : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]]) (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      have hc : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤
          sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) *
            (sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) +
              2 ^ sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) + 1) + 2 := by
        rw [fcost_cons, lineCost_eq]; simp only [fcost, List.map_nil, List.sum_nil, List.length_nil, Nat.pow_zero]; omega
      obtain ⟨T, Y, extra, mis, f, e, hx, hm, hmk, hf⟩ := dnf_flag_semUG ob mz obT mono sub fT fN ops inB hn fld hmd hkL fb _ hl inB' ok nr
        (fun R hR => by have := hM R hR; omega) res run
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
    have inB' : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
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
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      rw [unf] at run
      have cost := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6) (by omega) wb
        rl).1
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      obtain ⟨T, Y, extra, mis, f, e, hx, hm, hmk, hf⟩ := dnf_flag_semUG ob mz obT mono sub fT fN ops inB hn fld hmd hkL fb _ hl inB' ok nr
        (fun R hR => by have := hM R hR; omega) res run
      exact Or.inr ⟨T, Y, extra, mis, f, e, ⟨w₀, (inB' w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hx, hm, hmk, hf⟩

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub ops inB cv

/-- `map_update_named_key/5` for `:keep` and `:reject` of a value of `B` with values gives the maps and the old field,
`fcost` levels up. -/
theorem hk_valUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (keep : Bool) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M)
    (bd : Bool) (a : String) :
    ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], modeT keep])
        (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o := by
  cases bd
  · obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB (fun i hi => (ops [] i hi).toU)
      (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a lines hl (by omega)
    exact ⟨[], Fo, by simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember,
      Term.list, rF], hF, sF⟩
  · obtain ⟨ba, Fo, rb, -, -, hF, sF, -⟩ := updk_keep_lines ob mz obT mono inB (fun h => sub (inB h)) sub
      (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a hv vne keep
      lines hl (.atom "true") hc
    exact ⟨ba, Fo, rb, hF, sF⟩

/-- `map_update_named_key/5` forcing a value of `B` gives the maps and the old field, `fcost` levels up. -/
theorem hk_forceUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M)
    (bd : Bool) (a : String) :
    ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"])
        (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o := by
  obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB (fun i hi => (ops [] i hi).toU)
    (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a lines hl (by omega)
  cases bd
  · exact ⟨[], Fo, by simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember,
      Term.list, rF], hF, sF⟩
  · obtain ⟨ba, rba, -, -, -⟩ := put_linesLm ob mz obT mono inB (fun h => sub (inB h)) sub
      (fun S i hi => (ops S i hi).toU) cv hn a hv lines hl (by omega)
    exact ⟨ba, Fo, by simpa [boolAtom] using rba Bool.true Fo fun _ => rF, hF, sF⟩

end

/-! `map_update/5` for a constant at a static key type of a static map type of a group: its errors and found flag. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- The classes of the named keys of an update on a static map type of a group. -/
def HkLUG (Nd L : List Term) (N n : Nat) (Ty : Term → Prop) (F : Nat → Term → Prop) (M k : Nat) (fld : Term)
    (md : String) : Prop :=
  ∀ lines : List Term, (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) →
    2 * fcost lines ≤ M → ∀ (bd : Bool) a, ∃ (ba : List Term) (Fo : Term),
      Elixir.Module.Types.Descr.«map_update_named_key/5» (D (k + 9)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem (TDen Nd Ty) Fo o ↔ ∃ Ln ∈ lines, LongM (TDen Nd Ty) Ln a o

/-- `map_update/5` for a constant at a static key type, asking for the old values, on a static map type of a group:
`:badmap`, or the errors and found flag `flag_staticUG` gives, an error exactly when nothing is found. -/
theorem g_flag_updateUG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (fld : Term) {md : String} (hmd : Mode md)
    (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hupd : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (.atom md) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
        (.atom "true"))
    (hkL : ∀ k, k + 10 = m → HkLUG Nd L N n Ty F M k fld md)
    {r : Term} (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (.atom md) (.atom "true") = .ok r) :
    r = .atom "badmap" ∨ ∃ (er : Term) (extra mis : List Term) (f : Bool) (b : Term), MOnlyT Nd Tp X ∧
      mapLookup X (.atom "map") = some b ∧ er = Term.list (extra ++ mis.map bdErr) ∧
      ((f = Bool.false ∧ r = .tuple #[.atom "error", er]) ∨ (f = Bool.true ∧ ∃ T Y, r = .tuple #[T, Y, er])) ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧ (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ s ∈ Ds, s ≠ "atom" → (.atom s ∈ mis ↔
        ¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ HasKind w s)) ∧
      (md ≠ "force" → rk = [] → (f = Bool.true ↔ ∃ x w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧
        ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x)) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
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
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  rw [hupd] at run
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», sD] at run
  cases hb : mapLookup X (.atom "map") with
  | none =>
    left
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
      Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
    exact run.symm
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 10) (by omega)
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
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 10)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 10)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
          (.atom "true") (.atom "true") with
      | error e => simp [key, mo, hs, Lynx.Except.andAlso] at run
      | ok res =>
        rcases flag_staticUG ob' mz obT' mono sub fT fN opsA inB esem jops jsem (n := k + 4) (by omega) fld hmd
            (hkL k rfl) ok nr hb fb (fun R hR => hMo b R hb hR) res hs with
          rfl | ⟨T, Y, extra, mis, f, rfl, ⟨w₀, hw₀⟩, hx, hm', hmk, hf⟩
        · left
          simp [key, mo, hs, Lynx.Except.andAlso,
            Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
          exact run.symm
        · right
          refine ⟨_, extra, mis, f, b, only.mpr ⟨restE, w₀, hw₀⟩, rfl, rfl, ?_, hx, hm', hmk, hf⟩
          cases f
          · left; refine ⟨rfl, ?_⟩
            simp [key, mo, hs, Lynx.Except.andAlso, boolAtom, Lynx.Term.isMember] at run; exact run.symm
          · right; refine ⟨rfl, T, Y, ?_⟩
            simp [key, mo, hs, Lynx.Except.andAlso, boolAtom, Lynx.Term.isMember] at run; exact run.symm
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Whether `map_update/5` with `:keep` and `:reject` finds the keys of a key type without named atoms, on the static
types of a recursive group: an error exactly when `map_get/2` selects no value. The key types `unnamed_keys?/2` accepts
split into no required atoms (`g_unnamedUG`), from the atom types `atom/0` and `atom/1` of the group's classes. -/

section
variable {Nd L : List Term} {N : Nat}

/-- `atom/0` is a type of every level of a group. -/
theorem atom0_tdaUG (j : Nat) :
    TDA Nd L N (j + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) := by
  refine single_tdaT (j := j) (Or.inr (Or.inl ⟨rfl, ⟨Bool.false, [], rfl, by simp [Lynx.Sets.elements?]⟩, .atom "a",
    by simp [amemV, mapLookup]⟩)) ?_
  refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
  simp at mx
  rcases mx with rfl | rfl
  · exact .atom _
  · exact .map _ (fun e me => by simp at me) (fun e me => by simp at me) (fun e me => by simp at me)

/-- `atom/1` on a non-empty list of atoms is a type of every level of a group holding exactly those atoms. -/
theorem atoms_tdaUG (j : Nat) (A : List Term) (ha : ∀ a ∈ A, ∃ s, a = .atom s) (hne : A ≠ []) :
    ∃ Y, Elixir.Module.Types.Descr.«atom/1» (Term.list A) = .ok (.map Y) ∧ TDA Nd L N (j + 1) (.map Y) ∧
      ∀ q, amemV (mapLookup Y (.atom "atom")) q = Bool.true ↔ q ∈ A := by
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, A = a :: rest := by
    cases A with
    | nil => exact absurd rfl hne
    | cons a rest => exact ⟨a, rest, rfl⟩
  let S := mapPutAll [] ((a :: rest).map (·, Term.nil))
  have hS : ∀ q, (mapLookup S q).isSome = Bool.true ↔ q ∈ a :: rest := by
    intro q
    have := lookup_nil_pairs (a :: rest).reverse (fun x mx => ha x (List.mem_reverse.mp mx)) q
    rw [List.mem_reverse] at this
    have nil : mapLookup ([] : List (Term × Term)) q = none := rfl
    simp only [S]
    rw [mapLookup_mapPutAll, ← List.map_reverse, nil, Option.or_none, this]
  have keyS : ∀ e ∈ S, ∃ s, e.1 = .atom s := fun e me =>
    ha e.1 ((hS e.1).mp ((mapLookup_isSome S e.1).mpr ⟨e, me, compareExact_self _⟩))
  have valS : ∀ e ∈ S, e.2 = .nil := fun e me => by
    rcases mem_mapPutAll me with h | ⟨p, mp, he⟩
    · cases h
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp mp
      exact he
  have set : Lynx.Sets.elements? (.map S) = some S := by
    simp only [Lynx.Sets.elements?, List.all_eq_true]
    rw [ite_eq_left_iff.mpr fun h => absurd ?_ h]
    intro e me
    rw [valS e (mem_of_mem_mapEntries me)]
  refine ⟨[(.atom "atom", .tuple #[.atom "union", .map S])], ?_, ?_, fun q => ?_⟩
  · have pl : Term.properList? (Term.cons a (Term.list rest)) = some (a :: rest) := Term.properList?_list (a :: rest)
    simp only [Term.list] at pl ⊢
    simp [Elixir.Module.Types.Descr.«atom/1», Elixir.Module.Types.Descr.«atom_new/1», Erlang.erlang.«is_list/1»,
      Erlang.sets.«from_list/2», Erlang.sets.«from_list/1», pl]
    rfl
  · refine single_tdaT (j := j) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, S, rfl, set⟩, a, ?_⟩)) ?_
    · simp [amemV, (hS a).mpr List.mem_cons_self]
    · refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
      simp at mx
      rcases mx with rfl | rfl
      · exact .atom _
      · refine .map _ (fun e me => ?_) (fun e me => ?_) (fun e me i hi => ?_)
        · obtain ⟨s, hs⟩ := keyS e me
          rw [hs]; exact .atom _
        · rw [valS e me]; exact .nil
        · obtain ⟨s, hs⟩ := keyS e me
          rw [hs] at hi; cases hi
  · have lk : mapLookup [(Term.atom "atom", Term.tuple #[.atom "union", .map S])] (.atom "atom") =
        some (.tuple #[.atom "union", .map S]) := by simp [mapLookup]
    rw [lk]
    exact hS q

end

/-- A key type `unnamed_keys?/2` accepts, of a level of a group, splits into no required atoms: it holds no atom,
every atom, or every atom but those of a list, while required atoms are finitely many. -/
theorem g_unnamedUG {Nd L : List Term} {N d K₀ : Nat} (pk : GPkg Nd L N (d + 1) K₀)
    {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
    (inF : ∀ {a}, TDA Nd L N (d + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
    (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
    (lift : ∀ {x}, TDA Nd L N (d + 1) x → ∀ w, GDen Nd L N (d + 1) x w ↔ TDen Nd Ty x w) (hM : 0 < M)
    {key atoms : Term} (tk : TDA Nd L N (d + 1) key) {rs : List Term} {neg : Term} {ds : List Term}
    (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = [])
    (sk : ∀ κ, SplitKey rs neg ds κ ↔ GKeyD Nd L N (d + 1) key κ) {m : Nat} (hm : K₀ + 3 + K + Kl ≤ m)
    (h : Elixir.STTDescrProofsTest.«unnamed_keys?/2» (D m) key atoms = .ok (.atom "true")) : rs = [] := by
  simp only [Elixir.STTDescrProofsTest.«unnamed_keys?/2», Lynx.Except.andAlso_eq_true] at h
  obtain ⟨hk, h⟩ := h
  obtain ⟨as, ks, rfl, -, ha, -⟩ := keys_ok hk
  cases rs with
  | nil => rfl
  | cons r rest =>
    exfalso
    obtain ⟨a, rfl⟩ := ok.hrs r List.mem_cons_self
    have hneg : neg = .atom "nil" := by
      rcases ok.hneg with e | ⟨N', e⟩
      · exact e
      · cases nr N' e
    subst hneg
    have strs : ∀ s, GDen Nd L N (d + 1) key ⟨.atm (.atom s), wf_atm _⟩ ↔ .atom s ∈ Term.atom a :: rest := fun s => by
      rw [show GDen Nd L N (d + 1) key ⟨.atm (.atom s), wf_atm _⟩ ↔ GKeyD Nd L N (d + 1) key (.atom s) from Iff.rfl,
        ← sk]
      simp [SplitKey]
    obtain ⟨c, hc⟩ := fresh_str ((as.filterMap fun r => match r with
      | .atom s => some s
      | _ => none) ++ ((Term.atom a :: rest).filterMap fun r => match r with
      | .atom s => some s
      | _ => none))
    have nc : ¬GDen Nd L N (d + 1) key ⟨.atm (.atom c), wf_atm _⟩ := fun hk => hc (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_, (strs c).mp hk, rfl⟩))
    have tA := atom0_tdaUG (Nd := Nd) (L := L) (N := N) d
    have inA : ∀ q, GDen Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])])
        ⟨.atm q, wf_atm q⟩ := fun q => (gden_atmKG pk q).mpr (by simp [amemV, mapLookup])
    simp only [Elixir.Module.Types.Descr.«atom/0», pure, Except.pure, Lynx.Except.ok_bind] at h
    rw [g_disj2 pk tk tA (by omega)] at h
    by_cases dj : ∀ w, GDen Nd L N (d + 1) key w →
        GDen Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) w → False
    · exact dj _ ((strs a).mpr List.mem_cons_self) (inA _)
    rw [bp_false.mpr dj] at h
    rw [g_sub2 pk tA tk (by omega)] at h
    by_cases sb : GSub Nd L N (d + 1) (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) key
    · exact nc (sb _ (inA _))
    rw [bp_false.mpr sb] at h
    simp only [boolAtom, Bool.false_eq_true, ↓reduceIte, Lynx.Except.orElse_false] at h
    cases as with
    | nil => simp [Erlang.erlang.«/=/2», Term.list] at h
    | cons a' A' =>
      have ne : Erlang.erlang.«/=/2» (Term.list (a' :: A')) .nil = .ok (.atom "true") := by
        simp [Erlang.erlang.«/=/2», Term.list]
      rw [ne, Lynx.Except.andAlso_true] at h
      obtain ⟨cd, hcd, rcd, scd⟩ := (ops [] 0 hM).opt_diff (inF tA) (inF tk) (m := m) (by omega)
      obtain ⟨Y, rY, tY, sY⟩ := atoms_tdaUG (Nd := Nd) (L := L) (N := N) d (a' :: A') ha (by simp)
      simp only [Elixir.Module.Types.Descr.«opt_difference/2», rcd, rY, Lynx.Except.ok_bind] at h
      rw [sub2_eq, g_sub3T sp (sub hcd) (sub (inF tY)) (by omega)] at h
      by_cases s : TSub Nd Ty cd (.map Y)
      · have h₁ : TDen Nd Ty cd ⟨.atm (.atom c), wf_atm _⟩ :=
          (scd _).mpr ⟨(lift tA _).mp (inA _), fun h' => nc ((lift tk _).mpr h')⟩
        have h₂ := (lift tY _).mpr (s _ h₁)
        rw [gden_atmKG pk, sY] at h₂
        exact hc (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h₂, rfl⟩))
      · rw [bp_false.mpr s] at h; simp [boolAtom] at h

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

/-- The named keys of `:keep` and `:reject` of a value with values, on the lines of a static map type of a group. -/
theorem g_hkL_valUG {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x) (keep : Bool) (k : Nat)
    (hk : K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ k) :
    HkLUG Nd L N n Ty F M k (.tuple #[v, .atom "false"]) (if keep then "keep" else "reject") := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  intro lines hl hc bd a
  have := hk_valUG ob' mz obT' mono sub opsA inB cv (n := k + 6) (by omega) hv vne keep lines hl hc bd a
  cases keep <;> exact this

end

/-- `map_update/5` with `:keep` and `:reject` at a key type without named atoms, on static types with arrows of a
group: an error exactly when `map_get/2` selects no value. -/
theorem g_update_foundUG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value atoms : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ keep : Bool,
      Elixir.STTDescrProofsTest.«unnamed_keys?/2» (D m) key atoms = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") → ∀ r,
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom (if keep then "keep" else "reject"))
        (.atom "true") = .ok r → r ≠ .atom "badmap" →
      ∃ G T' e, Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«empty?/1» (D m) T' = .ok (boolAtom e) ∧
        (((∃ er, r = .tuple #[.atom "error", er]) ∧ e = Bool.true) ∨
          ((∃ T Y er, r = .tuple #[T, Y, er]) ∧ e = Bool.false)) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨rk', rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk' = [] := fun N' e => by have := nr N' e; cases rk' <;> simp_all
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm keep _ _ r run nb => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk := rk m' (by omega)
    exfalso
    apply nb
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run <;>
        exact run.symm
    · cases keep <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run <;>
        exact run.symm
  obtain ⟨M₂, hM₂⟩ := old_boundUG X rk' Ds' neg
  obtain ⟨M₃, hM₃⟩ := get_bound X (rk'.map Term.atom) (Ds'.map Term.atom) neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₂ + M₃ + 1)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm keep hun hne r run nb => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk := rk m' (by omega)
  -- No named atoms.
  obtain rfl : rk' = [] := by
    have := g_unnamedUG pl.pk sp inF sub ops lift (by omega) (tda_mono (Nat.le_succ _) tK) ok nr sk
      (m := m' + 1) (by omega) hun
    cases rk' <;> simp_all
  -- The value has values.
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty value w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  have hmd : Mode (if keep then "keep" else "reject") := by
    cases keep
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D (m' + 1)) (.map X) key value
      (.atom (if keep then "keep" else "reject")) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m' + 1)) (.map X)
        (splitT (([] : List String).map Term.atom) neg (Ds'.map Term.atom))
        (.tuple #[.tuple #[.atom "constant", .tuple #[value, .atom "false"]], .atom (if keep then "keep" else "reject")])
        (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        Lynx.Term.getMapKeys]
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        getMapKeys_single, sZ]
  rcases g_flag_updateUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD ok nr' _ hmd
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) upd
      (fun k ek => g_hkL_valUG pl sp sp' up tr mapC mono inF sub ops lift obT tV vne keep k (by omega)) run with
    rfl | ⟨er, extra, mis, f, b, only, hb, rfl, hres, -, -, -, hf⟩
  · exact absurd rfl nb
  have hf := hf (by cases keep <;> simp) rfl
  obtain ⟨G, runG, ⟨-, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', ⟨x₀, hx₀⟩, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tM sD ok
      (fun b R hb hR => by have := hM₃ b R hb hR; omega) (m := m' + 1) (by omega) hk
  · exact absurd only nG
  · rw [hb] at hb'
    cases hb'
    have f0 : f = Bool.false := by
      cases f
      · rfl
      · obtain ⟨x, w, hw, κ, hκ, e⟩ := hf.mp rfl
        rw [noKey w hw κ hκ] at e; cases e
    subst f0
    refine ⟨_, .map [], Bool.true, runG, by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_, ?_⟩
    · rw [g_empty1T sp (sub (fN 0)) (m := m' + 1) (by omega), bp_true.mpr fun w h => obT.den_none w h]
    · rcases hres with ⟨-, rfl⟩ | ⟨e, -⟩
      · exact Or.inl ⟨⟨_, rfl⟩, rfl⟩
      · cases e
  · rw [hb] at hb'
    cases hb'
    have f1 : f = Bool.true := hf.mpr (let ⟨w, hw, κ, hκ, e⟩ := (sT' x₀).mp hx₀; ⟨x₀, w, hw, κ, hκ, e⟩)
    subst f1
    refine ⟨_, T', Bool.false, runG, by simp [«got/1», pure, Except.pure], ?_, ?_⟩
    · rw [g_empty1T sp (sub hT') (m := m' + 1) (by omega), bp_false.mpr fun h => h x₀ hx₀]
    · rcases hres with ⟨e, -⟩ | ⟨-, T, Y, rfl⟩
      · cases e
      · exact Or.inr ⟨⟨T, Y, _, rfl⟩, rfl⟩

end Elixir.STTDescrProofsTest.Nest
