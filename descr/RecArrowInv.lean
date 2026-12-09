module

public import Erlang.program
public import RecArrowExact

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Exactly equal types of two depths: a type with arrows exactly equal to a type with arrows of another depth, or to
a pure type, is itself of that other depth, or pure. Exact equality compares maps by their entries, so it does not
change the literals, fields, or function types of a type. -/

/-- Exactly equal terms. -/
abbrev ExEq (a b : Term) : Prop := compareExact (fuel a b) a b = .eq

theorem ExEq.symm {a b : Term} (h : ExEq a b) : ExEq b a := Lynx.Term.compareExact_eq_symm h

theorem exEq_list : ∀ {l l' : List Term}, ExEq (Term.list l) (Term.list l') → ExactL l l'
  | [], [], _ => trivial
  | [], _ :: _, h => by
    have := (compareExact_eq_nil _).mp (Lynx.Term.compareExact_eq_symm h); cases this
  | _ :: _, [], h => by
    have := cons_exact h
    simp at this
  | a :: as, b :: bs, h => by
    have := cons_exact h
    simp only [Term.list, Term.cons.injEq] at this
    obtain ⟨y, ys, ⟨rfl, rfl⟩, ha, hs⟩ := this
    exact ⟨ha, exEq_list hs⟩

theorem exactL_mem : ∀ {l l' : List Term}, ExactL l l' → ∀ a ∈ l, ∃ b ∈ l', ExEq a b
  | [], _, _, _, m => by simp at m
  | _ :: _, [], h, _, _ => h.elim
  | a :: as, b :: bs, h, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b, List.mem_cons_self, h.1⟩
    · obtain ⟨y, my, hy⟩ := exactL_mem h.2 x m
      exact ⟨y, List.mem_cons_of_mem _ my, hy⟩

theorem exactL_map_pairs (f : Term × Term → Term) :
    ∀ {l l' : List (Term × Term)}, ExactL (l.map f) (l'.map f) → ∀ e ∈ l, ∃ e' ∈ l', ExEq (f e) (f e')
  | [], _, _, _, m => by simp at m
  | _ :: _, [], h, _, _ => h.elim
  | a :: as, b :: bs, h, e, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b, List.mem_cons_self, h.1⟩
    · obtain ⟨e', me', he'⟩ := exactL_map_pairs f h.2 e m
      exact ⟨e', List.mem_cons_of_mem _ me', he'⟩

theorem fieldsTerm_cons_or_nil (l : List (Term × Term)) : fieldsTerm l = .nil ∨ ∃ h t, fieldsTerm l = .cons h t := by
  cases l <;> simp [fieldsTerm, Term.list]

theorem exEq_tuple2 {a b a' b' : Term} (h : ExEq (.tuple #[a, b]) (.tuple #[a', b'])) : ExEq a a' ∧ ExEq b b' := by
  obtain ⟨ys, e, ex⟩ := tuple_exact h
  simp only [Term.tuple.injEq] at e
  subst e
  simpa [ExactL] using ex

theorem exEq_tuple3 {a b c a' b' c' : Term} (h : ExEq (.tuple #[a, b, c]) (.tuple #[a', b', c'])) :
    ExEq a a' ∧ ExEq b b' ∧ ExEq c c' := by
  obtain ⟨ys, e, ex⟩ := tuple_exact h
  simp only [Term.tuple.injEq] at e
  subst e
  simpa [ExactL] using ex

theorem exEq_tuple5 {a b c d f a' b' c' d' f' : Term}
    (h : ExEq (.tuple #[a, b, c, d, f]) (.tuple #[a', b', c', d', f'])) :
    ExEq a a' ∧ ExEq b b' ∧ ExEq c c' ∧ ExEq d d' ∧ ExEq f f' := by
  obtain ⟨ys, e, ex⟩ := tuple_exact h
  simp only [Term.tuple.injEq] at e
  subst e
  simpa [ExactL] using ex

theorem exEq_tuple35 {a b c a' b' c' d' f' : Term} (h : ExEq (.tuple #[a, b, c]) (.tuple #[a', b', c', d', f'])) :
    False := by
  obtain ⟨ys, e, ex⟩ := tuple_exact h
  simp only [Term.tuple.injEq] at e
  subst e
  simp [ExactL] at ex

theorem exEq_tuple53 {a b c a' b' c' d f : Term} (h : ExEq (.tuple #[a', b', c', d, f]) (.tuple #[a, b, c])) :
    False := by
  obtain ⟨ys, e, ex⟩ := tuple_exact h
  simp only [Term.tuple.injEq] at e
  subst e
  simp [ExactL] at ex

theorem exEq_tuple_atom {xs : Array Term} {s : String} (h : ExEq (.tuple xs) (.atom s)) : False := by
  have := (compareExact_eq_atom _ _).mp h; cases this

/-- BDDs exactly equal to BDDs of other literals have, literal by literal, the literals both allow. -/
theorem bdd_exEq {ok₁ : Term → Prop} {x : Term} (wx : Bdd ok₁ x) : ∀ {ok₂ ok₃ : Term → Prop} {x' : Term},
    Bdd ok₂ x' → ExEq x x' → (∀ l l', ok₁ l → ok₂ l' → ExEq l l' → ok₃ l) → Bdd ok₃ x := by
  refine Bdd.induction (P := fun ok₁ x => ∀ {ok₂ ok₃ : Term → Prop} {x' : Term}, Bdd ok₂ x' → ExEq x x' →
    (∀ l l', ok₁ l → ok₂ l' → ExEq l l' → ok₃ l) → Bdd ok₃ x) ?_ ?_ ?_ ?_ ok₁ x wx
  · intros; exact Bdd.top
  · intros; exact Bdd.bot
  · intro ok k a b hk ok₂ ok₃ x' w' e h
    rcases w'.shape with rfl | rfl | ⟨k', a', b', rfl⟩ | ⟨h', l', c', u', d', rfl⟩
    · exact (exEq_tuple_atom e).elim
    · exact (exEq_tuple_atom e).elim
    · exact Bdd.leaf_iff.mpr (h _ _ hk (Bdd.leaf_iff.mp w') e)
    · exact (exEq_tuple35 e).elim
  · intro ok hh lit c u d isLeaf okLit _ _ _ ihc ihu ihd ok₂ ok₃ x' w' e h
    rcases w'.shape with rfl | rfl | ⟨k', a', b', rfl⟩ | ⟨h', l', c', u', d', rfl⟩
    · exact (exEq_tuple_atom e).elim
    · exact (exEq_tuple_atom e).elim
    · exact (exEq_tuple53 e).elim
    · obtain ⟨-, el, ec, eu, ed⟩ := exEq_tuple5 e
      obtain ⟨-, ol', wc', wu', wd'⟩ := Bdd.node_iff.mp w'
      have ha : ∀ l l'', Above ok lit l → Above ok₂ l' l'' → ExEq l l'' → Above ok₃ lit l :=
        fun l l'' ⟨o, c₁⟩ ⟨o', _⟩ el' => ⟨h l l'' o o' el', c₁⟩
      exact Bdd.node_iff.mpr ⟨isLeaf, h _ _ okLit ol' el, ihc wc' ec ha, ihu wu' eu ha, ihd wd' ed ha⟩

theorem oField_exEq {ok₁ ok₂ ok₃ : Term → Prop} {x x' : Term} (fx : OField ok₁ x) (fx' : OField ok₂ x')
    (e : ExEq x x') (h : ∀ l l', ok₁ l → ok₂ l' → ExEq l l' → ok₃ l) : OField ok₃ x := by
  rcases fx with top | wx
  · exact Or.inl top
  rcases fx' with ⟨k, rfl⟩ | wx'
  · rcases wx.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h', l, c, u, d, rfl⟩
    · exact (exEq_tuple_atom e.symm).elim
    · exact (exEq_tuple_atom e.symm).elim
    · obtain ⟨e₁, e₂, e₃⟩ := exEq_tuple3 e
      rw [(atom_exact e₂).mpr rfl, (nil_exact e₃).mpr rfl]
      exact Or.inl ⟨k', rfl⟩
    · exact (exEq_tuple53 e).elim
  · exact Or.inr (bdd_exEq wx wx' e h)

/-! Literals exactly equal to literals of other element types. -/

section
variable {E₁ E₂ E₃ : Term → Prop} (hE : ∀ a a', E₁ a → E₂ a' → ExEq a a' → E₃ a)
include hE

theorem tlit_exEq {l l' : Term} (hl : TLit E₁ l) (hl' : TLit E₂ l') (e : ExEq l l') : TLit E₃ l := by
  obtain ⟨⟨⟨k, tag, els, rfl, g, el⟩, nt⟩, key⟩ := hl
  obtain ⟨⟨⟨k', tag', els', rfl, -, el'⟩, -⟩, -⟩ := hl'
  obtain ⟨-, -, e₃⟩ := exEq_tuple3 e
  have f := exEq_list e₃
  refine ⟨⟨⟨k, tag, els, rfl, g, fun a ma => ?_⟩, nt⟩, key⟩
  obtain ⟨b, mb, hb⟩ := exactL_mem f a ma
  exact hE a b (el a ma) (el' b mb) hb

theorem llit_exEq {l l' : Term} (hl : LLit E₁ l) (hl' : LLit E₂ l') (e : ExEq l l') : LLit E₃ l := by
  obtain ⟨k, a, b, rfl, ha, hb⟩ := hl
  obtain ⟨k', a', b', rfl, ha', hb'⟩ := hl'
  obtain ⟨-, e₂, e₃⟩ := exEq_tuple3 e
  exact ⟨k, a, b, rfl, hE _ _ ha ha' e₂, hE _ _ hb hb' e₃⟩

theorem mlit_exEq {l l' : Term} (hl : MLit E₁ l) (hl' : MLit E₂ l') (e : ExEq l l') : MLit E₃ l := by
  obtain ⟨⟨k, tag, fs, rfl, gt, fv⟩, nt, key⟩ := hl
  obtain ⟨⟨k', tag', fs', rfl, gt', fv'⟩, -, -⟩ := hl'
  obtain ⟨-, e₂, e₃⟩ := exEq_tuple3 e
  refine ⟨⟨k, tag, fs, rfl, ?_, ⟨fun f mf => ⟨(fv.1 f mf).1, ?_⟩, fv.2⟩⟩, nt, key⟩
  · rcases gt with rfl | rfl | ⟨dl, rfl, dv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    refine Or.inr (Or.inr ⟨dl, rfl, ⟨fun d md => ⟨(dv.1 d md).1, ?_⟩, dv.2⟩⟩)
    rcases gt' with rfl | rfl | ⟨dl', rfl, dv'⟩
    · rcases fieldsTerm_cons_or_nil dl with h | ⟨h, t, h'⟩
      · rw [h] at e₂; have := (atom_exact e₂).mpr rfl; cases this
      · rw [h'] at e₂; have := (atom_exact e₂).mpr rfl; cases this
    · rcases fieldsTerm_cons_or_nil dl with h | ⟨h, t, h'⟩
      · rw [h] at e₂; have := (atom_exact e₂).mpr rfl; cases this
      · rw [h'] at e₂; have := (atom_exact e₂).mpr rfl; cases this
    · obtain ⟨d', md', hd⟩ := exactL_map_pairs (fun e => .tuple #[e.1, e.2]) (exEq_list e₂) d md
      obtain ⟨-, e₂'⟩ := exEq_tuple2 hd
      exact hE _ _ (dv.1 d md).2 (dv'.1 d' md').2 e₂'
  · obtain ⟨f', mf', hf⟩ := exactL_map_pairs (fun e => .tuple #[e.1, e.2]) (exEq_list e₃) f mf
    obtain ⟨-, ev⟩ := exEq_tuple2 hf
    obtain ⟨t, o, ht, et⟩ := (fv.1 f mf).2
    obtain ⟨t', o', ht', et'⟩ := (fv'.1 f' mf').2
    rw [ht, ht'] at ev
    exact ⟨t, o, ht, hE _ _ et et' (exEq_tuple2 ev).1⟩

theorem funArityN_exEq {q l l' : Term} (hl : FunArityN E₁ q l) (hl' : FunArityN E₂ q l') (e : ExEq l l') :
    FunArityN E₃ q l := by
  obtain ⟨n, rfl, k, args, ret, rfl, len, ha, hr⟩ := hl
  obtain ⟨n', e', k', args', ret', rfl, -, ha', hr'⟩ := hl'
  obtain ⟨-, e₂, e₃⟩ := exEq_tuple3 e
  refine ⟨n, rfl, k, args, ret, rfl, len, fun a ma => ?_, hE _ _ hr hr' e₃⟩
  obtain ⟨b, mb, hb⟩ := exactL_mem (exEq_list e₂) a ma
  exact hE _ _ (ha a ma) (ha' b mb) hb

/-- Function types exactly equal to function types of other element types are function types of the types both
allow. -/
theorem funA_exEq {f f' : Term} (hf : FunA E₁ f) (hf' : FunA E₂ f') (e : ExEq f f') : FunA E₃ f := by
  obtain ⟨p, R, rfl, ne, bR, kR⟩ := hf
  obtain ⟨p', R', rfl, -, bR', -⟩ := hf'
  obtain ⟨-, eR⟩ := exEq_tuple2 e
  refine ⟨p, R, rfl, ne, fun q b hb => ?_, kR⟩
  obtain ⟨b', hb', eb⟩ := lookup_exact eR hb
  exact bdd_exEq (bR q b hb) (bR' q b' hb') eb fun l l' h h' el => funArityN_exEq hE h h' el

theorem fieldC_exEq {Fn₁ Fn₂ Fn₃ : Term → Prop} {name : String} {x x' : Term}
    (fx : FieldC Fn₁ (TField E₁) (LF E₁) (MField E₁) name x) (fx' : FieldC Fn₂ (TField E₂) (LF E₂) (MField E₂) name x')
    (e : ExEq x x') (hF : Fn₁ x → Fn₂ x' → Fn₃ x) : FieldC Fn₃ (TField E₃) (LF E₃) (MField E₃) name x := by
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, fieldC_bitmap fx⟩
  · exact Or.inr (Or.inl ⟨rfl, fieldC_atom fx⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hF (fieldC_fun fx) (fieldC_fun fx')⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, bdd_exEq (fieldC_list fx) (fieldC_list fx') e
      fun l l' h h' el => llit_exEq hE h h' el⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, oField_exEq (fieldC_tuple fx) (fieldC_tuple fx') e
      fun l l' h h' el => tlit_exEq hE h h' el⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, oField_exEq (fieldC_map fx) (fieldC_map fx') e
      fun l l' h h' el => mlit_exEq hE h h' el⟩))))

/-- Maps exactly equal to maps of fields of other element types are maps of fields of the types both allow. -/
theorem descrC_exEq {Fn₁ Fn₂ Fn₃ : Term → Prop} {M M' : List (Term × Term)}
    (sM : DescrC Fn₁ (TField E₁) (LF E₁) (MField E₁) M) (sM' : DescrC Fn₂ (TField E₂) (LF E₂) (MField E₂) M')
    (e : ExEq (.map M) (.map M')) (hF : ∀ {f f'}, Fn₁ f → Fn₂ f' → ExEq f f' → Fn₃ f) :
    DescrC Fn₃ (TField E₃) (LF E₃) (MField E₃) M := by
  refine ⟨sM.keys, fun name x hx => ?_⟩
  obtain ⟨x', hx', ex⟩ := lookup_exact e hx
  exact fieldC_exEq hE (sM.fields name x hx) (sM'.fields name x' hx') ex fun h h' => hF h h' ex

end

theorem funTop_exEq {f f' : Term} (hf' : FunTop f') (e : ExEq f f') : FunTop f := by
  rw [show f' = funTopT from hf'] at e
  obtain ⟨ys, ey, ex⟩ := tuple_exact e.symm
  obtain ⟨l⟩ := ys
  match l, ex with
  | [y₁, y₂], ex =>
    simp only [ExactL] at ex
    obtain ⟨e₁, e₂, -⟩ := ex
    rw [(atom_compareExact_eq _ _).mp e₁] at ey
    obtain ⟨Y, rfl⟩ := map_exact e₂
    have : Y = [] := by
      cases Y with
      | nil => rfl
      | cons p Y =>
        obtain ⟨w, hw, -⟩ := lookup_exact (ExEq.symm e₂) (q := p.1) (v := p.2) (by simp [mapLookup])
        simp [mapLookup] at hw
    subst this
    exact ey
  | [], ex | [_], ex | _ :: _ :: _ :: _, ex => simp [ExactL] at ex

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N : Nat}

theorem tda_cases : ∀ {b : Nat} {x : Term}, TDA Nd L N b x →
    TDA Nd L N 0 x ∨ ∃ c, c + 1 ≤ b ∧ MapC (FunA (TDA Nd L N c)) (TDA Nd L N c) x ∧ HashD N (· ∈ L) x
  | 0, _, h => Or.inl h
  | _ + 1, _, Or.inl h => (tda_cases h).imp id fun ⟨c, hc, h'⟩ => ⟨c, by omega, h'⟩
  | b + 1, _, Or.inr h => Or.inr ⟨b, Nat.le_refl _, h⟩

theorem td_cases {Fn : Term → Prop} : ∀ {b : Nat} {x : Term}, TD Fn Nd L N b x →
    ELd Fn Nd L N x ∨ ∃ c, c + 1 ≤ b ∧ MapC Fn (TD Fn Nd L N c) x
  | 0, _, h => Or.inl h
  | _ + 1, _, Or.inl h => (td_cases h).imp id fun ⟨c, hc, h'⟩ => ⟨c, by omega, h'⟩
  | b + 1, _, Or.inr h => Or.inr ⟨b, Nat.le_refl _, h⟩

theorem tda_shape (shape : ∀ n ∈ Nd, IsNode n) {b : Nat} {x : Term} (h : TDA Nd L N b x) :
    x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M := by
  rcases tda_cases h with ⟨⟨-, h | h | ⟨M, e, -⟩⟩, -⟩ | ⟨c, -, ⟨M, e, -⟩, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨M, e⟩)
  · exact Or.inr (Or.inr ⟨M, e⟩)

theorem tda_descr (shape : ∀ n ∈ Nd, IsNode n) {b : Nat} {M : List (Term × Term)} (h : TDA Nd L N b (.map M)) :
    ∃ (Fn E : Term → Prop), DescrC Fn (TField E) (LF E) (MField E) M := by
  rcases tda_cases h with ⟨⟨-, h | h | ⟨M', e, sM⟩⟩, -⟩ | ⟨c, -, ⟨M', e, sM⟩, -⟩
  · cases h
  · obtain ⟨k, x, S, e⟩ := shape _ h; cases e
  · cases e; exact ⟨_, _, sM⟩
  · cases e; exact ⟨_, _, sM⟩

/-- Types with arrows exactly equal to element types of the group are such element types. -/
theorem e0_exEq (shape : ∀ n ∈ Nd, IsNode n) {c : Nat} {a a' : Term} (ha : TDA Nd L N c a) (ha' : E0 Nd L N a')
    (e : ExEq a a') : E0 Nd L N a := by
  refine ⟨tda_hashD ha, ?_⟩
  obtain ⟨-, ⟨h' | ⟨X', rfl, vX'⟩⟩ | h'⟩ := ha'
  · subst h'; exact Or.inl (Or.inl ((atom_exact e).mpr rfl))
  · obtain ⟨X, rfl⟩ := map_exact e.symm
    obtain ⟨Fn, E, sX⟩ := tda_descr shape ha
    refine Or.inl (Or.inr ⟨X, rfl, ⟨fun q hq => ?_, fun w hw => ?_, fun w hw => ?_, fun S hS => ?_⟩⟩)
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hq
      obtain ⟨w', hw', -⟩ := lookup_exact e hw
      exact vX'.keys q (by rw [hw']; rfl)
    · exact fieldC_bitmap (sX.fields "bitmap" w hw)
    · exact (fieldC_atom (sX.fields "atom" w hw)).1
    · rintro rfl
      obtain ⟨-, q, hq⟩ := fieldC_atom (sX.fields "atom" _ hS)
      simp [amemV, mapLookup] at hq
  · obtain ⟨k, x, S, rfl⟩ := shape a' h'
    rcases tda_shape shape ha with rfl | h | ⟨M, rfl⟩
    · have := (compareExact_eq_atom _ _).mp e.symm; cases this
    · exact Or.inr h
    · obtain ⟨Y, e'⟩ := map_exact e; cases e'

/-- Types with arrows exactly equal to pure types are pure, of the smaller depth. -/
theorem tda_tdh_exEq (shape : ∀ n ∈ Nd, IsNode n) : ∀ (a : Nat) {b : Nat} {e e' : Term},
    TDA Nd L N a e → TD FunTop Nd L N b e' → ExEq e e' → TDH Nd L N (min a b) e := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  intro b e e' he he' ex
  rcases tda_cases he with h0 | ⟨c, hc, ⟨M, rfl, sM⟩, hM⟩
  · exact tdh_le (Nat.zero_le _) h0
  obtain ⟨M', rfl⟩ := map_exact ex
  rcases td_cases he' with ⟨-, h | h | ⟨M'', e'', sM'⟩⟩ | ⟨c', hc', ⟨M'', e'', sM'⟩⟩
  · cases h
  · obtain ⟨k, x, S, e⟩ := shape _ h; cases e
  · cases e''
    have sE := descrC_exEq (E₁ := TDA Nd L N c) (E₂ := E0 Nd L N) (E₃ := E0 Nd L N)
      (fun a a' ha ha' ea => e0_exEq shape ha ha' ea) sM sM' ex (Fn₃ := FunTop) fun _ hf' ef => funTop_exEq hf' ef
    exact tdh_le (Nat.zero_le _) ⟨⟨hM, Or.inr (Or.inr ⟨M, rfl, sE⟩)⟩, hM⟩
  · cases e''
    have sE := descrC_exEq (E₁ := TDA Nd L N c) (E₂ := TD FunTop Nd L N c') (E₃ := TD FunTop Nd L N (min c c'))
      (fun a a' ha ha' ea => (ih c (by omega) ha ha' ea).1) sM sM' ex (Fn₃ := FunTop)
      fun _ hf' ef => funTop_exEq hf' ef
    exact tdh_le (show min c c' + 1 ≤ min a b by omega) ⟨Or.inr ⟨M, rfl, sE⟩, hM⟩

/-- Types with arrows exactly equal to types with arrows of another depth are of the smaller depth. -/
theorem tda_exEq (shape : ∀ n ∈ Nd, IsNode n) : ∀ (a : Nat) {b : Nat} {e e' : Term},
    TDA Nd L N a e → TDA Nd L N b e' → ExEq e e' → TDA Nd L N (min a b) e := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  intro b e e' he he' ex
  rcases tda_cases he with h0 | ⟨c, hc, ⟨M, rfl, sM⟩, hM⟩
  · exact tda_mono (Nat.zero_le _) h0
  rcases tda_cases he' with h0' | ⟨c', hc', ⟨M', e'', sM'⟩, -⟩
  · have := tda_tdh_exEq shape a he h0'.1 ex
    exact tda_mono (Nat.zero_le _) (tdh_tda (tdh_le (by omega) this : TDH Nd L N 0 _))
  · subst e''
    have hE : ∀ a a', TDA Nd L N c a → TDA Nd L N c' a' → ExEq a a' → TDA Nd L N (min c c') a :=
      fun a a' ha ha' ea => ih c (by omega) ha ha' ea
    have sE := descrC_exEq hE sM sM' ex (Fn₃ := FunA (TDA Nd L N (min c c')))
      fun hf hf' ef => funA_exEq hE hf hf' ef
    exact tda_mono (show min c c' + 1 ≤ min a b by omega) (Or.inr ⟨⟨M, rfl, sE⟩, hM⟩)

end

end Elixir.STTDescrProofsTest.Nest
