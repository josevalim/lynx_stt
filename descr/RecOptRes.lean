module

public import Erlang.program
public import RecOptLevels

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The classes of the literals of the results of the optimized operations of list and map fields, when the
operations of their literal elements land in a class `R` of their own, between the literal elements' class `Ein` and
the semantic class `E` (whose `OptBase` gives the checks the walks run): the literals the walks build hold elements of
`R`, the ones they keep elements of `Ein`. The values of the results come from the operations over `E` (the results
are the same terms); these lemmas only follow the classes. -/

section
variable {E Ein R : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The facts of list literals over a class inside a semantic class holding the top type. -/
theorem OptBase.baseR (ef : OptBase E V den K) (rE : ∀ {a}, R a → E a) (rT : R (.atom "term")) :
    ElemBase R den :=
  ⟨⟨rT, ef.den_term, fun _ _ _ ha hb e h => ef.litOk.resp _ _ _ (rE ha) (rE hb) e h⟩, fun ha => ef.shape (rE ha)⟩

variable (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a) (rT : R (.atom "term"))
include ef inR rE rT

omit inR rT in
/-- Optimized intersections of list literals build literals of the elements' intersections. -/
theorem nl_leaf_interC {m : Nat} (hm : K + 1 ≤ m)
    {k₁ k₂ : Int} {a₁ b₁ a₂ b₂ : Term} (ha₁ : Ein a₁) (hb₁ : Ein b₁) (ha₂ : Ein a₂) (hb₂ : Ein b₂)
    (S : List (Term × Term)) (oa : OptIAt Ein Ein R V den K S) :
    ∃ r, Elixir.Module.Types.Descr.«opt_list_leaf_intersection/3» (D m) (.tuple #[.integer k₁, a₁, b₁])
        (.tuple #[.integer k₂, a₂, b₂]) (.map S) = .ok r ∧ LF R r := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  obtain ⟨a, ea, ra, -⟩ := oa.opt_inter ha₁ ha₂ hn
  obtain ⟨b, eb, rb, -⟩ := oa.opt_inter hb₁ hb₂ hn
  obtain ⟨xa, runa, -⟩ := nl_empty1 ef (m := n + 1) (by omega) (rE ea)
  obtain ⟨xb, runb, -⟩ := nl_empty1 ef (m := n + 1) (by omega) (rE eb)
  obtain ⟨k, leaf⟩ := nl_leaf_new ef (rE ea) (rE eb)
  have unfold : Elixir.Module.Types.Descr.«opt_list_leaf_intersection/3» (D (n + 1)) (.tuple #[.integer k₁, a₁, b₁])
      (.tuple #[.integer k₂, a₂, b₂]) (.map S) =
      if xa then .ok (.atom "bdd_bot") else if xb then .ok (.atom "bdd_bot")
      else .ok (.tuple #[.integer k, a, b]) := by
    unfold Elixir.Module.Types.Descr.«opt_list_leaf_intersection/3»
    have fa : Lynx.Dispatcher.pure (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-opt_list_leaf_intersection/3-fun-0-" 2 #[.map S]) #[a₁, a₂] = .ok a := by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_list_leaf_intersection/3-fun-0-/2».pure]
      simpa [Elixir.Module.Types.Descr.«-opt_list_leaf_intersection/3-fun-0-/3»] using ra
    have fb : Lynx.Dispatcher.pure (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-opt_list_leaf_intersection/3-fun-0-" 2 #[.map S]) #[b₁, b₂] = .ok b := by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_list_leaf_intersection/3-fun-0-/2».pure]
      simpa [Elixir.Module.Types.Descr.«-opt_list_leaf_intersection/3-fun-0-/3»] using rb
    cases xa <;> cases xb <;>
      simp [Elixir.Module.Types.Descr.«non_empty_intersection!/3», fa, fb, runa, runb, isMember,
        boolAtom, Lynx.Except.tryWith, Lynx.Exception.classTerm, Lynx.Exception.reason, leaf]
  rw [unfold]
  cases xa
  · cases xb
    · exact ⟨_, rfl, Bdd.leaf_iff.mpr ⟨k, a, b, rfl, ea, eb⟩⟩
    · exact ⟨_, rfl, Bdd.bot⟩
  · exact ⟨_, rfl, Bdd.bot⟩

/-- Optimized intersections of list literals build literals of the elements' intersections, or keep literals. -/
theorem nl_oi_leaves_valC {P : Term → Prop}
    (hP : ∀ {t}, P t → LLit Ein t) {m : Nat} (hm : K + 1 ≤ m)
    {x y : Term} (px : Bdd P x) (py : Bdd P y)
    (lx : ∃ k a b, x = .tuple #[k, a, b]) (ly : ∃ k a b, y = .tuple #[k, a, b]) (nx : NoTopL x) (ny : NoTopL y)
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein R V den K) S "list_intersection" P P) :
    ∃ r, Elixir.Module.Types.Descr.«opt_list_intersection/3» (D m) x y (.map S) = .ok r ∧ LF R r := by
  have wx₀ : LF Ein x := px.mono fun _ h => hP h
  have wy₀ : LF Ein y := py.mono fun _ h => hP h
  have wx : LF R x := wx₀.mono fun _ => LLit.mono fun _ => inR
  have wy : LF R y := wy₀.mono fun _ => LLit.mono fun _ => inR
  obtain ⟨k₁, a₁, b₁, rfl⟩ := lx
  obtain ⟨k₂, a₂, b₂, rfl⟩ := ly
  obtain ⟨k₁, rfl⟩ := leaf_int wx
  obtain ⟨k₂, rfl⟩ := leaf_int wy
  obtain ⟨k₁', a₁', b₁', e₁, ha₁, hb₁⟩ := Bdd.leaf_iff.mp wx₀
  obtain ⟨-, e₁₂, e₁₃⟩ := tuple3_inj e₁
  subst e₁₂ e₁₃
  obtain ⟨k₂', a₂', b₂', e₂, ha₂, hb₂⟩ := Bdd.leaf_iff.mp wy₀
  obtain ⟨-, e₂₂, e₂₃⟩ := tuple3_inj e₂
  subst e₂₂ e₂₃
  by_cases same : compareExact (fuel (.tuple #[.integer k₂, a₂, b₂]) (.tuple #[.integer k₁, a₁, b₁])) (.tuple #[.integer k₂, a₂, b₂]) (.tuple #[.integer k₁, a₁, b₁]) = .eq
  · exact ⟨_, nl_oi_same nx ny same, wx⟩
  rcases opt_bdd_seen_map S (.atom "list_intersection") (.tuple #[.integer k₁, a₁, b₁])
    (.tuple #[.integer k₂, a₂, b₂]) with seen | ⟨S', ok⟩
  · obtain ⟨r, run, wr, -, -⟩ := nl_bare_inter (ef.baseR rE rT) wx wy
    have r' := run (D m)
    simp only [Elixir.Module.Types.Descr.«bare_intersection/3»] at r'
    exact ⟨r, by rw [(nl_oi_leaves nx ny same).1 seen]; simpa using r', wr⟩
  · obtain ⟨r, run, wr⟩ := nl_leaf_interC ef rE hm ha₁ hb₁ ha₂ hb₂ S'
      (oe _ _ S' (Bdd.leaf_iff.mp px) (Bdd.leaf_iff.mp py) ok)
    exact ⟨r, by rw [(nl_oi_leaves nx ny same).2 _ ok, run], wr⟩

/-- Optimized intersections of a list BDD with a list literal, intersecting literals eagerly. -/
theorem nl_oi_closedC {P : Term → Prop}
    (hP : ∀ {t}, P t → LLit Ein t) {m : Nat} (hm : K + 2 ≤ m)
    {b leaf : Term} (wb : Bdd P b)
    (pl : Bdd P leaf) (ll : ∃ k a c, leaf = .tuple #[k, a, c]) (nl : NoTopL leaf) (S : List (Term × Term)) (f : Term)
    (hpure : ∀ n a, (D (n + 1)).pure f #[a, leaf] =
      Elixir.Module.Types.Descr.«opt_list_intersection/3» (D n) a leaf (.map S))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "list_intersection" P P) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b leaf f = .ok r ∧ LF R r := by
  have wl₀ : LF Ein leaf := pl.mono fun _ h => hP h
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 1 + 1 ≤ m by omega)
  have up : ∀ t, LLit Ein t → LLit R t := fun _ => LLit.mono fun _ => inR
  have wl : LF R leaf := wl₀.mono up
  obtain ⟨k, a', c, rfl⟩ := ll
  obtain ⟨k, rfl⟩ := leaf_int wl
  have lk : IsLeaf (.tuple #[.integer k, a', c]) := ⟨k, _, _, rfl⟩
  have hf : ∀ a, P a → ∃ r, (D (n + 1)).pure f #[a, .tuple #[.integer k, a', c]] = .ok r ∧ Bdd (LLit R) r ∧
      ∀ ρ, (fun _ => False : (Term → Bool) → Prop) ρ → eval ρ r = (ρ a && ρ (.tuple #[.integer k, a', c])) := by
    intro a ha
    rw [hpure]
    have ha₀ := ha
    obtain ⟨ka, aa, ba, rfl, -, -⟩ := hP ha
    by_cases ta : ∃ k', Term.tuple #[.integer ka, aa, ba] = .tuple #[k', .atom "term", .atom "term"]
    · obtain ⟨k', e⟩ := ta
      rw [e]
      exact ⟨.tuple #[.integer k, a', c], nl_oi_top_l, wl, fun _ h => h.elim⟩
    · obtain ⟨r, run, wr⟩ := nl_oi_leaves_valC ef inR rE rT hP (m := n) (by omega) (Bdd.leaf_iff.mpr ha₀) pl
        ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ (fun k e => ta ⟨k, e⟩) nl S oe
      exact ⟨r, run, wr, fun _ h => h.elim⟩
  obtain ⟨r, run, wr, -⟩ := closed_leaf_semI (D (n + 1)) f _ P (LLit R) (fun t h => up t (hP h))
    (fun _ => False) (fun _ h => h.elim) (Bdd.leaf_iff.mp wl) lk hf P b wb (fun _ h => h)
  exact ⟨r, run, wr⟩

/-- Optimized intersections of list fields: their literals are kept or hold the elements' intersections. -/
theorem nl_opt_interC {P : Term → Prop}
    (hP : ∀ {t}, P t → LLit Ein t) {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (px : Bdd P x) (py : Bdd P y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "list_intersection" P P) :
    ∃ r, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom "list") x y (.map S) = .ok r ∧ LF R r := by
  have wx₀ : LF Ein x := px.mono fun _ h => hP h
  have wy₀ : LF Ein y := py.mono fun _ h => hP h
  have wx : LF R x := wx₀.mono fun _ => LLit.mono fun _ => inR
  have wy : LF R y := wy₀.mono fun _ => LLit.mono fun _ => inR
  simp only [Elixir.Module.Types.Descr.«opt_intersection/4»]
  have plain : Elixir.Module.Types.Descr.«opt_list_intersection/3» (D m) x y (.map S) =
      Elixir.Module.Types.Descr.«list_intersection/2» x y → ∃ r,
      Elixir.Module.Types.Descr.«opt_list_intersection/3» (D m) x y (.map S) = .ok r ∧ LF R r := by
    intro e
    obtain ⟨r, run, wr, -, -⟩ := nl_bare_inter (ef.baseR rE rT) wx wy
    exact ⟨r, by rw [e]; simpa [Elixir.Module.Types.Descr.«bare_intersection/3»] using run (D m), wr⟩
  by_cases tx : ∃ k, x = .tuple #[k, .atom "term", .atom "term"]
  · obtain ⟨k, rfl⟩ := tx
    exact ⟨y, nl_oi_top_l, wy⟩
  have nx : NoTopL x := fun k e => tx ⟨k, e⟩
  by_cases ty : ∃ k, y = .tuple #[k, .atom "term", .atom "term"]
  · obtain ⟨k, rfl⟩ := ty
    exact ⟨x, nl_oi_top_r nx, wx⟩
  have ny : NoTopL y := fun k e => ty ⟨k, e⟩
  by_cases lx : ∃ k a b, x = .tuple #[k, a, b]
  · by_cases ly : ∃ k a b, y = .tuple #[k, a, b]
    · exact nl_oi_leaves_valC ef inR rE rT hP (by omega) px py lx ly nx ny S oe
    rcases wy.shape with ey | ey | ⟨k₂, a₂, b₂, ey⟩ | ⟨h₂, lit₂, c₂, u₂, d₂, rfl⟩
    · obtain ⟨k, a, b, rfl⟩ := lx; subst ey; exact plain (nl_oi_leaf_atom nx)
    · obtain ⟨k, a, b, rfl⟩ := lx; subst ey; exact plain (nl_oi_leaf_atom nx)
    · exact absurd ⟨_, _, _, ey⟩ ly
    obtain ⟨k, a, b, rfl⟩ := lx
    obtain ⟨r, run, wr⟩ := nl_oi_closedC ef inR rE rT hP hm py px ⟨_, _, _, rfl⟩ nx S _ (fun n a => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_list_intersection/3-fun-0-/2».pure]; rfl) oe
    exact ⟨r, by rw [nl_oi_leaf_node nx]; exact run, wr⟩
  by_cases ly : ∃ k a b, y = .tuple #[k, a, b]
  · rcases wx.shape with ex | ex | ⟨k₁, a₁, b₁, ex⟩ | ⟨h₁, lit₁, c₁, u₁, d₁, rfl⟩
    · obtain ⟨k, a, b, rfl⟩ := ly; subst ex; exact plain (nl_oi_atom_leaf ny)
    · obtain ⟨k, a, b, rfl⟩ := ly; subst ex; exact plain (nl_oi_atom_leaf ny)
    · exact absurd ⟨_, _, _, ex⟩ lx
    obtain ⟨k, a, b, rfl⟩ := ly
    obtain ⟨r, run, wr⟩ := nl_oi_closedC ef inR rE rT hP hm px py ⟨_, _, _, rfl⟩ ny S _ (fun n a => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_list_intersection/3-fun-1-/2».pure]; rfl) oe
    exact ⟨r, by rw [nl_oi_node_leaf ny]; exact run, wr⟩
  exact plain (nl_oi_plain' nx ny (fun k a b e => lx ⟨k, a, b, e⟩) (fun k a b e => ly ⟨k, a, b, e⟩))

omit inR rE rT in
/-- `opt_list_leaf_difference/3` only answers whether literals are disjoint. -/
theorem nl_list_cmpC {n : Nat} (hn : K ≤ n) (a₁ a₂ type : Term) (h₁ : LLit E a₁) (h₂ : LLit E a₂) :
    ∃ res, (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "opt_list_leaf_difference" 3 #[])
      #[a₁, a₂, type] = .ok res ∧ (res = .atom "none" ∨ res = .atom "disjoint") := by
  obtain ⟨k₁, l₁, t₁, rfl, hl₁, ht₁⟩ := h₁
  obtain ⟨k₂, l₂, t₂, rfl, hl₂, ht₂⟩ := h₂
  rw [Erlang.program.«Elixir.Module.Types.Descr:opt_list_leaf_difference/3».pure]
  obtain ⟨b₁, hb₁, -⟩ := ef.disj hl₁ hl₂
  obtain ⟨b₂, hb₂, -⟩ := ef.disj ht₁ ht₂
  have r₁ := hb₁ n hn
  have r₂ := hb₂ n hn
  cases b₁
  · cases b₂
    · refine ⟨.atom "none", ?_, Or.inl rfl⟩
      rw [Elixir.Module.Types.Descr.«opt_list_leaf_difference/3».eq_def]
      simp [r₁, r₂, boolAtom, Lynx.Except.orElse, isMember]
    · refine ⟨.atom "disjoint", ?_, Or.inr rfl⟩
      rw [Elixir.Module.Types.Descr.«opt_list_leaf_difference/3».eq_def]
      simp [r₁, r₂, boolAtom, Lynx.Except.orElse, isMember]
  · refine ⟨.atom "disjoint", ?_, Or.inr rfl⟩
    rw [Elixir.Module.Types.Descr.«opt_list_leaf_difference/3».eq_def]
    simp [r₁, boolAtom, Lynx.Except.orElse, isMember]

/-- Optimized differences of list fields: their literals are kept or hold the elements' differences. -/
theorem nl_opt_diffC {P : Term → Prop}
    (hP : ∀ {t}, P t → LLit Ein t) {m : Nat} (hm : K + 1 ≤ m)
    {x y : Term} (px : Bdd P x) (py : Bdd P y) (S : List (Term × Term))
    (oe : OptSeen (OptDAt Ein Ein R V den K) S "list_difference" P P) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom "list") x y (.map S) = .ok w ∧ LF R w := by
  have wx₀ : LF Ein x := px.mono fun _ h => hP h
  have wy₀ : LF Ein y := py.mono fun _ h => hP h
  have wx : LF R x := wx₀.mono fun _ => LLit.mono fun _ => inR
  have wy : LF R y := wy₀.mono fun _ => LLit.mono fun _ => inR
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  simp only [Elixir.Module.Types.Descr.«opt_difference/4»]
  have spec : ∀ a₁ a₂ type, TypeOk type → LLit R a₁ → LLit R a₂ →
      ∃ res, (D (n + 1)).pure optListCmp #[a₁, a₂, type] = .ok res ∧
        CmpOk (fun _ => False) (LLit R) a₁ a₂ type res := fun a₁ a₂ type _ h₁ h₂ => by
    obtain ⟨res, run, hres⟩ := nl_list_cmpC ef hn a₁ a₂ type (LLit.mono (fun _ => rE) h₁) (LLit.mono (fun _ => rE) h₂)
    refine ⟨res, run, ?_⟩
    rcases hres with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl ⟨rfl, fun _ h => h.elim⟩
  have viaDiff3 : Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) =
      Elixir.Module.Types.Descr.«bdd_difference/3» (D (n + 1)) x y optListCmp → ∃ w,
      Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧ LF R w := by
    intro e
    obtain ⟨r, hr, okr, -⟩ := diff3_ok (fun _ h => h.elim) spec _ y wy (fun _ h => h) x wx
    exact ⟨r, by rw [e, hr], okr⟩
  have viaBare : Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) =
      Elixir.Module.Types.Descr.«list_difference/2» x y → ∃ w,
      Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧ LF R w := by
    intro e
    obtain ⟨w, run, ww, -, -⟩ := nl_bare_diff (ef.baseR rE rT) wx wy
    exact ⟨w, by rw [e]; simpa [Elixir.Module.Types.Descr.«bare_difference/3»] using run (D (n + 1)), ww⟩
  have same : ∀ {k a b : Term}, x = .tuple #[k, a, b] → compareExact (fuel y x) y x = .eq → ∃ w,
      Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧ LF R w := by
    rintro k a b rfl e
    exact ⟨_, opt_list_same e, Bdd.bot⟩
  by_cases tx : ∃ k, x = .tuple #[k, .atom "term", .atom "term"]
  · obtain ⟨k, rfl⟩ := tx
    by_cases e : compareExact (fuel y (.tuple #[k, .atom "term", .atom "term"])) y (.tuple #[k, .atom "term", .atom "term"]) = .eq
    · exact same rfl e
    obtain ⟨k', rfl⟩ := leaf_int wx
    obtain ⟨r, hr, okr, -⟩ := neg_ok wy
    exact ⟨r, by rw [opt_list_top, ite_eq_right e, hr], okr _ wy⟩
  have nt : ∀ k, x ≠ .tuple #[k, .atom "term", .atom "term"] := fun k e => tx ⟨k, e⟩
  by_cases leaves : (∃ k a b, x = .tuple #[k, a, b]) ∧ ∃ k a b, y = .tuple #[k, a, b]
  rotate_left
  · exact viaDiff3 (opt_list_other nt leaves)
  obtain ⟨⟨k₁, l₁, t₁, rfl⟩, ⟨k₂, l₂, t₂, rfl⟩⟩ := leaves
  obtain ⟨k₁, rfl⟩ := leaf_int wx
  obtain ⟨k₂, rfl⟩ := leaf_int wy
  obtain ⟨k₁', l₁', t₁', e₁, hl₁', ht₁'⟩ := Bdd.leaf_iff.mp wx₀
  obtain ⟨-, e₁₂, e₁₃⟩ := tuple3_inj e₁
  subst e₁₂ e₁₃
  obtain ⟨k₂', l₂', t₂', e₂, hl₂', ht₂'⟩ := Bdd.leaf_iff.mp wy₀
  obtain ⟨-, e₂₂, e₂₃⟩ := tuple3_inj e₂
  subst e₂₂ e₂₃
  have hl₁ := rE (inR hl₁')
  have ht₁ := rE (inR ht₁')
  have hl₂ := rE (inR hl₂')
  have ht₂ := rE (inR ht₂')
  have ntop : ¬(l₁ = .atom "term" ∧ t₁ = .atom "term") := fun ⟨a, b⟩ => nt _ (by rw [a, b])
  by_cases e : compareExact (fuel (.tuple #[.integer k₂, l₂, t₂]) (.tuple #[.integer k₁, l₁, t₁])) (.tuple #[.integer k₂, l₂, t₂]) (.tuple #[.integer k₁, l₁, t₁]) = .eq
  · exact same rfl e
  obtain ⟨c₁, hc₁, -⟩ := ef.sub hl₁ hl₂
  obtain ⟨c₂, hc₂, -⟩ := ef.sub ht₁ ht₂
  have r₁ := hc₁ (n + 1) (by omega)
  have r₂ := hc₂ (n + 1) (by omega)
  obtain ⟨L₁, L₂, L₃, L₄⟩ := opt_list_leaves (d := D (n + 1)) (S := .map S) (k₁ := .integer k₁) (k₂ := .integer k₂)
    (t₂ := t₂) ntop e
  cases c₁
  · exact viaDiff3 (L₁ r₁)
  cases c₂
  · rcases opt_bdd_seen_map S (.atom "list_difference") (.tuple #[.integer k₁, l₁, t₁])
        (.tuple #[.integer k₂, l₂, t₂]) with seen | ⟨S', ok⟩
    · exact viaBare (L₃ r₁ r₂ seen)
    obtain ⟨c, hc, run, -⟩ := (oe _ _ S' (Bdd.leaf_iff.mp px) (Bdd.leaf_iff.mp py) ok).opt_diff ht₁' ht₂'
      (show K ≤ n + 1 by omega)
    obtain ⟨k, leaf⟩ := nl_leaf_new ef hl₁ (rE hc)
    exact ⟨.tuple #[.integer k, l₁, c], by rw [L₄ _ r₁ r₂ ok, run]; exact leaf,
      Bdd.leaf_iff.mpr ⟨k, l₁, c, rfl, inR hl₁', hc⟩⟩
  · exact ⟨.atom "bdd_bot", L₂ r₁ r₂, Bdd.bot⟩

end

section
variable {E Ein R : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
  (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
include ef inR rE

/-- `opt_map_union_strategy/5` on literals of value maps, with the merged field in the class of the elements'
unions. -/
theorem strat_valC {m : Nat} (hm : K ≤ m) {sub : Term}
    (hsub : SubOk E den (D m) sub) {t₁ t₂ : String} (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {l₁ l₂ : List (Term × Term)} (s₁₀ : FieldsV Ein l₁) (s₂₀ : FieldsV Ein l₂)
    (e₁ : ElemFields Ein l₁) (e₂ : ElemFields Ein l₂) (S : List (Term × Term)) (oa : OptUAt Ein Ein R V den K S) :
    ∃ st, Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (D m) (fieldsTerm l₁) (fieldsTerm l₂) (.atom t₁)
      (.atom t₂) (.atom "all_equal") sub = .ok st ∧ StratM R den m S t₁ t₂ l₁ l₂ st := by
  have s₁ := FieldsV.mono (fun _ h => rE (inR h)) s₁₀
  have s₂ := FieldsV.mono (fun _ h => rE (inR h)) s₂₀
  have s₁R := FieldsV.mono (fun _ h => inR h) s₁₀
  obtain ⟨st, run, mres⟩ := mwalk ef hsub t₁ t₂ g₁ g₂ _ l₁ l₂ [] [] (.atom "all_equal") (Nat.le_refl _)
    (by simpa using s₁) (by simpa using s₂) (by simp) (Or.inl ⟨rfl, fun s tag o => Iff.rfl⟩)
  simp only [List.nil_append] at mres
  refine ⟨st, by simpa using run, ?_⟩
  · rcases mres with ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, la₁, la₂, eqv⟩ | ⟨rfl, sub⟩ | ⟨rfl, sub⟩ | rfl
    · subst et
      obtain ⟨x₁, mx₁, ex₁⟩ := lookup_mem la₁
      obtain ⟨x₂, mx₂, ex₂⟩ := lookup_mem la₂
      obtain ⟨u₁, o₁, eu₁, hu₁⟩ := e₁ x₁ mx₁
      obtain ⟨u₂, o₂, eu₂, hu₂⟩ := e₂ x₂ mx₂
      rw [ex₁] at eu₁
      rw [ex₂] at eu₂
      obtain ⟨t, ht, runF, semF⟩ := field_opt_union_valU (show K ≤ m by omega) eu₁ eu₂ hu₁ hu₂ S oa
      obtain ⟨l', runS, sl', mem, look⟩ := store_val a ⟨t, o₁ || o₂, rfl, ht⟩ s₁R
      obtain ⟨l'', runS', len⟩ := store_len a ⟨t, o₁ || o₂, rfl, ht⟩ s₁R (by rw [la₁]; rfl)
      have ll : l' = l'' := by rw [runS] at runS'; exact fieldsTerm_inj (Except.ok.inj runS')
      subst ll
      refine Or.inl ⟨_, _, _, _, l', rfl, runF, runS, sl', fun e me => ?_, len,
        ⟨a, rfl, by rw [la₁]; simp, fun s' ne => by rw [look s', ite_eq_right ne]⟩, fun w => ?_⟩
      · rcases mem e me with rfl | me
        · exact ⟨t, _, rfl, ht⟩
        · obtain ⟨t', o', h', ht'⟩ := e₁ e me
          exact ⟨t', o', h', inR ht'⟩
      · have fs : ∀ s o, FSem den (.atom t₁) l' s o ↔ if a = s then FieldSem den (.tuple #[t, boolAtom (o₁ || o₂)]) o
            else FSem den (.atom t₁) l₁ s o := by
          intro s o
          unfold FSem TagSem
          rw [look s]
          by_cases e : a = s <;> simp [e]
        have at₁ : ∀ o, FSem den (.atom t₁) l₁ a o ↔ FieldSem den p₁ o := fun o => by unfold FSem TagSem; rw [la₁]
        have at₂ : ∀ o, FSem den (.atom t₁) l₂ a o ↔ FieldSem den p₂ o := fun o => by unfold FSem TagSem; rw [la₂]
        constructor
        · intro h
          have ha := (fs a (w (.atom a))).mp (h a)
          rw [ite_eq_left rfl, semF] at ha
          rcases ha with ha | ha
          · left
            refine ⟨fun s => ?_, h.doms⟩
            by_cases e : a = s
            · subst e; exact (at₁ _).mpr ha
            · have := (fs s (w (.atom s))).mp (h s); rwa [ite_eq_right e] at this
          · right
            refine ⟨fun s => ?_, h.doms⟩
            by_cases e : a = s
            · subst e; exact (at₂ _).mpr ha
            · have := (fs s (w (.atom s))).mp (h s); rw [ite_eq_right e] at this
              exact (eqv s (Ne.symm e) t₁ (w (.atom s))).mp this
        · intro h
          refine ⟨fun s => ?_, fun k i => h.elim (fun h => h.doms k i) (fun h => h.doms k i)⟩
          rw [fs]
          by_cases e : a = s
          · subst e; rw [ite_eq_left rfl, semF]
            rcases h with h | h
            · exact Or.inl ((at₁ _).mp (h a))
            · exact Or.inr ((at₂ _).mp (h a))
          · rw [ite_eq_right e]
            rcases h with h | h
            · exact h s
            · exact (eqv s (Ne.symm e) t₁ (w (.atom s))).mpr (h s)
    · obtain ⟨v⟩ := ef.inhabited
      exact Or.inr (Or.inl ⟨rfl, fun w h₁ => msem_of_atoms v (fun s o => sub s o) h₁⟩)
    · obtain ⟨v⟩ := ef.inhabited
      exact Or.inr (Or.inr (Or.inl ⟨rfl, fun w h₂ => msem_of_atoms v (fun s o => sub s o) h₂⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Optimized unions of map types: their literals are kept, or merge one into the other at one key with the
elements' union there. -/
theorem opt_map_union_semC {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (hx₀ : MField Ein x) (hy₀ : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein R V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField R r := by
  have up : ∀ t, MLit Ein t → MLit R t := fun _ => MLit.mono fun _ => inR
  have upE : ∀ t, MLit R t → MLit E t := fun _ => MLit.mono fun _ => rE
  have hx : MField R x := OField.mono up hx₀
  have hy : MField R y := OField.mono up hy₀
  obtain ⟨r₀, run₀, f₀, -, -⟩ := map_union_field (den := den) hx hy
  by_cases leaves : (∃ a b c, x = .tuple #[a, b, c]) ∧ (∃ a b c, y = .tuple #[a, b, c])
  · obtain ⟨⟨a₁, b₁, c₁, rfl⟩, ⟨a₂, b₂, c₂, rfl⟩⟩ := leaves
    obtain ⟨k₁, l₁, rfl, rfl, g₁₀, s₁₀, el₁⟩ := leafE hx₀
    obtain ⟨k₂, l₂, rfl, rfl, g₂₀, s₂₀, el₂⟩ := leafE hy₀
    by_cases n₁ : b₁ = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      exact ⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, hx⟩
    by_cases n₂ : b₂ = .atom "open" ∧ l₂ = []
    · obtain ⟨rfl, rfl⟩ := n₂
      refine ⟨_, ?_, hy⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · simp_all
      · rename_i h; exact (h (.integer k₂) (by simp [fieldsTerm, Term.list])).elim
    have w₁ : Bdd (MLit R) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) :=
      hx.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have w₂ : Bdd (MLit R) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) :=
      hy.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e
    by_cases same : compareExact (fuel (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁])) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) = .eq
    · refine ⟨_, ?_, hx⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_left (by simpa using same)]
      rfl
    rcases opt_bdd_seen_map S (.atom "map_union") (.tuple #[.integer k₁, b₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
    · refine ⟨r₀, ?_, f₀⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [seen, run₀]
    by_cases atoms : ¬∃ t₁ t₂ : String, b₁ = .atom t₁ ∧ b₂ = .atom t₂
    · refine ⟨r₀, ?_, f₀⟩
      rw [← run₀, map_union_bdd (not_top_of_ok w₁ mlit_not) (not_top_of_ok w₂ mlit_not)]
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, atoms_guard g₁₀ g₂₀ atoms]
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    have g₁ := g₁₀.of_atom
    have g₂ := g₂₀.of_atom
    obtain ⟨st, run, strat⟩ := strat_valC ef inR rE (m := m) (by omega) (field_sub_ok ef (m := m) (by omega)) g₁ g₂
      s₁₀ s₂₀ (fieldsV_elem s₁₀) (fieldsV_elem s₂₀) S'
      (oe _ _ S' (Bdd.leaf_iff.mp (hx₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e))
        (Bdd.leaf_iff.mp (hy₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e)) ok)
    rcases strat with ⟨key, v₁, v₂, f, l, rfl, rf, rs, sl, el, sem⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl
    · obtain ⟨len, ⟨s, rfl, ls, look⟩, -⟩ := sem
      obtain ⟨k, hk, key⟩ := leaf_new_key t₁ g₁ (l.map fun e => .tuple #[e.1, e.2])
      refine ⟨.tuple #[.integer k, .atom t₁, fieldsTerm l], ?_, leaf_field (TagV.atom g₁) sl key⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom t₁) (fieldsTerm l) =
          .ok (.tuple #[.integer k, .atom t₁, fieldsTerm l]) := hk
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, rf, rs, hk']
    · refine ⟨_, ?_, hy⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
    · refine ⟨_, ?_, hx⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
    · obtain ⟨r, hr, okr, -⟩ := union_ok w₁ w₂
      refine ⟨r, ?_, Or.inr (okr _ w₁ w₂)⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, hr]
  -- A leaf and a node: the node is walked to unite the leaf into it.
  have walk : ∀ {a b : Term}, MField R a → Bdd (MLit R) b → (∃ (k : Int) (tg f : Term), a = .tuple #[.integer k, tg, f]) →
      (∃ h lit c u e, b = .tuple #[h, lit, c, u, e]) →
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) a b (.map S) = .ok r ∧ MField R r) ∧
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) b a (.map S) = .ok r ∧ MField R r) := by
    rintro a b ha wb ⟨k, tag, f, rfl⟩ ⟨h, lit, c, u, e, rfl⟩
    obtain ⟨k, l₁, ek, rfl, g₁, s₁, el₁⟩ := leafE ha
    cases ek
    by_cases n₁ : tag = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      simp only [fieldsTerm, Term.list, List.map] at ha ⊢
      refine ⟨⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, ha⟩, ⟨_, ?_, ha⟩⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · exfalso; simp_all
      · simp_all [pure, Except.pure]
      · rename_i h₂; exact (h₂ _ rfl).elim
    have wa : Bdd (MLit R) (.tuple #[.integer k, tag, fieldsTerm l₁]) :=
      ha.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have ma := Bdd.leaf_iff.mp wa
    obtain ⟨r, run, keep, -⟩ := union_leaf_spec (d := D m)
      (fn := .function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) (Q := MLit E)
      (R := fun _ => False) (fun _ h => h.elim) ⟨k, _, _, rfl⟩
      (fun a' ma' la' => by
        obtain ⟨r, run, hr⟩ := map_union_leaf_spec (den := den) ef (m := m) (by omega) (upE _ ma) a' ma' la'
        refine ⟨r, run, ?_⟩
        rcases hr with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h, fun _ h => h.elim⟩)
        · exact Or.inr (Or.inr ⟨h, fun _ h => h.elim⟩)) _ _ wb (fun t h => upE t h)
    have wr := keep _ wb ma
    exact ⟨⟨r, by rw [opt_map_union_leaf_node _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr⟩,
      ⟨r, by rw [opt_map_union_node_leaf _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr⟩⟩
  by_cases ln : (∃ (k : Int) (tg f : Term), x = .tuple #[.integer k, tg, f]) ∧ ∃ h lit c u e, y = .tuple #[h, lit, c, u, e]
  · exact (walk hx (hy.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := ln.2; simp at e) ln.1 ln.2).1
  by_cases nl : (∃ h lit c u e, x = .tuple #[h, lit, c, u, e]) ∧ ∃ (k : Int) (tg f : Term), y = .tuple #[.integer k, tg, f]
  · exact (walk hy (hx.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := nl.1; simp at e) nl.2 nl.1).2
  have leafI : ∀ {z : Term}, MField R z → (∃ a b c, z = .tuple #[a, b, c]) → ∃ (k : Int) (tg f : Term), z = .tuple #[.integer k, tg, f] := by
    rintro z hz ⟨a, b, c, rfl⟩
    obtain ⟨k, l, rfl, -⟩ := leafE hz
    exact ⟨k, b, c, rfl⟩
  refine ⟨r₀, ?_, f₀⟩
  rw [opt_map_union_fallback _ _ _ _ (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e => leaves ⟨h, a, b, c, e⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e f ey => ln ⟨leafI hx h, a, b, c, e, f, ey⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, y = .tuple #[a, b, c]
      · exact Or.inl fun a b c e f ex => nl ⟨⟨a, b, c, e, f, ex⟩, leafI hy h⟩
      · exact Or.inr fun a b c e => h ⟨a, b, c, e⟩)]
  exact run₀

end

end Elixir.STTDescrProofsTest.Nest
