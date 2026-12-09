module

public import Erlang.program
public import RecHashDescr

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Termination of emptiness checks by induction on the keys of a finite universe that the seen set has not seen
yet: every check either finds its key seen and stops, or adds a key of the universe, leaving fewer to see. -/

/-- Strong induction on how many keys of `U` a seen set has not seen. -/
theorem seen_induction (U : List Term) {Good : List (Term × Term) → Prop}
    (step : ∀ S, (∀ S', left U S' < left U S → Good S') → Good S) : ∀ S, Good S := by
  suffices h : ∀ n S, left U S ≤ n → Good S from fun S => h _ S (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro S hS; exact step S fun S' h => absurd h (by omega)
  | succ n ih => intro S hS; exact step S fun S' h => ih S' (by omega)

/-- Putting a key of the universe that is not seen yet leaves fewer keys to see. -/
theorem put_left {U : List Term} {S S' : List (Term × Term)} {k : Term} (mk : k ∈ U)
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel k e.1) k e.1 = .eq)) = Bool.false)
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S')) : left U S' < left U S := by
  simp only [Erlang.maps.«put/3», Except.ok.injEq, Term.map.injEq] at put
  subst put
  rw [mapPut_fresh fresh]
  exact left_lt mk fresh

/-- Seen sets with fewer keys of `U` left than `S`. -/
def Below (U : List Term) (S : List (Term × Term)) (S' : List (Term × Term)) : Prop := left U S' < left U S

/-- What seen sets with fewer keys left decide gives element types that decide their emptiness there. -/
theorem elemOk_below {E : Term → Prop} {K : Nat} (U : List Term) (S : List (Term × Term))
    (hterm : E (.atom "term"))
    (hinter : ∀ {a b}, E a → E b → ∃ c, E c ∧ ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c)
    (hnone : E (.map [])) (hpos : 1 ≤ K)
    (IH : ∀ S', left U S' < left U S →
      (∀ a, E a → ∃ b : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S') = .ok (boolAtom b)) ∧
      (∀ a b, E a → E b → ∃ s : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S') = .ok (boolAtom s)) ∧
      (∀ a b, E a → E b → ∃ s : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S') = .ok (boolAtom s))) :
    ElemOk E K (Below U S) :=
  ⟨hterm, hinter, fun ha S' h => (IH S' h.holds).1 _ ha, hnone, hpos,
    fun ha hb S' h => (IH S' h.holds).2.1 _ _ ha hb, fun ha hb S' h => (IH S' h.holds).2.2 _ _ ha hb⟩

/-! Seen sets below a seen set stay below it when walks put more keys. -/

theorem seenK_mapPut (k v : Term) : ∀ (S : List (Term × Term)) (x : Term), seenK S x = Bool.true →
    seenK (mapPut k v S) x = Bool.true
  | [], x, h => by simp [seenK] at h
  | e :: rest, x, h => by
    simp only [mapPut]
    split
    · simpa [seenK] using h
    · simp only [seenK, List.any_cons, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (seenK_mapPut k v rest x h)

theorem put_le {U : List Term} {S S' : List (Term × Term)} {k : Term}
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S')) : left U S' ≤ left U S := by
  simp only [Erlang.maps.«put/3», Except.ok.injEq, Term.map.injEq] at put
  subst put
  unfold left
  refine List.countP_mono_left fun x _ h => ?_
  simp only [Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
  cases hs : seenK S x
  · rfl
  · rw [seenK_mapPut k _ S x hs] at h; cases h

/-- Seen sets below `S₀` stay below it after any put. -/
theorem below_put {U : List Term} {S₀ S S' : List (Term × Term)} {k : Term} (h : SeenP (Below U S₀) S)
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S')) : SeenP (Below U S₀) S' :=
  ⟨Nat.lt_of_le_of_lt (put_le put) h.holds⟩

/-- A fresh key of the universe put at `S₀` gives a seen set below it. -/
theorem below_fresh {U : List Term} {S₀ S' : List (Term × Term)} {k : Term} (mk : k ∈ U)
    (fresh : seenK S₀ k = Bool.false)
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S₀) = .ok (.map S')) : SeenP (Below U S₀) S' :=
  ⟨put_left mk fresh put⟩

/-- Seen-set predicates that every put keeps. -/
def Down (P : List (Term × Term) → Prop) : Prop :=
  ∀ (S S' : List (Term × Term)) (k : Term), SeenP P S →
    Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S') → SeenP P S'

theorem below_down (U : List Term) (S₀ : List (Term × Term)) : Down (Below U S₀) :=
  fun _ _ _ h put => below_put h put

section
variable {E Dm : Term → Prop} {K : Nat} {P : List (Term × Term) → Prop}

/-- Domains of function types, as `domOk` builds them, at the seen sets `P` allows when puts keep `P`. -/
theorem domOkP (ops : ElemOk E K P) (dops : ElemDiff E K) (fops : ElemFun E K P) (hnone : E (.map []))
    (tail : TailOk E) (hD : Down P) : DomOk (TupC E) E (K + 3) P := by
  have hterm := ops.term
  refine ⟨fun l hl => ?_, ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩,
    fun q h => by simp [mapLookup] at h⟩, fun ⟨X, e, _⟩ => ⟨X, e⟩, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_,
    fun {a b} ha hb => ?_, fun {a} ha S hS => ?_, fun {a b} ha hb S hS => ?_⟩
  · obtain ⟨k, run⟩ := args_domainG l fun e me => fops.static (hl e me)
    have look : ∀ q, mapLookup [(Term.atom "tuple", Term.tuple #[.integer k, .atom "closed", Term.list l])] q =
        if compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq then some (.tuple #[.integer k, .atom "closed", Term.list l])
        else Option.none := by
      intro q; by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq <;> simp [mapLookup, e]
    refine ⟨_, ⟨_, rfl, ⟨fun q h => ?_, fun name w h => ?_⟩, fun q h => ?_⟩, run⟩
    · rw [look] at h; split at h
      · rename_i e; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((compareExact_eq_atom _ _).mp e)))))
      · simp at h
    · rw [look] at h; split at h
      · rename_i e
        simp only [atom_compareExact_eq, Term.atom.injEq] at e
        subst e
        simp at h; subst h
        exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Bdd.leaf_iff.mpr
          ⟨⟨k, "closed", l, rfl, Or.inr rfl, hl⟩, fun ⟨_, e⟩ => by simp at e⟩)⟩))
      · simp at h
    · rw [look] at h; split at h
      · rename_i e; exact (compareExact_eq_atom _ _).mp e
      · simp at h
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨B, rfl, nB, tB⟩ := hb
    obtain ⟨U, run, nU, keys⟩ := nest_union A B nA nB
    exact ⟨_, ⟨U, rfl, nU, fun q h => (keys q h).elim (tA q) (tB q)⟩, fun m hm => run m (by omega)⟩
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨B, rfl, nB, -⟩ := hb
    obtain ⟨C, run, nC, keys⟩ := nest_inter A B nA nB
    exact ⟨_, ⟨C, rfl, nC, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega)⟩
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨B, rfl, nB, -⟩ := hb
    obtain ⟨C, run, nC, keys⟩ := nest_diff_fold hterm (.map A) A B nA nB (Or.inl rfl)
    exact ⟨_, ⟨C, rfl, nC, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega)⟩
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨b, hb⟩ := nest_empty ops dops hnone tail nA S ⟨Bool.false, fun w h => by
      have := tA _ (by rw [h]; rfl); simp at this⟩ ⟨Bool.false, fun w h => by
      have := tA _ (by rw [h]; rfl); simp at this⟩ (fun _ _ _ _ _ S' put => hD S S' _ hS put)
    exact ⟨b, fun m hm => hb m (by omega)⟩
  · obtain ⟨A, rfl, nA, tA⟩ := ha
    obtain ⟨B, rfl, nB, -⟩ := hb
    have tupleEmpty : ∀ x, NField E "tuple" x →
        BoolAt (K + 1) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom "tuple") x (.map S)) := by
      intro x hx
      have fx : OField (TupleOk E) x := by
        rcases hx with ⟨n, -⟩ | ⟨e, -⟩ | ⟨-, fx⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd rfl n
        all_goals first | exact fx | simp at e
      obtain ⟨b, hb⟩ := tuple_total ops dops S fx (fun _ S' put => hD S S' _ hS put)
      exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m hm⟩
    obtain ⟨b, hb⟩ := static_sub_maps (K + 1) A B (.map S) nA.static (fun e me y hy => by
        have hx := mapLookup_of_mem_mapEntries me
        have key := tA e.1 (by rw [hx]; rfl)
        rw [key] at hx hy ⊢
        obtain ⟨r, run, k⟩ := nfield_diff hterm (nA.fields _ _ hx) (nB.fields _ _ hy)
        exact ⟨r, fun m hm => by obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact run n,
          fun kk => tupleEmpty r (k kk)⟩)
      (fun e me _ => by
        have hx := mapLookup_of_mem_mapEntries me
        have key := tA e.1 (by rw [hx]; rfl)
        rw [key] at hx ⊢
        exact tupleEmpty e.2 (nA.fields _ _ hx))
    exact ⟨b, fun m hm => hb m (by omega)⟩

/-- The keys the emptiness walk of the field `name` puts, when not seen yet, give seen sets `P` allows. -/
def KeysP (P : List (Term × Term) → Prop) (S : List (Term × Term)) (name : String) (x : Term) : Prop :=
  ((name = "tuple" ∨ name = "map" ∨ name = "list") → seenK S (.cons (.atom name) x) = Bool.false → ∀ S',
    Erlang.maps.«put/3» (.cons (.atom name) x) (.atom "true") (.map S) = .ok (.map S') → SeenP P S') ∧
  (name = "fun" → ∀ k b, FunKey x k b → seenK S (.cons k b) = Bool.false →
    SeenP P (mapPut (.cons k b) (.atom "true") S))

/-- Fields of nested types decide their emptiness, at the seen sets their walks allow. -/
theorem nfield_emptyP {J : Nat} (ops : ElemOk E K P) (dops : ElemDiff E K) (jops : ElemDisj E K P)
    (fj : ElemDisj E J P) (hJ : J + 3 ≤ K) (fops : ElemFun E K P) (dm : DomOk Dm E K P)
    (hnone : E (.map [])) (tail : TailOk E) {name : String} {x : Term} (hx : NField E name x)
    (S : List (Term × Term)) (hK : KeysP P S name x) :
    BoolAt (K + 5) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S)) := by
  rcases hx with ⟨nt, nm, nl, nf, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩
  · rcases fx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨nb, na, tx⟩
    · exact ⟨Bool.false, fun m _ => by dsimp only; rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl⟩
    · exact ⟨Bool.false, fun m _ => by dsimp only; rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl⟩
    · simp [topValue] at tx
  · obtain ⟨b, hb⟩ := fun_total ops dops fops fj hJ dm hnone fx S (hK.2 rfl)
    exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m hm⟩
  · obtain ⟨b, hb⟩ := tuple_total ops dops S fx (hK.1 (Or.inl rfl))
    exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m (by omega)⟩
  · obtain ⟨b, hb⟩ := map_total ops dops jops S fx (hK.1 (Or.inr (Or.inl rfl)))
    exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m (by omega)⟩
  · obtain ⟨b, hb⟩ := list_total ops dops tail S fx (hK.1 (Or.inr (Or.inr rfl)))
    exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty_key?/3»; exact hb m (by omega)⟩


/-- Disjointness walks of BDDs, as `bdd_disjoint_total`, asking for their lines only at the seen set they put their
key in, when it is not seen yet. -/
theorem bdd_disjoint_totalP (kind top0 : Term) (Kb : Nat) (Inv L : Term → Prop)
    (htop : Elixir.Module.Types.Descr.«bdd_line_top/1» kind = .ok top0) (hInv : Inv top0)
    (S : List (Term × Term)) {x y : Term}
    (inter : seenK S (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) = Bool.false → ∀ S',
      Erlang.maps.«put/3» (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) (.atom "true") (.map S) = .ok (.map S') →
      ∀ p t, Inv p → L t →
      (∀ m, Kb ≤ m → Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) kind p t (.map S') = .ok (.atom "empty")) ∨
        ∃ p', Inv p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          ∀ m, Kb ≤ m → Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) kind p t (.map S') = .ok p')
    (line : seenK S (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) = Bool.false → ∀ S',
      Erlang.maps.«put/3» (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) (.atom "true") (.map S) = .ok (.map S') →
      ∀ p negs, Inv p → (∀ t ∈ negs, L t) →
      BoolAt Kb (fun m => Elixir.Module.Types.Descr.«bdd_line_empty?/4» (D m) kind p (Term.list negs) (.map S')))
    {okx oky : Term → Prop} (wx : Bdd okx x) (lx : ∀ t, okx t → L t)
    (wy : Bdd oky y) (ly : ∀ t, oky t → L t)
    (same : BoolAt Kb (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) kind x (.map S))) :
    BoolAt Kb (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) kind x y (.map S)) := by
  by_cases xb : x = .atom "bdd_bot"
  · subst xb
    exact ⟨Bool.true, fun m _ => by dsimp only; unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; rfl⟩
  by_cases yb : y = .atom "bdd_bot"
  · subst yb
    refine ⟨Bool.true, fun m _ => ?_⟩
    dsimp only
    unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
    split <;> simp_all [boolAtom]
  have unfold3 : ∀ m (g : Except Exception Term → Prop),
      g (if compareExact (fuel y x) y x = .eq then Elixir.Module.Types.Descr.«empty_key?/3» (D m) kind x (.map S)
        else Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) kind x y (.map S)) →
      g (Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) kind x y (.map S)) := by
    intro m g h
    by_cases e : compareExact (fuel y x) y x = .eq
    · rw [if_pos e] at h
      unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
      split
      · exact absurd rfl xb
      · exact absurd rfl yb
      · simpa [Erlang.erlang.«=:=/2», Lynx.Except.guard, e, Term.true] using h
    · rwa [if_neg e] at h
  by_cases e : compareExact (fuel y x) y x = .eq
  · obtain ⟨b, hb⟩ := same
    exact ⟨b, fun m hm => by dsimp only; exact unfold3 m (· = _) (by rw [if_pos e]; exact hb m hm)⟩
  by_cases seen : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) e.1) (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) e.1 = .eq)) = Bool.true
  · exact ⟨Bool.true, fun m _ => by
      dsimp only
      unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
      split
      · exact absurd rfl xb
      · exact absurd rfl yb
      · simp [Erlang.erlang.«=:=/2», Lynx.Except.guard, e, Term.false, Erlang.erlang.«is_map_key/2», seen,
          Term.true, boolAtom]⟩
  have fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) e.1) (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) e.1 = .eq)) = Bool.false := by
    simpa using seen
  obtain ⟨S', put⟩ : ∃ S', Erlang.maps.«put/3» (.cons (.tuple #[.atom "disjoint", kind]) (.cons x y)) (.atom "true")
      (.map S) = .ok (.map S') := by
    simp [Erlang.maps.«put/3»]
  have walkY : ∀ p negs, Inv p → (∀ t ∈ negs, L t) →
      BoolAt Kb (fun m => Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) kind p (Term.list negs)
        (.atom "bdd_top") y (.map S')) := by
    intro p negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt
      obtain ⟨b, hb⟩ := line fresh S' put p negs hp hn
      exact ⟨b, fun m hm => by dsimp only; rw [lines_top]; exact hb m hm⟩
    · obtain ⟨b, hb⟩ := lines_total kind Kb S' Inv L (inter fresh S' put) (line fresh S' put) wy ly p negs hp hn
      exact ⟨b, fun m hm => by dsimp only; rw [lines_top_next _ _ _ _ _ _ yt]; exact hb m hm⟩
  have walkXY : BoolAt Kb (fun m => Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) kind top0 .nil x
      y (.map S')) := by
    have := lines_total_next kind y Kb S' Inv L (inter fresh S' put) walkY wx lx top0 [] hInv (by simp)
    simpa [Term.list] using this
  obtain ⟨b, hb⟩ := walkXY
  refine ⟨b, fun m hm => ?_⟩
  dsimp only
  unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
  split
  · exact absurd rfl xb
  · exact absurd rfl yb
  · simp [Erlang.erlang.«=:=/2», Lynx.Except.guard, e, Term.false, Erlang.erlang.«is_map_key/2», fresh, put, htop]
    exact hb m hm

/-- Fields of nested types decide their disjointness, at the seen sets their walks allow. -/
theorem nfield_disjointP {J : Nat} (ops : ElemOk E K P) (dops : ElemDiff E K) (jops : ElemDisj E K P)
    (fj : ElemDisj E J P) (hJ : J + 3 ≤ K) (fops : ElemFun E K P)
    (dm : DomOk Dm E K P) (hnone : E (.map [])) (tail : TailOk E) {name : String} {x y : Term} (hx : NField E name x)
    (hy : NField E name y) (nm : name = "map" ∨ name = "tuple" ∨ name = "list") (S : List (Term × Term))
    (hK : KeysP P S name x)
    (hd : seenK S (.cons (.tuple #[.atom "disjoint", .atom name]) (.cons x y)) = Bool.false → ∀ S',
      Erlang.maps.«put/3» (.cons (.tuple #[.atom "disjoint", .atom name]) (.cons x y)) (.atom "true") (.map S) =
        .ok (.map S') → SeenP P S') :
    BoolAt (K + 5) (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S)) := by
  have same := nfield_emptyP ops dops jops fj hJ fops dm hnone tail hx S hK
  rcases hx with ⟨nt, nm', nl, -, -⟩ | ⟨rfl, -⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩ | ⟨rfl, fx⟩
  · rcases nm with rfl | rfl | rfl <;> simp_all
  · simp at nm
  · have fy : OField (TupleOk E) y := by
      rcases hy with h | ⟨e, -⟩ | ⟨-, fy⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> first | exact fy | simp_all
    have wl : ∀ {w}, OField (TupleOk E) w → Bdd (TupleLit E) w := fun {w} f => by
      rcases f with ⟨k, rfl⟩ | wx
      · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
      · exact wx.mono fun _ h => h.1
    refine bdd_disjoint_totalP (.atom "tuple") (.tuple #[.atom "open", .nil]) (K + 5) (TuplePos E) (TupleLit E) rfl
      ⟨"open", [], rfl, Or.inl rfl, by simp⟩ S (fun fr S' put p t hp ht => ?_) (fun fr S' put p negs hp hn => ?_) (wl fx)
      (fun _ h => h) (wl fy) (fun _ h => h) same
    · haveI := hd fr S' put
      simp only [line_inter_tuple]
      rcases line_ok ops hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m _ (by omega)
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m _ (by omega)⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · haveI := hd fr S' put
      obtain ⟨tag, l, rfl, -, el⟩ := hp
      obtain ⟨b, hb⟩ := line_seen_total (tag := tag) ops dops S' el hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_tuple]; exact hb m (by omega)⟩
  · have fy : OField (MapOk E) y := by
      rcases hy with h | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fy⟩ | ⟨e, -⟩ <;> first | exact fy | simp_all
    have wl : ∀ {w}, OField (MapOk E) w → Bdd (MapLit E) w := fun {w} f => by
      rcases f with ⟨k, rfl⟩ | wx
      · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, MapTag.atom_open, by simp⟩
      · exact wx.mono fun _ h => h.1
    refine bdd_disjoint_totalP (.atom "map") (.tuple #[.atom "open", .nil]) (K + 5) (MapPos E) (MapLit E) rfl
      ⟨.atom "open", [], rfl, MapTag.atom_open, by simp⟩ S (fun fr S' put p t hp ht => ?_) (fun fr S' put p negs hp hn => ?_)
      (wl fx) (fun _ h => h) (wl fy) (fun _ h => h) same
    · haveI := hd fr S' put
      simp only [line_inter_map]
      rcases map_line_ok ops S' hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m (by omega)
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m (by omega)⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · haveI := hd fr S' put
      obtain ⟨tag, l, rfl, gt, hl⟩ := hp
      obtain ⟨b, hb⟩ := init_total ops dops jops S' gt hl hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_map]; exact hb m (by omega)⟩
  · have fy : Bdd (LLit E) y := by
      rcases hy with h | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fy⟩ <;> first | exact fy | simp_all
    refine bdd_disjoint_totalP (.atom "list") (.tuple #[.atom "term", .atom "term"]) (K + 5) (ListPos E) (LLit E) rfl
      ⟨_, _, rfl, ops.term, ops.term⟩ S (fun fr S' put p t hp ht => ?_) (fun fr S' put p negs hp hn => ?_) fx (fun _ h => h) fy
      (fun _ h => h) same
    · haveI := hd fr S' put
      simp only [line_inter_list]
      obtain ⟨q, hq, run⟩ := list_line_ok ops hp ht S'
      rcases hq with rfl | hq
      · exact Or.inl fun m hm => run m (by omega)
      · refine Or.inr ⟨q, hq, ?_, fun m hm => run m (by omega)⟩
        obtain ⟨a, b, rfl, -⟩ := hq
        exact ⟨a, b, rfl⟩
    · haveI := hd fr S' put
      obtain ⟨a, b, rfl, ha, hb⟩ := hp
      obtain ⟨bl, hbl⟩ := line_list_total ops dops tail S' ha hb hn
      exact ⟨bl, fun m hm => by dsimp only; rw [line_empty_list]; exact hbl m (by omega)⟩


/-! Nodes of any group: their checks are the checks of their expansions. -/

def IsTriple (n : Term) : Prop := ∃ x y z, n = .tuple #[x, y, z]

/-- How the checks unfold a type into the map `R`: the top type, a map, or a node expanding to either. -/
def Unf (d : Dispatcher) (a : Term) (R : List (Term × Term)) : Prop :=
  (a = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map R)) ∨ a = .map R ∨
    (IsTriple a ∧ ∃ r, Elixir.Module.Types.Descr.«expand_node/1» d a = .ok r ∧
      ((r = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map R)) ∨ r = .map R))

theorem unfold_term (d : Dispatcher) :
    Elixir.Module.Types.Descr.«unfold/1» d (.atom "term") = Elixir.Module.Types.Descr.«unfolded_term/0» := by
  rw [Elixir.Module.Types.Descr.«unfold/1».eq_def]; rfl

theorem gmk_atom (ks : List Term) (s : String) : getMapKeys ks (.atom s) = [] := rfl
theorem gmk_tuple (ks : List Term) (xs : Array Term) : getMapKeys ks (.tuple xs) = [] := rfl

theorem unf_sub3 (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none) (Sm : Term) :
    Elixir.Module.Types.Descr.«subtype?/3» d a b Sm =
      Elixir.Module.Types.Descr.«subtype_static?/3» d (.map A) (.map B) Sm := by
  rw [← sub3_static d (.map A) (.map B) Sm (Or.inr rfl) (Or.inr rfl) sA sB]
  unfold Elixir.Module.Types.Descr.«subtype?/3»
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩ <;>
  rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩ <;>
  (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e)) <;>
  simp [*, unfold_map, unfold_term, Erlang.erlang.«is_map_key/2», any_key, Lynx.Except.andAlso,
    Erlang.erlang.«/=/2»]


theorem unf_edsub (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (nb : b ≠ .atom "term") (sA : mapLookup A (.atom "dynamic") = Option.none)
    (sB : mapLookup B (.atom "dynamic") = Option.none) (Sm : Term) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d a b Sm =
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d (.map A) (.map B) Sm := by
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def,
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
  · exact absurd rfl nb
  all_goals
    rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩ <;>
    (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e)) <;>
    simp [*, unfold_map, unfold_term, gmk_atom, gmk_tuple, getMapKeys_single]


theorem empty_node_seen (d : Dispatcher) {n : Term} (hn : IsTriple n) {S : List (Term × Term)}
    (seen : seenK S n = Bool.true) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d n (.map S) = .ok (.atom "true") := by
  obtain ⟨x, y, z, rfl⟩ := hn
  simp only [seenK] at seen
  rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
  simp [Erlang.erlang.«is_map_key/2», seen, Term.true]

theorem empty_node_fresh (d : Dispatcher) {n r : Term} (hn : IsTriple n) {S S' : List (Term × Term)}
    (fresh : seenK S n = Bool.false) (put : Erlang.maps.«put/3» n (.atom "true") (.map S) = .ok (.map S'))
    (run : Elixir.Module.Types.Descr.«expand_node/1» d n = .ok r) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d n (.map S) = Elixir.Module.Types.Descr.«empty_seen?/2» d r (.map S') := by
  obtain ⟨x, y, z, rfl⟩ := hn
  simp only [seenK] at fresh
  conv => lhs; rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
  simp [Erlang.erlang.«is_map_key/2», fresh, Term.false, put, run]

theorem left_le_nil (U : List Term) (S : List (Term × Term)) : left U S ≤ left U [] := by
  unfold left
  refine List.countP_mono_left fun x _ _ => ?_
  simp [seenK]

/-! The induction step. -/

/-- The keys the emptiness walks of the field `name` put in seen sets lie in the universe `U`. -/
def FieldKeys (U : List Term) (name : String) (x : Term) : Prop :=
  ((name = "tuple" ∨ name = "map" ∨ name = "list") → .cons (.atom name) x ∈ U) ∧
    (name = "fun" → ∀ k b, FunKey x k b → .cons k b ∈ U)

/-- Fields of nested types whose walks put keys of the universe `U`. -/
def FU (E : Term → Prop) (U : List Term) (G : String → Term → Prop) (name : String) (x : Term) : Prop :=
  NField E name x ∧ FieldKeys U name x ∧ G name x

/-- Nested types whose walks put keys of the universe `U`. -/
def NestU (E : Term → Prop) (U : List Term) (G : String → Term → Prop) (M : List (Term × Term)) : Prop :=
  NestFields E M ∧ ∀ name w, mapLookup M (.atom name) = some w → FieldKeys U name w ∧ G name w

/-- Element types over a finite universe of keys `U`: closed under the operations of the walks, the top type,
nested types whose fields put keys of `U`, or nodes of `U` expanding to element types that are the top type or
static maps, at every call depth from `K`. -/
structure TotOk (E : Term → Prop) (U : List Term) (G : String → Term → Prop) (K : Nat) : Prop where
  term : E (.atom "term")
  none : E (.map [])
  pos : 1 ≤ K
  inter : ∀ {a b}, E a → E b → ∃ c, E c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c
  dops : ElemDiff E K
  union : ∀ {a b}, E a → E b → ∃ c, E c ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c
  static : ∀ {a}, E a → StaticG a
  tail : TailOk E
  termKeys : ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧ NestU E U G T
  shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ M, a = .map M ∧ NestU E U G M) ∨
    (IsTriple a ∧ a ∈ U ∧ ∃ r, E r ∧ (r = .atom "term" ∨ ∃ R, r = .map R ∧ NestU E U G R) ∧
      ∀ m, K ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) a = .ok r)
  fdiff : ∀ name x y, FU E U G name x → FU E U G name y → ∃ r, (∀ n,
    Elixir.Module.Types.Descr.«bare_difference/3» (D (n + 1)) (.atom name) x y = .ok r) ∧
      (kept (.atom name, r) = Bool.true → FU E U G name r)
  finter : ∀ name x y, FU E U G name x → FU E U G name y → ∃ r, (∀ n,
    Elixir.Module.Types.Descr.«bare_intersection/3» (D (n + 1)) (.atom name) x y = .ok r) ∧
      (kept (.atom name, r) = Bool.true → FU E U G name r)
  disjKey : ∀ name x y, FU E U G name x → FU E U G name y → (name = "map" ∨ name = "tuple" ∨ name = "list") →
    .cons (.tuple #[.atom "disjoint", .atom name]) (.cons x y) ∈ U

/-- What the checks decide at a seen set: emptiness, subtyping, and disjointness of element types. -/
def Good (E : Term → Prop) (Kd : Nat) (S : List (Term × Term)) : Prop :=
  ∀ a b, E a → E b →
    BoolAt Kd (fun m => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S)) ∧
    BoolAt Kd (fun m => Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S)) ∧
    BoolAt Kd (fun m => Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S)) ∧
    BoolAt Kd (fun m => Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S))


theorem Good.mono {E : Term → Prop} {Kd Kd' : Nat} {S : List (Term × Term)} (g : Good E Kd S) (le : Kd ≤ Kd') :
    Good E Kd' S := fun a b ha hb =>
  let ⟨e, s, gs, dj⟩ := g a b ha hb
  ⟨e.mono le, s.mono le, gs.mono le, dj.mono le⟩

theorem fieldKeys_below {U : List Term} {S₀ : List (Term × Term)} {name : String} {x : Term}
    (hk : FieldKeys U name x) : KeysP (Below U S₀) S₀ name x :=
  ⟨fun nm fr S' put => below_fresh (hk.1 nm) fr put,
    fun nf k b fk fr => below_fresh (hk.2 nf k b fk) fr (by simp [Erlang.maps.«put/3»])⟩

/-- The induction step: what seen sets with fewer keys of `U` left decide, `S₀` decides too, a few call depths
higher. -/
theorem good_step {E : Term → Prop} {U : List Term} {G : String → Term → Prop} {K : Nat} (T : TotOk E U G K) {Kd : Nat} (hKd : K ≤ Kd)
    (S₀ : List (Term × Term)) (IH : ∀ S', left U S' < left U S₀ → Good E Kd S') : Good E (Kd + 14) S₀ := by
  -- What the seen sets below `S₀` decide.
  have ops : ElemOk E Kd (Below U S₀) := elemOk_below U S₀ T.term
    (fun ha hb => let ⟨c, hc, run⟩ := T.inter ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩) T.none
    (by have := T.pos; omega)
    (fun S' h => ⟨fun a ha => IH S' h a a ha ha |>.1, fun a b ha hb => IH S' h a b ha hb |>.2.1,
      fun a b ha hb => IH S' h a b ha hb |>.2.2.1⟩)
  have dops : ElemDiff E Kd := T.dops.mono hKd
  have jops : ElemDisj E Kd (Below U S₀) :=
    ⟨fun ha hb S' h => (IH S' h.holds _ _ ha hb).2.2.2.mono (by omega)⟩
  have noNil : ¬SeenP (Below U S₀) [] := fun h => by
    have := h.holds; have := left_le_nil U S₀; simp only [Below] at *; omega
  have fops : ElemFun E Kd (Below U S₀) :=
    ⟨T.static, fun ha hb => let ⟨c, hc, run⟩ := T.union ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩,
      fun _ _ h => absurd h noNil, fun _ _ h => absurd h noNil⟩
  have dm := domOkP ops dops fops T.none T.tail (below_down U S₀)
  have ops3 := ops.mono (Nat.le_add_right Kd 3)
  have dops3 := dops.mono (Nat.le_add_right Kd 3)
  have jops3 := jops.mono (Nat.le_add_right Kd 3)
  have fops3 := fops.mono (Nat.le_add_right Kd 3)
  -- Fields decide their emptiness and disjointness at `S₀`.
  have fEmpty : ∀ name x, FU E U G name x →
      BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S₀)) :=
    fun name x hx => nfield_emptyP ops3 dops3 jops3 jops (Nat.le_refl _) fops3 dm T.none T.tail hx.1 S₀
      (fieldKeys_below hx.2.1)
  have fDisj : ∀ name x y, (name = "map" ∨ name = "tuple" ∨ name = "list") → FU E U G name x → FU E U G name y →
      BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S₀)) :=
    fun name x y nm hx hy => nfield_disjointP ops3 dops3 jops3 jops (Nat.le_refl _) fops3 dm T.none T.tail hx.1 hy.1
      nm S₀ (fieldKeys_below hx.2.1) (fun fr S' put => below_fresh (T.disjKey name x y hx hy nm) fr put)
  -- Emptiness of nested types at `S₀`.
  have emptyMap : ∀ M, NestU E U G M →
      BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S₀)) := by
    intro M ⟨nM, kM⟩
    have funB : ∃ fb, ∀ w, mapLookup M (.atom "fun") = some w → ∀ m, Kd + 6 + 2 ≤ m →
        Elixir.Module.Types.Descr.«fun_empty?/2» (D m) w (.map S₀) = .ok (boolAtom fb) := by
      cases h : mapLookup M (.atom "fun") with
      | none => exact ⟨Bool.false, fun w hw => by cases hw⟩
      | some w =>
        rcases nM.fields _ w h with ⟨-, -, -, n, -⟩ | ⟨-, f⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd rfl n
        · obtain ⟨fb, hfb⟩ := fun_total ops3 dops3 fops3 jops (Nat.le_refl _) dm T.none f S₀
            ((fieldKeys_below (kM _ _ h).1).2 rfl)
          exact ⟨fb, fun w' hw' m hm => by cases hw'; exact hfb m (by omega)⟩
        all_goals simp at e
    have mapB : ∃ mb, ∀ w, mapLookup M (.atom "map") = some w → ∀ m, Kd + 6 + 2 ≤ m →
        Elixir.Module.Types.Descr.«map_empty?/2» (D m) w (.map S₀) = .ok (boolAtom mb) := by
      cases h : mapLookup M (.atom "map") with
      | none => exact ⟨Bool.false, fun w hw => by cases hw⟩
      | some w =>
        rcases nM.fields _ w h with ⟨-, e, -, -, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, f⟩ | ⟨e, -⟩
        · exact absurd rfl e
        · simp at e
        · simp at e
        · obtain ⟨mb, hmb⟩ := map_total ops3 dops3 jops3 S₀ f
            ((fieldKeys_below (kM _ _ h).1).1 (Or.inr (Or.inl rfl)))
          exact ⟨mb, fun w' hw' m hm => by cases hw'; exact hmb m (by omega)⟩
        · simp at e
    exact nest_empty (ops.mono (Nat.le_add_right Kd 6)) (dops.mono (Nat.le_add_right Kd 6)) T.none T.tail nM S₀
      funB mapB (fun name w nm h fr S' put => (fieldKeys_below (kM name w h).1).1
        (by rcases nm with rfl | rfl <;> simp) fr S' put)
  have empty : ∀ a, E a → BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S₀)) := by
    intro a ha
    rcases T.shape ha with rfl | ⟨M, rfl, nM⟩ | ⟨tr, mU, r, hr, -, run⟩
    · exact ⟨Bool.false, fun m _ => by dsimp only; rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]; rfl⟩
    · exact emptyMap M nM
    · cases seen : seenK S₀ a
      · obtain ⟨S', put⟩ : ∃ S', Erlang.maps.«put/3» a (.atom "true") (.map S₀) = .ok (.map S') := by
          simp [Erlang.maps.«put/3»]
        obtain ⟨b, hb⟩ := (IH S' (put_left mU seen put) r r hr hr).1
        exact ⟨b, fun m hm => by dsimp only; rw [empty_node_fresh _ tr seen put (run m (by omega))]; exact hb m (by omega)⟩
      · exact ⟨Bool.true, fun m _ => by dsimp only; rw [empty_node_seen _ tr seen]; rfl⟩
  -- Unfoldings of element types.
  obtain ⟨T₀, termT, nT⟩ := T.termKeys
  have unfE : ∀ a, E a → ∃ A, (∀ m, K ≤ m → Unf (D m) a A) ∧ NestU E U G A := by
    intro a ha
    rcases T.shape ha with rfl | ⟨M, rfl, nM⟩ | ⟨tr, -, r, -, hr, run⟩
    · exact ⟨T₀, fun m _ => Or.inl ⟨rfl, termT⟩, nT⟩
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), nM⟩
    · rcases hr with rfl | ⟨R, rfl, nR⟩
      · exact ⟨T₀, fun m hm => Or.inr (Or.inr ⟨tr, _, run m hm, Or.inl ⟨rfl, termT⟩⟩), nT⟩
      · exact ⟨R, fun m hm => Or.inr (Or.inr ⟨tr, _, run m hm, Or.inr rfl⟩), nR⟩
  have fieldOf : ∀ {A : List (Term × Term)}, NestU E U G A → ∀ e ∈ mapEntries A, ∃ name, e.1 = .atom name ∧
      mapLookup A (.atom name) = some e.2 ∧ FU E U G name e.2 := by
    intro A nA e me
    have hx := mapLookup_of_mem_mapEntries me
    obtain ⟨name, key⟩ := nA.1.atomKey hx
    rw [key] at hx
    exact ⟨name, key, hx, nA.1.fields _ _ hx, nA.2 _ _ hx⟩
  have both : ∀ {A B : List (Term × Term)}, NestU E U G A → NestU E U G B → ∀ e ∈ mapEntries A, ∀ y,
      mapLookup B e.1 = some y → ∃ r, (∀ m, Kd + 8 ≤ m →
        Elixir.Module.Types.Descr.«bare_difference/3» (D m) e.1 e.2 y = .ok r) ∧
        (kept (e.1, r) = Bool.true →
          BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 r (.map S₀))) := by
    intro A B nA nB e me y hy
    obtain ⟨name, key, hx, fx⟩ := fieldOf nA e me
    rw [key] at hy ⊢
    obtain ⟨r, run, k⟩ := T.fdiff name e.2 y fx ⟨nB.1.fields _ _ hy, nB.2 _ _ hy⟩
    exact ⟨r, fun m hm => by obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact run n,
      fun kk => fEmpty name r (k kk)⟩
  have alone : ∀ {A : List (Term × Term)} (B : List (Term × Term)), NestU E U G A → ∀ e ∈ mapEntries A,
      mapLookup B e.1 = Option.none →
        BoolAt (Kd + 8) (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 e.2 (.map S₀)) := by
    intro A B nA e me _
    obtain ⟨name, key, -, fx⟩ := fieldOf nA e me
    rw [key]
    exact fEmpty name e.2 fx
  intro a b ha hb
  obtain ⟨A, uA, nA⟩ := unfE a ha
  obtain ⟨B, uB, nB⟩ := unfE b hb
  refine ⟨(empty a ha).mono (by omega), ?_, ?_, ?_⟩
  · -- Subtyping through differences.
    by_cases bt : b = .atom "term"
    · subst bt
      refine ⟨Bool.true, fun m hm => ?_⟩
      dsimp only
      rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
      rcases uA m (by omega) with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, -⟩
      · simp [getMapKeys]
      · simp [getMapKeys_single, nA.1.static]
      · simp [getMapKeys]
    · obtain ⟨s, hs⟩ := edsub_maps (Kd + 8) A B (.map S₀) nA.1.static (both nA nB) (alone B nA)
      exact ⟨s, fun m hm => by
        dsimp only
        rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) bt nA.1.static nB.1.static]
        exact hs m (by omega)⟩
  · obtain ⟨s, hs⟩ := static_sub_maps (Kd + 8) A B (.map S₀) nA.1.static (both nA nB) (alone B nA)
    exact ⟨s, fun m hm => by
      dsimp only
      rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) nA.1.static nB.1.static]
      exact hs m (by omega)⟩
  · -- Disjointness: fields of maps, or emptiness of intersections.
    have viaInter : (∀ d, Elixir.Module.Types.Descr.«disjoint_seen?/3» d a b (.map S₀) =
        (Elixir.Module.Types.Descr.«bare_intersection/2» d a b).bind
          fun c => Elixir.Module.Types.Descr.«empty_seen?/2» d c (.map S₀)) →
        BoolAt (Kd + 14) (fun m => Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S₀)) := by
      intro eq
      obtain ⟨c, hc, rc⟩ := T.inter ha hb
      obtain ⟨e, he⟩ := empty c hc
      exact ⟨e, fun m hm => by dsimp only; rw [eq, rc m (by omega)]; exact he m (by omega)⟩
    by_cases ma : ∃ M, a = .map M
    · obtain ⟨M, rfl⟩ := ma
      by_cases mb : ∃ N, b = .map N
      · obtain ⟨N, rfl⟩ := mb
        have eA : A = M := by
          rcases uA K (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x, y, z, e⟩, -⟩ <;> first | exact (Term.map.inj e).symm | cases e
        have eB : B = N := by
          rcases uB K (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x, y, z, e⟩, -⟩ <;> first | exact (Term.map.inj e).symm | cases e
        subst eA eB
        obtain ⟨d, hd⟩ := nondisj_fields (Kd + 8) (FU E U G) A B (.map S₀) nA.1.keys nB.1.keys
          (fun name w h => ⟨nA.1.fields _ _ h, nA.2 _ _ h⟩) (fun name w h => ⟨nB.1.fields _ _ h, nB.2 _ _ h⟩)
          (fun name x y hx hy => by
            obtain ⟨r, run, k⟩ := T.finter name x y hx hy
            exact ⟨r, fun m hm => by obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact run n, k⟩)
          fEmpty fDisj
        refine ⟨!d, fun m hm => ?_⟩
        have e := hd m (by omega)
        dsimp only at e ⊢
        rw [disj_seen_maps _ _ _ _ nA.1.static nB.1.static, e]
        cases d <;> rfl
      · exact viaInter fun d => disj_seen_nonmap_r d _ _ fun X h => mb ⟨X, h⟩
    · exact viaInter fun d => disj_seen_nonmap_l d _ _ fun X h => ma ⟨X, h⟩


theorem left_le_length (U : List Term) (S : List (Term × Term)) : left U S ≤ U.length :=
  List.countP_le_length

/-- Termination: element types over a finite universe of keys decide emptiness, subtyping, and disjointness at every
seen set, at every call depth from `K + 14 * (|U| + 1)`. -/
theorem good_all {E : Term → Prop} {U : List Term} {G : String → Term → Prop} {K : Nat} (T : TotOk E U G K) (S : List (Term × Term)) :
    Good E (K + 14 * (U.length + 1)) S := by
  suffices h : ∀ n S, left U S ≤ n → Good E (K + 14 * (n + 1)) S from
    (h _ S (left_le_length U S)).mono (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro S hS
    exact good_step T (Nat.le_refl K) S fun S' h => absurd h (by omega)
  | succ n ih =>
    intro S hS
    have := good_step T (Kd := K + 14 * (n + 1)) (by omega) S fun S' h => ih S' (by omega)
    exact this.mono (by omega)

/-- Element types over a finite universe of keys decide their emptiness at every seen set. -/
theorem totOk_elemOk {E : Term → Prop} {U : List Term} {G : String → Term → Prop} {K : Nat} (T : TotOk E U G K) :
    ElemOk E (K + 14 * (U.length + 1)) ∧ ElemDisj E (K + 14 * (U.length + 1)) := by
  have g := good_all T
  refine ⟨⟨T.term, fun ha hb => let ⟨c, hc, run⟩ := T.inter ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩,
    fun ha S _ => (g S _ _ ha ha).1, T.none, by have := T.pos; omega,
    fun ha hb S _ => (g S _ _ ha hb).2.1, fun ha hb S _ => (g S _ _ ha hb).2.2.1⟩,
    ⟨fun ha hb S _ => (g S _ _ ha hb).2.2.2.mono (by omega)⟩⟩

end

end Elixir.STTDescrProofsTest.Nest
