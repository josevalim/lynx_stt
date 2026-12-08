module

public import Erlang.program
public import RecExpand

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Termination of emptiness checks over a finite set of literals. Every line of a BDD meets at most as many literals
as the set holds, and each of them intersects or subtracts the elements of the line with the elements of a literal,
the atoms. So the elements whose emptiness the checks of lines ask are combinations of atoms of bounded grade. The
walks below return a Boolean when the emptiness of those combinations does, at the seen set of the walk. -/

/-- Element types of lines by grade: combinations of the atoms `A` with at most that many intersections and
differences. Up to the grade `B`, their emptiness under the seen set `S` returns a Boolean, at every call depth from
`K`. -/
structure GOk (A : Term → Prop) (G : Nat → Term → Prop) (K B : Nat) (S : List (Term × Term)) : Prop where
  term : A (.atom "term")
  atom : ∀ {a}, A a → G 0 a
  mono : ∀ {i j a}, i ≤ j → G i a → G j a
  inter : ∀ {i a b}, G i a → A b → ∃ c, G (i + 1) c ∧
    ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c
  diff : ∀ {i a b}, G i a → A b → ∃ c, G (i + 1) c ∧
    ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c
  empty : ∀ {i a}, i ≤ B → G i a → ∃ b : Bool,
    ∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)
  pos : 1 ≤ K

section
variable {A : Term → Prop} {G : Nat → Term → Prop} {K B : Nat} {S : List (Term × Term)}

/-- Elements of lines of grade `i` that are not empty under `S`. -/
def FullG (G : Nat → Term → Prop) (K : Nat) (S : List (Term × Term)) (i : Nat) (e : Term) : Prop :=
  G i e ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) e (.map S) = .ok (.atom "false")

theorem fullG_term (g : GOk A G K B S) (i : Nat) : FullG G K S i (.atom "term") :=
  ⟨g.mono (Nat.zero_le i) (g.atom g.term), fun m _ => by rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]; rfl⟩

theorem FullG.mono {i j : Nat} {e : Term} (g : GOk A G K B S) (h : FullG G K S i e) (le : i ≤ j) : FullG G K S j e :=
  ⟨g.mono le h.1, h.2⟩

/-- Element-wise intersections of the elements of a line with the elements of a literal. -/
theorem zip_g (g : GOk A G K B S) (i : Nat) (l₁ : List Term) (h₁ : ∀ e ∈ l₁, G i e) :
    ∀ (l₂ : List Term), (∀ e ∈ l₂, A e) → ∀ acc, AllElem (G (i + 1)) acc →
    ∃ r, AllElem (G (i + 1)) r ∧ ∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«zip_intersection/4» (D m)
      (Term.list l₁) (Term.list l₂) acc (.function false "Elixir.Module.Types.Descr" "bare_intersection" 2 #[]) =
        .ok r := by
  induction l₁ with
  | nil =>
    rintro l₂ h₂ acc ⟨la, rfl, hla⟩
    obtain ⟨r, run, hr⟩ := reverse_elems la hla (Term.list l₂)
      ⟨l₂, rfl, fun e me => g.mono (Nat.zero_le _) (g.atom (h₂ e me))⟩
    exact ⟨r, hr, fun _ _ => by unfold Elixir.Module.Types.Descr.«zip_intersection/4»; exact run⟩
  | cons x xs ih =>
    rintro l₂ h₂ acc ⟨la, rfl, hla⟩
    cases l₂ with
    | nil =>
      obtain ⟨r, run, hr⟩ := reverse_elems la hla (Term.list (x :: xs))
        ⟨_, rfl, fun e me => g.mono (Nat.le_succ i) (h₁ e me)⟩
      exact ⟨r, hr, fun _ _ => by unfold Elixir.Module.Types.Descr.«zip_intersection/4»; exact run⟩
    | cons y ys =>
      obtain ⟨e, he, run⟩ := g.inter (h₁ x List.mem_cons_self) (h₂ y List.mem_cons_self)
      obtain ⟨r, hr, runr⟩ := ih (fun e me => h₁ e (List.mem_cons_of_mem _ me)) ys
        (fun e me => h₂ e (List.mem_cons_of_mem _ me)) (Term.list (e :: la))
        ⟨e :: la, rfl, fun e' me => by
          rcases List.mem_cons.mp me with rfl | me
          · exact he
          · exact hla e' me⟩
      refine ⟨r, hr, fun m hm => ?_⟩
      obtain ⟨n, rfl, hn⟩ := succ_of_le hm
      unfold Elixir.Module.Types.Descr.«zip_intersection/4»
      simp only [Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/2».pure, run n hn,
        Lynx.Except.ok_bind]
      exact runr _ hm

/-- Intersecting a line with a literal: empty, or a line one grade up. -/
theorem line_ok_g (g : GOk A G K B S) {i : Nat} {p t : Term} (hp : TuplePos (G i) p) (ht : TupleLit A t) :
    (∀ m seen, K + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_line_intersection/3» (D m) p t seen = .ok (.atom "empty")) ∨
      ∃ p', TuplePos (G (i + 1)) p' ∧
        ∀ m seen, K + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_line_intersection/3» (D m) p t seen = .ok p' := by
  obtain ⟨t₁, l₁, rfl, g₁, e₁⟩ := hp
  obtain ⟨k, t₂, l₂, rfl, g₂, e₂⟩ := ht
  obtain ⟨v, strategy⟩ := sizes_ok t₁ t₂ g₁ g₂ l₁.length l₂.length
  obtain ⟨r, ⟨lr, rfl, hr⟩, zip⟩ := zip_g g i l₁ e₁ l₂ e₂ .nil ⟨[], rfl, by simp⟩
  by_cases dis : v = .atom "disjoint"
  · subst dis
    left
    intro m _ _
    unfold Elixir.Module.Types.Descr.«tuple_line_intersection/3»
    simp only [length_list, Lynx.Except.ok_bind, strategy]
    rfl
  · right
    have run : ∀ tag, tag = (if t₁ = "open" ∧ t₂ = "open" then "open" else "closed") → ∀ m seen, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«tuple_line_intersection/3» (D m) (.tuple #[.atom t₁, Term.list l₁])
          (.tuple #[.integer k, .atom t₂, Term.list l₂]) seen = .ok (.tuple #[.atom tag, Term.list lr]) := by
      intro tag htag m seen hm
      unfold Elixir.Module.Types.Descr.«tuple_line_intersection/3»
      simp only [length_list, Lynx.Except.ok_bind, strategy]
      subst htag
      rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl <;>
        simp [Erlang.erlang.«==/2», Lynx.Except.andAlso, zip m hm]
    exact ⟨_, ⟨_, lr, rfl, by split <;> simp, hr⟩, run _ rfl⟩

/-- Meets of the elements of a line of grade `i` with a negated literal. -/
theorem meets_cases_g (g : GOk A G K B S) {i : Nat} (hi : i + 1 ≤ B) : ∀ nl : List Term, (∀ e ∈ nl, A e) →
    ∀ acc l : List Term, (∀ e ∈ l, FullG G K S i e) →
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«tuple_elements_meets/4» (D m) (Term.list l) (Term.list nl)
      (Term.list acc) (.map S) = .ok (.atom "disjoint")) ∨
    ∃ ms : List Term, ms.length = nl.length ∧ (∀ e ∈ ms, FullG G K S (i + 1) e) ∧ ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«tuple_elements_meets/4» (D m) (Term.list l) (Term.list nl) (Term.list acc)
        (.map S) = .ok (Term.list (acc.reverse ++ ms)) := by
  intro nl
  induction nl with
  | nil => intro _ acc l _; exact Or.inr ⟨[], rfl, by simp, fun m _ => by simpa using meets_done (D m) _ _ acc⟩
  | cons nt nl ih =>
    intro hnl acc l hl
    obtain ⟨ty, es, hshape, hty, hes⟩ : ∃ ty es, ((l = [] ∧ ty = .atom "term" ∧ es = []) ∨ l = ty :: es) ∧
        FullG G K S i ty ∧ ∀ e ∈ es, FullG G K S i e := by
      cases l with
      | nil => exact ⟨_, _, Or.inl ⟨rfl, rfl, rfl⟩, fullG_term g i, by simp⟩
      | cons x xs => exact ⟨x, xs, Or.inr rfl, hl x List.mem_cons_self, fun e m => hl e (List.mem_cons_of_mem _ m)⟩
    have hnt := hnl nt List.mem_cons_self
    have hnl' : ∀ e ∈ nl, A e := fun e m => hnl e (List.mem_cons_of_mem _ m)
    obtain ⟨meet, lmeet, hmeet⟩ := g.inter hty.1 hnt
    have step := fun m (hm : K ≤ m) => meets_step (D m) acc l nt nl (.map S) ty es hshape meet (hmeet m hm)
    rw [list_cons nt nl]
    obtain ⟨bm, em⟩ := g.empty hi lmeet
    cases bm
    · have fullMeet : FullG G K S (i + 1) meet := ⟨lmeet, fun m' h' => by simpa [boolAtom] using em m' h'⟩
      rcases ih hnl' (meet :: acc) es hes with h | ⟨ms, hlen, hms, h⟩
      · exact Or.inl fun m hm => by rw [(step m hm).2 (fullMeet.2 m hm)]; exact h m hm
      · refine Or.inr ⟨meet :: ms, by simp [hlen], fun e me => ?_, fun m hm => ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact fullMeet
          · exact hms e me
        · rw [(step m hm).2 (fullMeet.2 m hm), h m hm]
          simp
    · exact Or.inl fun m hm => (step m hm).1 (by simpa [boolAtom] using em m hm)

theorem fullG_fill (g : GOk A G K B S) {i : Nat} {l : List Term} (hl : ∀ e ∈ l, FullG G K S i e) (k : Nat) :
    ∀ e ∈ l ++ List.replicate k (Term.atom "term"), FullG G K S i e := by
  intro e m
  rcases List.mem_append.mp m with m | m
  · exact hl e m
  · rw [List.eq_of_mem_replicate m]; exact fullG_term g i

/-- `tuple_elements_empty?/7` on a line of grade `i` returns a Boolean when the lines one grade up do. -/
theorem elements_total_g (g : GOk A G K B S) {i : Nat} (hi : i + 1 ≤ B) (tag rest : Term)
    (lineOk : ∀ l, (∀ e ∈ l, FullG G K S (i + 1) e) →
      BoolAt K (fun m => Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» (D m) tag (Term.list l) rest (.map S))) :
    ∀ nl : List Term, (∀ e ∈ nl, A e) → ∀ ms : List Term, ms.length = nl.length →
      (∀ e ∈ ms, FullG G K S (i + 1) e) →
      ∀ acc l : List Term, (∀ e ∈ acc, FullG G K S (i + 1) e) → (∀ e ∈ l, FullG G K S i e) →
      BoolAt K (fun m => Elixir.Module.Types.Descr.«tuple_elements_empty?/7» (D m) (Term.list acc) tag
        (Term.list l) (Term.list nl) (Term.list ms) rest (.map S)) := by
  intro nl
  induction nl with
  | nil =>
    intro _ _ _ _ acc l _ _
    exact ⟨Bool.true, fun m _ => by simpa [Term.list, boolAtom] using elements_done (D m) _ _ _ _ _ _⟩
  | cons nt nl ih =>
    intro hnl ms hlen hms acc l hacc hl
    obtain ⟨meet, ms, rfl⟩ : ∃ meet ms', ms = meet :: ms' := by
      cases ms with
      | nil => simp at hlen
      | cons a b => exact ⟨a, b, rfl⟩
    have fullMeet := hms meet List.mem_cons_self
    have hms' : ∀ e ∈ ms, FullG G K S (i + 1) e := fun e m => hms e (List.mem_cons_of_mem _ m)
    have hlen' : ms.length = nl.length := by simpa using hlen
    obtain ⟨ty, es, hshape, hty, hes⟩ : ∃ ty es, ((l = [] ∧ ty = .atom "term" ∧ es = []) ∨ l = ty :: es) ∧
        FullG G K S i ty ∧ ∀ e ∈ es, FullG G K S i e := by
      cases l with
      | nil => exact ⟨_, _, Or.inl ⟨rfl, rfl, rfl⟩, fullG_term g i, by simp⟩
      | cons x xs => exact ⟨x, xs, Or.inr rfl, hl x List.mem_cons_self, fun e m => hl e (List.mem_cons_of_mem _ m)⟩
    have hnt := hnl nt List.mem_cons_self
    have hnl' : ∀ e ∈ nl, A e := fun e m => hnl e (List.mem_cons_of_mem _ m)
    obtain ⟨diff, ldiff, hdiff⟩ := g.diff hty.1 hnt
    have step := fun m (hm : K ≤ m) =>
      elements_step (D m) acc tag l nt nl meet (Term.list ms) rest (.map S) ty es hshape diff (hdiff m hm)
    have allRev : ∀ x, FullG G K S (i + 1) x → ∀ e ∈ acc.reverse ++ x :: es, FullG G K S (i + 1) e := by
      intro x hx e m
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at m
      rcases m with m | rfl | m
      · exact hacc e m
      · exact hx
      · exact (hes e m).mono g (Nat.le_succ i)
    rw [list_cons nt nl, list_cons meet ms]
    obtain ⟨bd, ed⟩ := g.empty hi ldiff
    cases bd
    · have fullDiff : FullG G K S (i + 1) diff := ⟨ldiff, fun m' h' => by simpa [boolAtom] using ed m' h'⟩
      obtain ⟨b, hb⟩ := (lineOk _ (allRev diff fullDiff)).andAlso
        (ih hnl' ms hlen' hms' (meet :: acc) es (fun e m => by
          rcases List.mem_cons.mp m with rfl | m
          · exact fullMeet
          · exact hacc e m) hes)
      exact ⟨b, fun m hm => by
        dsimp only
        rw [(step m hm).2 (fullDiff.2 m hm)]
        exact hb m hm⟩
    · obtain ⟨b, hb⟩ := ih hnl' ms hlen' hms' (ty :: acc) es (fun e m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact hty.mono g (Nat.le_succ i)
        · exact hacc e m) hes
      exact ⟨b, fun m hm => by
        dsimp only
        rw [(step m hm).1 (by simpa [boolAtom] using ed m hm)]
        exact hb m hm⟩

/-- A line of grade `i` minus `negs` returns a Boolean when the grades it reaches stay within `B`. -/
theorem line_total_g (g : GOk A G K B S) :
    ∀ negs : List Term, (∀ t ∈ negs, TupleLit A t) → ∀ (i : Nat) (tag : String) (l : List Term),
      i + negs.length ≤ B → (∀ e ∈ l, FullG G K S i e) →
      BoolAt K (fun m => Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» (D m) (.atom tag) (Term.list l)
        (Term.list negs) (.map S)) := by
  intro negs
  induction negs with
  | nil =>
    intro _ i tag l _ _
    exact ⟨Bool.false, fun m _ => by simpa [Term.list, boolAtom] using line_nil (D m) _ _ _⟩
  | cons N rest ih =>
    intro lits i tag l hB hl
    simp only [List.length_cons] at hB
    obtain ⟨k, tag', nl, rfl, -, hnl⟩ := lits N List.mem_cons_self
    have lits' : ∀ t ∈ rest, TupleLit A t := fun t m => lits t (List.mem_cons_of_mem _ m)
    have ih' := ih lits'
    rw [list_cons]
    by_cases top : tag' = "open" ∧ nl = []
    · obtain ⟨rfl, rfl⟩ := top
      exact ⟨Bool.true, fun m _ => by simpa [boolAtom] using line_top (D m) _ _ k _ _⟩
    by_cases last : tag = "open" ∧ tag' = "closed" ∧ rest = []
    · obtain ⟨rfl, rfl, rfl⟩ := last
      exact ⟨Bool.false, fun m _ => by simpa [boolAtom, Term.list] using line_last (D m) _ k _ _⟩
    by_cases cond : (tag = "closed" ∧ l.length < nl.length) ∨ (tag' = "closed" ∧ nl.length < l.length)
    · obtain ⟨b, hb⟩ := ih' i tag l (by omega) hl
      exact ⟨b, fun m hm => by dsimp only; rw [line_size (D m) tag l k tag' nl rest (.map S) top last cond]; exact hb m hm⟩
    rcases meets_cases_g g (i := i) (by omega) nl hnl [] l hl with dis | ⟨ms, hlen, hms, run⟩
    · obtain ⟨b, hb⟩ := ih' i tag l (by omega) hl
      exact ⟨b, fun m hm => by
        dsimp only
        rw [line_disjoint (D m) tag l k tag' nl rest (.map S) top last cond (by simpa using dis m hm)]
        exact hb m hm⟩
    have elems := elements_total_g g (i := i) (by omega) (.atom tag) (Term.list rest)
      (fun l' hl' => ih' (i + 1) tag l' (by omega) hl') nl hnl ms hlen hms [] l (by simp) hl
    have arity := arity_total S nl.length tag l tag' (Term.list rest)
      (by
        by_cases o : tag' = "open"
        · exact Or.inl o
        by_cases c : tag = "closed"
        · exact Or.inr (Or.inl c)
        · refine Or.inr (Or.inr ?_)
          have closed : tag' = "closed" := by
            rcases lits _ List.mem_cons_self with ⟨_, _, _, e, g, -⟩
            simp at e; obtain ⟨-, rfl, -⟩ := e; rcases g with g | g <;> simp_all
          simp only [closed, true_and, not_or] at cond
          omega)
      (sizes_total S l nl.length (Term.list rest)
        (fun _ _ _ => ih' i "closed" _ (by omega) (fullG_fill g hl _)) l.length (Nat.le_refl _))
      (fun _ => ih' i "open" _ (by omega) (fullG_fill g hl _))
    obtain ⟨b, hb⟩ := elems.andAlso arity
    exact ⟨b, fun m hm => by
      dsimp only
      rw [line_meets (D m) tag l k tag' nl rest (.map S) top last cond _ (by simpa using run m hm)
        (by cases ms <;> simp)]
      simpa using hb m hm⟩

theorem elements_check_g (g : GOk A G K B S) {i : Nat} (hi : i ≤ B) (l : List Term) (hl : ∀ e ∈ l, G i e) :
    ∃ b, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2» (D m) (Term.list l) (.map S) =
      .ok (boolAtom b)) ∧ (b = Bool.false → ∀ e ∈ l, FullG G K S i e) := by
  have each : ∀ e ∈ l, ∃ b, ∀ m', K ≤ m' →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m') e (.map S) = .ok (boolAtom b) :=
    fun e me => g.empty hi (hl e me)
  classical
  let res : Term → Bool := fun e => if h : e ∈ l then Classical.choose (each e h) else Bool.false
  have hres : ∀ e ∈ l, ∀ m', K ≤ m' →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m') e (.map S) = .ok (boolAtom (res e)) := by
    intro e me m' h
    simp only [res, dite_eq_left me]
    exact Classical.choose_spec (each e me) m' h
  refine ⟨l.any res, fun m hm => ?_, fun no e me => ⟨hl e me, fun m' h => ?_⟩⟩
  · obtain ⟨n, rfl, hn⟩ := succ_of_le hm
    simp only [Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2»]
    refine any_list _ _ _ _ res l fun x mx => ?_
    rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_line_elements_empty?/2-fun-0-/1».pure]
    simp only [Elixir.Module.Types.Descr.«-tuple_line_elements_empty?/2-fun-0-/2»]
    exact hres x mx n hn
  · have := List.any_eq_false.mp no e me
    rw [hres e me m' h]
    simp_all [boolAtom]

/-- Lines of grade `i` return a Boolean, whether or not some element is empty. -/
theorem line_seen_total_g (g : GOk A G K B S) {i : Nat} {tag : String} {l : List Term} (el : ∀ e ∈ l, G i e)
    {negs : List Term} (lits : ∀ t ∈ negs, TupleLit A t) (hB : i + negs.length ≤ B) :
    BoolAt (K + 1) (fun m => Elixir.Module.Types.Descr.«tuple_line_empty?/4» (D m) (.atom tag) (Term.list l)
      (Term.list negs) (.map S)) := by
  obtain ⟨b, check, full⟩ := elements_check_g g (i := i) (by omega) l el
  cases b
  · cases negs with
    | nil =>
      refine ⟨Bool.false, fun m hm => ?_⟩
      dsimp only
      rw [Elixir.Module.Types.Descr.«tuple_line_empty?/4».eq_def]
      simp [check m hm, boolAtom, Erlang.erlang.«/=/2», Lynx.Except.andAlso, Term.list,
        Erlang.erlang.«==/2»]
    | cons N rest =>
      obtain ⟨b, hb⟩ := line_total_g g (N :: rest) lits i tag l hB (full rfl)
      refine ⟨b, fun m hm => ?_⟩
      dsimp only
      have notNil : Erlang.erlang.«==/2» (Term.list (N :: rest)) .nil = .ok (.atom "false") := by
        simp [Erlang.erlang.«==/2», Term.list, Term.false]
      rw [Elixir.Module.Types.Descr.«tuple_line_empty?/4».eq_def]
      simp [check m hm, boolAtom, Erlang.erlang.«/=/2», Lynx.Except.andAlso, notNil]
      simpa [boolAtom] using hb m (by omega)
  · refine ⟨Bool.true, fun m hm => ?_⟩
    dsimp only
    rw [Elixir.Module.Types.Descr.«tuple_line_empty?/4».eq_def]
    simp [check m hm, boolAtom, Erlang.erlang.«/=/2», Lynx.Except.andAlso]

end

/-! The literals a BDD may still hold below a node, out of a finite list of literals. -/

open Classical in
/-- How many literals of `Lit` satisfy `ok`. -/
noncomputable def cnt (Lit : List Term) (ok : Term → Prop) : Nat := Lit.countP fun t => decide (ok t)

theorem countP_lt {p q : Term → Bool} : ∀ (L : List Term), (∀ x ∈ L, q x = Bool.true → p x = Bool.true) →
    ∀ y ∈ L, p y = Bool.true → q y = Bool.false → L.countP q < L.countP p := by
  intro L
  induction L with
  | nil => intro _ y my; simp at my
  | cons x xs ih =>
    intro sub y my py qy
    have sub' : ∀ z ∈ xs, q z = Bool.true → p z = Bool.true := fun z mz => sub z (List.mem_cons_of_mem _ mz)
    have le : xs.countP q ≤ xs.countP p := List.countP_mono_left fun z mz h => sub' z mz h
    rcases List.mem_cons.mp my with rfl | my
    · simp only [List.countP_cons, py, qy]; simp; omega
    · have lt := ih sub' y my py qy
      simp only [List.countP_cons]
      cases hq : q x <;> cases hp : p x <;> simp
      · omega
      · omega
      · exact absurd (sub x List.mem_cons_self hq) (by simp [hp])
      · omega

open Classical in
theorem cnt_above {Lit : List Term} {ok : Term → Prop} {lit : Term} (ml : lit ∈ Lit) (okl : ok lit) :
    cnt Lit (Above ok lit) + 1 ≤ cnt Lit ok := by
  unfold cnt
  have := countP_lt (p := fun t => decide (ok t)) (q := fun t => decide (Above ok lit t)) Lit
    (fun x _ h => by simp only [decide_eq_true_eq] at h ⊢; exact h.1) lit ml (by simpa using okl)
    (by simp [Above])
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq (by congr; funext t; exact decide_eq_decide.mpr Iff.rfl)) this)

open Classical in
theorem cnt_pos {Lit : List Term} {ok : Term → Prop} {lit : Term} (ml : lit ∈ Lit) (okl : ok lit) :
    1 ≤ cnt Lit ok := by
  unfold cnt
  exact List.countP_pos_iff.mpr ⟨lit, ml, by simpa using okl⟩

section
variable {A : Term → Prop} {G : Nat → Term → Prop} {K B : Nat} {S : List (Term × Term)}

/-- Tuple BDDs over the literals `Lit` return a Boolean along every path, when the grade of the positive line, the
negated literals, and the literals left below stay within `B`. -/
theorem tuple_bdd_total_g (g : GOk A G K B S) (Lit : List Term) {ok : Term → Prop} {r : Term} (wr : Bdd ok r) :
    (∀ t, ok t → TupleLit A t ∧ t ∈ Lit) → ∀ i pos negs, TuplePos (G i) pos → (∀ t ∈ negs, TupleLit A t) →
      i + negs.length + cnt Lit ok ≤ B →
      BoolAt (K + 1) (fun m => Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") pos
        (Term.list negs) r (.atom "bdd_top") (.map S)) := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → TupleLit A t ∧ t ∈ Lit) → ∀ i pos negs, TuplePos (G i) pos →
    (∀ t ∈ negs, TupleLit A t) → i + negs.length + cnt Lit ok ≤ B →
    BoolAt (K + 1) (fun m => Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") pos
      (Term.list negs) r (.atom "bdd_top") (.map S)))
    ?_ ?_ ?_ ?_ ok r wr
  · intro ok _ i pos negs hp lits hB
    obtain ⟨tag, l, rfl, -, el⟩ := hp
    obtain ⟨b, hb⟩ := line_seen_total_g g (tag := tag) el lits (by omega)
    refine ⟨b, fun m hm => ?_⟩
    dsimp only
    rw [lines_top, line_empty_tuple]
    exact hb m hm
  · intro ok _ i pos negs _ _ _
    refine ⟨Bool.true, fun m _ => ?_⟩
    dsimp only
    rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
    split <;> simp_all [boolAtom]
  · intro ok k x y okl okLit i pos negs hp lits hB
    have one := cnt_pos (okLit _ okl).2 okl
    rcases line_ok_g g hp (okLit _ okl).1 with empty | ⟨pos', hp', run⟩
    · refine ⟨Bool.true, fun m hm => ?_⟩
      dsimp only
      rw [lines_leaf, line_inter_tuple]
      simp [empty m _ hm, boolAtom]
    · obtain ⟨tag, l, rfl, -, el⟩ := hp'
      obtain ⟨b, hb⟩ := line_seen_total_g g (tag := tag) el lits (by omega)
      refine ⟨b, fun m hm => ?_⟩
      dsimp only
      rw [lines_leaf, line_inter_tuple]
      simp [run m _ hm, line_empty_tuple]
      exact hb m hm
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit i pos negs hp lits hB
    have okLit' : ∀ t, Above ok lit t → TupleLit A t ∧ t ∈ Lit := fun t ht => okLit t ht.1
    have hl := okLit _ okl
    have dec := cnt_above hl.2 okl
    obtain ⟨bd, hbd⟩ := idd okLit' i pos (lit :: negs) hp (fun t m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact hl.1
      · exact lits t m) (by simp; omega)
    obtain ⟨bu, hbu⟩ := iu okLit' i pos negs hp lits (by omega)
    rcases line_ok_g g hp hl.1 with empty | ⟨pos', hp', run⟩
    · refine ⟨bd && bu, fun m hm => ?_⟩
      dsimp only
      have dPart := hbd m hm
      rw [list_cons] at dPart
      obtain ⟨tag, l, rfl, -⟩ := hp
      rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
      simp only [line_inter_tuple]
      cases bd <;> cases bu <;> simp [empty m _ hm, dPart, hbu m hm, Lynx.Except.andAlso, boolAtom]
    · obtain ⟨bc, hbc⟩ := ic okLit' (i + 1) pos' negs hp' lits (by omega)
      refine ⟨bd && bc && bu, fun m hm => ?_⟩
      dsimp only
      have dPart := hbd m hm
      rw [list_cons] at dPart
      obtain ⟨tag, l, rfl, -⟩ := hp
      obtain ⟨tag2, l2, rfl, -⟩ := hp'
      rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
      simp only [line_inter_tuple]
      cases bd <;> cases bc <;> cases bu <;>
        simp [run m _ hm, dPart, hbu m hm, hbc m hm, Lynx.Except.andAlso, boolAtom]

/-- Tuple fields over the literals `Lit` decide their emptiness under `S0`: a seen field is empty, and otherwise its
walk runs under `S0` with the field added, given the graded elements there. -/
theorem tuple_total_g (Lit : List Term) {S0 : List (Term × Term)} {w : Term}
    (field : (∃ k : Int, w = .tuple #[.integer k, .atom "open", .nil]) ∨ Bdd (fun t => TupleLit A t ∧ t ∈ Lit) w)
    (topLit : ∀ k : Int, w = .tuple #[.integer k, .atom "open", .nil] → w ∈ Lit)
    (g : ∀ S', Erlang.maps.«put/3» (.cons (.atom "tuple") w) (.atom "true") (.map S0) = .ok (.map S') →
      GOk A G K B S') (hB : cnt Lit (fun t => TupleLit A t ∧ t ∈ Lit) ≤ B) :
    BoolAt (K + 1) (fun m => Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) w (.map S0)) := by
  have wl : Bdd (fun t => TupleLit A t ∧ t ∈ Lit) w := by
    rcases field with ⟨k, rfl⟩ | wx
    · exact Bdd.leaf_iff.mpr ⟨⟨k, "open", [], rfl, Or.inl rfl, by simp⟩, topLit k rfl⟩
    · exact wx
  by_cases seen : S0.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") w) e.1) (.cons (.atom "tuple") w) e.1 = .eq)) = Bool.true
  · refine ⟨Bool.true, fun m _ => ?_⟩
    dsimp only
    unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», seen, Term.true, boolAtom]
  · have fresh : S0.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") w) e.1) (.cons (.atom "tuple") w) e.1 = .eq)) = Bool.false := by
      simpa using seen
    obtain ⟨S', put⟩ : ∃ S', Erlang.maps.«put/3» (.cons (.atom "tuple") w) (.atom "true") (.map S0) =
        .ok (.map S') := by
      simp [Erlang.maps.«put/3»]
    have gS := g S' put
    obtain ⟨b, hb⟩ := tuple_bdd_total_g gS Lit wl (fun _ h => h) 0 (.tuple #[.atom "open", .nil]) []
      ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp) (by simpa using hB)
    refine ⟨b, fun m hm => ?_⟩
    dsimp only
    unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», fresh,
      Term.false, put]
    simpa [Term.list] using hb m hm

end

/-! Hashes of BDD nodes: `bdd_node_new/4` masks them to 32 bits, so the nodes it builds have bounded hashes. -/

theorem bind_ok_inv {α β : Type} {x : Except Exception α} {f : α → Except Exception β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok v => exact ⟨v, rfl, h⟩

theorem band_mask_bound {z r : Term} (h : Erlang.erlang.«band/2» z (.integer 4294967295) = .ok r) :
    ∃ k : Int, r = .integer k ∧ 0 ≤ k ∧ k < 2 ^ 32 := by
  cases z with
  | integer x =>
    rw [band_int] at h
    cases h
    refine ⟨_, rfl, ?_⟩
    cases x with
    | ofNat x =>
      have := Nat.lt_of_le_of_lt (Nat.and_le_right (n := x) (m := 4294967295)) (by decide : 4294967295 < 2 ^ 32)
      simp only [bandI, Int.ofNat_eq_coe]; omega
    | negSucc x =>
      have := Nat.xor_lt_two_pow (x := 4294967295) (y := 4294967295 &&& x) (n := 32) (by decide)
        (Nat.lt_of_le_of_lt Nat.and_le_left (by decide))
      simp only [bandI, Int.ofNat_eq_coe]; omega
  | _ => simp [Erlang.erlang.«band/2»] at h

/-- Nodes `bdd_node_new/4` builds have hashes in `[0, 2^32)`. -/
theorem node_new_bounded {lit c u d t : Term} (h : Elixir.Module.Types.Descr.«bdd_node_new/4» lit c u d = .ok t) :
    ∃ k : Int, t = .tuple #[.integer k, lit, c, u, d] ∧ 0 ≤ k ∧ k < 2 ^ 32 := by
  unfold Elixir.Module.Types.Descr.«bdd_node_new/4» at h
  obtain ⟨hash, run, ht⟩ := bind_ok_inv h
  simp only [pure, Except.pure, Except.ok.injEq] at ht
  subst ht
  unfold Elixir.Module.Types.Descr.«bdd_compute_hash/4» at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨k, rfl, lo, hi⟩ := band_mask_bound run
  exact ⟨k, rfl, lo, hi⟩

end Elixir.STTDescrProofsTest.Nest
