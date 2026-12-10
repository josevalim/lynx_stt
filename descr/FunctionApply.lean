module

public import Erlang.program
public import FunctionArity
public import ListsRukeymerge

@[expose] public section

-- Static function application normalizes the function into the positive arrows of its non-empty lines,
-- checks the arguments against their domains, and applies the arrows to the arguments.
/-! Static function application: `fun_apply/2` on static types whose function types are arrows. -/

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

-- The mode of applications, whether the module is static: static types apply alike in both modes.
variable {s : Term}

theorem filter_list (d : Dispatcher) (mo nm : String) (caps : Array Term) (res : Term → Bool) (l : List Term)
    (hf : ∀ x ∈ l, d.pure (.function false mo nm 1 caps) #[x] = .ok (boolAtom (res x))) :
    Erlang.lists.«filter/2» d (.function false mo nm 1 caps) (Term.list l) = .ok (Term.list (l.filter res)) := by
  have loop : ∀ l' : List Term, (∀ x ∈ l', d.pure (.function false mo nm 1 caps) #[x] = .ok (boolAtom (res x))) →
      Erlang.lists.«-filter/2-lc$^0/1-/2» d (Term.list l') (.function false mo nm 1 caps) = .ok (Term.list (l'.filter res)) := by
    intro l'
    induction l' with
    | nil => intro _; simp [Erlang.lists.«-filter/2-lc$^0/1-/2», Term.list]
    | cons x xs ih =>
      intro hf
      rw [Erlang.lists.«-filter/2-lc$^0/1-/2».eq_def]
      have tail := ih fun y m => hf y (List.mem_cons_of_mem _ m)
      cases h : res x <;> simp [Term.list, hf x List.mem_cons_self, h, boolAtom] at tail ⊢ <;>
        simp [tail]
  simp [Erlang.lists.«filter/2», Erlang.erlang.«is_function/2», loop l hf]

/-- The answer of a `filtermap/2` callback: `false`, or `{true, value}`. -/
def fmAns : Option Term → Term
  | none => .atom "false"
  | some y => .tuple #[.atom "true", y]

theorem filtermap_list (d : Dispatcher) (mo nm : String) (caps : Array Term) (o : Term → Option Term)
    (l : List Term) (hf : ∀ x ∈ l, d.pure (.function false mo nm 1 caps) #[x] = .ok (fmAns (o x))) :
    Erlang.lists.«filtermap/2» d (.function false mo nm 1 caps) (Term.list l) = .ok (Term.list (l.filterMap o)) := by
  have loop : ∀ l' : List Term, (∀ x ∈ l', d.pure (.function false mo nm 1 caps) #[x] = .ok (fmAns (o x))) →
      Erlang.lists.«filtermap_1/2» d (.function false mo nm 1 caps) (Term.list l') = .ok (Term.list (l'.filterMap o)) := by
    intro l'
    induction l' with
    | nil => intro _; simp [Erlang.lists.«filtermap_1/2», Term.list]
    | cons x xs ih =>
      intro hf
      rw [Erlang.lists.«filtermap_1/2».eq_def]
      have tail := ih fun y m => hf y (List.mem_cons_of_mem _ m)
      cases h : o x <;> simp [Term.list, hf x List.mem_cons_self, h, fmAns] at tail ⊢ <;>
        simp [tail]
  simp [Erlang.lists.«filtermap/2», Erlang.erlang.«is_function/2», loop l hf]


section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {K : Nat} {seen : Term}

/-- Arrow lists whose arrows allow every row the arrows of the first one allow. -/
def ArrSub (den : Term → V → Prop) (q q' : List (Term × List Term × Term)) : Prop :=
  ∀ r : FunSem.Row V, (∀ p ∈ semP den q, FunSem.Allows p r) → ∀ p ∈ semP den q', FunSem.Allows p r

theorem arrSub_refl (q : List (Term × List Term × Term)) : ArrSub den q q := fun _ h => h

theorem arrSub_trans {a b c : List (Term × List Term × Term)} (h₁ : ArrSub den a b) (h₂ : ArrSub den b c) :
    ArrSub den a c := fun r h => h₂ r (h₁ r h)

/-- Argument types included in others, position by position. -/
def ArgsIn (den : Term → V → Prop) : List Term → List Term → Prop
  | a :: as, b :: bs => (∀ v, den a v → den b v) ∧ ArgsIn den as bs
  | _, _ => True

theorem args_subtype_run (fe : FunElem E den K seen) {m : Nat} (hm : K ≤ m) :
    ∀ (as bs : List Term), (∀ a ∈ as, E a) → (∀ b ∈ bs, E b) →
      Elixir.Module.Types.Descr.«args_subtype?/2» (D m) (Term.list as) (Term.list bs) =
        .ok (boolAtom (bp (ArgsIn den as bs)))
  | a :: as, b :: bs, ha, hb => by
    rw [Elixir.Module.Types.Descr.«args_subtype?/2».eq_def]
    have rest := args_subtype_run fe hm as bs (fun x mx => ha x (List.mem_cons_of_mem _ mx))
      (fun x mx => hb x (List.mem_cons_of_mem _ mx))
    simp only at rest ⊢
    rw [fe.sub (ha a List.mem_cons_self) (hb b List.mem_cons_self) m hm]
    by_cases h : ∀ v, den a v → den b v
    · rw [bp_true.mpr h, rest]
      by_cases h' : ArgsIn den as bs
      · rw [bp_true.mpr h', bp_true.mpr (show ArgsIn den (a :: as) (b :: bs) from ⟨h, h'⟩)]; rfl
      · rw [bp_false.mpr h', bp_false.mpr (show ¬ArgsIn den (a :: as) (b :: bs) from fun h'' => h' h''.2)]; rfl
    · rw [bp_false.mpr h, bp_false.mpr (show ¬ArgsIn den (a :: as) (b :: bs) from fun h'' => h h''.1)]; rfl
  | [], bs, _, _ => by
    rw [Elixir.Module.Types.Descr.«args_subtype?/2».eq_def]
    rw [bp_true.mpr (show ArgsIn den [] bs by cases bs <;> trivial)]
    cases bs <;> rfl
  | a :: as, [], _, _ => by
    rw [Elixir.Module.Types.Descr.«args_subtype?/2».eq_def, bp_true.mpr (show ArgsIn den (a :: as) [] from trivial)]
    rfl

theorem inDom_argsIn : ∀ (as bs : List Term) (x : List (Option V)), as.length = bs.length → ArgsIn den as bs →
    FunSem.InDom (as.map den) x → FunSem.InDom (bs.map den) x
  | a :: as, b :: bs, o :: os, len, ⟨h, hs⟩, ⟨ho, hos⟩ => by
    refine ⟨?_, inDom_argsIn as bs os (by simpa using len) hs hos⟩
    cases o with
    | none => exact ho
    | some v => exact h v ho
  | [], [], _, _, _, h => by cases ‹List (Option V)› <;> simp_all [FunSem.InDom]
  | [], _ :: _, _, len, _, _ => by simp at len
  | _ :: _, [], _, len, _, _ => by simp at len
  | _ :: _, _ :: _, [], _, _, h => by simp [FunSem.InDom] at h

/-- Whether an arrow is in another one: its return is in the other's, whose arguments are in its own. -/
noncomputable def arrowSubB (den : Term → V → Prop) (p p' : Term × List Term × Term) : Bool :=
  bp ((∀ v, den p.2.2 v → den p'.2.2 v) ∧ ArgsIn den p'.2.1 p.2.1)

/-- `arrow_subtype?/4` checks that an arrow is in another one. -/
theorem arrow_subtype_run (fe : FunElem E den K seen) {m : Nat} (hm : K ≤ m) {n : Nat}
    (p p' : Term × List Term × Term) (hp : PosOk E n [p]) (hp' : PosOk E n [p']) :
    Elixir.Module.Types.Descr.«arrow_subtype?/4» (D m) (Term.list p.2.1) p.2.2 (Term.list p'.2.1) p'.2.2 =
      .ok (boolAtom (arrowSubB den p p')) := by
  obtain ⟨ha, hr, hl⟩ := hp p List.mem_cons_self
  obtain ⟨ha', hr', hl'⟩ := hp' p' List.mem_cons_self
  unfold Elixir.Module.Types.Descr.«arrow_subtype?/4»
  rw [fe.sub hr hr' m hm, args_subtype_run fe hm _ _ ha' ha]
  by_cases h₁ : ∀ v, den p.2.2 v → den p'.2.2 v
  · rw [bp_true.mpr h₁]
    by_cases h₂ : ArgsIn den p'.2.1 p.2.1
    · rw [bp_true.mpr h₂, show arrowSubB den p p' = Bool.true from bp_true.mpr ⟨h₁, h₂⟩]; rfl
    · rw [bp_false.mpr h₂, show arrowSubB den p p' = Bool.false from bp_false.mpr fun h => h₂ h.2]; rfl
  · rw [bp_false.mpr h₁, show arrowSubB den p p' = Bool.false from bp_false.mpr fun h => h₁ h.1]; rfl

theorem arrowSubB_sub {n : Nat} {p p' : Term × List Term × Term} (hp : PosOk E n [p]) (hp' : PosOk E n [p'])
    (h : arrowSubB den p p' = Bool.true) : ArrSub den [p] [p'] := by
  obtain ⟨h₁, h₂⟩ := bp_true.mp h
  intro r all q mq
  simp only [semP, List.map_cons, List.map_nil, List.mem_singleton] at mq all
  subst mq
  intro hd
  have len : p'.2.1.length = p.2.1.length := by
    rw [(hp' p' List.mem_cons_self).2.2, (hp p List.mem_cons_self).2.2]
  obtain ⟨y, ey, hy⟩ := all _ rfl (inDom_argsIn _ _ _ len h₂ hd)
  exact ⟨y, ey, h₁ y hy⟩

/-- Whether the arrows `w` are a single arrow that contains the arrow `p`. -/
noncomputable def supB (den : Term → V → Prop) (p : Term × List Term × Term) (x : Term) : Bool :=
  bp (∃ p', x = encP [p'] ∧ arrowSubB den p p' = Bool.true)

theorem supB_run (fe : FunElem E den K seen) {m : Nat} (hm : K ≤ m) {n : Nat} (p : Term × List Term × Term)
    (hp : PosOk E n [p]) (w : List (Term × List Term × Term)) (hw : PosOk E n w) :
    (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-fun_eliminate_unions/2-fun-0-" 1
      #[Term.list p.2.1, p.2.2]) #[encP w] = .ok (boolAtom (supB den p (encP w))) := by
  rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_eliminate_unions/2-fun-0-/1».pure]
  match w, hw with
  | [], _ =>
    rw [show supB den p (encP []) = Bool.false from bp_false.mpr fun ⟨p', e, _⟩ => by
      simp [encP, Term.list] at e]
    simp [encP, Term.list, Elixir.Module.Types.Descr.«-fun_eliminate_unions/2-fun-0-/3», boolAtom]
  | [p'], hw =>
    have run := arrow_subtype_run fe hm p p' hp hw
    rw [show supB den p (encP [p']) = arrowSubB den p p' from by
      unfold supB
      cases h : arrowSubB den p p'
      · exact bp_false.mpr fun ⟨p'', e, h'⟩ => by
          have e' := encP_inj e
          simp only [List.cons.injEq, and_true] at e'
          subst e'; simp_all
      · exact bp_true.mpr ⟨p', rfl, h⟩]
    simpa [encP, Term.list, Elixir.Module.Types.Descr.«-fun_eliminate_unions/2-fun-0-/3»] using run
  | p₁ :: p₂ :: w', _ =>
    rw [show supB den p (encP (p₁ :: p₂ :: w')) = Bool.false from bp_false.mpr fun ⟨p', e, _⟩ => by
      have := encP_inj e; simp at this]
    simp [encP, Term.list, Elixir.Module.Types.Descr.«-fun_eliminate_unions/2-fun-0-/3», boolAtom]

theorem supB_sub {n : Nat} {p : Term × List Term × Term} (hp : PosOk E n [p]) {w : List (Term × List Term × Term)}
    (hw : PosOk E n w) (h : supB den p (encP w) = Bool.true) : ArrSub den [p] w := by
  obtain ⟨p', e, h'⟩ := bp_true.mp h
  obtain rfl := encP_inj e
  exact arrowSubB_sub hp hw h'

/-- `fun_eliminate_unions/2` drops single arrows that another line contains: what it keeps comes from its lines
and its accumulator, and contains each of them. -/
theorem eliminate_run (fe : FunElem E den K seen) {n : Nat} :
    ∀ (ins acc : List (List (Term × List Term × Term))), (∀ q ∈ ins, PosOk E n q) → (∀ q ∈ acc, PosOk E n q) →
      ∃ out : List (List (Term × List Term × Term)), (∀ m, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«fun_eliminate_unions/2» (D m) (Term.list (ins.map encP))
          (Term.list (acc.map encP)) = .ok (Term.list (out.map encP))) ∧
        (∀ q ∈ out, q ∈ ins ∨ q ∈ acc) ∧ ∀ q ∈ ins ++ acc, ∃ q' ∈ out, ArrSub den q q'
  | [], acc, _, _ => ⟨acc, fun m _ => by
      rw [Elixir.Module.Types.Descr.«fun_eliminate_unions/2».eq_def]; simp [Term.list],
      fun q mq => Or.inr mq, fun q mq => ⟨q, by simpa using mq, arrSub_refl q⟩⟩
  | P :: ins, acc, hins, hacc => by
    have hP := hins P List.mem_cons_self
    have hins' : ∀ q ∈ ins, PosOk E n q := fun q mq => hins q (List.mem_cons_of_mem _ mq)
    -- Keeping the line.
    have keep : ∃ out : List (List (Term × List Term × Term)), (∀ m, K + 1 ≤ m →
          Elixir.Module.Types.Descr.«fun_eliminate_unions/2» (D m) (Term.list (ins.map encP))
            (Term.list ((P :: acc).map encP)) = .ok (Term.list (out.map encP))) ∧
          (∀ q ∈ out, q ∈ P :: ins ∨ q ∈ acc) ∧ ∀ q ∈ (P :: ins) ++ acc, ∃ q' ∈ out, ArrSub den q q' := by
      obtain ⟨out, run, from', sup⟩ := eliminate_run fe ins (P :: acc) hins' (fun q mq => by
        rcases List.mem_cons.mp mq with rfl | mq
        · exact hP
        · exact hacc q mq)
      refine ⟨out, run, fun q mq => ?_, fun q mq => sup q ?_⟩
      · rcases from' q mq with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl List.mem_cons_self
          · exact Or.inr h
      · simp only [List.cons_append, List.mem_cons, List.mem_append] at mq ⊢
        rcases mq with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    match P, hP with
    | [p], hP =>
      let res := supB den p
      have each : ∀ (l : List (List (Term × List Term × Term))), (∀ q ∈ l, PosOk E n q) → ∀ m, K ≤ m →
          ∀ x ∈ l.map encP, (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-fun_eliminate_unions/2-fun-0-" 1
            #[Term.list p.2.1, p.2.2]) #[x] = .ok (boolAtom (res x)) := by
        intro l hl m hm x mx
        obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mx
        exact supB_run fe hm p hP w (hl w mw)
      by_cases found : ((ins.map encP).any res || (acc.map encP).any res) = Bool.true
      · obtain ⟨out, run, from', sup⟩ := eliminate_run fe ins acc hins' hacc
        refine ⟨out, fun m hm => ?_, fun q mq => ?_, fun q mq => ?_⟩
        · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
          rw [Elixir.Module.Types.Descr.«fun_eliminate_unions/2».eq_def]
          have a₁ := any_list (D (m' + 1)) _ _ _ res _ (each ins hins' m' hm')
          have a₂ := any_list (D (m' + 1)) _ _ _ res _ (each acc hacc m' hm')
          simp only [encP, List.map_cons, List.map_nil, Term.list] at a₁ a₂ run ⊢
          rw [Bool.or_eq_true] at found
          rcases found with f | f
          · simp [a₁, f, boolAtom, Lynx.Except.orElse, run (m' + 1) hm]
          · cases f' : (ins.map encP).any res <;> simp_all [boolAtom, Lynx.Except.orElse]
        · rcases from' q mq with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
        · simp only [List.cons_append, List.mem_cons] at mq
          rcases mq with rfl | mq
          · rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at found
            obtain ⟨x, mx, hx⟩ : ∃ x ∈ (ins ++ acc).map encP, res x = Bool.true := by
              rcases found with ⟨x, mx, hx⟩ | ⟨x, mx, hx⟩
              · exact ⟨x, by simp only [List.map_append, List.mem_append]; exact Or.inl mx, hx⟩
              · exact ⟨x, by simp only [List.map_append, List.mem_append]; exact Or.inr mx, hx⟩
            obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mx
            have hw : PosOk E n w := by
              rcases List.mem_append.mp mw with h | h
              · exact hins' w h
              · exact hacc w h
            obtain ⟨q', mq', s'⟩ := sup w mw
            exact ⟨q', mq', arrSub_trans (supB_sub hP hw hx) s'⟩
          · exact sup q mq
      · obtain ⟨out, run, from', sup⟩ := keep
        refine ⟨out, fun m hm => ?_, from', sup⟩
        obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
        rw [Elixir.Module.Types.Descr.«fun_eliminate_unions/2».eq_def]
        have a₁ := any_list (D (m' + 1)) _ _ _ res _ (each ins hins' m' hm')
        have a₂ := any_list (D (m' + 1)) _ _ _ res _ (each acc hacc m' hm')
        have r := run (m' + 1) hm
        simp only [encP, List.map_cons, List.map_nil, Term.list] at a₁ a₂ r ⊢
        rw [Bool.or_eq_true, not_or] at found
        simp only [Bool.not_eq_true] at found
        simp [a₁, a₂, found.1, found.2, boolAtom, Lynx.Except.orElse, r]
    | [], _ =>
      obtain ⟨out, run, from', sup⟩ := keep
      refine ⟨out, fun m hm => ?_, from', sup⟩
      rw [Elixir.Module.Types.Descr.«fun_eliminate_unions/2».eq_def]
      simpa [encP, Term.list] using run m hm
    | p₁ :: p₂ :: P', _ =>
      obtain ⟨out, run, from', sup⟩ := keep
      refine ⟨out, fun m hm => ?_, from', sup⟩
      rw [Elixir.Module.Types.Descr.«fun_eliminate_unions/2».eq_def]
      simpa [encP, Term.list] using run m hm

/-- A line of positive and negative arrows, as `bdd_to_dnf/4` builds it. -/
abbrev encL (l : List (Term × List Term × Term) × List (Term × List Term × Term)) : Term :=
  .tuple #[encP l.1, encP l.2]

theorem posOk_mono {E' : Term → Prop} (h : ∀ a, E a → E' a) {n : Nat} {P : List (Term × List Term × Term)}
    (hP : PosOk E n P) : PosOk E' n P := fun p mp =>
  let ⟨ha, hr, hl⟩ := hP p mp
  ⟨fun u mu => h u (ha u mu), h _ hr, hl⟩

/-- The lines of a BDD of arrows: a function satisfies the BDD exactly when it satisfies one of them. -/
theorem bdd_sat_lines {E₀ : Term → Prop} (cg : DenCongr E₀ den) (hE : ∀ a, E a → E₀ a) {n : Nat}
    {L : Term → Prop} (hL : ∀ t, L t → FunLit E n t) {b : Term} (wb : Bdd L b) :
    ∃ ls : List (List (Term × List Term × Term) × List (Term × List Term × Term)),
      Elixir.Module.Types.Descr.«bdd_to_dnf/1» b = .ok (Term.list (ls.map encL)) ∧
      (∀ l ∈ ls, PosOk E n l.1 ∧ PosOk E n l.2 ∧ (∀ p ∈ l.1, L (.tuple #[p.1, Term.list p.2.1, p.2.2])) ∧
        ∀ p ∈ l.2, L (.tuple #[p.1, Term.list p.2.1, p.2.2])) ∧
      ∀ g : List (FunSem.Row V), eval (valF E₀ den g) b = Bool.true ↔ ∃ l ∈ ls,
        (∀ p ∈ semP den l.1, ∀ r ∈ g, FunSem.Allows p r) ∧ ∀ q ∈ semP den l.2, ¬∀ r ∈ g, FunSem.Allows q r := by
  obtain ⟨lines, run, hlines⟩ := dnf_lines wb L (fun _ h => h) [] [] [] (by simp) (by simp) (by simp)
  obtain ⟨ls, rfl, hls⟩ := lines_enc (E := E) hL lines hlines
  obtain ⟨lines₁, run₁, sat⟩ := dnf_sat wb [] [] []
  obtain ⟨lines₂, run₂, -, cover⟩ := nl_dnf_cover wb [] [] []
  rw [run] at run₁ run₂
  have e₁ := list_inj (Except.ok.inj run₁)
  have e₂ := list_inj (Except.ok.inj run₂)
  rw [← e₁] at sat
  rw [← e₂] at cover
  refine ⟨ls, by simpa [Elixir.Module.Types.Descr.«bdd_to_dnf/1»] using run, fun l ml => hls l ml,
    fun g => ⟨fun h => ?_, fun ⟨l, ml, hl⟩ => ?_⟩⟩
  · obtain ⟨t, mt, lt⟩ := cover _ (by simp) (by simp) h
    obtain ⟨l, ml, rfl⟩ := List.mem_map.mp mt
    exact ⟨l, ml, (lineSat_valF cg g l.1 l.2 (posOk_mono hE (hls l ml).1) (posOk_mono hE (hls l ml).2.1)).mp lt⟩
  · have lt := (lineSat_valF cg g l.1 l.2 (posOk_mono hE (hls l ml).1) (posOk_mono hE (hls l ml).2.1)).mpr hl
    rcases sat _ (List.mem_map.mpr ⟨l, ml, rfl⟩) with m | sat
    · simp at m
    · exact (sat _ lt).2.2

theorem encL_inj {l l' : List (Term × List Term × Term) × List (Term × List Term × Term)} (h : encL l = encL l') :
    l = l' := by
  simp only [encL, encP] at h
  obtain ⟨e₁, e₂⟩ := line_inj h
  have h₁ := encP_inj (P := l.1) (P' := l'.1) (by simp only [encP]; rw [e₁])
  have h₂ := encP_inj (P := l.2) (P' := l'.2) (by simp only [encP]; rw [e₂])
  exact Prod.ext h₁ h₂

end

section
variable {V : Type} {E Dm : Term → Prop} {den : Term → V → Prop} {dden : Term → List V → Prop} {K : Nat}

/-- Arrows whose lists of arguments, and of as many empty types, satisfy `A`. -/
def ArgsOf (A : List Term → Prop) (t : Term) : Prop :=
  ∀ k args ret, t = .tuple #[k, Term.list args, ret] → A args ∧ A (args.map fun _ => .map [])

/-- Whether a line of arrows is not empty. -/
noncomputable def liveB (den : Term → V → Prop) (n : Nat) (x : Term) : Bool :=
  bp (∃ l : List (Term × List Term × Term) × List (Term × List Term × Term), x = encL l ∧
    ¬FunSem.LineEmpty n (semP den l.1) (semP den l.2))

/-- The top arrow of arity `n`, from `n` arguments of `none()` to `term()`, with key `k`. -/
def topA (k : Int) (n : Nat) : Term × List Term × Term := (.integer k, List.replicate n (.map []), .atom "term")

/-- The positive arrows `fun_bdd_to_pos_dnf/2` applies for a line: the top arrow when it has none. -/
def posOf (k : Int) (n : Nat) : List (Term × List Term × Term) → List (Term × List Term × Term)
  | [] => [topA k n]
  | P => P

theorem posOf_cons (k : Int) (n : Nat) (p : Term × List Term × Term) (P : List (Term × List Term × Term)) :
    posOf k n (p :: P) = p :: P := rfl

theorem semP_top (fe : FunElem E den K (.map [])) (k : Int) (n : Nat) : semP den [topA k n] = [FunSem.top n] := by
  simp only [semP, List.map_cons, List.map_nil, FunSem.top, topA, List.map_replicate]
  have e₁ : den (.map []) = fun _ => False := funext fun v => propext (iff_false_intro (fe.none.2 v))
  have e₂ : den (.atom "term") = fun _ => True := funext fun v => propext (iff_true_intro (fe.term.2 v))
  rw [e₁, e₂]

theorem topA_ok (fe : FunElem E den K (.map [])) (k : Int) (n : Nat) : PosOk E n [topA k n] := by
  intro p mp
  rw [List.mem_singleton.mp mp]
  exact ⟨fun u mu => by rw [List.eq_of_mem_replicate mu]; exact fe.none.1, fe.term.1, by simp [topA]⟩

/-- `fun_bdd_to_pos_dnf/2` on BDDs other than the top one: the positive arrows of the non-empty lines, or the top
arrow for lines without any, without the single arrows other lines contain. Each function of the BDD is in one of
them, and each comes from a non-empty line of the BDD, whose functions the BDD holds. -/
theorem pos_dnf_run {Args : List Term → Prop} (fe : FunElem E den K (.map []))
    (fd : FunDom Dm E den dden K (.map []) Args) {E₀ : Term → Prop}
    (cg : DenCongr E₀ den) (hE : ∀ a, E a → E₀ a) {n : Nat} {L : Term → Prop} (hL : ∀ t, L t → FunLit E n t)
    {b : Term} (wb : Bdd L b) (ntop : b ≠ .atom "bdd_top")
    (hLA : ∀ t, L t → ArgsOf Args t := by intros; exact fun _ _ _ _ => ⟨trivial, trivial⟩)
    (hTop : Args (List.replicate n (.map [])) := by trivial) :
    ∃ Q : List (List (Term × List Term × Term)),
      (∀ m, K + 5 ≤ m → Elixir.Module.Types.Descr.«fun_bdd_to_pos_dnf/2» (D m) (.integer n) b =
        .ok (Term.list (Q.map encP))) ∧ (∀ q ∈ Q, PosOk E n q) ∧ (∀ q ∈ Q, q ≠ []) ∧
      (∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) → eval (valF E₀ den g) b = Bool.true →
        ∃ q ∈ Q, ∀ p ∈ semP den q, ∀ r ∈ g, FunSem.Allows p r) ∧
      (∀ q ∈ Q, ∃ N, PosOk E n N ∧ ¬FunSem.LineEmpty n (semP den q) (semP den N) ∧
        ∀ g : List (FunSem.Row V), (∀ p ∈ semP den q, ∀ r ∈ g, FunSem.Allows p r) →
          (∀ q' ∈ semP den N, ¬∀ r ∈ g, FunSem.Allows q' r) → eval (valF E₀ den g) b = Bool.true) ∧
      ∀ q ∈ Q, ∀ p ∈ q, Args p.2.1 := by
  obtain ⟨ls, dnf, hls, sem⟩ := bdd_sat_lines cg hE hL wb
  obtain ⟨k, leaf⟩ := leaf_fun (List.replicate n (.map []))
  let kept := ls.filter fun l => liveB den n (encL l)
  have hkept : ∀ l ∈ kept, l ∈ ls ∧ ¬FunSem.LineEmpty n (semP den l.1) (semP den l.2) := by
    intro l ml
    obtain ⟨ml, h⟩ := List.mem_filter.mp ml
    obtain ⟨l', e, h'⟩ := bp_true.mp h
    obtain rfl := encL_inj e
    exact ⟨ml, h'⟩
  have live : ∀ l ∈ ls, ¬FunSem.LineEmpty n (semP den l.1) (semP den l.2) → l ∈ kept := fun l ml h =>
    List.mem_filter.mpr ⟨ml, bp_true.mpr ⟨l, rfl, h⟩⟩
  have posOk : ∀ l ∈ ls, PosOk E n (posOf k n l.1) := by
    intro l ml
    cases h : l.1 with
    | nil => exact topA_ok fe k n
    | cons p P => rw [posOf_cons, ← h]; exact (hls l ml).1
  have posSem : ∀ l : List (Term × List Term × Term) × List (Term × List Term × Term),
      ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) →
      (∀ p ∈ semP den l.1, ∀ r ∈ g, FunSem.Allows p r) → ∀ p ∈ semP den (posOf k n l.1), ∀ r ∈ g, FunSem.Allows p r := by
    intro l g vg allP
    cases h : l.1 with
    | nil =>
      simp only [posOf]
      rw [semP_top fe]
      intro p mp r mr
      rw [List.mem_singleton.mp mp]
      exact FunSem.allows_top (vg r mr)
    | cons p P => rw [posOf_cons, ← h]; exact allP
  obtain ⟨out, run, from', sup⟩ := eliminate_run fe (n := n) (kept.map fun l => posOf k n l.1) [] (fun q mq => by
    obtain ⟨l, ml, rfl⟩ := List.mem_map.mp mq
    exact posOk l (hkept l ml).1) (by simp)
  have filt : ∀ m, K + 3 ≤ m → Erlang.lists.«filter/2» (D (m + 1))
      (.function false "Elixir.Module.Types.Descr" "-fun_bdd_to_dnf/1-fun-0-" 1 #[]) (Term.list (ls.map encL)) =
      .ok (Term.list (kept.map encL)) := by
    intro m hm
    rw [filter_list _ _ _ _ (liveB den n) _ fun x mx => ?_, List.filter_map]
    · rfl
    obtain ⟨l, ml, rfl⟩ := List.mem_map.mp mx
    obtain ⟨b', rb, sb⟩ := fun_line_sem fe fd n l.1 l.2 (hls l ml).1 (hls l ml).2.1
      (fun p mp => (hLA _ ((hls l ml).2.2.1 p mp) _ _ _ rfl).1) (fun p mp => (hLA _ ((hls l ml).2.2.2 p mp) _ _ _ rfl).1)
      (fun p mp => (hLA _ ((hls l ml).2.2.2 p mp) _ _ _ rfl).2)
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_bdd_to_dnf/1-fun-0-/1».pure]
    have e : liveB den n (encL l) = !b' := by
      unfold liveB
      cases b'
      · exact bp_true.mpr ⟨l, rfl, fun h => by have := sb.mpr h; cases this⟩
      · exact bp_false.mpr fun ⟨l', e, h⟩ => by
          obtain rfl := encL_inj e
          exact h (sb.mp rfl)
    simp only [Elixir.Module.Types.Descr.«-fun_bdd_to_dnf/1-fun-0-/1», Elixir.Module.Types.Descr.«fun_line_empty?/2»]
    rw [rb m hm, e]
    cases b' <;> rfl
  refine ⟨out, fun m hm => ?_, fun q mq => ?_, fun q mq => ?_, fun g vg hg => ?_, fun q mq => ?_,
    fun q mq p mp => ?_⟩
  rotate_right
  · rcases from' q mq with h | h
    · obtain ⟨l, ml, rfl⟩ := List.mem_map.mp h
      cases h' : l.1 with
      | nil =>
        rw [h'] at mp
        simp only [posOf, topA, List.mem_singleton] at mp
        subst mp
        exact hTop
      | cons p' P' =>
        rw [h', posOf_cons, ← h'] at mp
        exact (hLA _ ((hls l (hkept l ml).1).2.2.1 p mp) _ _ _ rfl).1
    · simp at h
  · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
    rw [Elixir.Module.Types.Descr.«fun_bdd_to_pos_dnf/2».eq_def]
    split
    · exact absurd rfl ntop
    have mp : Erlang.lists.«map/2» (D (m' + 1))
        (.function false "Elixir.Module.Types.Descr" "-fun_bdd_to_pos_dnf/2-fun-0-" 1 #[.integer n])
        (Term.list (kept.map encL)) = .ok (Term.list ((kept.map fun l => posOf k n l.1).map encP)) := by
      rw [map_list _ _ _ _ (fun x => match x with
          | .tuple ⟨[.nil, _]⟩ => Term.list [.tuple #[.integer k, Term.list (List.replicate n (.map [])), .atom "term"]]
          | .tuple ⟨[p, _]⟩ => p
          | _ => .nil) _ fun x mx => ?_]
      · simp only [List.map_map]
        refine congrArg (fun l => Except.ok (Term.list l)) (List.map_congr_left fun l _ => ?_)
        simp only [Function.comp]
        cases h : l.1 with
        | nil => simp [encL, h, encP, posOf, topA, Term.list]
        | cons p P => simp [encL, h, encP, posOf, Term.list]
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp mx
      rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_bdd_to_pos_dnf/2-fun-0-/1».pure]
      cases h : l.1 with
      | nil => simp [Elixir.Module.Types.Descr.«-fun_bdd_to_pos_dnf/2-fun-0-/2», encL, h, encP, Term.list, dup_nat, leaf]
      | cons p P => simp [Elixir.Module.Types.Descr.«-fun_bdd_to_pos_dnf/2-fun-0-/2», encL, h, encP, Term.list]
    have r := run (m' + 1) (by omega)
    simp only [List.map_nil] at r
    simp only [Elixir.Module.Types.Descr.«fun_bdd_to_dnf/1», dnf, Lynx.Except.ok_bind]
    simp [filt m' (by omega), mp]
    simpa using r
  · rcases from' q mq with h | h
    · obtain ⟨l, ml, rfl⟩ := List.mem_map.mp h
      exact posOk l (hkept l ml).1
    · simp at h
  · rcases from' q mq with h | h
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp h
      cases l.1 with
      | nil => simp [posOf]
      | cons p P => simp [posOf_cons]
    · simp at h
  · obtain ⟨l, ml, allP, noN⟩ := (sem g).mp hg
    have lv : ¬FunSem.LineEmpty n (semP den l.1) (semP den l.2) := fun h => by
      obtain ⟨q, mq, hq⟩ := h g vg allP
      exact noN q mq hq
    obtain ⟨q', mq', s'⟩ := sup (posOf k n l.1) (List.mem_append_left _ (List.mem_map.mpr ⟨l, live l ml lv, rfl⟩))
    have all' := posSem l g vg allP
    exact ⟨q', mq', fun p mp r mr => s' r (fun p' mp' => all' p' mp' r mr) p mp⟩
  · rcases from' q mq with h | h
    · obtain ⟨l, ml, rfl⟩ := List.mem_map.mp h
      obtain ⟨ml', lv⟩ := hkept l ml
      refine ⟨l.2, (hls l ml').2.1, ?_, fun g allP noN => (sem g).mpr ⟨l, ml', ?_, noN⟩⟩
      · cases h : l.1 with
        | nil =>
          rw [h] at lv
          simp only [posOf]
          rw [semP_top fe, ← FunSem.lineEmpty_top]
          simpa [semP] using lv
        | cons p P => rw [posOf_cons, ← h]; exact lv
      · cases h : l.1 with
        | nil => simp [semP]
        | cons p P => rw [h, posOf_cons] at allP; exact allP
    · simp at h

/-- No function of arity `n` satisfies a line exactly when the line is empty. -/
theorem lineEmpty_iff_none (n : Nat) (P N : List (FunSem.Arrow V)) :
    FunSem.LineEmpty n P N ↔ ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) →
      ¬((∀ p ∈ P, ∀ r ∈ g, FunSem.Allows p r) ∧ ∀ q ∈ N, ¬∀ r ∈ g, FunSem.Allows q r) := by
  constructor
  · intro h g vg ⟨allP, noN⟩
    obtain ⟨q, mq, hq⟩ := h g vg allP
    exact noN q mq hq
  · intro h g vg allP
    apply Classical.byContradiction
    intro hn
    exact h g vg ⟨allP, fun q mq hq => hn ⟨q, mq, hq⟩⟩

/-- Whether a BDD of arrows of arity `n` holds no function of arity `n`. -/
noncomputable def deadB (E₀ : Term → Prop) (den : Term → V → Prop) (n : Nat) (b : Term) : Bool :=
  bp (∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) → eval (valF E₀ den g) b = Bool.false)

/-- The lines of a BDD of arrows are all empty exactly when it holds no function. -/
theorem bdd_dead_run {Args : List Term → Prop} (fe : FunElem E den K (.map []))
    (fd : FunDom Dm E den dden K (.map []) Args) {E₀ : Term → Prop}
    (cg : DenCongr E₀ den) (hE : ∀ a, E a → E₀ a) {n : Nat} {L : Term → Prop} (hL : ∀ t, L t → FunLit E n t)
    {b : Term} (wb : Bdd L b) {m : Nat} (hm : K + 3 ≤ m)
    (hLA : ∀ t, L t → ArgsOf Args t := by intros; exact fun _ _ _ _ => ⟨trivial, trivial⟩) :
    ∃ lines, Elixir.Module.Types.Descr.«bdd_to_dnf/1» b = .ok lines ∧
      Erlang.lists.«all/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-bdds_non_empty_arities/1-fun-0-" 1 #[])
        lines = .ok (boolAtom (deadB E₀ den n b)) := by
  obtain ⟨ls, dnf, hls, sem⟩ := bdd_sat_lines cg hE hL wb
  let res : Term → Bool := fun x => bp (∃ l : List (Term × List Term × Term) × List (Term × List Term × Term),
    x = encL l ∧ FunSem.LineEmpty n (semP den l.1) (semP den l.2))
  have all := all_list (D (m + 1)) _ _ _ res (ls.map encL) fun x mx => by
    obtain ⟨l, ml, rfl⟩ := List.mem_map.mp mx
    obtain ⟨b', rb, sb⟩ := fun_line_sem fe fd n l.1 l.2 (hls l ml).1 (hls l ml).2.1
      (fun p mp => (hLA _ ((hls l ml).2.2.1 p mp) _ _ _ rfl).1) (fun p mp => (hLA _ ((hls l ml).2.2.2 p mp) _ _ _ rfl).1)
      (fun p mp => (hLA _ ((hls l ml).2.2.2 p mp) _ _ _ rfl).2)
    rw [Erlang.program.«Elixir.Module.Types.Descr:-bdds_non_empty_arities/1-fun-0-/1».pure]
    simp only [Elixir.Module.Types.Descr.«-bdds_non_empty_arities/1-fun-0-/1»,
      Elixir.Module.Types.Descr.«fun_line_empty?/2»]
    rw [rb m hm]
    congr 2
    cases b'
    · exact (bp_false.mpr fun ⟨l', e, h⟩ => by obtain rfl := encL_inj e; exact absurd (sb.mpr h) (by simp)).symm
    · exact (bp_true.mpr ⟨l, rfl, sb.mp rfl⟩).symm
  refine ⟨_, dnf, ?_⟩
  rw [all]
  congr 2
  unfold deadB
  cases h : (ls.map encL).all res
  · symm; refine bp_false.mpr fun dead => ?_
    obtain ⟨x, mx, hx⟩ := List.all_eq_false.mp h
    obtain ⟨l, ml, rfl⟩ := List.mem_map.mp mx
    refine absurd (bp_true.mpr ⟨l, rfl, (lineEmpty_iff_none n _ _).mpr fun g vg sat => ?_⟩) hx
    have := dead g vg
    rw [(sem g).mpr ⟨l, ml, sat⟩] at this
    cases this
  · symm; refine bp_true.mpr fun g vg => ?_
    cases he : eval (valF E₀ den g) b
    · rfl
    · obtain ⟨l, ml, sat⟩ := (sem g).mp he
      obtain ⟨l', e, le⟩ := bp_true.mp (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨l, ml, rfl⟩))
      obtain rfl := encL_inj e
      exact absurd sat ((lineEmpty_iff_none n _ _).mp le g vg)

/-- Maps from arities to BDDs of arrows of that arity. -/
def ArityBdds (E : Term → Prop) (R : List (Term × Term)) (A : List Term → Prop := fun _ => True) : Prop :=
  ∀ q v, mapLookup R q = some v → ∃ n : Nat, q = .integer n ∧ ∃ L : Term → Prop,
    (∀ t, L t → FunLit E n t ∧ ArgsOf A t) ∧ Bdd L v

/-- `bdds_non_empty_arities/1` finds no arity exactly when no arity holds a function. -/
theorem nonempty_arities_run {Args : List Term → Prop} (fe : FunElem E den K (.map []))
    (fd : FunDom Dm E den dden K (.map []) Args)
    {E₀ : Term → Prop} (cg : DenCongr E₀ den) (hE : ∀ a, E a → E₀ a) {R : List (Term × Term)}
    (hR : ArityBdds E R Args) :
    ∃ l : List Term, (∀ m, K + 5 ≤ m →
      Elixir.Module.Types.Descr.«bdds_non_empty_arities/1» (D m) (.map R) = .ok (Term.list l)) ∧
      (l = [] ↔ ∀ (n : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow n r) →
        evalR R (.integer n) (valF E₀ den g) = Bool.false) := by
  classical
  let dead : Term → Prop := fun x => ∃ e ∈ mapEntries R, x = .tuple #[e.1, e.2] ∧ ∀ (n : Nat), e.1 = .integer n →
    deadB E₀ den n e.2 = Bool.true
  let o : Term → Option Term := fun x => if dead x then none else
    match x with
    | .tuple ⟨[a, _]⟩ => some a
    | _ => none
  have each : ∀ e ∈ mapEntries R, ∀ m, K + 3 ≤ m →
      (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-bdds_non_empty_arities/1-fun-1-" 1 #[])
        #[.tuple #[e.1, e.2]] = .ok (fmAns (o (.tuple #[e.1, e.2]))) := by
    intro e me m hm
    obtain ⟨n, hn, L, hL, wb⟩ := hR e.1 e.2 (mapLookup_of_mem_mapEntries me)
    obtain ⟨lines, dnf, run⟩ := bdd_dead_run fe fd cg hE (fun t ht => (hL t ht).1) wb hm (fun t ht => (hL t ht).2)
    have hd : dead (.tuple #[e.1, e.2]) ↔ deadB E₀ den n e.2 = Bool.true := by
      constructor
      · rintro ⟨e', me', h, d⟩
        have h₀ := congrArg (fun a : Term => match a with | .tuple ⟨[x, _]⟩ => x | _ => .nil) h
        have h₁ := congrArg (fun a : Term => match a with | .tuple ⟨[_, y]⟩ => y | _ => .nil) h
        simp only at h₀ h₁
        rw [h₁]; exact d n (h₀ ▸ hn)
      · intro d
        refine ⟨e, me, rfl, fun n' hn' => ?_⟩
        rw [hn] at hn'
        simp only [Term.integer.injEq] at hn'
        obtain rfl : n' = n := by omega
        exact d
    rw [Erlang.program.«Elixir.Module.Types.Descr:-bdds_non_empty_arities/1-fun-1-/1».pure]
    simp only [Elixir.Module.Types.Descr.«-bdds_non_empty_arities/1-fun-1-/1»]
    simp only [dnf, pure, Except.pure, Lynx.Except.ok_bind]
    erw [run]
    cases h : deadB E₀ den n e.2
    · have : ¬dead (.tuple #[e.1, e.2]) := fun d => by rw [hd.mp d] at h; cases h
      simp [o, this, boolAtom, fmAns, Term.isMember]
    · have : dead (.tuple #[e.1, e.2]) := hd.mpr h
      simp [o, this, boolAtom, fmAns, Term.isMember]
  refine ⟨((mapEntries R).map fun e => Term.tuple #[e.1, e.2]).filterMap o, fun m hm => ?_, ?_⟩
  · obtain ⟨m', rfl, hm'⟩ : ∃ m', m = m' + 2 ∧ K + 3 ≤ m' := ⟨m - 2, by omega, by omega⟩
    unfold Elixir.Module.Types.Descr.«bdds_non_empty_arities/1»
    simp only [Erlang.maps.«to_list/1», Lynx.Except.ok_bind, pure, Except.pure]
    exact filtermap_list _ _ _ _ o _ fun x mx => by
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
      exact each e me m' hm'
  · rw [List.filterMap_eq_nil_iff]
    constructor
    · intro h n g vg
      cases hl : mapLookup R (.integer n) with
      | none => simp [evalR, hl]
      | some b =>
        obtain ⟨e, me, ek, rfl⟩ := lookup_entry hl
        have ho := h _ (List.mem_map.mpr ⟨e, me, rfl⟩)
        have d : dead (.tuple #[e.1, e.2]) := by
          refine Classical.byContradiction fun nd => ?_
          simp [o, nd] at ho
        obtain ⟨e', me', h', d'⟩ := d
        have h₀ := congrArg (fun a : Term => match a with | .tuple ⟨[x, _]⟩ => x | _ => .nil) h'
        have h₁ := congrArg (fun a : Term => match a with | .tuple ⟨[_, y]⟩ => y | _ => .nil) h'
        simp only at h₀ h₁
        have en : e.1 = .integer n := (integer_compareExact_eq n e.1).mp ek
        simp only [evalR, hl, Option.elim]
        rw [h₁]
        exact bp_true.mp (d' n (h₀ ▸ en)) g vg
    · intro h x mx
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
      obtain ⟨n, hn, -⟩ := hR e.1 e.2 (mapLookup_of_mem_mapEntries me)
      have d : dead (.tuple #[e.1, e.2]) := ⟨e, me, rfl, fun n' hn' => by
        rw [hn] at hn'
        simp only [Term.integer.injEq] at hn'
        obtain rfl : n' = n := by omega
        refine bp_true.mpr fun g vg => ?_
        have := h n' g vg
        simpa [evalR, ← hn, mapLookup_of_mem_mapEntries me, Option.elim] using this⟩
      simp [o, d]

/-- The domain of positive arrows, as `fun_normalize/2` folds it: `term()` or a domain. -/
def NDom (Dm : Term → Prop) (t : Term) : Prop := t = .atom "term" ∨ Dm t

/-- The argument lists of such a domain. -/
def nden (dden : Term → List V → Prop) (t : Term) (x : List V) : Prop := t = .atom "term" ∨ dden t x

/-- The fold of `fun_normalize/2` intersects the domains of the lines, and gathers the lines in reverse. -/
theorem domain_fold {Args : List Term → Prop} (fd : FunDom Dm E den dden K (.map []) Args) {n : Nat} :
    ∀ (Q : List (List (Term × List Term × Term))), (∀ q ∈ Q, PosOk E n q) → (∀ q ∈ Q, ∀ p ∈ q, Args p.2.1) →
      ∀ (dom₀ : Term) (acc : List (List (Term × List Term × Term))), NDom Dm dom₀ →
      ∃ dom, NDom Dm dom ∧ (Q ≠ [] → Dm dom) ∧ (∀ m, K + 2 ≤ m → Erlang.lists.«foldl_1/3» (D m)
          (.function false "Elixir.Module.Types.Descr" "-fun_normalize/2-fun-0-" 2 #[])
          (.tuple #[dom₀, Term.list (acc.map encP)]) (Term.list (Q.map encP)) =
            .ok (.tuple #[dom, Term.list ((Q.reverse ++ acc).map encP)])) ∧
        ∀ x, nden dden dom x ↔ nden dden dom₀ x ∧ ∀ q ∈ Q, ∃ p ∈ semP den q, FunSem.InDomR p.1 x
  | [], _, _, dom₀, acc, h₀ => ⟨dom₀, h₀, fun h => absurd rfl h, fun m _ => by simp [Erlang.lists.«foldl_1/3», Term.list], fun x => by simp⟩
  | q :: Q, hQ, hQA, dom₀, acc, h₀ => by
    obtain ⟨fdom, hfd, rfd, sfd⟩ := fetch_domain_sem fd n q (hQ q List.mem_cons_self) (hQA q List.mem_cons_self)
    obtain ⟨dom₁, h₁, run₁, sem₁⟩ : ∃ dom₁, NDom Dm dom₁ ∧ (∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«bare_intersection/2» (D m) dom₀ fdom = .ok dom₁) ∧
        ∀ x, nden dden dom₁ x ↔ nden dden dom₀ x ∧ dden fdom x := by
      rcases h₀ with rfl | h₀
      · refine ⟨fdom, Or.inr hfd, fun m _ => inter_term_left _ _, fun x => ?_⟩
        simp only [nden, true_or, true_and]
        constructor
        · rintro (h | h)
          · obtain ⟨X, rfl⟩ := fd.isMap hfd; cases h
          · exact h
        · exact Or.inr
      · obtain ⟨c, hc, rc, sc⟩ := fd.inter h₀ hfd
        refine ⟨c, Or.inr hc, rc, fun x => ?_⟩
        have nt : ∀ {t}, Dm t → t ≠ .atom "term" := fun ht e => by
          obtain ⟨X, rfl⟩ := fd.isMap ht; cases e
        simp only [nden, nt hc, nt h₀, false_or]
        exact sc x
    obtain ⟨dom, hd, hne, run, sem⟩ := domain_fold fd Q (fun q' mq => hQ q' (List.mem_cons_of_mem _ mq))
      (fun q' mq => hQA q' (List.mem_cons_of_mem _ mq)) dom₁ (q :: acc) h₁
    have hdm : Dm dom := by
      cases Q with
      | nil =>
        have e : dom = dom₁ := by
          have := run (K + 2) (Nat.le_refl _)
          simp [Erlang.lists.«foldl_1/3», Term.list] at this
          exact this.symm
        subst e
        rcases h₁ with rfl | h
        · rcases h₀ with rfl | h₀
          · exact absurd (run₁ K (Nat.le_refl _)) (by rw [inter_term_left]; intro e; cases e; obtain ⟨X, h⟩ := fd.isMap hfd; cases h)
          · obtain ⟨c, hc, rc, -⟩ := fd.inter h₀ hfd
            have := (run₁ K (Nat.le_refl _)).symm.trans (rc K (Nat.le_refl _))
            cases this; obtain ⟨X, h⟩ := fd.isMap hc; cases h
        · exact h
      | cons _ _ => exact hne (by simp)
    refine ⟨dom, hd, fun _ => hdm, fun m hm => ?_, fun x => ?_⟩
    · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
      rw [Erlang.lists.«foldl_1/3».eq_def]
      simp only [List.map_cons, Term.list]
      rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_normalize/2-fun-0-/2».pure]
      simp only [Elixir.Module.Types.Descr.«-fun_normalize/2-fun-0-/2»]
      rw [rfd m' (by omega), Lynx.Except.ok_bind, run₁ m' (by omega), Lynx.Except.ok_bind]
      have r := run (m' + 1) hm
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, Term.list] at r ⊢
      exact r
    · rw [sem, sem₁, sfd]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

open Classical in
/-- Removing a key from a map, for keys only equal to themselves. -/
theorem lookup_drop_key (k : Term) (hk : ∀ x, compareExact (fuel k x) k x = .eq ↔ x = k)
    (hk' : ∀ x, compareExact (fuel x k) x k = .eq ↔ x = k) : ∀ (R : List (Term × Term)) (q : Term),
    mapLookup (R.filter fun e => !decide (Term.compareExact (Term.fuel k e.1) k e.1 = .eq)) q =
      (if q = k then none else mapLookup R q : Option Term)
  | [], q => by simp [mapLookup]
  | e :: R, q => by
    have ih := lookup_drop_key k hk hk' R q
    by_cases he : e.1 = k
    · have : (!decide (Term.compareExact (Term.fuel k e.1) k e.1 = .eq)) = Bool.false := by
        simp [he]
      rw [List.filter_cons, this]
      simp only [Bool.false_eq_true, ite_false]
      rw [ih]
      by_cases hq : q = k
      · simp [hq]
      · have nq : ¬compareExact (fuel q e.1) q e.1 = .eq := by rw [he, hk']; exact hq
        simp [hq, mapLookup, nq]
    · have : (!decide (Term.compareExact (Term.fuel k e.1) k e.1 = .eq)) = Bool.true := by
        simp [hk, he]
      rw [List.filter_cons, this]
      simp only [ite_true]
      by_cases hq : q = k
      · subst hq
        have nq : ¬compareExact (fuel q e.1) q e.1 = .eq := by rw [hk]; exact he
        simp only [mapLookup, List.find?_cons, nq, decide_false, equalExact_eq_decide] at ih ⊢
        simp
      · simp only [hq, ite_false] at ih ⊢
        simp only [mapLookup, List.find?_cons, equalExact_eq_decide] at ih ⊢
        split <;> simp_all

open Classical in
/-- Removing an arity from a map of arities. -/
theorem lookup_drop (n : Int) (R : List (Term × Term)) (q : Term) :
    mapLookup (R.filter fun e => !decide (Term.compareExact (Term.fuel (.integer n) e.1) (.integer n) e.1 = .eq)) q =
      (if q = .integer n then none else mapLookup R q : Option Term) :=
  lookup_drop_key (.integer n) (integer_compareExact_eq n) (fun x => compareExact_eq_integer x n) R q

theorem arityBdds_drop {R : List (Term × Term)} {A : List Term → Prop} (h : ArityBdds E R A) (n : Int) :
    ArityBdds E (R.filter fun e => !decide (Term.compareExact (Term.fuel (.integer n) e.1) (.integer n) e.1 = .eq)) A := by
  intro q v hv
  classical
  rw [lookup_drop] at hv
  split at hv
  · cases hv
  · exact h q v hv

/-- The lines `fun_normalize/2` applies, for the BDD `b` of arity `n`: each function of the BDD is in one of them,
and each comes from a non-empty line of the BDD, whose functions the BDD holds. -/
structure NormOk (E E₀ : Term → Prop) (den : Term → V → Prop) (n : Nat) (b : Term)
    (Q : List (List (Term × List Term × Term))) : Prop where
  pos : ∀ q ∈ Q, PosOk E n q
  nonempty : ∀ q ∈ Q, q ≠ []
  cover : ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) → eval (valF E₀ den g) b = Bool.true →
    ∃ q ∈ Q, ∀ p ∈ semP den q, ∀ r ∈ g, FunSem.Allows p r
  live : ∀ q ∈ Q, ∃ N, PosOk E n N ∧ ¬FunSem.LineEmpty n (semP den q) (semP den N) ∧
    ∀ g : List (FunSem.Row V), (∀ p ∈ semP den q, ∀ r ∈ g, FunSem.Allows p r) →
      (∀ q' ∈ semP den N, ¬∀ r ∈ g, FunSem.Allows q' r) → eval (valF E₀ den g) b = Bool.true

/-- `fun_bdd_to_pos_dnf/2` on the lines of a BDD of arrows. -/
theorem pos_dnf_norm {Args : List Term → Prop} (fe : FunElem E den K (.map []))
    (fd : FunDom Dm E den dden K (.map []) Args) {E₀ : Term → Prop}
    (cg : DenCongr E₀ den) (hE : ∀ a, E a → E₀ a) {n : Nat} {L : Term → Prop} (hL : ∀ t, L t → FunLit E n t)
    {b : Term} (wb : Bdd L b)
    (hLA : ∀ t, L t → ArgsOf Args t := by intros; exact fun _ _ _ _ => ⟨trivial, trivial⟩)
    (hTop : Args (List.replicate n (.map [])) := by trivial) :
    ∃ Q, (∀ m, K + 5 ≤ m → Elixir.Module.Types.Descr.«fun_bdd_to_pos_dnf/2» (D m) (.integer n) b =
      .ok (Term.list (Q.map encP))) ∧ NormOk E E₀ den n b Q ∧ ∀ q ∈ Q, ∀ p ∈ q, Args p.2.1 := by
  by_cases top : b = .atom "bdd_top"
  · subst top
    obtain ⟨k, leaf⟩ := leaf_fun (List.replicate n (.map []))
    let a : Term × List Term × Term := (.integer k, List.replicate n (.map []), .atom "term")
    have semT : semP den [a] = [FunSem.top n] := semP_top fe k n
    refine ⟨[[a]], fun m _ => ?_, ⟨fun q mq => ?_, fun q mq => by rw [List.mem_singleton.mp mq]; simp, fun g vg _ => ⟨[a], List.mem_singleton_self _, ?_⟩,
      fun q mq => ⟨[], by simp [PosOk], ?_, fun g _ _ => eval_top _⟩⟩, fun q mq p mp => ?_⟩
    rotate_right
    · rw [List.mem_singleton.mp mq] at mp; rw [List.mem_singleton.mp mp]; exact hTop
    · rw [Elixir.Module.Types.Descr.«fun_bdd_to_pos_dnf/2».eq_def]
      simp [dup_nat, leaf, encP, Term.list, a]
    · rw [List.mem_singleton.mp mq]
      intro p mp
      rw [List.mem_singleton.mp mp]
      exact ⟨fun u mu => by rw [List.eq_of_mem_replicate mu]; exact fe.none.1, fe.term.1, by simp [a]⟩
    · rw [semT]
      intro p mp r mr
      rw [List.mem_singleton.mp mp]
      exact FunSem.allows_top (vg r mr)
    · rw [List.mem_singleton.mp mq, semT]
      simp only [semP, List.map_nil]
      exact fun h => FunSem.lineEmpty_nil n ((FunSem.lineEmpty_top n []).mpr h)
  · obtain ⟨Q, run, pos, ne, cover, live, args⟩ := pos_dnf_run fe fd cg hE hL wb top hLA hTop
    exact ⟨Q, run, ⟨pos, ne, cover, live⟩, args⟩

theorem foldl3_of_1 (d : Dispatcher) (mo nm : String) (caps : Array Term) (acc r : Term) (l : List Term)
    (h : Erlang.lists.«foldl_1/3» d (.function false mo nm 2 caps) acc (Term.list l) = .ok r) :
    Erlang.lists.«foldl/3» d (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  cases l with
  | nil =>
    have e : acc = r := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using h
    subst e
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at h
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using h

/-- `fun_normalize/2` on a union of arities, at the arity `n`: the domain and lines of the BDD of `n` when it holds
functions, or else `:badfun` exactly when no arity holds functions, and `:badarity` otherwise. -/
theorem normalize_union {Args : List Term → Prop} (fe : FunElem E den K (.map []))
    (fd : FunDom Dm E den dden K (.map []) Args)
    {E₀ : Term → Prop} (cg : DenCongr E₀ den) (hE : ∀ a, E a → E₀ a) {X R : List (Term × Term)}
    (hX : mapLookup X (.atom "fun") = some (.tuple #[.atom "union", .map R])) (hR : ArityBdds E R Args) (n : Nat)
    (hTop : Args (List.replicate n (.map [])) := by trivial) :
    ∃ res, (∀ m, K + 8 ≤ m → Elixir.Module.Types.Descr.«fun_normalize/2» (D m) (.map X) (.integer n) = .ok res) ∧
      ((∃ b dom Q, mapLookup R (.integer n) = some b ∧ NormOk E E₀ den n b Q ∧ Q ≠ [] ∧ Dm dom ∧
          (∀ x, dden dom x ↔ ∀ q ∈ Q, ∃ p ∈ semP den q, FunSem.InDomR p.1 x) ∧
          res = .tuple #[.atom "ok", dom, Term.list (Q.reverse.map encP)]) ∨
        ((∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) → evalR R (.integer n) (valF E₀ den g) = Bool.false) ∧
          (res = .atom "badfun" ↔ ∀ (a : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow a r) →
            evalR R (.integer a) (valF E₀ den g) = Bool.false) ∧
          (res = .atom "badfun" ∨ ∃ o, res = .tuple #[.atom "badarity", .atom "positive", o]))) := by
  classical
  let rest := R.filter fun e => !decide (Term.compareExact (Term.fuel (.integer n) e.1) (.integer n) e.1 = .eq)
  have evalRest : ∀ (a : Nat) ρ, a ≠ n → evalR rest (.integer a) ρ = evalR R (.integer a) ρ := by
    intro a ρ ha
    simp only [evalR, rest, lookup_drop, Term.integer.injEq]
    rw [ite_eq_right (by omega)]
  have restN : ∀ ρ, evalR rest (.integer n) ρ = Bool.false := by
    intro ρ; simp [evalR, rest, lookup_drop, -integer_compareExact_eq]
  -- What `bdds_non_empty_arities/1` answers on the other arities, once the arity `n` holds no function.
  have others : ∀ (dead : ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) →
      evalR R (.integer n) (valF E₀ den g) = Bool.false) (R' : List (Term × Term)), ArityBdds E R' Args →
      (∀ (a : Nat) ρ, a ≠ n → evalR R' (.integer a) ρ = evalR R (.integer a) ρ) →
      (∀ ρ, evalR R' (.integer n) ρ = Bool.false ∨ evalR R' (.integer n) ρ = evalR R (.integer n) ρ) →
      ∃ res, (∀ m, K + 5 ≤ m → (do
          let l ← Elixir.Module.Types.Descr.«bdds_non_empty_arities/1» (D m) (.map R')
          match l with
          | .nil => pure (Term.atom "badfun")
          | o => pure (Term.tuple #[.atom "badarity", .atom "positive", o])) = .ok res) ∧
        (res = .atom "badfun" ↔ ∀ (a : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow a r) →
            evalR R (.integer a) (valF E₀ den g) = Bool.false) ∧
        (res = .atom "badfun" ∨ ∃ o, res = .tuple #[.atom "badarity", .atom "positive", o]) := by
    intro dead R' hR' same atN
    obtain ⟨l, run, sem⟩ := nonempty_arities_run fe fd cg hE hR'
    have iff : (∀ (a : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow a r) →
        evalR R' (.integer a) (valF E₀ den g) = Bool.false) ↔
        ∀ (a : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow a r) →
          evalR R (.integer a) (valF E₀ den g) = Bool.false := by
      constructor
      · intro h a g vg
        by_cases ha : a = n
        · subst ha; exact dead g vg
        · rw [← same a _ ha]; exact h a g vg
      · intro h a g vg
        by_cases ha : a = n
        · subst ha
          rcases atN (valF E₀ den g) with e | e
          · exact e
          · rw [e]; exact h a g vg
        · rw [same a _ ha]; exact h a g vg
    cases l with
    | nil =>
      refine ⟨.atom "badfun", fun m hm => by rw [run m hm]; rfl, ⟨fun _ => iff.mp (sem.mp rfl), fun _ => rfl⟩,
        Or.inl rfl⟩
    | cons o os =>
      refine ⟨.tuple #[.atom "badarity", .atom "positive", Term.list (o :: os)], fun m hm => by rw [run m hm]; rfl,
        Iff.intro (fun h => by cases h) (fun h => by have := sem.mpr (iff.mpr h); cases this), Or.inr ⟨_, rfl⟩⟩
  have shape : ∀ d, Elixir.Module.Types.Descr.«fun_normalize/2» d (.map X) (.integer n) =
      (do
        let t ← Erlang.maps.«take/2» (.integer n) (.map R)
        match t with
        | .tuple ⟨[bdd, rest]⟩ => do
          let q ← Elixir.Module.Types.Descr.«fun_bdd_to_pos_dnf/2» d (.integer n) bdd
          let acc ← Erlang.lists.«foldl/3» d (.function false "Elixir.Module.Types.Descr" "-fun_normalize/2-fun-0-" 2 #[])
            (.tuple #[.atom "term", .nil]) q
          match acc with
          | .tuple ⟨[dom, arrows]⟩ => do
            let e ← Erlang.erlang.«==/2» arrows .nil
            match e with
            | .atom "false" => pure (.tuple #[.atom "ok", dom, arrows])
            | .atom "true" => do
              let l ← Elixir.Module.Types.Descr.«bdds_non_empty_arities/1» d rest
              match l with
              | .nil => pure (.atom "badfun")
              | o => pure (.tuple #[.atom "badarity", .atom "positive", o])
            | u => .error (.error (.tuple #[.atom "case_clause", u]))
          | u => .error (.error (.tuple #[.atom "badmatch", u]))
        | .atom "error" => do
          let l ← Elixir.Module.Types.Descr.«bdds_non_empty_arities/1» d (.map R)
          match l with
          | .nil => pure (.atom "badfun")
          | o => pure (.tuple #[.atom "badarity", .atom "positive", o])
        | u => .error (.error (.tuple #[.atom "case_clause", u]))) := by
    intro d
    rw [Elixir.Module.Types.Descr.«fun_normalize/2».eq_def]
    simp [getMapKeys_single, hX]
    rfl
  cases hl : mapLookup R (.integer n) with
  | none =>
    have dead : ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) →
        evalR R (.integer n) (valF E₀ den g) = Bool.false := fun g _ => by simp [evalR, hl]
    obtain ⟨res, run, sem, sh⟩ := others dead R hR (fun _ _ _ => rfl) (fun _ => Or.inr rfl)
    refine ⟨res, fun m hm => ?_, Or.inr ⟨dead, sem, sh⟩⟩
    rw [shape]
    simp only [Erlang.maps.«take/2», hl, Lynx.Except.ok_bind]
    exact run m (by omega)
  | some b =>
    obtain ⟨n', hn', L, hL, wb⟩ := hR _ _ hl
    simp only [Term.integer.injEq] at hn'
    obtain rfl : n = n' := by omega
    obtain ⟨Q, rQ, nQ, qA⟩ := pos_dnf_norm fe fd cg hE (fun t ht => (hL t ht).1) wb (fun t ht => (hL t ht).2) hTop
    obtain ⟨dom, -, hdom, rdom, sdom⟩ := domain_fold fd Q nQ.pos qA (.atom "term") [] (Or.inl rfl)
    have fold : ∀ m, K + 2 ≤ m → Erlang.lists.«foldl/3» (D m)
        (.function false "Elixir.Module.Types.Descr" "-fun_normalize/2-fun-0-" 2 #[])
        (.tuple #[.atom "term", .nil]) (Term.list (Q.map encP)) =
          .ok (.tuple #[dom, Term.list (Q.reverse.map encP)]) := fun m hm =>
      foldl3_of_1 _ _ _ _ _ _ _ (by simpa using rdom m hm)
    cases Q with
    | nil =>
      have dead : ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) →
          evalR R (.integer n) (valF E₀ den g) = Bool.false := fun g vg => by
        simp only [evalR, hl, Option.elim]
        cases he : eval (valF E₀ den g) b
        · rfl
        · obtain ⟨q, mq, -⟩ := nQ.cover g vg he; cases mq
      obtain ⟨res, run, sem, sh⟩ := others dead rest (arityBdds_drop hR n) evalRest (fun ρ => Or.inl (restN ρ))
      refine ⟨res, fun m hm => ?_, Or.inr ⟨dead, sem, sh⟩⟩
      rw [shape]
      simp only [Erlang.maps.«take/2», hl, Lynx.Except.ok_bind, equalExact_eq_decide]
      rw [rQ m (by omega), Lynx.Except.ok_bind, fold m (by omega), Lynx.Except.ok_bind]
      simp [Term.list, Erlang.erlang.«==/2», -integer_compareExact_eq]
      exact run m (by omega)
    | cons q Q' =>
      refine ⟨.tuple #[.atom "ok", dom, Term.list ((q :: Q').reverse.map encP)], fun m hm => ?_,
        Or.inl ⟨b, dom, q :: Q', rfl, nQ, by simp, hdom (by simp), fun x => ?_, rfl⟩⟩
      · rw [shape]
        simp only [Erlang.maps.«take/2», hl, Lynx.Except.ok_bind, equalExact_eq_decide]
        rw [rQ m (by omega), Lynx.Except.ok_bind, fold m (by omega), Lynx.Except.ok_bind]
        have ne : Term.list ((Q'.map encP).reverse ++ [encP q]) ≠ .nil := by
          cases h : (Q'.map encP).reverse <;> simp [Term.list]
        simp [Erlang.erlang.«==/2», List.reverse_cons, ne]
      · have nt : dom ≠ .atom "term" := fun e => by
          obtain ⟨X, h⟩ := fd.isMap (hdom (by simp)); rw [e] at h; cases h
        have := sdom x
        simp only [nden, nt, false_or, true_or, true_and] at this
        exact this

end

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {K : Nat} {seen : Term}

/-- `fun_apply_static/2` applies each line of positive arrows to nonempty arguments, and unites the results. -/
theorem apply_static_lines (fe : FunElem E den K (.map [])) (n : Nat) (args : List Term) (hargs : ∀ a ∈ args, E a)
    (ne : ∀ a ∈ args, ∃ v, den a v) (len : args.length = n) (Q : List (List (Term × List Term × Term)))
    (hQ : ∀ q ∈ Q, PosOk E n q) :
    ∃ r, E r ∧ (∀ m, K + 1 ≤ m →
      Elixir.Module.Types.Descr.«fun_apply_static/2» (D m) (Term.list args) (Term.list (Q.map encP)) = .ok r) ∧
      ∀ v, den r v ↔ ∃ q ∈ Q, FunSem.App (FunSem.InDomR (args.map den)) (fun _ => True) (semP den q) v := by
  let G : Term → V → Prop := fun t v => ∃ q ∈ Q, t = encP q ∧
    FunSem.App (FunSem.InDomR (args.map den)) (fun _ => True) (semP den q) v
  have prod : ∀ x, ProdSem den [args] x ↔ FunSem.InDomR (args.map den) x := fun x => by simp [ProdSem]
  obtain ⟨r, hr, run, s⟩ := foldl_or (K + 1) "Elixir.Module.Types.Descr" "-fun_apply_static/3-fun-0-"
    #[Term.list args, .map []] E den G (Q.map encP) (by
      intro t mt a ha
      obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mt
      obtain ⟨r, hr, run, s⟩ := aux_apply_sem fe n q (hQ q mq) a (.atom "term") [args] ha fe.term.1
        (fun p mp => by
          rw [List.mem_singleton.mp mp]
          exact ⟨len, fun e me => ⟨hargs e me, ne e me⟩⟩) (by simp)
      refine ⟨r, hr, fun m hm => ?_, fun v => ?_⟩
      · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
        rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_apply_static/3-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-fun_apply_static/3-fun-0-/4»] using run m' hm'
      · rw [s, app_congr_I prod, app_congr_r _ (fun v => iff_true_intro (fe.term.2 v))]
        refine or_congr Iff.rfl ⟨fun h => ⟨q, mq, rfl, h⟩, fun ⟨q', mq', e, h⟩ => ?_⟩
        rw [encP_inj e]; exact h) (.map []) fe.none.1
  refine ⟨r, hr, fun m hm => by
      unfold Elixir.Module.Types.Descr.«fun_apply_static/2» Elixir.Module.Types.Descr.«fun_apply_static/3»
      simpa using run m hm,
    fun v => ?_⟩
  rw [s]
  simp only [fe.none.2, false_or, List.mem_map, G]
  constructor
  · rintro ⟨_, ⟨q, mq, rfl⟩, q', mq', e, h⟩
    exact ⟨q', mq', h⟩
  · rintro ⟨q, mq, h⟩
    exact ⟨_, ⟨q, mq, rfl⟩, q, mq, rfl, h⟩

end

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop}

/-- Applying positive arrows that cover non-empty arguments: every row of a function in the arrows is allowed by the
arrow from the arguments to any type that holds the results of the application. -/
theorem app_allows {n : Nat} (args : List Term) (len : args.length = n) (ne : ∃ w, FunSem.InDomR (args.map den) w)
    (q : List (Term × List Term × Term)) (hq : PosOk E n q)
    (cover : ∀ x, FunSem.InDomR (args.map den) x → ∃ p ∈ semP den q, FunSem.InDomR p.1 x)
    (s : V → Prop) (hs : ∀ v, FunSem.App (FunSem.InDomR (args.map den)) (fun _ => True) (semP den q) v → s v) :
    ∀ r, FunSem.ValidRow n r → (∀ p ∈ semP den q, FunSem.Allows p r) → FunSem.Allows (args.map den, s) r := by
  obtain ⟨w, hw⟩ := ne
  have qne : semP den q ≠ [] := by
    obtain ⟨p, mp, -⟩ := cover w hw
    exact List.ne_nil_of_mem mp
  have lP : ∀ p ∈ semP den q, p.1.length = n := by
    intro p mp
    obtain ⟨p', mp', rfl⟩ := List.mem_map.mp mp
    simp [(hq p' mp').2.2]
  have noRow := (FunSem.noRow_app (semP den q) (args.map den) s w hw cover).mpr hs
  have phi := (FunSem.phiS_iff _ _ _ (fun p mp => by rw [lP p mp]; simp [len])).mpr noRow
  exact (FunSem.neg_iff_phi n _ qne lP _ _ (by simp [len])).mpr phi

end

theorem leaf_arrow (args : List Term) {ret : Term} (hr : Static ret) : ∃ k : Int,
    Elixir.Module.Types.Descr.«bdd_leaf_new/2» (Term.list args) ret = .ok (.tuple #[.integer k, Term.list args, ret]) := by
  obtain ⟨hash, hrun, -⟩ := Erlang.erlang.phash2_range (.cons (Term.list args) ret)
  have nl : Erlang.erlang.«is_list/1» ret = .ok (.atom "false") := by
    rcases hr with rfl | ⟨X, rfl, -⟩ | ⟨r, st, g, rfl⟩ <;> rfl
  unfold Elixir.Module.Types.Descr.«bdd_leaf_new/2»
  cases args <;> simp [hrun, Elixir.Module.Types.Descr.«bdd_leaf_key/2», nl, Term.list]

/-- The arrow from static arguments to a static return. -/
theorem fun2_run (args : List Term) (hargs : ∀ e ∈ args, Static e) {ret : Term} (hr : Static ret) : ∃ k : Int,
    Elixir.Module.Types.Descr.«bdd_leaf_new/2» (Term.list args) ret = .ok (.tuple #[.integer k, Term.list args, ret]) ∧
    ∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«fun/2» (D m) (Term.list args) ret =
      .ok (.map [(.atom "fun", .tuple #[.atom "union", .map [(.integer args.length, .tuple #[.integer k, Term.list args, ret])]])]) := by
  obtain ⟨k, leaf⟩ := leaf_arrow args hr
  obtain ⟨r, ⟨s, d, rfl⟩, run⟩ := foldl_uni 1 "Elixir.Module.Types.Descr" "-fun_descr/2-fun-0-" #[]
    (fun a => ∃ s d, a = .tuple #[s, d, .atom "false"]) args (by
      intro x mx a ⟨s, d, ha⟩
      subst ha
      refine ⟨.tuple #[.cons x s, .cons x d, .atom "false"], ⟨_, _, rfl⟩, fun m hm => ?_⟩
      obtain ⟨m', rfl, -⟩ := succ_of_le hm
      rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_descr/2-fun-0-/2».pure]
      simp [Elixir.Module.Types.Descr.«-fun_descr/2-fun-0-/2», split_static (hargs x mx),
        Lynx.Except.orElse]) (.tuple #[.nil, .nil, .atom "false"]) ⟨_, _, rfl⟩
  refine ⟨k, leaf, fun m hm => ?_⟩
  have hl : Erlang.erlang.«is_list/1» (Term.list args) = .ok (.atom "true") := by
    cases args <;> simp [Erlang.erlang.«is_list/1»]
  unfold Elixir.Module.Types.Descr.«fun/2» Elixir.Module.Types.Descr.«fun_descr/2»
  simp [hl, length_list, run m hm, split_static hr, Lynx.Except.orElse, isMember,
    Elixir.Module.Types.Descr.«fun_new/3», leaf]

theorem descrC_fn {Fn Fn' TF LF MF : Term → Prop} (h : ∀ x, Fn x → Fn' x) {X : List (Term × Term)}
    (sX : DescrC Fn TF LF MF X) : DescrC Fn' TF LF MF X := by
  refine ⟨sX.keys, fun name x hx => ?_⟩
  rcases sX.fields name x hx with h₁ | h₂ | ⟨e, f⟩ | h₄ | h₅ | h₆
  · exact Or.inl h₁
  · exact Or.inr (Or.inl h₂)
  · exact Or.inr (Or.inr (Or.inl ⟨e, h x f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h₄)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₅))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h₆))))

section
variable {t : Term} {n : Nat}

theorem domA_de {a : Term} (ha : DomZ (level t n).E a) : DE (level t n).E a := by
  obtain ⟨-, X, rfl, sX⟩ := ha
  exact Or.inr ⟨X, rfl, descrC_fn (fun x h => by rw [h]; exact funA_top) sX⟩

end

section
variable {t : Term} {n : Nat}

/-- Functions of arity `a` in the function field of a map. -/
def FunIn (t : Term) (n : Nat) (X : List (Term × Term)) (a : Nat) (g : List (FunSem.Row (level t n).V)) : Prop :=
  ∃ F, mapLookup X (.atom "fun") = some F ∧ arityOf F (.integer a) (valF (level t n).E (level t n).den g) = Bool.true

open Classical in
theorem lookup_drop_fun (X : List (Term × Term)) (q : Term) :
    mapLookup (X.filter fun e => !decide (Term.compareExact (Term.fuel (.atom "fun") e.1) (.atom "fun") e.1 = .eq)) q =
      (if q = .atom "fun" then none else mapLookup X q : Option Term) := by
  classical
  exact lookup_drop_key (.atom "fun") (atom_compareExact_eq "fun") (fun x => compareExact_eq_atom x "fun") X q

end

section
variable {V : Type} {E Dm : Term → Prop} {den : Term → V → Prop} {dden : Term → List V → Prop} {K : Nat}

/-- A live line of a BDD holds some function. -/
theorem normOk_live {E₀ : Term → Prop} {n : Nat} {b : Term} {Q : List (List (Term × List Term × Term))}
    (h : NormOk E E₀ den n b Q) (ne : Q ≠ []) :
    ∃ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) ∧ eval (valF E₀ den g) b = Bool.true := by
  obtain ⟨q, mq⟩ := List.exists_mem_of_ne_nil Q ne
  obtain ⟨N, -, lv, sat⟩ := h.live q mq
  rw [lineEmpty_iff_none] at lv
  obtain ⟨g, hg⟩ := Classical.not_forall.mp lv
  obtain ⟨vg, hab⟩ := Classical.not_imp.mp hg
  obtain ⟨allP, noN⟩ := Classical.not_not.mp hab
  exact ⟨g, vg, sat g allP noN⟩

/-- `fun_normalize_both/3` on a static union of arities, at the arity `n`: the domain and lines of the BDD of `n`
when it holds functions and no other arity does, or else neither `{:ok, _}` nor `{:ok, _, _, _}`, and `:badfun`
exactly when no arity holds functions. -/
theorem normalize_both_union {Args : List Term → Prop} (fe : FunElem E den K (.map []))
    (fd : FunDom Dm E den dden K (.map []) Args)
    {E₀ : Term → Prop} (cg : DenCongr E₀ den) (hE : ∀ a, E a → E₀ a) {X R : List (Term × Term)}
    (hX : mapLookup X (.atom "fun") = some (.tuple #[.atom "union", .map R])) (hR : ArityBdds E R Args) (n : Nat)
    (hTop : Args (List.replicate n (.map [])) := by trivial) :
    ∃ nb, (∀ m, K + 8 ≤ m →
        Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map X) (.atom "nil") (.integer n) = .ok nb) ∧
      ((∃ b dom Q, mapLookup R (.integer n) = some b ∧ NormOk E E₀ den n b Q ∧ Q ≠ [] ∧ Dm dom ∧
          (∀ x, dden dom x ↔ ∀ q ∈ Q, ∃ p ∈ semP den q, FunSem.InDomR p.1 x) ∧
          (∀ (a : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow a r) → a ≠ n →
            evalR R (.integer a) (valF E₀ den g) = Bool.false) ∧
          nb = .tuple #[.atom "ok", dom, Term.list (Q.reverse.map encP), Term.list (Q.reverse.map encP)]) ∨
        ((∀ x, nb ≠ .tuple #[.atom "ok", x]) ∧ (∀ a b c, nb ≠ .tuple #[.atom "ok", a, b, c]) ∧
          (nb = .atom "badfun" ↔ ∀ (a : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow a r) →
            evalR R (.integer a) (valF E₀ den g) = Bool.false) ∧
          ((∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) →
              evalR R (.integer n) (valF E₀ den g) = Bool.false) ∨
            ∃ (a : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow a r) ∧ a ≠ n ∧
              evalR R (.integer a) (valF E₀ den g) = Bool.true))) := by
  classical
  obtain ⟨res, run, cs⟩ := normalize_union fe fd cg hE hX hR n hTop
  rcases cs with ⟨b, dom, Q, hb, nQ, ne, hdom, sdom, rfl⟩ | ⟨dead, bf, sh⟩
  · let rest := R.filter fun e => !decide (Term.compareExact (Term.fuel (.integer n) e.1) (.integer n) e.1 = .eq)
    obtain ⟨l, rl, sl⟩ := nonempty_arities_run fe fd cg hE (arityBdds_drop hR n)
    have other : ∀ m, K + 5 ≤ m → Elixir.Module.Types.Descr.«fun_other_non_empty_arities/2» (D m) (.map X)
        (.integer n) = .ok (Term.list l) := by
      intro m hm
      unfold Elixir.Module.Types.Descr.«fun_other_non_empty_arities/2»
      simp [getMapKeys_single, hX, Erlang.maps.«take/2», hb, -integer_compareExact_eq]
      exact rl m hm
    have restEq : ∀ (a : Nat) ρ, a ≠ n → evalR rest (.integer a) ρ = evalR R (.integer a) ρ := by
      intro a ρ ha
      simp only [evalR, rest, lookup_drop, Term.integer.injEq]
      rw [ite_eq_right (by omega)]
    cases l with
    | nil =>
      refine ⟨_, fun m hm => ?_, Or.inl ⟨b, dom, Q, hb, nQ, ne, hdom, sdom, fun a g vg ha => ?_, rfl⟩⟩
      · rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
        simp [getMapKeys_single, hX, run m hm, other m (by omega), Term.list]
      · rw [← restEq a _ ha]; exact sl.mp rfl a g vg
    | cons o os =>
      obtain ⟨g, vg, hg⟩ := normOk_live nQ ne
      have elsewhere : ∃ (a : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow a r) ∧ a ≠ n ∧
          evalR R (.integer a) (valF E₀ den g) = Bool.true := by
        refine Classical.byContradiction fun none => ?_
        have : o :: os = [] := sl.mpr fun a g vg => by
          by_cases ha : a = n
          · subst ha; simp [evalR, lookup_drop, -integer_compareExact_eq]
          · rw [restEq a _ ha]
            cases h : evalR R (.integer a) (valF E₀ den g)
            · rfl
            · exact absurd ⟨a, g, vg, ha, h⟩ none
        cases this
      refine ⟨.tuple #[.atom "badarity", .atom "positive", .cons (.integer n) (Term.list (o :: os))],
        fun m hm => ?_, Or.inr ⟨fun x e => by simp at e, fun a b c e => by simp at e,
          ⟨fun e => by simp at e, fun h => ?_⟩, Or.inr elsewhere⟩⟩
      · rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
        simp [getMapKeys_single, hX, run m hm, other m (by omega), Term.list]
      · have := h n g vg
        simp [evalR, hb, hg] at this
  · refine ⟨res, fun m hm => ?_, Or.inr ⟨?_, ?_, ?_, Or.inl dead⟩⟩
    · rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
      rcases sh with rfl | ⟨o, rfl⟩ <;> simp [getMapKeys_single, hX, run m hm]
    · rcases sh with rfl | ⟨o, rfl⟩ <;> simp
    · rcases sh with rfl | ⟨o, rfl⟩ <;> simp
    · exact bf

end

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop}

/-- A row with real arguments and a result is allowed by an arrow when the result is in its return whenever the
arguments are in its domain. -/
theorem allows_row (p : FunSem.Arrow V) (x : List V) (v : V) :
    FunSem.Allows p (x.map some, some v) ↔ (FunSem.InDomR p.1 x → p.2 v) := by
  simp only [FunSem.Allows, FunSem.inDom_real]
  exact ⟨fun h hd => by obtain ⟨y, e, hy⟩ := h hd; cases e; exact hy, fun h hd => ⟨v, rfl, h hd⟩⟩

/-- The image of the functions of a BDD of arrows of arity `n` on argument lists `I`: the results of their rows
whose arguments are in `I`. -/
def ImgB (E₀ : Term → Prop) (den : Term → V → Prop) (n : Nat) (b : Term) (I : List V → Prop) (v : V) : Prop :=
  ∃ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) ∧ eval (valF E₀ den g) b = Bool.true ∧
    ∃ x, I x ∧ (x.map some, some v) ∈ g

/-- Applying the lines `fun_normalize/2` keeps for a BDD gives its image: a function of a line can return any result
the arrows of the line allow, by adding a row. -/
theorem app_image {E₀ : Term → Prop} {n : Nat} {b : Term} {Q : List (List (Term × List Term × Term))}
    (nQ : NormOk E E₀ den n b Q) {I : List V → Prop} (len : ∀ x, I x → List.length x = n) (ne : ∃ x, I x) (v : V) :
    (∃ q ∈ Q, FunSem.App I (fun _ => True) (semP den q) v) ↔ ImgB E₀ den n b I v := by
  constructor
  · rintro ⟨q, mq, app⟩
    obtain ⟨x, hx, -, hall⟩ := (FunSem.app_iff _ I _ ne v).mp app
    obtain ⟨N, -, lv, sat⟩ := nQ.live q mq
    rw [lineEmpty_iff_none] at lv
    obtain ⟨g, hg⟩ := Classical.not_forall.mp lv
    obtain ⟨vg, hab⟩ := Classical.not_imp.mp hg
    obtain ⟨allP, noN⟩ := Classical.not_not.mp hab
    let row : FunSem.Row V := (x.map some, some v)
    refine ⟨row :: g, fun r mr => ?_, sat _ (fun p mp r mr => ?_) (fun q' mq' h => noN q' mq' fun r mr =>
      h r (List.mem_cons_of_mem _ mr)), x, hx, List.mem_cons_self⟩
    · rcases List.mem_cons.mp mr with rfl | mr
      · exact ⟨by simp [row, len x hx], fun h => by simp [row] at h⟩
      · exact vg r mr
    · rcases List.mem_cons.mp mr with rfl | mr
      · exact (allows_row p x v).mpr (hall p mp)
      · exact allP p mp r mr
  · rintro ⟨g, vg, hg, x, hx, mr⟩
    obtain ⟨q, mq, allP⟩ := nQ.cover g vg hg
    exact ⟨q, mq, (FunSem.app_iff _ I _ ne v).mpr ⟨x, hx, trivial, fun p mp => (allows_row p x v).mp (allP p mp _ mr)⟩⟩

end

theorem normalize_both_ok {X : List (Term × Term)} (F : Term) (hF : mapLookup X (.atom "fun") = some F)
    (hneg : ∀ R, F ≠ .tuple #[.atom "negation", R]) {d : Dispatcher} {len res : Term}
    (h : Elixir.Module.Types.Descr.«fun_normalize_both/3» d (.map X) (.atom "nil") len = .ok res)
    (shape : ∃ dom a₁ a₂, res = .tuple #[.atom "ok", dom, a₁, a₂])
    (norm : ∀ r₀, Elixir.Module.Types.Descr.«fun_normalize/2» d (.map X) len = .ok r₀ →
      ∀ a b c, r₀ ≠ .tuple #[.atom "ok", a, b, c]) :
    ∃ dom a, res = .tuple #[.atom "ok", dom, a, a] ∧
      Elixir.Module.Types.Descr.«fun_normalize/2» d (.map X) len = .ok (.tuple #[.atom "ok", dom, a]) ∧
      Elixir.Module.Types.Descr.«fun_other_non_empty_arities/2» d (.map X) len = .ok .nil := by
  obtain ⟨dom, a₁, a₂, rfl⟩ := shape
  rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def] at h
  have hm : (match getMapKeys [Term.atom "fun"] (Term.map X) with
      | [Term.tuple ⟨[Term.atom "negation", _]⟩] => (0 : Nat)
      | _ => 1) = 1 := by
    rw [getMapKeys_single, hF]
    split
    · rename_i h'; simp at h'; subst h'; exact absurd rfl (hneg _)
    · rfl
  simp [getMapKeys_single, hF] at h
  split at h
  · rename_i R _ e; simp only [List.cons.injEq, and_true] at e; exact absurd e (hneg _)
  cases hn : Elixir.Module.Types.Descr.«fun_normalize/2» d (.map X) len with
  | error err => simp [hn] at h
  | ok r₀ =>
    simp only [hn, Lynx.Except.ok_bind] at h
    split at h
    · rename_i sd sa
      cases ho : Elixir.Module.Types.Descr.«fun_other_non_empty_arities/2» d (.map X) len with
      | error err => simp [ho] at h
      | ok o =>
        simp only [ho, Lynx.Except.ok_bind] at h
        split at h
        · simp only [Except.ok.injEq] at h
          exact ⟨sd, sa, h.symm, rfl, rfl⟩
        · split at h
          · contradiction
          · simp at h
    · split at h
      · simp at h
      · split at h
        · contradiction
        · exact absurd (Except.ok.inj h) (norm r₀ hn _ _ _)

theorem normalize_both_neg {X : List (Term × Term)} {R : Term}
    (hF : mapLookup X (.atom "fun") = some (.tuple #[.atom "negation", R])) {d : Dispatcher} {len res : Term}
    (h : Elixir.Module.Types.Descr.«fun_normalize_both/3» d (.map X) (.atom "nil") len = .ok res) :
    ∀ a b c, res ≠ .tuple #[.atom "ok", a, b, c] := by
  intro a b c e
  subst e
  rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def] at h
  simp [getMapKeys_single, hF] at h
  cases hn : Elixir.Module.Types.Descr.«fun_negation_arities/1» d (.map X) <;> simp [hn] at h

/-- The static branch of `fun_apply_with_strategy/4`, once the arguments are not empty and the function normalizes:
the arguments are in the domain, and the arrows apply to them. -/
theorem strategy_ok {X : List (Term × Term)} {args : List Term} {d : Dispatcher} {dom a r : Term}
    (hany : Erlang.lists.«any/2» d (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) (Term.list args) =
      .ok (.atom "false"))
    (hnb : Elixir.Module.Types.Descr.«fun_normalize_both/3» d (.map X) (.atom "nil") (.integer args.length) =
      .ok (.tuple #[.atom "ok", dom, a, a]))
    {T Y : List (Term × Term)} (hT : Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list args) = .ok (.map T))
    (sT : mapLookup T (.atom "dynamic") = none) (hdom : dom = .map Y) (sY : mapLookup Y (.atom "dynamic") = none)
    (hall : Erlang.lists.«all/2» d (.function false "Elixir.Module.Types.Descr" "-fun_apply_with_strategy/4-fun-0-" 1 #[])
      (Term.list args) = .ok (.atom "true"))
    (run : Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» d (.map X) (.atom "nil") (Term.list args) s =
      .ok (.tuple #[.atom "ok", r])) :
    Elixir.Module.Types.Descr.«subtype?/2» d (.map T) (.map Y) = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«fun_apply_static/2» d (Term.list args) a = .ok r := by
  subst hdom
  unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» at run
  simp [hany, length_list, hnb, hT, hall, getMapKeys_single, sT, sY] at run
  cases hs : Elixir.Module.Types.Descr.«subtype?/2» d (.map T) (.map Y) with
  | error e => simp [hs] at run
  | ok v =>
    simp only [hs, Lynx.Except.ok_bind] at run
    split at run
    · refine ⟨rfl, ?_⟩
      unfold Elixir.Module.Types.Descr.«fun_apply_result/5» at run
      cases hf : Elixir.Module.Types.Descr.«fun_apply_static/2» d (Term.list args) a <;>
        simp_all [Erlang.erlang.«/=/2», Lynx.Except.andAlso]
    · simp [Elixir.Module.Types.Descr.«domain_to_flat_args/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso] at run
    · simp at run

theorem strategy_needs {X : List (Term × Term)} {args : List Term} {d : Dispatcher} {r : Term}
    (hany : Erlang.lists.«any/2» d (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) (Term.list args) =
      .ok (.atom "false"))
    {nb : Term} (hnb : Elixir.Module.Types.Descr.«fun_normalize_both/3» d (.map X) (.atom "nil") (.integer args.length) =
      .ok nb) (n2 : ∀ x, nb ≠ .tuple #[.atom "ok", x])
    (run : Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» d (.map X) (.atom "nil") (Term.list args) s =
      .ok (.tuple #[.atom "ok", r])) :
    ∃ dom a₁ a₂, nb = .tuple #[.atom "ok", dom, a₁, a₂] := by
  unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» at run
  simp [hany, length_list, hnb] at run
  split at run
  · exact ⟨_, _, _, rfl⟩
  · simp only [Except.ok.injEq] at run
    exact absurd run (n2 r)

/-- `fun_apply_with_strategy/4` with non-empty arguments returns what fails to normalize. -/
theorem strategy_fail {X : List (Term × Term)} {args : List Term} {d : Dispatcher}
    (hany : Erlang.lists.«any/2» d (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) (Term.list args) =
      .ok (.atom "false"))
    {nb : Term} (hnb : Elixir.Module.Types.Descr.«fun_normalize_both/3» d (.map X) (.atom "nil") (.integer args.length) =
      .ok nb) (n4 : ∀ a b c, nb ≠ .tuple #[.atom "ok", a, b, c]) :
    Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» d (.map X) (.atom "nil") (Term.list args) s =
      .ok nb := by
  unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4»
  simp [hany, length_list, hnb]
  done

/-- The static branch of `fun_apply_with_strategy/4` succeeds when the arguments are in the domain. -/
theorem strategy_run {X : List (Term × Term)} {args : List Term} {d : Dispatcher} {a r : Term}
    (hany : Erlang.lists.«any/2» d (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) (Term.list args) =
      .ok (.atom "false"))
    {T Y : List (Term × Term)}
    (hnb : Elixir.Module.Types.Descr.«fun_normalize_both/3» d (.map X) (.atom "nil") (.integer args.length) =
      .ok (.tuple #[.atom "ok", .map Y, a, a]))
    (hT : Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list args) = .ok (.map T))
    (sT : mapLookup T (.atom "dynamic") = none) (sY : mapLookup Y (.atom "dynamic") = none)
    (hall : Erlang.lists.«all/2» d (.function false "Elixir.Module.Types.Descr" "-fun_apply_with_strategy/4-fun-0-" 1 #[])
      (Term.list args) = .ok (.atom "true"))
    (sub : Elixir.Module.Types.Descr.«subtype?/2» d (.map T) (.map Y) = .ok (.atom "true"))
    (app : Elixir.Module.Types.Descr.«fun_apply_static/2» d (Term.list args) a = .ok r) :
    Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» d (.map X) (.atom "nil") (Term.list args) s =
      .ok (.tuple #[.atom "ok", r]) := by
  unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4»
  simp [hany, length_list, hnb, hT, hall, getMapKeys_single, sT, sY, sub]
  unfold Elixir.Module.Types.Descr.«fun_apply_result/5»
  simp [app, Erlang.erlang.«/=/2», Lynx.Except.andAlso]

section
variable {t : Term} {n : Nat}

/-- `fun_apply/2` on a static map: `:badfun` unless it only holds functions. -/
theorem apply_head {X : List (Term × Term)} (hd : mapLookup X (.atom "dynamic") = none) (args : Term) {m : Nat}
    {fo : Bool} (run : Elixir.Module.Types.Descr.«fun_only?/1» (D m) (.map X) = .ok (boolAtom fo)) :
    Elixir.Module.Types.Descr.«fun_apply/3» (D m) (.map X) args s =
      if fo then Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» (D m) (.map X) (.atom "nil") args s
      else .ok (.atom "badfun") := by
  rw [Elixir.Module.Types.Descr.«fun_apply/3».eq_def]
  cases fo <;> simp [Erlang.maps.«take/2», hd, run, boolAtom]

end

theorem arguments_ok : ∀ {args nested : Term}, «arguments?/2» args nested = .ok (.atom "true") →
    ∃ l, args = Term.list l ∧ ∀ a ∈ l, «arrows_static?/2» a nested = .ok (.atom "true")
  | .cons a rest, nested, h => by
    unfold «arguments?/2» at h
    obtain ⟨h₁, h₂⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
    obtain ⟨l, rfl, hl⟩ := arguments_ok h₂
    refine ⟨a :: l, rfl, fun x mx => ?_⟩
    rcases List.mem_cons.mp mx with rfl | mx
    · exact h₁
    · exact hl x mx
  | .nil, _, _ => ⟨[], rfl, by simp⟩
  | .atom _, _, h | .integer _, _, h | .float _, _, h | .tuple _, _, h | .map _, _, h | .pid _, _, h
  | .reference _, _, h | .function .., _, h | .bitstring .., _, h => by
    unfold «arguments?/2» at h; simp at h



end Elixir.STTDescrProofsTest.Nest

-- Gradual function application unites the application of the static arrows to the lower bounds of the arguments
-- with the dynamic application of the dynamic arrows to their upper bounds.
/-! Gradual function application: the shapes of its results, element types of the level of the arguments, or the
recursive node, which unfolds to its expansion. -/

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop}

/-- Lines of arrows of arity `n` that `fun_normalize/2` keeps for the functions `Live`: each function is in one of
them, and each comes from a non-empty line whose functions are live. -/
structure NormP (E : Term → Prop) (den : Term → V → Prop) (n : Nat) (Live : List (FunSem.Row V) → Prop)
    (Q : List (List (Term × List Term × Term))) : Prop where
  pos : ∀ q ∈ Q, PosOk E n q
  nonempty : ∀ q ∈ Q, q ≠ []
  cover : ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) → Live g →
    ∃ q ∈ Q, ∀ p ∈ semP den q, ∀ r ∈ g, FunSem.Allows p r
  live : ∀ q ∈ Q, ∃ N, PosOk E n N ∧ ¬FunSem.LineEmpty n (semP den q) (semP den N) ∧
    ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) → (∀ p ∈ semP den q, ∀ r ∈ g, FunSem.Allows p r) →
      (∀ q' ∈ semP den N, ¬∀ r ∈ g, FunSem.Allows q' r) → Live g

theorem NormOk.toP {E₀ : Term → Prop} {n : Nat} {b : Term} {Q : List (List (Term × List Term × Term))}
    (h : NormOk E E₀ den n b Q) : NormP E den n (fun g => eval (valF E₀ den g) b = Bool.true) Q :=
  ⟨h.pos, h.nonempty, h.cover, fun q mq => let ⟨N, hN, lv, sat⟩ := h.live q mq; ⟨N, hN, lv, fun g _ => sat g⟩⟩

theorem NormP.congr {n : Nat} {Live Live' : List (FunSem.Row V) → Prop} {Q : List (List (Term × List Term × Term))}
    (h : NormP E den n Live Q) (e : ∀ g, (∀ r ∈ g, FunSem.ValidRow n r) → (Live g ↔ Live' g)) :
    NormP E den n Live' Q :=
  ⟨h.pos, h.nonempty, fun g vg hg => h.cover g vg ((e g vg).mpr hg),
    fun q mq => let ⟨N, hN, lv, sat⟩ := h.live q mq; ⟨N, hN, lv, fun g vg a b => (e g vg).mp (sat g vg a b)⟩⟩

/-- Some live function of a line. -/
theorem NormP.witness {n : Nat} {Live : List (FunSem.Row V) → Prop} {Q : List (List (Term × List Term × Term))}
    (h : NormP E den n Live Q) {q : List (Term × List Term × Term)} (mq : q ∈ Q) :
    ∃ N, ∃ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) ∧ (∀ p ∈ semP den q, ∀ r ∈ g, FunSem.Allows p r) ∧
      (∀ q' ∈ semP den N, ¬∀ r ∈ g, FunSem.Allows q' r) ∧
      ∀ g' : List (FunSem.Row V), (∀ r ∈ g', FunSem.ValidRow n r) → (∀ p ∈ semP den q, ∀ r ∈ g', FunSem.Allows p r) →
        (∀ q' ∈ semP den N, ¬∀ r ∈ g', FunSem.Allows q' r) → Live g' := by
  obtain ⟨N, -, lv, sat⟩ := h.live q mq
  rw [lineEmpty_iff_none] at lv
  obtain ⟨g, hg⟩ := Classical.not_forall.mp lv
  obtain ⟨vg, hab⟩ := Classical.not_imp.mp hg
  obtain ⟨allP, noN⟩ := Classical.not_not.mp hab
  exact ⟨N, g, vg, allP, noN, sat⟩

/-- The image of live functions of arity `n` on the argument lists `I`. -/
def ImgP (n : Nat) (Live : List (FunSem.Row V) → Prop) (I : List V → Prop) (v : V) : Prop :=
  ∃ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) ∧ Live g ∧ ∃ x, I x ∧ (x.map some, some v) ∈ g

/-- Applying the lines `fun_normalize/2` keeps gives the image of the live functions. -/
theorem app_imageP {n : Nat} {Live : List (FunSem.Row V) → Prop} {Q : List (List (Term × List Term × Term))}
    (nQ : NormP E den n Live Q) {I : List V → Prop} (len : ∀ x, I x → List.length x = n) (ne : ∃ x, I x) (v : V) :
    (∃ q ∈ Q, FunSem.App I (fun _ => True) (semP den q) v) ↔ ImgP n Live I v := by
  constructor
  · rintro ⟨q, mq, app⟩
    obtain ⟨x, hx, -, hall⟩ := (FunSem.app_iff _ I _ ne v).mp app
    obtain ⟨N, g, vg, allP, noN, sat⟩ := nQ.witness mq
    let row : FunSem.Row V := (x.map some, some v)
    have vg' : ∀ r ∈ row :: g, FunSem.ValidRow n r := by
      intro r mr
      rcases List.mem_cons.mp mr with rfl | mr
      · exact ⟨by simp [row, len x hx], fun h => by simp [row] at h⟩
      · exact vg r mr
    refine ⟨row :: g, vg', sat _ vg' (fun p mp r mr => ?_) (fun q' mq' h => noN q' mq' fun r mr =>
      h r (List.mem_cons_of_mem _ mr)), x, hx, List.mem_cons_self⟩
    rcases List.mem_cons.mp mr with rfl | mr
    · exact (allows_row p x v).mpr (hall p mp)
    · exact allP p mp r mr
  · rintro ⟨g, vg, hg, x, hx, mr⟩
    obtain ⟨q, mq, allP⟩ := nQ.cover g vg hg
    exact ⟨q, mq, (FunSem.app_iff _ I _ ne v).mpr ⟨x, hx, trivial, fun p mp => (allows_row p x v).mp (allP p mp _ mr)⟩⟩

/-- Argument lists in the domain of the lines are those no live function fails on. -/
theorem dom_safeP {n : Nat} {Live : List (FunSem.Row V) → Prop} {Q : List (List (Term × List Term × Term))}
    (nQ : NormP E den n Live Q) (x : List V) (lx : x.length = n) :
    (∀ q ∈ Q, ∃ p ∈ semP den q, FunSem.InDomR p.1 x) ↔
      ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) → Live g → (x.map some, Option.none) ∉ g := by
  constructor
  · intro h g vg hg mr
    obtain ⟨q, mq, allP⟩ := nQ.cover g vg hg
    obtain ⟨p, mp, hp⟩ := h q mq
    obtain ⟨y, e, -⟩ := allP p mp _ mr ((FunSem.inDom_real p.1 x).mpr hp)
    cases e
  · intro h q mq
    refine Classical.byContradiction fun none => ?_
    obtain ⟨N, g, vg, allP, noN, sat⟩ := nQ.witness mq
    obtain ⟨v, x', rfl⟩ : ∃ v x', x = v :: x' := by
      cases x with
      | cons v x' => exact ⟨v, x', rfl⟩
      | nil =>
        exfalso
        obtain ⟨p, mp⟩ := List.exists_mem_of_ne_nil q (nQ.nonempty q mq)
        have lp : p.2.1.length = 0 := by rw [(nQ.pos q mq p mp).2.2]; simp at lx; omega
        exact none ⟨_, List.mem_map.mpr ⟨p, mp, rfl⟩, by simp [List.length_eq_zero_iff.mp lp, FunSem.InDomR]⟩
    let row : FunSem.Row V := ((v :: x').map some, Option.none)
    have vg' : ∀ r ∈ row :: g, FunSem.ValidRow n r := by
      intro r mr
      rcases List.mem_cons.mp mr with rfl | mr
      · refine ⟨by simp only [row, List.length_map]; exact lx, fun h => ?_⟩
        have e := h.1
        simp only [row] at e
        rw [← lx] at e
        simp [List.replicate_succ] at e
      · exact vg r mr
    refine h (row :: g) vg' (sat _ vg' (fun p mp r mr => ?_) (fun q' mq' h' => noN q' mq' fun r mr =>
      h' r (List.mem_cons_of_mem _ mr))) List.mem_cons_self
    rcases List.mem_cons.mp mr with rfl | mr
    · intro hd; exact absurd ⟨p, mp, (FunSem.inDom_real p.1 _).mp hd⟩ none
    · exact allP p mp r mr

end

section
variable {t : Term} {d : Nat}

/-- Element types of the level above `d` are types of level `d`, or the node, whose expansion is one. -/
theorem el_canon {e : Term} (he : (level t (d + 1)).E e) :
    ∃ c, DE (level t d).E c ∧ (∀ v : PN t d, (level t (d + 1)).den e v ↔ denD c v) ∧
      (DE (level t d).E e ∧ c = e ∨ (level t d).isNd e ∧ c = (level t d).unf e) := by
  rcases he with h | h
  · exact ⟨e, h, fun v => den_succ h v, Or.inl ⟨h, rfl⟩⟩
  · refine ⟨_, (level t d).unf_de h, fun v => ?_, Or.inr ⟨h, rfl⟩⟩
    show denN (level t d).isNd (level t d).unf denD e v ↔ _
    rw [denN_node h]

theorem node_tuple {e : Term} (h : (level t d).isNd e) : ∃ a b c, e = .tuple #[a, b, c] := (level t d).nd_tuple h

/-- A node is compared as its expansion. -/
theorem sub_node {e : Term} (hn : (level t d).isNd e) (b : Term) (m : Nat) :
    Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) e b =
      Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) ((level t d).unf e) b := by
  obtain ⟨r₁, r₂, r₃, rfl⟩ := node_tuple hn
  have ex := (level t d).unf_run hn m
  obtain ⟨X, eX, -⟩ := (level t d).unf_shape hn
  rw [eX] at ex ⊢
  rw [Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def, Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def]
  simp [ex, unfold_map]

/-- The bounds and the dynamic type of an element type of the level above `d`. -/
theorem el_ops {e : Term} (he : (level t (d + 1)).E e) (m : Nat) :
    ∃ c, DE (level t d).E c ∧ (∀ v : PN t d, (level t (d + 1)).den e v ↔ denD c v) ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D (m + 1)) e = .ok c ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D (m + 1)) e = .ok c ∧
      Elixir.Module.Types.Descr.«dynamic/1» (D (m + 1)) e = .ok (.map [(.atom "dynamic", c)]) ∧
      ((level t d).K + 22 ≤ m → ∀ b, GD t d b → Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) e b =
        .ok (boolAtom (bp (SubN t d c (lower b) ∧ SubN t d c (upper b))))) := by
  obtain ⟨c, hc, sem, h⟩ := el_canon he
  refine ⟨c, hc, sem, ?_⟩
  have subC : (level t d).K + 22 ≤ m → ∀ b, GD t d b → Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) c b =
      .ok (boolAtom (bp (SubN t d c (lower b) ∧ SubN t d c (upper b)))) := by
    intro hm b gb
    obtain ⟨g, lo, up⟩ := de_gd hc
    rw [gd_sub g.1 gb.1 g.2.1 g.2.2 gb.2.1 gb.2.2 (by omega), lo, up]
  suffices Elixir.Module.Types.Descr.«upper_bound/1» (D (m + 1)) e = .ok c ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D (m + 1)) e = .ok c ∧
      Elixir.Module.Types.Descr.«dynamic/1» (D (m + 1)) e = .ok (.map [(.atom "dynamic", c)]) by
    refine ⟨this.1, this.2.1, this.2.2, fun hm b gb => ?_⟩
    rcases h with ⟨-, rfl⟩ | ⟨hn, rfl⟩
    · exact subC hm b gb
    · rw [sub_node hn b m]; exact subC hm b gb
  have st : c = .atom "term" ∨ ∃ X, c = .map X ∧ mapLookup X (.atom "dynamic") = none := by
    rcases hc with rfl | ⟨X, rfl, sX⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨X, rfl, sX.static⟩
  rcases h with ⟨-, rfl⟩ | ⟨hn, rfl⟩
  · rcases st with rfl | ⟨X, rfl, sX⟩
    · refine ⟨upper_bound_term _, ?_, ?_⟩
      · unfold Elixir.Module.Types.Descr.«lower_bound/1»; rfl
      · unfold Elixir.Module.Types.Descr.«dynamic/1»; rfl
    · refine ⟨upper_bound_static sX, ?_, ?_⟩
      · rw [lower_bound_run (Or.inr ⟨X, rfl⟩)]; simp [lower, rmDyn_static sX]
      · unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sX]
  · obtain ⟨r₁, r₂, r₃, rfl⟩ := node_tuple hn
    have ex := (level t d).unf_run hn m
    obtain ⟨X, eX, sX⟩ := (level t d).unf_shape hn
    rw [eX] at ⊢
    have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[r₁, r₂, r₃]) = [] := by
      simp [getMapKeys]
    refine ⟨?_, ?_, ?_⟩
    · unfold Elixir.Module.Types.Descr.«upper_bound/1»
      simp [getMapKeys_single, gt, ex, eX, unfold_map, sX]
    · unfold Elixir.Module.Types.Descr.«lower_bound/1»
      simp [ex, eX, unfold_map, lower_bound_run (Or.inr ⟨X, rfl⟩), lower, rmDyn_static sX]
    · unfold Elixir.Module.Types.Descr.«dynamic/1»
      simp [getMapKeys_single, gt, ex, eX, unfold_map, sX]

end

/-! Domains of gradual arguments: tuples of their lower bounds, with the tuples of their upper bounds as dynamic
part. -/

/-- Gradual types as arguments: the top type or maps. -/
def GA (a : Term) : Prop := a = .atom "term" ∨ ∃ X, a = .map X

/-- Whether a type has a dynamic part. -/
def isDynB : Term → Bool
  | .map X => (mapLookup X (.atom "dynamic")).isSome
  | _ => Bool.false

theorem split_ga {a : Term} (h : GA a) :
    Elixir.Module.Types.Descr.«split_dynamic/1» a = .ok (.tuple #[upper a, lower a, boolAtom (isDynB a)]) := by
  rcases h with rfl | ⟨X, rfl⟩
  · rfl
  · unfold Elixir.Module.Types.Descr.«split_dynamic/1»
    cases e : mapLookup X (.atom "dynamic") with
    | none => simp [getMapKeys_single, e, upper, lower, rmDyn_static e, isDynB, boolAtom]
    | some Dy => simp [getMapKeys_single, e, upper, lower, Erlang.maps.«remove/2», rmDyn, isDynB, boolAtom]

/-- Whether a type is `%{}` by comparison. -/
def isNoneB (a : Term) : Bool := Term.compare (Term.fuel a (.map [])) a (.map []) == .eq

theorem descr_fields_g (l : List Term) (hl : ∀ e ∈ l, GA e) :
    ∀ (acc dacc : List Term) (dy se : Bool),
      Elixir.Module.Types.Descr.«tuple_descr_fields/5» (Term.list l) (Term.list acc) (Term.list dacc)
        (boolAtom dy) (boolAtom se) =
      .ok (Term.tuple #[Term.list ((l.map lower).reverse ++ acc), Term.list ((l.map upper).reverse ++ dacc),
        boolAtom (dy || l.any isDynB), boolAtom (se || l.any fun e => isNoneB (lower e))]) := by
  induction l with
  | nil => intro acc dacc dy se; simp [Elixir.Module.Types.Descr.«tuple_descr_fields/5»]
  | cons x xs ih =>
    intro acc dacc dy se
    have hx := hl x List.mem_cons_self
    have run := ih (fun e m => hl e (List.mem_cons_of_mem _ m)) (lower x :: acc) (upper x :: dacc)
      (dy || isDynB x) (se || isNoneB (lower x))
    have eq : Erlang.erlang.«==/2» (lower x) (.map []) = .ok (boolAtom (isNoneB (lower x))) := by
      simp only [Erlang.erlang.«==/2», isNoneB, equal_eq_decide]
      by_cases h : Term.compare (Term.fuel (lower x) (.map [])) (lower x) (.map []) = .eq <;> simp [h, boolAtom]
    rw [Elixir.Module.Types.Descr.«tuple_descr_fields/5».eq_def]
    simp only [Term.list] at run ⊢
    simp only [split_ga hx, Lynx.Except.ok_bind, eq]
    have o₁ : Lynx.Except.orElse (pure (boolAtom dy)) (pure (boolAtom (isDynB x))) Bool.true =
        .ok (boolAtom (dy || isDynB x)) := by cases dy <;> cases isDynB x <;> rfl
    have o₂ : Lynx.Except.orElse (pure (boolAtom se)) (Except.ok (boolAtom (isNoneB (lower x)))) Bool.true =
        .ok (boolAtom (se || isNoneB (lower x))) := by cases se <;> cases isNoneB (lower x) <;> rfl
    simp only [o₁, o₂, Lynx.Except.ok_bind]
    rw [run]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.any_cons, Bool.or_assoc]

/-- The domain of gradual arguments: the tuple of their upper bounds, as a static type when none is gradual, and
otherwise as the dynamic part of the tuple of their lower bounds, or of `%{}` when one of them is `%{}`. -/
theorem args_domain_g (l : List Term) (hl : ∀ e ∈ l, GA e) : ∃ kU kL : Int,
    Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "closed") (Term.list (l.map upper)) =
      .ok (.tuple #[.integer kU, .atom "closed", Term.list (l.map upper)]) ∧
    Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "closed") (Term.list (l.map lower)) =
      .ok (.tuple #[.integer kL, .atom "closed", Term.list (l.map lower)]) ∧
    Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list l) =
      .ok (if l.any isDynB then
        (if l.any fun e => isNoneB (lower e) then
          .map [(.atom "dynamic", .map [(.atom "tuple", .tuple #[.integer kU, .atom "closed", Term.list (l.map upper)])])]
        else
          .map [(.atom "tuple", .tuple #[.integer kL, .atom "closed", Term.list (l.map lower)]),
            (.atom "dynamic", .map [(.atom "tuple", .tuple #[.integer kU, .atom "closed", Term.list (l.map upper)])])])
      else .map [(.atom "tuple", .tuple #[.integer kU, .atom "closed", Term.list (l.map upper)])]) := by
  have run := descr_fields_g l hl [] [] Bool.false Bool.false
  obtain ⟨kU, leafU⟩ := leaf_closed (l.map upper)
  obtain ⟨kL, leafL⟩ := leaf_closed (l.map lower)
  refine ⟨kU, kL, leafU, leafL, ?_⟩
  have revU : Erlang.lists.«reverse/1» (Term.list (l.map upper).reverse) = .ok (Term.list (l.map upper)) := by
    simpa using reverse1_list (l.map upper).reverse
  have revL : Erlang.lists.«reverse/1» (Term.list (l.map lower).reverse) = .ok (Term.list (l.map lower)) := by
    simpa using reverse1_list (l.map lower).reverse
  simp only [Term.list, List.append_nil, Bool.false_or] at run
  have run' : Elixir.Module.Types.Descr.«tuple_descr_fields/5» (Term.list l) .nil .nil (.atom "false") (.atom "false") =
      .ok (Term.tuple #[Term.list (l.map lower).reverse, Term.list (l.map upper).reverse, boolAtom (l.any isDynB),
        boolAtom (l.any fun e => isNoneB (lower e))]) := by simpa [boolAtom] using run
  have hlist : Erlang.erlang.«is_list/1» (Term.list l) = .ok (.atom "true") := by
    cases l <;> simp [Erlang.erlang.«is_list/1»]
  unfold Elixir.Module.Types.Descr.«args_to_domain/1»
  simp only [hlist, Lynx.Except.guard, Elixir.Module.Types.Descr.«tuple/1», Elixir.Module.Types.Descr.«tuple_descr/2»,
    run', Lynx.Except.ok_bind, Elixir.Module.Types.Descr.«tuple_descr_static/2», revU, revL,
    Elixir.Module.Types.Descr.«tuple_new/2», leafU, leafL]
  cases hd : l.any isDynB <;> cases hn : l.any (fun e => isNoneB (lower e)) <;>
    simp [boolAtom, Erlang.erlang.«/=/2», Lynx.Except.andAlso, Erlang.maps.«put/3», mapPut]

/-! `fun_normalize/2` on types of the level of functions: the top type, maps of unions of arities, of negations of
arities, or without functions. -/

section
variable {t : Term} {n : Nat}

/-- Functions of arity `a` of a type of the level of functions. -/
def FunT (t : Term) (n : Nat) (T : Term) (a : Nat) (g : List (FunSem.Row (level t n).V)) : Prop :=
  T = .atom "term" ∨ ∃ X, T = .map X ∧ FunIn t n X a g

/-- What `fun_normalize/2` answers at the arity `a`: the lines and domain of the functions of that arity when it
holds some, and otherwise anything but `{:ok, _, _}`, which is `:badfun` exactly when the type holds no function. -/
def NormRes (t : Term) (n : Nat) (T : Term) (a : Nat) (res : Except Exception Term) : Prop :=
  (∃ dom Q, NormP (level t n).E (level t n).den a (FunT t n T a) Q ∧ Q ≠ [] ∧ DomZ (level t n).E dom ∧
      (∀ x, ddenA (level t n).E (level t n).den dom x ↔ ∀ q ∈ Q, ∃ p ∈ semP (level t n).den q, FunSem.InDomR p.1 x) ∧
      res = .ok (.tuple #[.atom "ok", dom, Term.list (Q.reverse.map encP)])) ∨
    ((∀ g, (∀ r ∈ g, FunSem.ValidRow a r) → ¬FunT t n T a g) ∧
      (∀ w, res = .ok w → w = .atom "badfun" ∨ ∃ x y, w = .tuple #[.atom "badarity", x, y]) ∧
      (res = .ok (.atom "badfun") ↔ ∀ (b : Nat) g, (∀ r ∈ g, FunSem.ValidRow b r) → ¬FunT t n T b g))

theorem top_noneg (a : Nat) (R : Term) :
    mapLookup [(.atom "fun", .tuple #[.atom "union", .map [(.integer a, .atom "bdd_top")]])] (.atom "fun") ≠
      some (.tuple #[.atom "negation", R]) := by
  simp [mapLookup]

/-- The dynamic type of a type of the level: no lower bound, and the type as upper bound. -/
theorem dyn_gd {c : Term} (hc : DE (level t n).E c) :
    GD t n (.map [(.atom "dynamic", c)]) ∧ lower (.map [(.atom "dynamic", c)]) = .map [] ∧
      upper (.map [(.atom "dynamic", c)]) = c := by
  have lo : lower (.map [(.atom "dynamic", c)]) = .map [] := by
    simp [lower, rmDyn]
  have up : upper (.map [(.atom "dynamic", c)]) = c := by simp [upper, mapLookup]
  refine ⟨⟨Or.inr ⟨_, c, rfl, by simp [mapLookup], de_tc hc, ?_, fun v hv => ?_⟩, ?_, ?_⟩, lo, up⟩
  · simp only [rmDyn, List.filter_cons]; simp; exact descrC_nil
  · exfalso
    rw [denD_map] at hv
    by_cases e : v.1.1 = "dynamic"
    · have := v.2.1; rw [e] at this; simp [names] at this
    · simp [mapLookup, e, dn_none] at hv
  · rw [lo]; exact de_none
  · rw [up]; exact hc

/-- The extended domain `fun_normalize_both/3` builds: the dynamic domain united with a dynamic static domain. -/
theorem dom_union {dd sd : Term} (hdd : DE (level t n).E dd) (hsd : DE (level t n).E sd) {m : Nat}
    (hm : (level t n).K + 25 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_union/2» (D m) dd (.map [(.atom "dynamic", sd)]) = .ok c ∧ GD t n c ∧
      (∀ v : PN t n, denD (lower c) v ↔ denD dd v) ∧ (∀ v : PN t n, denD (upper c) v ↔ denD dd v ∨ denD sd v) := by
  obtain ⟨gdd, ldd, udd⟩ := de_gd hdd
  obtain ⟨gs, ls, us⟩ := dyn_gd hsd
  obtain ⟨c, run, gc, lc, uc⟩ := gd_union gdd gs hm
  refine ⟨c, run, gc, fun v => ?_, fun v => ?_⟩
  · rw [lc, ldd, ls]; exact ⟨fun h => h.elim id fun h => absurd h (denN_nil v), Or.inl⟩
  · rw [uc, udd, us]

/-- Argument lists every line of `Q` covers. -/
def Covers (t : Term) (n : Nat) (Q : List (List (Term × List Term × Term))) (x : List (level t n).V) : Prop :=
  ∀ q ∈ Q, ∃ p ∈ semP (level t n).den q, FunSem.InDomR p.1 x

/-- Domains of tuples: types of the level holding tuples only, whose tuples are those of a property. -/
def TupDom (t : Term) (n : Nat) (dom : Term) (P : List (level t n).V → Prop) : Prop :=
  DE (level t n).E dom ∧ (∀ v : PN t n, denD dom v → v.1.1 = "tuple") ∧ ∀ w, denD dom (tpt (t := t) (n := n) w) ↔ P w

/-- What `fun_normalize/3` answers for a function whose static and dynamic parts are `Fs` and `Fd`, at the arity
`a`: the lines of both parts and their extended domain when the static part holds functions of that arity only, or
the dynamic lines with any domain when the static part holds no function, or otherwise a failure that is neither
`{:ok, _}` nor `{:ok, _, _, _}`, as the static part holds functions of other arities or the dynamic part none of
that arity. -/
def NormBoth (t : Term) (n : Nat) (Fs Fd : Term) (a : Nat) (nb : Except Exception Term) : Prop :=
  (∃ dom Qs Qd, NormP (level t n).E (level t n).den a (FunT t n Fs a) Qs ∧ Qs ≠ [] ∧
      NormP (level t n).E (level t n).den a (FunT t n Fd a) Qd ∧ Qd ≠ [] ∧ GD t n dom ∧
      TupDom t n (upper dom) (fun w => Covers t n Qs w ∨ Covers t n Qd w) ∧
      (∀ (b : Nat) (g : List (FunSem.Row (level t n).V)), (∀ r ∈ g, FunSem.ValidRow b r) → b ≠ a → ¬FunT t n Fs b g) ∧
      nb = .ok (.tuple #[.atom "ok", dom, Term.list (Qs.reverse.map encP), Term.list (Qd.reverse.map encP)])) ∨
    (∃ dom Qd, (∀ (b : Nat) (g : List (FunSem.Row (level t n).V)), (∀ r ∈ g, FunSem.ValidRow b r) → ¬FunT t n Fs b g) ∧
      NormP (level t n).E (level t n).den a (FunT t n Fd a) Qd ∧ Qd ≠ [] ∧ GD t n dom ∧
      (∀ v : PN t n, denD (upper dom) v) ∧
      nb = .ok (.tuple #[.atom "ok", dom, .nil, Term.list (Qd.reverse.map encP)])) ∨
    ((∀ x, nb ≠ .ok (.tuple #[.atom "ok", x])) ∧ (∀ x y z, nb ≠ .ok (.tuple #[.atom "ok", x, y, z])) ∧
      ((∃ (b : Nat) (g : List (FunSem.Row (level t n).V)), (∀ r ∈ g, FunSem.ValidRow b r) ∧ b ≠ a ∧ FunT t n Fs b g) ∨
        ∀ g : List (FunSem.Row (level t n).V), (∀ r ∈ g, FunSem.ValidRow a r) → ¬FunT t n Fd a g))

/-- `fun_normalize_both/3` once the static part normalizes to `:badfun`: the dynamic part alone. -/
theorem both_after_badfun {Fs Fd : Term} {a m : Nat} (hm : (level t n).K + 25 ≤ m)
    (noS : ∀ (b : Nat) (g : List (FunSem.Row (level t n).V)), (∀ r ∈ g, FunSem.ValidRow b r) → ¬FunT t n Fs b g)
    (rD : NormRes t n Fd a (Elixir.Module.Types.Descr.«fun_normalize/2» (D m) Fd (.integer a))) :
    NormBoth t n Fs Fd a (do
      let r ← Elixir.Module.Types.Descr.«fun_normalize/2» (D m) Fd (.integer a)
      match r with
      | .tuple ⟨[.atom "ok", dd, da]⟩ => do
        let x ← Elixir.Module.Types.Descr.«dynamic/0»
        let y ← Elixir.Module.Types.Descr.«bare_union/2» (D m) dd x
        Except.ok (Term.tuple #[.atom "ok", y, .nil, da])
      | e => Except.ok e) := by
  rcases rD with ⟨dd, Qd, nQd, neQd, hdd, sdd, rd⟩ | ⟨deadD, shD, -⟩
  · rw [rd]
    obtain ⟨dom, ru, gd, -, ud⟩ := dom_union (domA_de hdd) (Or.inl rfl : DE (level t n).E (.atom "term"))
      (m := m) (by omega)
    refine Or.inr (Or.inl ⟨dom, Qd, noS, nQd, neQd, gd, fun v => (ud v).mpr (Or.inr (denD_term v)), ?_⟩)
    simp [Elixir.Module.Types.Descr.«dynamic/0», ru]
  · have pass : ∀ w, (do
        let r ← Elixir.Module.Types.Descr.«fun_normalize/2» (D m) Fd (.integer a)
        match r with
        | .tuple ⟨[.atom "ok", dd, da]⟩ => do
          let x ← Elixir.Module.Types.Descr.«dynamic/0»
          let y ← Elixir.Module.Types.Descr.«bare_union/2» (D m) dd x
          Except.ok (Term.tuple #[.atom "ok", y, .nil, da])
        | e => Except.ok e) = .ok w → w = .atom "badfun" ∨ ∃ x y, w = .tuple #[.atom "badarity", x, y] := by
      intro w e
      cases hr : Elixir.Module.Types.Descr.«fun_normalize/2» (D m) Fd (.integer a) with
      | error err => simp [hr] at e
      | ok r =>
        rcases shD r hr with rfl | ⟨x, y, rfl⟩ <;> simp [hr] at e <;> subst e
        · exact Or.inl rfl
        · exact Or.inr ⟨x, y, rfl⟩
    refine Or.inr (Or.inr ⟨fun x e => ?_, fun x y z e => ?_, Or.inr deadD⟩)
    · rcases pass _ e with h | ⟨_, _, h⟩ <;> simp at h
    · rcases pass _ e with h | ⟨_, _, h⟩ <;> simp at h

theorem linesL_inj {A B : List (List (Term × List Term × Term))}
    (h : Term.list (A.reverse.map encP) = Term.list (B.reverse.map encP)) : A = B := by
  have e := list_inj h
  have inj : ∀ {A B : List (List (Term × List Term × Term))}, A.map encP = B.map encP → A = B := by
    intro A; induction A with
    | nil => intro B h; cases B <;> simp_all
    | cons x xs ih =>
      intro B h; cases B with
      | nil => simp at h
      | cons y ys => simp only [List.map_cons, List.cons.injEq] at h; rw [encP_inj h.1, ih h.2]
  simpa using inj e

end

/-! Gradual arguments, of the level below the functions. -/


section
variable {t : Term} {n : Nat}

/-- The domain of static arguments is the tuple of them, with the key of its leaf. -/
theorem args_domain_static {l : List Term} (hl : ∀ e ∈ l, GA e) (st : ∀ e ∈ l, isDynB e = Bool.false) {k : Int}
    (leaf : Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "closed") (Term.list l) =
      .ok (.tuple #[.integer k, .atom "closed", Term.list l])) :
    Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list l) =
      .ok (.map [(.atom "tuple", .tuple #[.integer k, .atom "closed", Term.list l])]) := by
  have up : l.map upper = l := by
    refine (List.map_congr_left fun e me => ?_).trans (List.map_id l)
    rcases hl e me with rfl | ⟨X, rfl⟩
    · rfl
    · have := st _ me
      simp only [isDynB, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
      simp [upper, this]
  obtain ⟨kU, kL, leafU, leafL, run⟩ := args_domain_g l hl
  have nd : l.any isDynB = Bool.false := List.any_eq_false.mpr fun e me h => by rw [st e me] at h; cases h
  rw [up] at leafU
  rw [leaf] at leafU
  simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq] at leafU
  rw [run, nd, up, leafU.1]
  rfl

end

section
variable {t : Term} {d : Nat}

theorem inDomR_mem {V : Type} {den : Term → V → Prop} : ∀ (Z : List Term) (w : List V),
    FunSem.InDomR (Z.map den) w → ∀ z ∈ Z, ∃ v, den z v
  | [], _, _, z, mz => by simp at mz
  | z' :: Z, v :: w, h, z, mz => by
    rcases List.mem_cons.mp mz with rfl | mz
    · exact ⟨v, h.1⟩
    · exact inDomR_mem Z w h.2 z mz
  | _ :: _, [], h, _, _ => h.elim

/-- Images grow with the live functions and the arguments. -/
theorem imgP_mono {V : Type} {a : Nat} {Live Live' : List (FunSem.Row V) → Prop} {I I' : List V → Prop}
    (hL : ∀ g, (∀ r ∈ g, FunSem.ValidRow a r) → Live g → Live' g) (hI : ∀ x, I x → I' x) {v : V}
    (h : ImgP a Live I v) : ImgP a Live' I' v := by
  obtain ⟨g, vg, lg, x, hx, mr⟩ := h
  exact ⟨g, vg, hL g vg lg, x, hI x hx, mr⟩

/-- Where some line does not cover the arguments, its functions return anything there. -/
theorem img_uncovered {V : Type} {E : Term → Prop} {den : Term → V → Prop} {a : Nat}
    {Live : List (FunSem.Row V) → Prop} {Q : List (List (Term × List Term × Term))} (nQ : NormP E den a Live Q)
    {x : List V} (lx : x.length = a) (nc : ¬∀ q ∈ Q, ∃ p ∈ semP den q, FunSem.InDomR p.1 x) (v : V) :
    ImgP a Live (fun y => y = x) v := by
  obtain ⟨q, hq⟩ := Classical.not_forall.mp nc
  obtain ⟨mq, none⟩ := Classical.not_imp.mp hq
  obtain ⟨N, g, vg, allP, noN, sat⟩ := nQ.witness mq
  let row : FunSem.Row V := (x.map some, some v)
  have vg' : ∀ r ∈ row :: g, FunSem.ValidRow a r := by
    intro r mr
    rcases List.mem_cons.mp mr with rfl | mr
    · exact ⟨by simp [row, lx], fun h => by simp [row] at h⟩
    · exact vg r mr
  refine ⟨row :: g, vg', sat _ vg' (fun p mp r mr => ?_) (fun q' mq' h => noN q' mq' fun r mr =>
    h r (List.mem_cons_of_mem _ mr)), x, rfl, List.mem_cons_self⟩
  rcases List.mem_cons.mp mr with rfl | mr
  · intro hd; exact absurd ⟨p, mp, (FunSem.inDom_real p.1 x).mp hd⟩ none
  · exact allP p mp r mr

end

/-! What `fun_apply_with_strategy/4` computes. -/

section
variable {t : Term} {d : Nat}

/-- Argument lists no live function fails on. -/
def Safe {V : Type} (a : Nat) (Live : List (FunSem.Row V) → Prop) (w : List V) : Prop :=
  ∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow a r) → Live g → (w.map some, Option.none) ∉ g

/-- The inlined `dynamic/1` of `fun_apply_result/5` on an element type of the level above `d`. -/
theorem inline_dyn {e : Term} (he : (level t (d + 1)).E e) (m : Nat) :
    ∃ c, DE (level t d).E c ∧ (∀ v : PN t d, (level t (d + 1)).den e v ↔ denD c v) ∧
      ((match Lynx.Term.getMapKeys [Lynx.Term.atom "dynamic"] e with
        | [x] => (pure (Lynx.Term.map [(Lynx.Term.atom "dynamic", x)]) : Except Lynx.Exception Lynx.Term)
        | _ => match e with
          | Lynx.Term.tuple ⟨[_, _, _]⟩ => do
            let y ← (match e with
              | Lynx.Term.atom "term" => Elixir.Module.Types.Descr.«unfolded_term/0»
              | z@(Lynx.Term.tuple ⟨[_, _, _]⟩) => do
                let w ← Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) z
                Elixir.Module.Types.Descr.«unfold/1» (D (m + 1)) w
              | o => pure o)
            Elixir.Module.Types.Descr.«dynamic/1» (D (m + 1)) y
          | _ => pure (Lynx.Term.map [(Lynx.Term.atom "dynamic", e)])) =
        .ok (.map [(.atom "dynamic", c)])) := by
  obtain ⟨c, hc, sem, h⟩ := el_canon he
  refine ⟨c, hc, sem, ?_⟩
  rcases h with ⟨hd, rfl⟩ | ⟨hn, rfl⟩
  · rcases hd with rfl | ⟨X, rfl, sX⟩
    · simp [getMapKeys]
    · simp [getMapKeys_single, sX.static]
  · obtain ⟨r₁, r₂, r₃, rfl⟩ := node_tuple hn
    have ex := (level t d).unf_run hn m
    obtain ⟨X, eX, sX⟩ := (level t d).unf_shape hn
    rw [eX] at ex ⊢
    have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[r₁, r₂, r₃]) = [] := by simp [getMapKeys]
    have dX : Elixir.Module.Types.Descr.«dynamic/1» (D (m + 1)) (.map X) = .ok (.map [(.atom "dynamic", .map X)]) := by
      unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sX]
    simp [gt, ex, unfold_map, dX]



/-- Lines hold live functions. -/
theorem norm_live {V : Type} {E : Term → Prop} {den : Term → V → Prop} {a : Nat}
    {Live : List (FunSem.Row V) → Prop} {Q : List (List (Term × List Term × Term))} (nQ : NormP E den a Live Q)
    (ne : Q ≠ []) : ∃ g, (∀ r ∈ g, FunSem.ValidRow a r) ∧ Live g := by
  obtain ⟨q, mq⟩ := List.exists_mem_of_ne_nil Q ne
  obtain ⟨N, -, lv, sat⟩ := nQ.live q mq
  obtain ⟨g, vg, all, none⟩ : ∃ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow a r) ∧
      (∀ p ∈ semP den q, ∀ r ∈ g, FunSem.Allows p r) ∧ ∀ q' ∈ semP den N, ¬∀ r ∈ g, FunSem.Allows q' r := by
    refine Classical.byContradiction fun h => lv fun g vg all => ?_
    refine Classical.byContradiction fun h' => h ⟨g, vg, all, fun q' mq' al => h' ⟨q', mq', al⟩⟩
  exact ⟨g, vg, sat g vg all none⟩

set_option maxHeartbeats 1000000 in

/-- All functions of an arity give every value on arguments. -/
theorem img_top {V : Type} {a : Nat} {Live : List (FunSem.Row V) → Prop} {I : List V → Prop}
    (top : ∀ g, (∀ r ∈ g, FunSem.ValidRow a r) → Live g) {w : List V} (hw : I w) (lw : w.length = a) (v : V) :
    ImgP a Live I v := by
  have vg : ∀ r ∈ [(w.map some, some v)], FunSem.ValidRow a r := by
    intro r mr
    simp only [List.mem_singleton] at mr
    subst mr
    exact ⟨by simp [lw], fun h => by simp at h⟩
  exact ⟨_, vg, top _ vg, w, hw, List.mem_singleton_self _⟩

/-! The predicates of the gradual laws. -/

/-- Lists related element by element. -/
inductive Pairwise2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairwise2 R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → Pairwise2 R l l' → Pairwise2 R (a :: l) (b :: l')

theorem and_true_atoms {p q : Bool} {b : Bool} (h : Lynx.Except.andAlso (.ok (boolAtom p)) (.ok (boolAtom q)) b =
    .ok (.atom "true")) : p = Bool.true ∧ q = Bool.true := by
  cases p <;> cases q <;> simp_all [boolAtom, Lynx.Except.andAlso]

/-- Argument tuples grow with their types. -/
theorem inDomR_mono {V : Type} : ∀ {P Q : List (V → Prop)}, Pairwise2 (fun p q => ∀ v, p v → q v) P Q →
    ∀ {w : List V}, FunSem.InDomR P w → FunSem.InDomR Q w
  | [], [], .nil, [], _ => trivial
  | _ :: _, _ :: _, .cons hpq rest, _ :: _, h => ⟨hpq _ h.1, inDomR_mono rest h.2⟩
  | [], [], .nil, _ :: _, h => h.elim
  | _ :: _, _ :: _, .cons _ _, [], h => h.elim

theorem pairwise2_length {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : Pairwise2 R l l') :
    l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem boolean_mode {s : Term} (h : Erlang.erlang.«is_boolean/1» s = .ok (.atom "true")) :
    s = .atom "true" ∨ s = .atom "false" := by
  cases s <;> simp [Erlang.erlang.«is_boolean/1»] at h
  rename_i a
  by_cases e : a = "true"
  · exact Or.inl (by rw [e])
  · by_cases e' : a = "false"
    · exact Or.inr (by rw [e'])
    · simp_all

theorem pairwise2_imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) {l : List α} {l' : List β}
    (p : Pairwise2 R l l') : Pairwise2 S l l' := by
  induction p with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (h _ _ hab) ih

theorem pairwise2_imp_mem {α β : Type} {R S : α → β → Prop} {l : List α} {l' : List β}
    (h : ∀ a ∈ l, ∀ b, R a b → S a b) (p : Pairwise2 R l l') : Pairwise2 S l l' := by
  induction p with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (h _ List.mem_cons_self _ hab) (ih fun a ma => h a (List.mem_cons_of_mem _ ma))

theorem pairwise2_swap {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (p : Pairwise2 R l l') :
    Pairwise2 (fun b a => R a b) l' l := by
  induction p with
  | nil => exact .nil
  | cons hab _ ih => exact .cons hab ih

theorem pairwise2_refl {α : Type} {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → Pairwise2 R l l
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self) (pairwise2_refl fun x mx => h x (List.mem_cons_of_mem _ mx))

theorem pairwise2_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (p : Pairwise2 R l l') :
    ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction p with
  | nil => intro b mb; cases mb
  | cons hab _ ih =>
    intro b mb
    rcases List.mem_cons.mp mb with rfl | mb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ma, h⟩ := ih b mb; exact ⟨a, List.mem_cons_of_mem _ ma, h⟩

theorem safe_anti {V : Type} {a : Nat} {L L' : List (FunSem.Row V) → Prop}
    (h : ∀ g, (∀ r ∈ g, FunSem.ValidRow a r) → L' g → L g) {w : List V} (s : Safe a L w) : Safe a L' w :=
  fun g vg hg => s g vg (h g vg hg)

end

end Elixir.STTDescrProofsTest.Nest
