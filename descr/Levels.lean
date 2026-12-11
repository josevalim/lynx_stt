module

public import Erlang.program
public import MapKind

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The element types a level of the laws provides: what the law library needs of them, with checks exact only
with no seen set, and nothing of literal heights or of the node. -/

/-- Element types `E` of values `V`, as the laws use them: the facts the optimized operations need (`OptBase`),
complete subtyping, disjointness and seen subtyping checks that run at every seen set and are exact with no seen set,
the optimized operations and tuple fusions of elements, and list tails, whose values `tl` excludes, at every call
depth from `K`. -/
structure LEF (E : Term → Prop) (V : Type) (den : Term → V → Prop) (tl : V → Prop) (K : Nat) : Prop where
  optBase : OptBase E V den K
  subc : ∀ {a b}, E a → E b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true")
  sdisj : ∀ {a b} (S : List (Term × Term)), E a → E b → ∃ s : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
    (S = [] → (s = Bool.true ↔ ∀ v, den a v → den b v → False))
  esub0 : ∀ {a b s m}, E a → E b → K ≤ m →
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ v, den a v → den b v)
  gsub0 : ∀ {a b s m}, E a → E b → K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ v, den a v → den b v)
  opt : ∀ S, OptAt E E E V den K S
  fuse : FuseAt E E V den K
  tail : ∀ {e}, E e → ∃ e', (∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ E e' ∧
    ∀ v, den e' v ↔ den e v ∧ ¬tl v
  tl_witness : ∃ v, ¬tl v

/-- Emptiness of tuple fields of element types, with no seen set, is exact. -/
def TupEx (E : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) : Prop :=
  ∀ {x}, TField E x → ∃ b : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map []) = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ v, denTF E den x v = Bool.false)

/-- Emptiness of map fields of element types, with no seen set, is exact. -/
def MapEx (E : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) : Prop :=
  ∀ {x}, MField E x → ∃ b : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map []) = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ w, denMF E den x w = Bool.false)

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem EF.mapEx (ef : EF nd E V den tl K) : MapEx E V den (K + 4) := fun {x} fx =>
  let ⟨b, run, ex⟩ := map_empty_exact ef fx []
  ⟨b, run, ex (lh x + 1) (by omega) (safeN_nil _)⟩

theorem EF.tupEx (ef : EF nd E V den tl K) : TupEx E V den (K + 1) := fun {x} fx =>
  let ⟨b, run, ex⟩ := tuple_empty_exact ef fx []
  ⟨b, run, ex (lh x + 1) (by omega) (safeT_nil _)⟩

theorem EF.toLEF (ef : EF nd E V den tl K) : LEF E V den tl K where
  optBase := ef.optBase
  subc := ef.subc
  sdisj := fun {a b} S ha hb => let ⟨s, run, ex⟩ := ef.sdisj S ha hb
    ⟨s, run, fun hS => by subst hS; exact ex (max (lh a) (lh b) + 1) (by omega) (by omega) (safeN_nil _)⟩
  esub0 := fun {a b s m} ha hb hm run => by
    obtain ⟨s', run', ex⟩ := ef.esub [] ha hb
    rw [run' m hm] at run
    have : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
    subst this
    exact ex (max (lh a) (lh b) + 1) (by omega) (by omega) (safeN_nil _)
  gsub0 := fun {a b s m} ha hb hm run => by
    obtain ⟨s', run', ex⟩ := ef.gsub [] ha hb
    rw [run' m hm] at run
    have : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
    subst this
    exact ex (max (lh a) (lh b) + 1) (by omega) (by omega) (safeN_nil _)
  opt := ef.optAt
  fuse := ef.fuseAt
  tail := fun he => let ⟨e', run, he', sem, _⟩ := ef.tail he; ⟨e', run, he', sem⟩
  tl_witness := ef.tl_witness

/-- The empty map holds no value. -/
theorem OptBase.den_none (ob : OptBase E V den K) (v : V) : ¬den (.map []) v := by
  obtain ⟨b, run, ex⟩ := ob.empty [] ob.none
  have r := run K (Nat.le_refl _)
  rw [empty_none_seen] at r
  have : b = Bool.true := by cases b <;> simp_all [boolAtom]
  subst this
  exact (ex rfl).mp rfl v

variable (ef : LEF E V den tl K)
include ef

theorem LEF.term : E (.atom "term") := ef.optBase.term
theorem LEF.den_term (v : V) : den (.atom "term") v := ef.optBase.den_term v
theorem LEF.static {a : Term} (ha : E a) : Static a := ef.optBase.static ha
theorem LEF.inhabited : Nonempty V := ef.optBase.inhabited
theorem LEF.none : E (.map []) := ef.optBase.none
theorem LEF.pos : 1 ≤ K := ef.optBase.pos
theorem LEF.resp {e e' : Term} {v : V} (he : E e) (he' : E e') (c : compare (fuel e e') e e' = .eq)
    (d : den e' v) : den e v := ef.optBase.resp he he' c d

theorem LEF.union {a b : Term} (ha : E a) (hb : E b) : ∃ c, E c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) ∧ ∀ v, den c v ↔ den a v ∨ den b v :=
  ef.optBase.union ha hb
theorem LEF.inter {a b : Term} (ha : E a) (hb : E b) : ∃ c, E c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) ∧
    ∀ v, den c v ↔ den a v ∧ den b v := ef.optBase.inter ha hb
theorem LEF.diff {a b : Term} (ha : E a) (hb : E b) : ∃ c, E c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) ∧
    ∀ v, den c v ↔ den a v ∧ ¬den b v := ef.optBase.diff ha hb
theorem LEF.empty {a : Term} (S : List (Term × Term)) (ha : E a) : ∃ b : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) ∧
    (S = [] → (b = Bool.true ↔ ∀ v, ¬den a v)) := ef.optBase.empty S ha
theorem LEF.sub {a b : Term} (ha : E a) (hb : E b) : ∃ s : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s)) ∧
    (s = Bool.true → ∀ v, den a v → den b v) := ef.optBase.sub ha hb
theorem LEF.disj {a b : Term} (ha : E a) (hb : E b) : ∃ s : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b = .ok (boolAtom s)) ∧
    (s = Bool.true → ∀ v, den a v → den b v → False) := ef.optBase.disj ha hb
theorem LEF.esub {a b : Term} (S : List (Term × Term)) (ha : E a) (hb : E b) : ∃ s : Bool,
    ∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) :=
  ef.optBase.esub S ha hb
theorem LEF.gsub {a b : Term} (S : List (Term × Term)) (ha : E a) (hb : E b) : ∃ s : Bool,
    ∀ m, K ≤ m → Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) :=
  ef.optBase.gsub S ha hb

theorem LEF.opt_union {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : E a) (hb : E b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∨ den b v :=
  (ef.opt S).opt_union ha hb hm
theorem LEF.opt_inter {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : E a) (hb : E b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ den b v :=
  (ef.opt S).opt_inter ha hb hm
theorem LEF.opt_diff {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : E a) (hb : E b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ ¬den b v :=
  (ef.opt S).opt_diff ha hb hm

theorem LEF.optAt (S : List (Term × Term)) : OptAt E E E V den K S := ef.opt S
theorem LEF.fuseAt : FuseAt E E V den K := ef.fuse
theorem LEF.optSeen (S : List (Term × Term)) (op : String) (P Q : Term → Prop) :
    OptSeen (OptAt E E E V den K) S op P Q := fun _ _ S' _ _ _ => ef.opt S'
theorem LEF.optSeenI (S : List (Term × Term)) (op : String) (P Q : Term → Prop) :
    OptSeen (OptIAt E E E V den K) S op P Q := fun _ _ S' _ _ _ => (ef.opt S').toI
theorem LEF.optSeenU (S : List (Term × Term)) (op : String) (P Q : Term → Prop) :
    OptSeen (OptUAt E E E V den K) S op P Q := fun _ _ S' _ _ _ => (ef.opt S').toU

theorem LEF.mopsE : ElemOk E K := ef.optBase.mopsE
theorem LEF.mdopsE : ElemDiff E K := ef.optBase.mdopsE
theorem LEF.opsU : ElemOk E K := ef.optBase.opsU
theorem LEF.dopsU : ElemDiff E K := ef.optBase.dopsU
theorem LEF.litOk : LitOk E den := ef.optBase.litOk
theorem LEF.base : ElemBase E den := ef.optBase.base
theorem LEF.semR : ElemSem E K V den (fun _ => False) := ef.optBase.semR
theorem LEF.msemZ : ElemSem E K V den (fun S => S = []) := ef.optBase.msemZ
theorem LEF.shape {a : Term} (ha : E a) : a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a := ef.optBase.shape ha

theorem LEF.msemZS : ElemSemS E K V den (fun S => S = []) where
  toElemSem := ef.msemZ
  sub := fun {a b S m s} ha hb hS hm run => by
    subst hS
    exact ef.esub0 ha hb hm run

theorem LEF.jopsU : ElemDisj E K :=
  ⟨fun ha hb S _ => let ⟨s, run, _⟩ := ef.sdisj S ha hb; ⟨s, fun m hm => run m (by omega)⟩⟩

theorem LEF.jsemZ : ElemDisjSem E K V den (fun S => S = []) :=
  ⟨fun {a b S m s} ha hb hS hm run => by
    subst hS
    obtain ⟨s', run', ex⟩ := ef.sdisj [] ha hb
    rw [run' m hm] at run
    have : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
    subst this
    exact ex rfl⟩

theorem LEF.empty_pub {a : Term} (ha : E a) :
    ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, ¬den a v) := ef.optBase.empty_pub ha

theorem LEF.empty1 {m : Nat} (hm : K ≤ m) {c : Term} (hc : E c) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∀ v, ¬den c v) :=
  ef.optBase.empty1 hm hc

theorem LEF.den_none (v : V) : ¬den (.map []) v := ef.optBase.den_none v

theorem LEF.den_none' {a : Term} (ha : E a) (none : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) (v : V) :
    ¬den a v := fun d => ef.den_none v (ef.resp ef.none ha (Lynx.Term.compare_eq_symm none) d)

theorem LEF.congrE : DenCongr E den := by
  intro a a' ha ha' e
  funext v
  exact propext ⟨fun d => ef.resp ha' ha (Lynx.Term.compare_eq_symm e) d, fun d => ef.resp ha ha' e d⟩

/-- Emptiness with no seen set is exact. -/
theorem LEF.empty0 {a : Term} (ha : E a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom (isEmpty den a)) := by
  obtain ⟨b, run, ex⟩ := ef.empty [] ha
  rw [run m hm]
  congr 2
  cases b
  · symm; exact Bool.eq_false_iff.mpr fun h => by
      have := (ex rfl).mpr ((isEmpty_iff den a).mp h); cases this
  · symm; exact (isEmpty_iff den a).mpr ((ex rfl).mp rfl)

/-- Element types are element types of the function checks with no seen set. -/
theorem LEF.felem : FunElem E den K (.map []) where
  phi := {
    inter := fun ha hb => ef.inter ha hb
    diff := fun ha hb => ef.diff ha hb
    empty := fun ha m hm => ef.empty0 ha hm
    congr := ef.congrE }
  empty0 := fun ha m hm => ef.empty0 ha hm
  empty1 := fun ha m hm => by rw [empty1_static (ef.static ha)]; exact ef.empty0 ha hm
  union := fun ha hb => ef.union ha hb
  neg := fun {a} ha => by
    rcases ef.static ha with rfl | ⟨X, rfl, -⟩ | ⟨r, x', st, rfl⟩
    · refine ⟨.map [], ef.none, fun m _ => by
        unfold Elixir.Module.Types.Descr.«bare_negation/1»; rfl, fun v => ?_⟩
      exact ⟨fun d => absurd d (ef.den_none v), fun d => absurd (ef.den_term v) d⟩
    all_goals
      obtain ⟨c, hc, run, sem⟩ := ef.diff ef.term ha
      exact ⟨c, hc, fun m hm => by
        unfold Elixir.Module.Types.Descr.«bare_negation/1»; exact run m hm,
        fun v => by rw [sem]; exact ⟨fun h => h.2, fun h => ⟨ef.den_term v, h⟩⟩⟩
  sub := fun {a b} ha hb m hm => by
    obtain ⟨s, run, sound⟩ := ef.sub ha hb
    rw [run m hm]
    congr 2
    cases s
    · symm; refine bp_false.mpr fun incl => ?_
      have := (run m hm).symm.trans (ef.subc ha hb incl m hm)
      simp [boolAtom] at this
    · symm; exact bp_true.mpr (sound rfl)
  disj := fun ha hb => ef.disj ha hb
  sdisj := fun ha hb => let ⟨s, run, ex⟩ := ef.sdisj [] ha hb
    ⟨s, run, fun h v da db => (ex rfl).mp h v da db⟩
  term := ⟨ef.term, ef.den_term⟩
  none := ⟨ef.none, ef.den_none⟩
  ssub := fun {a b} ha hb m hm => by
    obtain ⟨s, run⟩ := ef.esub [] ha hb
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    by_cases same : compareExact (fuel b a) b a = .eq
    · have : bp (∀ v, den a v → den b v) = Bool.true :=
        bp_true.mpr fun v hv => ef.resp hb ha (compare_eq_of_compareExact_eq _ _ same) hv
      simp [Erlang.erlang.«=:=/2», same, this, boolAtom]
    · simp [Erlang.erlang.«=:=/2», same, run m hm, bool_bp (ef.esub0 ha hb hm (run m hm))]
  gsub := fun {a b} ha hb m hm => by
    obtain ⟨s, run⟩ := ef.gsub [] ha hb
    rw [run m hm, bool_bp (ef.gsub0 ha hb hm (run m hm))]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Classes inside a semantic class (the leveled classes of recursive groups, and `LEF` classes as their own
semantic class): `LB E Ty`, a class `E` inside `Ty` with the facts of `OptBase` of `Ty`, holding `term()` and
`none()`; `LC E E' Ty`, whose optimized operations of `E` give elements of `E'`. -/

/-- A class `E` inside a semantic class `Ty`, with the facts of `OptBase` of `Ty`. -/
structure LB (E Ty : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) : Prop where
  ob : OptBase Ty V den K
  up : ∀ {a}, E a → Ty a
  term : E (.atom "term")
  none : E (.map [])

/-- Optimized operations of `E` giving elements of `E'`. -/
structure LC (E E' Ty : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) : Prop where
  lb : LB E Ty V den K
  lb' : LB E' Ty V den K
  inc : ∀ {a}, E a → E' a
  opt : ∀ S, OptAt E E E' V den K S

section
variable {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem LB.den_term (ef : LB E Ty V den K) (v : V) : den (.atom "term") v := ef.ob.den_term v
theorem LB.den_none (ef : LB E Ty V den K) (v : V) : ¬den (.map []) v := ef.ob.den_none v
theorem LB.resp (ef : LB E Ty V den K) {e e' : Term} {v : V} (he : E e) (he' : E e')
    (c : compare (fuel e e') e e' = .eq) (d : den e' v) : den e v := ef.ob.resp (ef.up he) (ef.up he') c d
theorem LB.empty1 (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) {c : Term} (hc : E c) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∀ v, ¬den c v) :=
  ef.ob.empty1 hm (ef.up hc)
theorem LB.sub (ef : LB E Ty V den K) {a b : Term} (ha : E a) (hb : E b) : ∃ s : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s)) ∧
    (s = Bool.true → ∀ v, den a v → den b v) := ef.ob.sub (ef.up ha) (ef.up hb)
theorem LB.mono (ef : LB E Ty V den K) {E₂ : Term → Prop} (h : ∀ {a}, E₂ a → E a) (t : E₂ (.atom "term"))
    (n : E₂ (.map [])) : LB E₂ Ty V den K := ⟨ef.ob, fun ha => ef.up (h ha), t, n⟩

theorem LC.term (ef : LC E E' Ty V den K) : E (.atom "term") := ef.lb.term
theorem LC.none (ef : LC E E' Ty V den K) : E (.map []) := ef.lb.none
theorem LC.den_term (ef : LC E E' Ty V den K) (v : V) : den (.atom "term") v := ef.lb.den_term v
theorem LC.den_none (ef : LC E E' Ty V den K) (v : V) : ¬den (.map []) v := ef.lb.den_none v
theorem LC.empty1 (ef : LC E E' Ty V den K) {m : Nat} (hm : K ≤ m) {c : Term} (hc : E c) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∀ v, ¬den c v) :=
  ef.lb.empty1 hm hc
theorem LC.optAt (ef : LC E E' Ty V den K) (S : List (Term × Term)) : OptAt E E E' V den K S := ef.opt S
theorem LC.opt_union (ef : LC E E' Ty V den K) {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : E a) (hb : E b)
    (hm : K ≤ m) : ∃ c, E' c ∧
    Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∨ den b v :=
  (ef.opt S).opt_union ha hb hm
theorem LC.opt_diff (ef : LC E E' Ty V den K) {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : E a) (hb : E b)
    (hm : K ≤ m) : ∃ c, E' c ∧
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ ¬den b v :=
  (ef.opt S).opt_diff ha hb hm

theorem field_empty_valB (ef : LB E Ty V den K) {f : Term} (hf : FieldValue E f) :
    ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_empty?/1» (D m) f = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ o, ¬FieldSem den f o) := by
  obtain ⟨t, o, rfl, ht⟩ := hf
  exact field_empty1_valU ef.ob (ef.up ht) o

theorem OptBase.lb (ob : OptBase E V den K) : LB E E V den K := ⟨ob, id, ob.term, ob.none⟩
theorem LEF.lb {tl : V → Prop} (ef : LEF E V den tl K) : LB E E V den K := ⟨ef.optBase, id, ef.term, ef.none⟩
theorem LEF.lc {tl : V → Prop} (ef : LEF E V den tl K) : LC E E E V den K := ⟨ef.lb, ef.lb, id, ef.opt⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- Element types and the nodes `isNd`. -/
def DEN (isNd : Term → Prop) (E : Term → Prop) (a : Term) : Prop := E a ∨ isNd a

/-- A node holds the values of its unfolding `unf`; other types hold their own. -/
def denN {V : Type} (isNd : Term → Prop) (unf : Term → Term) (den : Term → V → Prop) (a : Term) (v : V) : Prop :=
  (isNd a ∧ den (unf a) v) ∨ (¬isNd a ∧ den a v)

/-- Classes that hold the unfoldings of the nodes, and no node. -/
structure NodeOk (isNd : Term → Prop) (unf : Term → Term) (E : Term → Prop) : Prop where
  exp : ∀ {e}, isNd e → E (unf e)
  notN : ∀ {a}, E a → ¬isNd a

section
variable {V : Type} {isNd : Term → Prop} {unf : Term → Term} {den : Term → V → Prop}

theorem denN_of {a : Term} {v : V} (hn : ¬isNd a) : denN isNd unf den a v ↔ den a v := by
  simp [denN, hn]

theorem denN_node {a : Term} {v : V} (hn : isNd a) : denN isNd unf den a v ↔ den (unf a) v := by
  simp [denN, hn]

end

/-- Domains of arrows of element types: tuple types over them. -/
def DomZ (E : Term → Prop) (t : Term) : Prop :=
  TupC E t ∧ ∃ X, t = .map X ∧ DescrC FunTop (TField E) (LF E) (MField E) X

/-- The facts the laws use of the element types `E` of a level, with values `V`, nodes `isNd` unfolding by `unf`,
from the call depth `K`: the element facts (`LEF`), exact emptiness of their tuple and map fields with no seen set,
the kinds and function fields over them, the function checks over them, the element facts of the types over them
(`nxt`), and the nodes, which are element types and 3-tuples whose expansion (`expand_node/1`) is a non-empty map
over the element types. -/
structure LevelOk (isNd : Term → Prop) (unf : Term → Term) (E : Term → Prop) (V : Type) (den : Term → V → Prop)
    (tl : V → Prop) (K : Nat) : Prop where
  lef : LEF E V den tl K
  tz : TupEx E V den (K + 1)
  mz : MapEx E V den (K + 4)
  ks : KindsZ (K + 11) (TField E) (LF E) (MField E) (ValT E den) (ValLN E den tl) (ValMN E den)
  fc : FunC (K + 11) (FunA E) (FVal E den) (fun _ => True) True
  fe : FunElem E den (K + 6) (.map [])
  fd : FunDom (DomZ E) E den (ddenA E den) (K + 6) (.map [])
  nxt : LEF (DE E) (PtD E den tl (FVal E den)) denD tlD (K + 23)
  none : E (.map [])
  hasNd : ∀ {e}, isNd e → E e
  nd_tuple : ∀ {e}, isNd e → ∃ a b c, e = .tuple #[a, b, c]
  unf_run : ∀ {e}, isNd e → ∀ m, Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (unf e)
  unf_map : ∀ {e}, isNd e → ∃ X, unf e = .map X ∧ X ≠ []
  unf_de : ∀ {e}, isNd e → DE E (unf e)

/-- Element types at a nesting level, with their values and nodes. -/
structure Level : Type 1 where
  isNd : Term → Prop
  unf : Term → Term
  E : Term → Prop
  V : Type
  den : Term → V → Prop
  tl : V → Prop
  K : Nat
  ok : LevelOk isNd unf E V den tl K

section
variable (L : Level)

theorem Level.lef : LEF L.E L.V L.den L.tl L.K := L.ok.lef
theorem Level.tz : TupEx L.E L.V L.den (L.K + 1) := L.ok.tz
theorem Level.mz : MapEx L.E L.V L.den (L.K + 4) := L.ok.mz
theorem Level.nxt : LEF (DE L.E) (PtD L.E L.den L.tl (FVal L.E L.den)) denD tlD (L.K + 23) := L.ok.nxt
theorem Level.none : L.E (.map []) := L.ok.none
theorem Level.fe : FunElem L.E L.den (L.K + 6) (.map []) := L.ok.fe
theorem Level.fd : FunDom (DomZ L.E) L.E L.den (ddenA L.E L.den) (L.K + 6) (.map []) := L.ok.fd

variable {L}

theorem Level.hasNd {e : Term} (h : L.isNd e) : L.E e := L.ok.hasNd h
theorem Level.nd_tuple {e : Term} (h : L.isNd e) : ∃ a b c, e = .tuple #[a, b, c] := L.ok.nd_tuple h
theorem Level.unf_run {e : Term} (h : L.isNd e) (m : Nat) :
    Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (L.unf e) := L.ok.unf_run h m
theorem Level.unf_de {e : Term} (h : L.isNd e) : DE L.E (L.unf e) := L.ok.unf_de h

/-- Nodes unfold to maps without a dynamic part. -/
theorem Level.unf_shape {e : Term} (h : L.isNd e) :
    ∃ X, L.unf e = .map X ∧ mapLookup X (.atom "dynamic") = Option.none := by
  obtain ⟨X, eX, -⟩ := L.ok.unf_map h
  rcases L.unf_de h with e' | ⟨X', e', sX⟩
  · rw [eX] at e'; cases e'
  · rw [eX] at e'
    simp only [Term.map.injEq] at e'
    subst e'
    exact ⟨_, eX, sX.static⟩

/-- Types over the element types are not nodes. -/
theorem DEG.notT {Fn TF LF MF : Term → Prop} {a : Term} (ha : DEG Fn TF LF MF a) : ¬L.isNd a := fun hn => by
  obtain ⟨x, y, z, rfl⟩ := L.nd_tuple hn
  rcases ha with h | ⟨X, h, -⟩ <;> simp at h

/-- The types over the element types hold the unfoldings of the nodes, and no node. -/
theorem Level.nodeOk : NodeOk L.isNd L.unf (DE L.E) := ⟨fun h => L.unf_de h, fun ha => DEG.notT ha⟩

end

/-- The element types of the level above `L`, at the call depth `L.K + 24 + k`: the types over the element types
of `L` and the nodes, whose values are the points of those types. -/
abbrev NextOk (L : Level) (k : Nat) : Prop :=
  LevelOk L.isNd L.unf (DEN L.isNd (DE L.E)) (PtD L.E L.den L.tl (FVal L.E L.den)) (denN L.isNd L.unf denD) tlD
    (L.K + 24 + k)

/-- The level above `L`. -/
def Level.next (L : Level) (k : Nat) (h : NextOk L k) : Level :=
  ⟨L.isNd, L.unf, DEN L.isNd (DE L.E), PtD L.E L.den L.tl (FVal L.E L.den), denN L.isNd L.unf denD, tlD, L.K + 24 + k, h⟩

/-- An instance of the tower of levels: its bottom level, and an invariant `Inv` of the level at each depth that
gives the facts of the level above it, whose call depth grows by `24 + kx n`. -/
structure Inst where
  base : Level
  Inv : Nat → Level → Prop
  kx : Nat → Nat
  inv0 : Inv 0 base
  step : ∀ n (L : Level), Inv n L → NextOk L (kx n)
  inv : ∀ n (L : Level) (h : Inv n L), Inv (n + 1) (L.next (kx n) (step n L h))

/-- The levels of an instance, with their invariant. -/
def levelOfS (I : Inst) : (n : Nat) → {L : Level // I.Inv n L}
  | 0 => ⟨I.base, I.inv0⟩
  | n + 1 => ⟨(levelOfS I n).1.next (I.kx n) (I.step n _ (levelOfS I n).2), I.inv n _ (levelOfS I n).2⟩

/-- The levels of an instance. -/
abbrev levelOf (I : Inst) (n : Nat) : Level := (levelOfS I n).1

theorem levelOf_unf (I : Inst) : ∀ n, (levelOf I n).unf = I.base.unf
  | 0 => rfl
  | n + 1 => levelOf_unf I n

/-- The call depth of the level above: 24 more, and what the instance adds. -/
theorem levelOf_K_succ (I : Inst) (n : Nat) : (levelOf I (n + 1)).K = (levelOf I n).K + 24 + I.kx n := rfl

theorem keyOf_neg (t : Term) : keyOf t < 0 := by
  obtain ⟨h, run, lt⟩ := Erlang.erlang.phash2_range (Term.list [.atom "term", t])
  simp only [keyOf, run]
  omega

theorem expN_descr {nd : Term} {TF LF MF : Term → Prop} {e : Term} (tf : TF (litN e (keyOf nd))) :
    DEG Fn TF LF MF (expN e (keyOf nd)) := by
  refine Or.inr ⟨_, rfl, fun q h => ?_, fun name w hw => ?_⟩
  · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
    by_cases t : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq
    · exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp t⟩
    · by_cases a : compareExact (fuel q (.atom "atom")) q (.atom "atom") = .eq
      · exact ⟨"atom", by simp [names], (compareExact_eq_atom _ _).mp a⟩
      · simp [t, a] at h
  · simp only [mapLookup, List.find?_cons, List.find?_nil, compareExact_eq_atom, Term.atom.injEq, equalExact_eq_decide] at hw
    by_cases t : name = "tuple"
    · subst t; simp at hw; subst hw; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tf⟩))))
    · by_cases a : name = "atom"
      · subst a; simp at hw; subst hw
        exact Or.inr (Or.inl ⟨rfl, ⟨Bool.true, [(.atom "nil", .nil)], rfl, by simp [Lynx.Sets.elements?]⟩,
          .atom "nil", by simp [amemV, mapLookup]⟩)
      · simp [t, a] at hw

theorem DEG.notIsT {nd : Term} {TF LF MF : Term → Prop} {a : Term} (ha : DEG Fn TF LF MF a) : ¬IsT nd a := by
  rcases ha with rfl | ⟨X, rfl, -⟩
  · exact isT_term
  · exact isT_map

theorem nodeOk0 (nd : Term) : NodeOkT nd (DEG FunTop (OField (PureLit nd)) (FieldOk "list") (FieldOk "map")) :=
  ⟨fun he => expN_descr (Or.inr (Bdd.leaf_iff.mpr ⟨_, he, rfl⟩)), DEG.notIsT⟩

theorem nodeOk_DE {nd : Term} {E : Term → Prop} (hterm : E (.atom "term")) (hasT : ∀ {e}, IsT nd e → E e) :
    NodeOkT nd (DE E) := by
  refine ⟨fun {e} he => expN_descr (Or.inr (Bdd.leaf_iff.mpr ⟨⟨⟨keyOf nd, "closed", [.atom "term", e], rfl,
    Or.inr rfl, fun x mx => ?_⟩, fun ⟨k, h⟩ => by simp [Term.list] at h⟩, fun k tag l h => ?_⟩)), DEG.notIsT⟩
  · simp at mx; rcases mx with h | h <;> subst h; exact hterm; exact hasT he
  · obtain ⟨e₁, e₂, -⟩ := tuple3_inj h
    simp only [Term.integer.injEq, Term.atom.injEq] at e₁ e₂
    subst e₁ e₂
    exact ⟨fun _ => keyOf_neg nd, fun h => by simp at h⟩

/-! The instance of the node `t = nil or {term(), t}`: every level holds element types (`EF`), whose literals have
heights, with the node. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem tupC_keysZ {X : List (Term × Term)} (h : TupC E (.map X)) {name : String} (ne : name ≠ "tuple") :
    mapLookup X (.atom name) = Option.none := by
  obtain ⟨X', e, -, keys⟩ := h
  simp only [Term.map.injEq] at e
  subst e
  cases hx : mapLookup X (.atom name) with
  | none => rfl
  | some x =>
    have := keys _ (by rw [hx]; rfl)
    simp only [Term.atom.injEq] at this
    exact absurd this ne

/-- Emptiness of domains with no seen set is exact. -/
theorem domZ_empty (ef : EF nd E V den tl K) {a : Term} (ha : DomZ E a) {m : Nat} (hm : K + 1 ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom (bp (∀ x, ¬ddenA E den a x))) := by
  obtain ⟨tc, X, rfl, sX⟩ := ha
  by_cases ne : X = []
  · subst ne
    rw [empty_none_seen]
    have : bp (∀ x, ¬ddenA E den (.map []) x) = Bool.true := bp_true.mpr fun x ⟨Y, e, d⟩ => by
      simp only [Term.map.injEq] at e; subst e; simp [mapLookup, dn_none] at d
    rw [this]; rfl
  obtain ⟨xt, hxt⟩ : ∃ xt, mapLookup X (.atom "tuple") = some xt := by
    cases X with
    | nil => exact absurd rfl ne
    | cons e rest =>
      obtain ⟨X', eX, -, keys⟩ := tc
      simp only [Term.map.injEq] at eX
      have h1 : (mapLookup (e :: rest) e.1).isSome := by simp [mapLookup]
      have q := keys e.1 (by rw [← eX]; exact h1)
      rw [q] at h1
      exact Option.isSome_iff_exists.mp h1
  have fx : TField E xt := fieldC_tuple (sX.fields "tuple" xt hxt)
  obtain ⟨bt, run, ex⟩ := tuple_empty_exact ef fx []
  have lt : lh xt < lh xt + 1 := by omega
  have r := descr_empty_run (D m) (S := .map []) (bt := bt) (bm := Bool.true) (bl := Bool.true) (bf := Bool.true)
    sX.static ne (fun x h => by rw [hxt] at h; cases h; exact run m hm)
    (fun x h => by rw [tupC_keysZ (name := "map") tc (by decide)] at h; cases h)
    (fun x h => by rw [tupC_keysZ (name := "list") tc (by decide)] at h; cases h)
    (fun x h => by rw [tupC_keysZ (name := "fun") tc (by decide)] at h; cases h)
  rw [r, tupC_keysZ (name := "atom") tc (by decide), tupC_keysZ (name := "bitmap") tc (by decide),
    tupC_keysZ (name := "map") tc (by decide), tupC_keysZ (name := "list") tc (by decide),
    tupC_keysZ (name := "fun") tc (by decide), hxt]
  simp only [Option.isSome_none, Bool.not_false, Bool.true_and, Option.isNone_some, Bool.false_or, Option.isNone_none,
    Bool.true_or, Bool.and_true]
  congr 2
  have sem : (∀ x, ¬ddenA E den (.map X) x) ↔ ∀ v, denTF E den xt v = Bool.false := by
    constructor
    · intro h v
      cases hv : denTF E den xt v
      · rfl
      · exact absurd ⟨X, rfl, by rw [hxt, dn_tupleT rfl]; exact hv⟩ (h v)
    · rintro h x ⟨Y, e, d⟩
      simp only [Term.map.injEq] at e; subst e
      rw [hxt, dn_tupleT rfl, h x] at d; cases d
  cases bt
  · symm; refine bp_false.mpr fun h => ?_
    have := (ex (lh xt + 1) lt (safeT_nil _)).mpr (sem.mp h); cases this
  · symm; exact bp_true.mpr (sem.mpr ((ex (lh xt + 1) lt (safeT_nil _)).mp rfl))

/-- Subtyping of domains with no seen set compares the lists of values they hold. -/
theorem domZ_ssub (ef : EF nd E V den tl K) {a b : Term} (ha : DomZ E a) (hb : DomZ E b)
    {s : Bool} {m : Nat} (hm : K + 6 ≤ m)
    (run : Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map []) = .ok (boolAtom s)) :
    s = bp (∀ x, ddenA E den a x → ddenA E den b x) := by
  obtain ⟨tA, X, rfl, sX⟩ := ha
  obtain ⟨tB, Y, rfl, sY⟩ := hb
  have ddenM : ∀ {X : List (Term × Term)} (x : List V), ddenA E den (.map X) x ↔
      dn "tuple" (mapLookup X (.atom "tuple")) (0, .nil, valT E den x) = Bool.true := by
    intro X x
    constructor
    · rintro ⟨U', e, d⟩; simp only [Term.map.injEq] at e; subst e; exact d
    · intro h; exact ⟨X, rfl, h⟩
  -- inclusion of domains is inclusion of their tuple fields at every point
  have incl : (∀ x, ddenA E den (.map X) x → ddenA E den (.map Y) x) ↔
      ∀ name p, PtOkC (ValT E den) (ValLN E den tl) (ValMN E den) FVT name p →
        dn name (mapLookup X (.atom name)) p = Bool.true → dn name (mapLookup Y (.atom name)) p = Bool.true := by
    constructor
    · intro h name p ok hx
      by_cases nt : name = "tuple"
      · subst nt
        obtain ⟨v, ev⟩ := ok.2.2.2.1 rfl
        have hp : p = (p.1, p.2.1, valT E den v) := by rw [← ev]
        cases hX : mapLookup X (.atom "tuple") with
        | none => rw [hX, dn_none] at hx; cases hx
        | some x =>
          rw [hX, dn_tupleT ev] at hx
          have := (ddenM v).mp (h v ((ddenM v).mpr (by rw [hX, dn_tupleT rfl]; exact hx)))
          cases hY : mapLookup Y (.atom "tuple") with
          | none => rw [hY, dn_none] at this; cases this
          | some y => rw [hY, dn_tupleT rfl] at this; rw [dn_tupleT ev]; exact this
      · rw [tupC_keysZ tA nt, dn_none] at hx; cases hx
    · intro h x hx
      exact (ddenM x).mpr (h "tuple" _ (ptTup' ef x) ((ddenM x).mp hx))
  rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def] at run
  by_cases same : compareExact (fuel (.map Y) (.map X)) (.map Y) (.map X) = .eq
  · simp [Erlang.erlang.«=:=/2», same] at run
    have : s = Bool.true := by revert run; cases s <;> simp [boolAtom]
    subst this
    symm; refine bp_true.mpr (incl.mpr fun name p ok hx => ?_)
    rw [descr_congr (FV := FVT) (kinds ef).cg (fcOf (K + 2)).funF sY sX (compare_eq_of_compareExact_eq _ _ same) name p ok]
    exact hx
  simp [Erlang.erlang.«=:=/2», same] at run
  have ex : ∀ name, (mapLookup X (.atom name)).isSome →
      KeyEx (ValT E den) (ValLN E den tl) (ValMN E den) FVT (FieldC FunTop (TField E) (LF E) (MField E) name) m []
        (lh (.map X) + lh (.map Y) + 1) name := by
    intro name hn w fw lw
    by_cases nt : name = "tuple"
    · subst nt
      obtain ⟨bt, rt, et⟩ := tuple_empty_exact ef (fieldC_tuple fw) []
      have e := et (lh (.map X) + lh (.map Y) + 1) lw (safeT_nil _)
      refine ⟨bt, by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using rt m (by omega), fun h => ?_, fun h p ok => ?_⟩
      · refine e.mpr fun v => ?_
        have := h _ (ptTup' ef v)
        rwa [dn_tupleT rfl] at this
      · obtain ⟨v, ev⟩ := ok.2.2.2.1 rfl
        rw [dn_tupleT ev]; exact e.mp h v
    · rw [tupC_keysZ tA nt] at hn; cases hn
  rw [propext incl]
  apply bool_bp
  constructor
  · intro hs
    subst hs
    exact descr_edsub_sound_ex (kinds ef).toZ (fcOf (K + 2)) trivial (m := m) (by omega) sX sY (by omega) (by omega) ex run
  · intro h
    have := descr_edsub_complete_ex (kinds ef).toZ (fcOf (K + 2)) trivial (m := m) (by omega) sX sY (by omega) (by omega)
      ex h
    rw [this] at run
    revert run; cases s <;> simp [boolAtom]

/-- Domains of arrows of element types are domains of the function checks with no seen set. -/
theorem fdomZ (ef : EF nd E V den tl K) : FunDom (DomZ E) E den (ddenA E den) (K + 6) (.map []) := by
  have fops : ElemFun E K := ⟨fun ha => (ef.static ha).g, fun ha hb => let ⟨c, hc, run, _⟩ := ef.union ha hb; ⟨c, hc, run⟩,
    fun ha hb => let ⟨s, run, _⟩ := ef.sub ha hb; ⟨s, run⟩, fun ha hb => let ⟨s, run, _⟩ := ef.disj ha hb; ⟨s, run⟩⟩
  have tail : TailOk E := fun _ he => let ⟨e', run, he', _⟩ := ef.tail he; ⟨e', fun m hm => run m (by omega), he'⟩
  have dm := domOk ef.opsU ef.dopsU fops ef.none tail
  have sem2 : ∀ {X Y : List (Term × Term)} {U : List (Term × Term)} (f : Bool → Bool → Bool),
      (∀ name p, PtOkC (ValT E den) (ValLN E den tl) (ValMN E den) FVT name p →
        dn name (mapLookup U (.atom name)) p = f (dn name (mapLookup X (.atom name)) p) (dn name (mapLookup Y (.atom name)) p)) →
      ∀ x, ddenA E den (.map U) x ↔ f (dn "tuple" (mapLookup X (.atom "tuple")) (0, .nil, valT E den x))
        (dn "tuple" (mapLookup Y (.atom "tuple")) (0, .nil, valT E den x)) = Bool.true := by
    intro X Y U f sem x
    constructor
    · rintro ⟨U', e, d⟩
      simp only [Term.map.injEq] at e; subst e
      rw [← sem _ _ (ptTup ef x)]; exact d
    · intro h; exact ⟨U, rfl, by rw [sem _ _ (ptTup ef x)]; exact h⟩
  have ddenM : ∀ {X : List (Term × Term)} (x : List V), ddenA E den (.map X) x ↔
      dn "tuple" (mapLookup X (.atom "tuple")) (0, .nil, valT E den x) = Bool.true := by
    intro X x
    constructor
    · rintro ⟨U', e, d⟩; simp only [Term.map.injEq] at e; subst e; exact d
    · intro h; exact ⟨X, rfl, h⟩
  refine ⟨fun l _ hl => ?_, ⟨⟨dm.none, [], rfl, descrC_nil⟩, fun x ⟨Y, e, d⟩ => ?_⟩,
    fun ha => dm.isMap ha.1, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_,
    fun ha m hm => domZ_empty ef ha (by omega), fun ha m hm => domZ_empty ef ha (by omega),
    fun {a b} ha hb m hm => ?_⟩
  rotate_right
  · obtain ⟨s, run⟩ := dm.sub ha.1 hb.1 []
    rw [run m (by omega), domZ_ssub ef ha hb (by omega) (run m (by omega))]
  · obtain ⟨k, run, key⟩ := args_domain_key l fun e me => ef.static (hl e me)
    obtain ⟨t, tc, run'⟩ := dm.dom l hl
    rw [run] at run'; cases run'
    have look : ∀ q, mapLookup [(Term.atom "tuple", Term.tuple #[.integer k, .atom "closed", Term.list l])] q =
        if compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq then some (.tuple #[.integer k, .atom "closed", Term.list l])
        else Option.none := by
      intro q; by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq <;> simp [mapLookup, e]
    have lit : TLit E (.tuple #[.integer k, .atom "closed", Term.list l]) :=
      ⟨⟨⟨k, "closed", l, rfl, Or.inr rfl, fun e me => hl e me⟩, fun ⟨_, e⟩ => by simp at e⟩, key⟩
    refine ⟨_, ⟨tc, _, rfl, ⟨fun q h => ?_, fun name w h => ?_⟩⟩, run, fun x => ?_⟩
    · rw [look] at h; split at h
      · rename_i e; exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
      · simp at h
    · rw [look] at h; split at h
      · rename_i e
        simp only [atom_compareExact_eq, Term.atom.injEq] at e
        subst e
        simp at h; subst h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Bdd.leaf_iff.mpr lit)⟩))))
      · simp at h
    · rw [ddenM, show mapLookup [(Term.atom "tuple", Term.tuple #[.integer k, .atom "closed", Term.list l])] (.atom "tuple") =
          some (.tuple #[.integer k, .atom "closed", Term.list l]) by simp [mapLookup], dn_tupleT rfl,
        denTF_leaf ef.optBase (Or.inr rfl) (fun e me => hl e me), vT_lit ef.optBase (Or.inr rfl) (fun e me => hl e me)]
      exact inT_dom l x
  · simp only [Term.map.injEq] at e; subst e; simp [mapLookup, dn_none] at d
  · obtain ⟨c, tc, run⟩ := dm.union ha.1 hb.1
    obtain ⟨-, A, rfl, sA⟩ := ha
    obtain ⟨-, B, rfl, sB⟩ := hb
    obtain ⟨U, run', sU, sem, -⟩ := descr_union (kinds ef).ops (fcOf (K + 2)).toFunCOps (m := K + 7) (by omega) sA sB
    rw [run (K + 8) (by omega)] at run'; cases run'
    refine ⟨_, ⟨tc, U, rfl, sU⟩, fun m hm => run m (by omega), fun x => ?_⟩
    rw [sem2 (· || ·) sem x, ddenM, ddenM, Bool.or_eq_true]
  · obtain ⟨c, tc, run⟩ := dm.inter ha.1 hb.1
    obtain ⟨-, A, rfl, sA⟩ := ha
    obtain ⟨-, B, rfl, sB⟩ := hb
    obtain ⟨U, run', sU, sem, -⟩ := descr_inter (kinds ef).ops (fcOf (K + 2)).toFunCOps (m := K + 7) (by omega) sA sB
    rw [run (K + 8) (by omega)] at run'; cases run'
    refine ⟨_, ⟨tc, U, rfl, sU⟩, fun m hm => run m (by omega), fun x => ?_⟩
    rw [sem2 (· && ·) sem x, ddenM, ddenM, Bool.and_eq_true]
  · obtain ⟨c, tc, run⟩ := dm.diff ha.1 hb.1
    obtain ⟨-, A, rfl, sA⟩ := ha
    obtain ⟨-, B, rfl, sB⟩ := hb
    obtain ⟨U, run', sU, sem, -⟩ := descr_diff (kinds ef).ops (fcOf (K + 2)).toFunCOps (m := K + 6) (by omega) sA sB
    rw [run (K + 8) (by omega)] at run'; cases run'
    refine ⟨_, ⟨tc, U, rfl, sU⟩, fun m hm => run m (by omega), fun x => ?_⟩
    rw [sem2 (fun a b => a && !b) sem x, ddenM, ddenM]
    simp

end

section
variable {t : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The facts of a level from its element types, with the node. -/
theorem levelOk_ef (ef : EF t E V den tl K) (hasT : ∀ {e}, IsT t e → E e) :
    LevelOk (IsT t) (fun e => expN e (keyOf t)) E V den tl K where
  lef := ef.toLEF
  tz := ef.tupEx
  mz := ef.mapEx
  ks := ((kinds ef).mono (by omega)).toZ
  fc := funAC ef ef.subc
  fe := ef.toLEF.felem.mono (by omega)
  fd := fdomZ ef
  nxt := (ef_step ef ef.none).toLEF
  none := ef.none
  hasNd := hasT
  nd_tuple := fun he => ⟨_, _, _, he.node⟩
  unf_run := fun he m => expand_isT he m
  unf_map := fun _ => ⟨_, rfl, by simp⟩
  unf_de := fun he => (nodeOk_DE ef.term hasT).exp he

end

/-- The invariant of the levels of the node `t`: their nodes are those of `t`, and they hold element types. -/
def InvT (t : Term) (_ : Nat) (L : Level) : Prop :=
  L.isNd = IsT t ∧ L.unf = (fun e => expN e (keyOf t)) ∧ EF t L.E L.V L.den L.tl L.K

/-- The bottom level of the node `t`. -/
def baseT (t : Term) : Level :=
  ⟨IsT t, fun e => expN e (keyOf t), DENT t (DEG FunTop (OField (PureLit t)) (FieldOk "list") (FieldOk "map")),
    PtG Resp Resp Resp FVT, denNT t denD, tlD, 23,
    levelOk_ef (addNode (ef_gen (step0 t) (fuse0 t)) (nodeOk0 t)) (fun h => Or.inr h)⟩

theorem stepT (t : Term) (L : Level) (h : InvT t n L) : EF t (DEN L.isNd (DE L.E)) (PtD L.E L.den L.tl (FVal L.E L.den))
    (denN L.isNd L.unf denD) tlD (L.K + 24 + 0) := by
  obtain ⟨h₁, h₂, ef⟩ := h
  have hasT : ∀ {e}, IsT t e → L.E e := fun he => L.hasNd (h₁ ▸ he)
  rw [h₁, h₂]
  exact addNode (ef_step ef ef.none) (nodeOk_DE ef.term hasT)

/-- The instance of the node `t`. -/
def instT (t : Term) : Inst where
  base := baseT t
  Inv := InvT t
  kx := fun _ => 0
  inv0 := ⟨rfl, rfl, addNode (ef_gen (step0 t) (fuse0 t)) (nodeOk0 t)⟩
  step := fun n L h => by
    have hasT : ∀ {e}, IsT t e → DEN L.isNd (DE L.E) e := fun he => Or.inr (h.1 ▸ he)
    have := levelOk_ef (stepT t L h) (fun he => hasT he)
    rw [← h.1, ← h.2.1] at this
    exact this
  inv := fun n L h => ⟨h.1, h.2.1, stepT t L h⟩

/-- The instance of the laws' node. -/
def inst (t : Term) : Inst := instT t

/-- The element types of each level, with the node `t`. -/
abbrev level (t : Term) (n : Nat) : Level := levelOf (inst t) n

theorem level_unf (t : Term) (n : Nat) : (level t n).unf = fun e => expN e (keyOf t) := levelOf_unf (inst t) n

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop} {FV : Term → (Term → Bool) → Prop}
  {FS : List (Term × Term) → Prop}
  {H : Prop}

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Top-level types over the element types of a level: the top type or types whose function fields are arrows
between element types. Their plain and optimized operations hold the expected points, and their emptiness and
subtyping checks are exact. -/

/-- Top-level types over the element types of a level. -/
def TC (L : Level) (a : Term) : Prop :=
  a = .atom "term" ∨ ∃ X, a = .map X ∧ DescrC (FunA L.E) (TField L.E) (LF L.E) (MField L.E) X

abbrev TP (L : Level) : Type := PtD L.E L.den L.tl (FVal L.E L.den)

theorem tks (L : Level) : KindsZ (L.K + 11) (TField L.E) (LF L.E) (MField L.E) (ValT L.E L.den) (ValLN L.E L.den L.tl)
    (ValMN L.E L.den) := L.ok.ks

theorem tfc (L : Level) : FunC (L.K + 11) (FunA L.E) (FVal L.E L.den) (fun _ => True) True := L.ok.fc

theorem lookup_out' {Fn TF LF MF : Term → Prop} {X : List (Term × Term)} (sX : DescrC Fn TF LF MF X) {name : String}
    (h : name ∉ names) : mapLookup X (.atom name) = none := by
  cases hx : mapLookup X (.atom name) with
  | none => rfl
  | some x =>
    obtain ⟨name', m, e⟩ := sX.keys _ (by rw [hx]; rfl)
    simp only [Term.atom.injEq] at e
    subst e; exact absurd m h

section
variable {L : Level}

theorem termT (L : Level) : ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧
    DescrC (FunA L.E) (TField L.E) (LF L.E) (MField L.E) T ∧ T ≠ [] ∧
    ∀ v : TP L, denD (.map T) v := by
  obtain ⟨T, term, sT, ne, -, all⟩ := termC (FV := FVal L.E L.den) (tks L).ops (Fn := FunA L.E) funA_top
  exact ⟨T, term, sT, ne, fun v => (denD_map v).mpr (all _ v.2.1 _ v.2.2)⟩

theorem denD_nil (v : TP L) : ¬denD (.map []) v := by simp [denD_map, mapLookup, dn_none]

theorem tc_opt_union {a b : Term} (ha : TC L a) (hb : TC L b) (S : List (Term × Term)) {m : Nat}
    (hm : L.K + 13 ≤ m) : ∃ c, TC L c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
      ∀ v : TP L, denD c v ↔ denD a v ∨ denD b v := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact ⟨_, Or.inl rfl, opt_union_term_left _ _ _, fun v => by simp [denD_term]⟩
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact ⟨_, Or.inl rfl, opt_union_term_r _ _ _, fun v => by simp [denD_term]⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨U, run, sU, sem⟩ := descr_opt_union (tks L) (tfc L) (m := n) (by omega) sA sB S
  exact ⟨_, Or.inr ⟨U, rfl, sU⟩, run, fun v => by simp only [denD_map, sem _ _ v.2.2, Bool.or_eq_true]⟩

/-- Subtyping of top-level types is complete. -/
theorem tc_sub {a b : Term} (ha : TC L a) (hb : TC L b) {m : Nat} (hm : L.K + 13 ≤ m)
    (incl : ∀ v : TP L, denD a v → denD b v) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
  obtain ⟨T, term, sT, -, all⟩ := termT L
  have left : ∃ A, DescrC (FunA L.E) (TField L.E) (LF L.E) (MField L.E) A ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map A) b ∧
      ∀ v : TP L, denD a v ↔ denD (.map A) v := by
    rcases ha with rfl | ⟨A, rfl, sA⟩
    · exact ⟨T, sT, subtype_term_l term _ _, fun v => ⟨fun _ => all v, fun _ => denD_term v⟩⟩
    · exact ⟨A, sA, rfl, fun v => Iff.rfl⟩
  obtain ⟨A, sA, eA, dA⟩ := left
  have right : ∃ B, DescrC (FunA L.E) (TField L.E) (LF L.E) (MField L.E) B ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map A) b =
        Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map A) (.map B) ∧
      ∀ v : TP L, denD b v ↔ denD (.map B) v := by
    rcases hb with rfl | ⟨B, rfl, sB⟩
    · exact ⟨T, sT, subtype_term_r term _ _, fun v => ⟨fun _ => all v, fun _ => denD_term v⟩⟩
    · exact ⟨B, sB, rfl, fun v => Iff.rfl⟩
  obtain ⟨B, sB, eB, dB⟩ := right
  rw [eA, eB]
  refine descr_sub_complete (tks L) (tfc L) trivial (by omega) sA sB fun name p ok h => ?_
  by_cases mem : name ∈ names
  · have := (dB ⟨(name, p), mem, ok⟩).mp (incl _ ((dA _).mpr ((denD_map _).mpr h)))
    exact (denD_map _).mp this
  · rw [lookup_out' sA mem, dn_none] at h; cases h

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Nested types of the specification whose literals are keyed are element types of their level. -/

/-- All literals of a BDD satisfy `Q`. -/
def AllLits (Q : Term → Prop) : Term → Prop
  | .tuple ⟨[_, lit, c, u, d]⟩ => Q lit ∧ AllLits Q c ∧ AllLits Q u ∧ AllLits Q d
  | .tuple ⟨[k, x, y]⟩ => Q (.tuple #[k, x, y])
  | _ => True

theorem bdd_allLits {ok Q : Term → Prop} {w : Term} (wb : Bdd ok w) (all : AllLits Q w) :
    Bdd (fun t => ok t ∧ Q t) w := by
  revert all
  refine Bdd.induction (P := fun ok w => AllLits Q w → Bdd (fun t => ok t ∧ Q t) w) ?_ ?_ ?_ ?_ ok w wb
  · intro _ _; exact Bdd.top
  · intro _ _; exact Bdd.bot
  · intro ok k x y okl all
    exact Bdd.leaf_iff.mpr ⟨okl, by simpa [AllLits] using all⟩
  · intro ok h lit c u d isLeaf okl _ _ _ ic iu id all
    simp only [AllLits] at all
    obtain ⟨ql, ac, au, ad⟩ := all
    have mono : ∀ {x}, Bdd (fun t => Above ok lit t ∧ Q t) x → Bdd (Above (fun t => ok t ∧ Q t) lit) x :=
      fun hx => hx.mono fun t ⟨⟨o, l⟩, q⟩ => ⟨⟨o, q⟩, l⟩
    exact Bdd.node_iff.mpr ⟨isLeaf, ⟨okl, ql⟩, mono (ic ac), mono (iu au), mono (id ad)⟩

/-- Keyed tuple literals whose elements satisfy `P`. -/
def TQ (P : Term → Prop) (t : Term) : Prop :=
  KeyOk t ∧ ∀ (k : Int) (tag : String) (l : List Term), t = .tuple #[.integer k, .atom tag, Term.list l] → ∀ e ∈ l, P e

/-- Keyed map literals with atom keys in order whose field types satisfy `P`. -/
def MQ (P : Term → Prop) (t : Term) : Prop :=
  KeyOk t ∧ ∀ (k : Int) (tag : Term) (l : List (Term × Term)), t = .tuple #[.integer k, tag, fieldsTerm l] →
    l.Pairwise (fun a b => Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt) ∧
    (∀ e ∈ l, (∃ s : String, e.1 = .atom s) ∧ ∀ u o, e.2 = .tuple #[u, boolAtom o] → P u) ∧
    ∀ dl, tag = fieldsTerm dl → DomsV P dl

/-- List literals whose element and tail types satisfy `P`. -/
def LQ (P : Term → Prop) (t : Term) : Prop := ∀ (k : Int) (a b : Term), t = .tuple #[.integer k, a, b] → P a ∧ P b

/-- Function literals whose argument and return types satisfy `P`. -/
def FLQ (P : Term → Prop) (t : Term) : Prop :=
  ∀ (k : Term) (args : List Term) (ret : Term), t = .tuple #[k, Term.list args, ret] → (∀ a ∈ args, P a) ∧ P ret

/-- Function types whose arities are natural numbers, at least one in unions, with literals of types `P`. -/
def FunK (P : Term → Prop) (w : Term) : Prop :=
  ∃ (tag : Term) (R : List (Term × Term)), w = .tuple #[tag, .map R] ∧ (tag = .atom "union" → R ≠ []) ∧
    NatKeys R ∧ ∀ q v, mapLookup R q = some v → AllLits (FLQ P) v

/-- The literal invariants the optimized operations expect of the fields of a type whose literals hold types `P`:
keyed tuple and map literals, map literals with atom keys in order, and, for element types, function types of
natural arities, at least one in unions. -/
structure KeyedF (P : Term → Prop) (el : Bool) (X : List (Term × Term)) : Prop where
  funs : el = Bool.true → ∀ w, mapLookup X (.atom "fun") = some w → FunK P w
  tuples : ∀ w, mapLookup X (.atom "tuple") = some w → AllLits (TQ P) w
  maps : ∀ w, mapLookup X (.atom "map") = some w → AllLits (MQ P) w
  lists : ∀ w, mapLookup X (.atom "list") = some w → AllLits (LQ P) w

/-- Keyed element types at each nesting depth. -/
def Keyed : Nat → Term → Prop
  | 0, _ => True
  | d + 1, e => e = .atom "term" ∨ (∃ a b c, e = .tuple #[a, b, c]) ∨ ∃ X, e = .map X ∧ KeyedF (Keyed d) Bool.true X

section
variable {E P E' : Term → Prop}

theorem tfield_of (conv : ∀ e, E e → P e → E' e) {w : Term} (tf : TupleField E w)
    (keys : AllLits (fun t => KeyOk t ∧ ∀ (k : Int) (tag : String) (l : List Term),
      t = .tuple #[.integer k, .atom tag, Term.list l] → ∀ e ∈ l, P e) w) : TField E' w := by
  rcases tf with top | b
  · exact Or.inl top
  refine Or.inr ((bdd_allLits b keys).mono fun t ⟨⟨⟨k, tag, l, e, g, els⟩, nt⟩, key, pe⟩ => ?_)
  subst e
  exact ⟨⟨⟨k, tag, l, rfl, g, fun x mx => conv x (els x mx) (pe k tag l rfl x mx)⟩, nt⟩, key⟩

/-- Nested function types with natural arities, at least one in unions, and literals of types `P`, are function
types of element types. -/
theorem funA_of (conv : ∀ e, E e → P e → E' e) {w : Term} (ff : FField E w) (fk : FunK P w) : FunA E' w := by
  obtain ⟨pos, R, rfl, bR⟩ := ff
  obtain ⟨tag, R', e, ne, nk, lits⟩ := fk
  have e₀ := congrArg (fun a : Term => match a with | .tuple ⟨[x, _]⟩ => x | _ => .nil) e
  have e₁ := congrArg (fun a : Term => match a with | .tuple ⟨[_, y]⟩ => y | _ => .nil) e
  simp only [Term.map.injEq] at e₀ e₁
  subst e₀ e₁
  refine ⟨pos, R, rfl, fun hp => ne (by subst hp; rfl), fun q v hv => ?_, nk⟩
  refine (bdd_allLits (bR q v hv) (lits q v hv)).mono fun t ⟨⟨n, hq, k, args, ret, et, len, ha, hr⟩, fl⟩ => ?_
  obtain ⟨pa, pr⟩ := fl _ _ _ et
  exact ⟨n.toNat, by rw [hq]; congr; omega, k, args, ret, et, by omega, fun a ma => conv a (ha a ma) (pa a ma),
    conv ret hr pr⟩

theorem lf_of (conv : ∀ e, E e → P e → E' e) (hterm : E' (.atom "term")) {w : Term} (lf : LField E w)
    (keys : AllLits (fun t => ∀ (k : Int) (a b : Term), t = .tuple #[.integer k, a, b] → P a ∧ P b) w) :
    LF E' w := by
  rcases lf with ⟨k, rfl⟩ | b
  · exact Bdd.leaf_iff.mpr ⟨k, _, _, rfl, hterm, hterm⟩
  refine (bdd_allLits b keys).mono fun t ⟨⟨_, k, a, c, e, ha, hc⟩, pe⟩ => ?_
  subst e
  obtain ⟨pa, pc⟩ := pe k a c rfl
  exact ⟨k, a, c, rfl, conv a ha pa, conv c hc pc⟩

theorem mfield_of (conv : ∀ e, E e → P e → E' e) {w : Term} (mf : MapField E w) (keys : AllLits (MQ P) w) :
    MField E' w := by
  rcases mf with top | b
  · exact Or.inl top
  refine Or.inr ((bdd_allLits b keys).mono fun t ⟨⟨⟨k, tag, l, e, g, fv⟩, nt⟩, key, pe⟩ => ?_)
  subst e
  obtain ⟨sorted, each, doms⟩ := pe k tag l rfl
  refine ⟨⟨k, tag, l, rfl, ?_, fun x mx => ⟨(each x mx).1, ?_⟩, sorted⟩, nt, key⟩
  · rcases g with rfl | rfl | ⟨dl, rfl, hdl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨dk, dp⟩ := doms dl rfl
      exact Or.inr (Or.inr ⟨dl, rfl, fun e me => ⟨(dk e me).1, conv _ (hdl e me) (dk e me).2⟩, dp⟩)
  · obtain ⟨u, o, eu, hu⟩ := fv x mx
    exact ⟨u, o, eu, conv u hu ((each x mx).2 u o eu)⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The top type is a top-level type at every level, and the laws use the level of their depth. -/

section
variable {L : Level} {m : Nat}

theorem tc_term : TC L (.atom "term") := Or.inl rfl

end

theorem level_K_succ (t : Term) (n : Nat) : (level t (n + 1)).K = (level t n).K + 24 + (inst t).kx n := rfl

/-- The instance of the laws' node adds nothing to the call depth of each level. -/
theorem level_K (t : Term) : ∀ n, (level t n).K = 23 + 24 * n
  | 0 => rfl
  | n + 1 => by
    show (level t n).K + 24 = _
    rw [level_K t n]
    omega

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! What the specification of the optimized laws checks: keyed literals at every depth. -/

theorem sizeOf_children5 (h lit c u d : Term) :
    sizeOf lit < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) ∧
    sizeOf c < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) ∧ sizeOf u < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) ∧
      sizeOf d < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) := by
  simp only [Term.tuple.sizeOf_spec, Array.mk.sizeOf_spec, List.cons.sizeOf_spec,
    List.nil.sizeOf_spec]
  omega

theorem int_lt_true {a b : Int} (h : Erlang.erlang.«</2» (.integer a) (.integer b) = .ok Term.true) : a < b := by
  refine Classical.byContradiction fun hk => ?_
  have : Ord.compare a b ≠ .lt := fun e => hk (Int.compare_eq_lt.mp e)
  simp [Erlang.erlang.«</2», this, Term.true] at h

theorem int_ge_true {a b : Int} (h : Erlang.erlang.«>=/2» (.integer a) (.integer b) = .ok Term.true) : b ≤ a := by
  refine Classical.byContradiction fun hk => ?_
  have : Ord.compare a b = .lt := Int.compare_eq_lt.mpr (by omega)
  simp [Erlang.erlang.«>=/2», this, Term.true] at h

/-- Element checks of `keyed?/2` at a depth that ensure `P`. -/
def KeyedOk (P : Term → Prop) (depth : Term) : Prop := ∀ e, «keyed?/2» e depth = .ok Term.true → P e

section
variable {P : Term → Prop} {depth : Term}

theorem keyed_elements_spec (hP : KeyedOk P depth) :
    ∀ l : List Term, «keyed_elements?/2» (Term.list l) depth = .ok Term.true → ∀ e ∈ l, P e
  | [], _ => by simp
  | x :: xs, h => by
    rw [«keyed_elements?/2».eq_def] at h
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    intro e me
    rcases List.mem_cons.mp me with rfl | me
    · exact hP _ h.1
    · exact keyed_elements_spec hP xs h.2 e me

end

section
variable {P : Term → Prop} {depth : Term}

theorem keyed_tuple_spec (hP : KeyedOk P depth) :
    ∀ n t, sizeOf t ≤ n → «keyed_tuple_bdd?/2» t depth = .ok Term.true → TQ P t ∧ AllLits (TQ P) t := by
  intro n
  induction n with
  | zero => intro t size; cases t <;> simp at size <;> omega
  | succ n ih =>
    intro t size h
    rw [«keyed_tuple_bdd?/2».eq_def] at h
    split at h
    · rename_i h₀ lit c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨hl, hc⟩, hu⟩, hd⟩ := h
      obtain ⟨sl, sc, su, sd⟩ := sizeOf_children5 h₀ lit c u d
      have il := ih lit (by omega) hl
      refine ⟨⟨fun k tag l e => by simp at e, fun k tag l e => by simp at e⟩, ?_⟩
      exact ⟨il.1, (ih c (by omega) hc).2, (ih u (by omega) hu).2, (ih d (by omega) hd).2⟩
    · rename_i key elements
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨hk, he⟩ := h
      have tq : TQ P (.tuple ⟨[key, .atom "closed", elements]⟩) := by
        refine ⟨fun k tag l e => ?_, fun k tag l e => ?_⟩
        · obtain ⟨rfl, e₂, rfl⟩ := tuple3_eq e
          simp only [Term.atom.injEq] at e₂
          subst e₂
          exact ⟨fun _ => int_lt_true (by simpa using hk), fun h => by simp at h⟩
        · obtain ⟨rfl, -, rfl⟩ := tuple3_eq e
          exact keyed_elements_spec hP l he
      exact ⟨tq, tq⟩
    · rename_i key tag elements notClosed
      simp only [Term.true, Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at h
      obtain ⟨hk, he⟩ := h
      have tq : TQ P (.tuple ⟨[key, tag, elements]⟩) := by
        refine ⟨fun k tag' l e => ?_, fun k tag' l e => ?_⟩
        · obtain ⟨rfl, rfl, rfl⟩ := tuple3_eq e
          refine ⟨fun c => by subst c; exact absurd rfl notClosed, fun _ ne => ?_⟩
          rcases hk with hk | ⟨-, hk⟩
          · cases l with
            | nil => exact absurd rfl ne
            | cons _ _ => simp [Erlang.erlang.«==/2», Term.list] at hk
          · exact int_ge_true (by simpa using hk)
        · obtain ⟨rfl, -, rfl⟩ := tuple3_eq e
          exact keyed_elements_spec hP l he
      exact ⟨tq, tq⟩
    · rename_i other notNode notClosed notLeaf
      refine ⟨⟨fun k tag l e => absurd e (notLeaf _ _ _), fun k tag l e => absurd e (notLeaf _ _ _)⟩, ?_⟩
      unfold AllLits
      split
      · exact (notNode _ _ _ _ _ rfl).elim
      · exact (notLeaf _ _ _ rfl).elim
      · trivial

end

section
variable {P : Term → Prop} {depth : Term}

theorem keyed_values_spec (hP : KeyedOk P depth) :
    ∀ l : List (Term × Term), «keyed_values?/2» (fieldsTerm l) depth = .ok Term.true →
      ∀ e ∈ l, ∀ u o, e.2 = .tuple #[u, boolAtom o] → P u
  | [], _ => by simp
  | (k, v) :: rest, h => by
    rw [«keyed_values?/2».eq_def] at h
    simp only [fieldsTerm, List.map, Term.list] at h
    by_cases shape : ∃ a b, v = .tuple #[a, b]
    · obtain ⟨a, b, rfl⟩ := shape
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      intro e me u o hv
      rcases List.mem_cons.mp me with rfl | me'
      · simp only [Term.tuple.injEq] at hv
        have := congrArg (fun a : Array Term => a[0]?) hv
        simp at this
        subst this
        exact hP _ h.1
      · exact keyed_values_spec hP rest (by simpa [fieldsTerm, Term.list] using h.2) e me' u o hv
    · exfalso
      split at h
      · rename_i heq
        simp only [Term.cons.injEq, Term.tuple.injEq] at heq
        have := congrArg (fun a : Array Term => a[1]?) heq.1
        simp at this
        exact shape ⟨_, _, this⟩
      · rename_i heq; simp at heq
      · simp at h

theorem domain_kind_spec {k : Term} (h : «domain_kind?/1» k = .ok Term.true) : ∃ s, k = .atom s ∧ s ∈ domainKinds := by
  have mem : ∀ L : List String, isMember k (L.map Term.atom) = .atom "true" → ∃ s, k = .atom s ∧ s ∈ L := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      intro hm
      simp only [List.map, isMember_cons] at hm
      split at hm
      · rename_i e
        exact ⟨x, (compare_eq_atom _ _).mp (compare_eq_of_compareExact_eq _ _ e), List.mem_cons_self⟩
      · obtain ⟨s, rfl, ms⟩ := ih hm
        exact ⟨s, rfl, List.mem_cons_of_mem _ ms⟩
  apply mem domainKinds
  unfold «domain_kind?/1» at h
  simp only [domainKinds, List.map]
  refine Classical.byContradiction fun hm => ?_
  simp [Term.true, -isMember_cons] at h

theorem domain_kinds_spec : ∀ dl : List (Term × Term), «domain_kinds?/1» (fieldsTerm dl) = .ok Term.true →
    (∀ e ∈ dl, ∃ s, e.1 = .atom s ∧ s ∈ domainKinds) ∧ dl.Pairwise (fun a b => Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt)
  | [], _ => ⟨by simp, by simp⟩
  | [(k, v)], h => by
    rw [«domain_kinds?/1».eq_def] at h
    simp only [fieldsTerm, List.map, Term.list] at h
    exact ⟨by simpa using domain_kind_spec h, by simp⟩
  | (k, v) :: (k', v') :: rest, h => by
    rw [«domain_kinds?/1».eq_def] at h
    simp only [fieldsTerm, List.map, Term.list] at h
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨ha, hlt⟩, hr⟩ := h
    obtain ⟨keys, pw⟩ := domain_kinds_spec ((k', v') :: rest) (by simpa [fieldsTerm, Term.list] using hr)
    have lt := lt_true (by simpa [Term.true] using hlt)
    refine ⟨fun e me => ?_, List.pairwise_cons.mpr ⟨fun e me => ?_, pw⟩⟩
    · rcases List.mem_cons.mp me with rfl | me
      · exact domain_kind_spec (by simpa [Term.true] using ha)
      · exact keys e me
    · rcases List.mem_cons.mp me with rfl | me
      · exact lt
      · exact cmp_lt_trans lt ((List.pairwise_cons.mp pw).1 e me)

theorem keyed_domains_spec (hP : KeyedOk P depth) : ∀ n T, sizeOf T ≤ n →
    «keyed_domains?/2» T depth = .ok Term.true → ∃ dl : List (Term × Term), T = fieldsTerm dl ∧ ∀ e ∈ dl, P e.2 := by
  intro n
  induction n with
  | zero => intro T size; cases T <;> simp at size <;> omega
  | succ n ih =>
    intro T size h
    rw [«keyed_domains?/2».eq_def] at h
    split at h
    · rename_i kind type rest
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨dl, rfl, hdl⟩ := ih rest (by simp at size; omega) h.2
      refine ⟨(kind, type) :: dl, rfl, fun e me => ?_⟩
      rcases List.mem_cons.mp me with rfl | me
      · exact hP _ h.1
      · exact hdl e me
    · exact ⟨[], rfl, by simp⟩
    · simp [Term.true] at h

/-- Map leaves other than closed ones, read from the spec. -/
theorem mq_leaf (hP : KeyedOk P depth) {key tag fields : Term} (notClosed : tag ≠ .atom "closed")
    (hk : ∀ (k : Int) (l : List Term), key = .integer k → fields = Term.list l → l ≠ [] → 0 ≤ k)
    (hs : «sorted_keys?/1» fields = .ok Term.true) (hv : «keyed_values?/2» fields depth = .ok Term.true)
    (hd : ∀ dl, tag = fieldsTerm dl → DomsV P dl) : MQ P (.tuple ⟨[key, tag, fields]⟩) := by
  refine ⟨fun k tag' l e => ?_, fun k tag' l e => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := tuple3_eq e
    exact ⟨fun c => by subst c; exact absurd rfl notClosed, fun _ ne => hk k l rfl rfl ne⟩
  · obtain ⟨rfl, rfl, rfl⟩ := tuple3_eq e
    obtain ⟨keys, pw⟩ := sorted_keys_spec l hs
    exact ⟨pw, fun e me => ⟨keys e me, keyed_values_spec hP l hv e me⟩, hd⟩

theorem keyed_map_spec (hP : KeyedOk P depth) :
    ∀ n t, sizeOf t ≤ n → «keyed_map_bdd?/2» t depth = .ok Term.true → MQ P t ∧ AllLits (MQ P) t := by
  intro n
  induction n with
  | zero => intro t size; cases t <;> simp at size <;> omega
  | succ n ih =>
    intro t size h
    rw [«keyed_map_bdd?/2».eq_def] at h
    split at h
    · rename_i h₀ lit c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨hl, hc⟩, hu⟩, hd⟩ := h
      obtain ⟨sl, sc, su, sd⟩ := sizeOf_children5 h₀ lit c u d
      have il := ih lit (by omega) hl
      refine ⟨⟨fun k tag l e => by simp at e, fun k tag l e => by simp at e⟩, ?_⟩
      exact ⟨il.1, (ih c (by omega) hc).2, (ih u (by omega) hu).2, (ih d (by omega) hd).2⟩
    · rename_i key fields
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨hk, hs⟩, hv⟩ := h
      have mq : MQ P (.tuple ⟨[key, .atom "closed", fields]⟩) := by
        refine ⟨fun k tag l e => ?_, fun k tag l e => ?_⟩
        · obtain ⟨rfl, e₂, rfl⟩ := tuple3_eq e
          simp only [Term.atom.injEq] at e₂
          subst e₂
          exact ⟨fun _ => int_lt_true (by simpa using hk), fun h => by simp at h⟩
        · obtain ⟨rfl, rfl, rfl⟩ := tuple3_eq e
          obtain ⟨keys, pw⟩ := sorted_keys_spec l hs
          exact ⟨pw, fun e me => ⟨keys e me, keyed_values_spec hP l hv e me⟩,
            fun dl e => absurd e.symm (fieldsTerm_ne_atom dl "closed")⟩
      exact ⟨mq, mq⟩
    · rename_i T notNode notClosed
      simp only at h
      split at h
      · rename_i key tag fields
        have nc : tag ≠ .atom "closed" := fun e => notClosed key fields (by rw [e])
        -- the leaf keys the tag clause reads
        have tagClause : ∀ {key fields : Term}, ((Erlang.erlang.«==/2» fields Term.nil = .ok (.atom "true") ∨
            Erlang.erlang.«==/2» fields Term.nil = .ok (.atom "false") ∧
              Erlang.erlang.«>=/2» key (Term.integer 0) = .ok (.atom "true")) ∧
            «sorted_keys?/1» fields = .ok (.atom "true")) ∧ «keyed_values?/2» fields depth = .ok (.atom "true") →
            (∀ dl, tag = fieldsTerm dl → DomsV P dl) → MQ P (.tuple ⟨[key, tag, fields]⟩) := by
          intro key fields h hd
          obtain ⟨⟨hk, hs⟩, hv⟩ := h
          refine mq_leaf hP nc (fun k l ek el ne => ?_) hs hv hd
          subst ek el
          rcases hk with hk | ⟨-, hk⟩
          · cases l with
            | nil => exact absurd rfl ne
            | cons _ _ => simp [Erlang.erlang.«==/2», Term.list] at hk
          · exact int_ge_true (by simpa using hk)
        have mq : MQ P (.tuple ⟨[key, tag, fields]⟩) := by
          cases tag with
          | nil =>
            simp [Erlang.erlang.«is_list/1», Term.true,
              Lynx.Except.andAlso_eq_true] at h
            obtain ⟨⟨⟨⟨hk, -⟩, -⟩, hs⟩, hv⟩ := h
            refine mq_leaf hP nc (fun k l ek _ _ => by subst ek; exact int_ge_true (by simpa using hk)) hs hv
              fun dl e => ?_
            have : dl = [] := fieldsTerm_eq_nil.mp e.symm
            subst this
            exact ⟨by simp, by simp⟩
          | cons a b =>
            simp [Erlang.erlang.«is_list/1», Term.true,
              Lynx.Except.andAlso_eq_true] at h
            obtain ⟨⟨⟨⟨hk, hkinds⟩, hdoms⟩, hs⟩, hv⟩ := h
            obtain ⟨dl, edl, hdl⟩ := keyed_domains_spec hP _ _ (Nat.le_refl _) hdoms
            refine mq_leaf hP nc (fun k l ek _ _ => by subst ek; exact int_ge_true (by simpa using hk)) hs hv
              fun dl' e => ?_
            rw [edl] at e hkinds
            obtain rfl := fieldsTerm_inj e
            obtain ⟨dk, dp⟩ := domain_kinds_spec dl hkinds
            exact ⟨fun e me => ⟨dk e me, hdl e me⟩, dp⟩
          | _ =>
            simp [Erlang.erlang.«is_list/1», Term.false] at h
            exact tagClause h fun dl e => absurd e (by cases dl <;> simp [fieldsTerm, Term.list])
        exact ⟨mq, mq⟩
      · rename_i notLeaf
        refine ⟨⟨fun k tag l e => absurd e (notLeaf _ _ _), fun k tag l e => absurd e (notLeaf _ _ _)⟩, ?_⟩
        unfold AllLits
        split
        · exact (notNode _ _ _ _ _ rfl).elim
        · exact (notLeaf _ _ _ rfl).elim
        · trivial

theorem keyed_list_spec (hP : KeyedOk P depth) :
    ∀ n t, sizeOf t ≤ n → «keyed_list_bdd?/2» t depth = .ok Term.true → LQ P t ∧ AllLits (LQ P) t := by
  intro n
  induction n with
  | zero => intro t size; cases t <;> simp at size <;> omega
  | succ n ih =>
    intro t size h
    rw [«keyed_list_bdd?/2».eq_def] at h
    split at h
    · rename_i h₀ lit c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨hl, hc⟩, hu⟩, hd⟩ := h
      obtain ⟨sl, sc, su, sd⟩ := sizeOf_children5 h₀ lit c u d
      have il := ih lit (by omega) hl
      refine ⟨fun k a b e => by simp at e, ?_⟩
      exact ⟨il.1, (ih c (by omega) hc).2, (ih u (by omega) hu).2, (ih d (by omega) hd).2⟩
    · rename_i key list last
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      have lq : LQ P (.tuple ⟨[key, list, last]⟩) := fun k a b e => by
        obtain ⟨-, rfl, rfl⟩ := tuple3_eq e
        exact ⟨hP _ h.1, hP _ h.2⟩
      exact ⟨lq, lq⟩
    · rename_i other notNode notLeaf
      refine ⟨fun k a b e => absurd e (notLeaf _ _ _), ?_⟩
      unfold AllLits
      split
      · exact (notNode _ _ _ _ _ rfl).elim
      · exact (notLeaf _ _ _ rfl).elim
      · trivial

end

section
variable {P : Term → Prop} {depth : Term}

theorem keyed_fun_spec (hP : KeyedOk P depth) :
    ∀ n t, sizeOf t ≤ n → «keyed_fun_bdd?/2» t depth = .ok Term.true → FLQ P t ∧ AllLits (FLQ P) t := by
  intro n
  induction n with
  | zero => intro t size; cases t <;> simp at size <;> omega
  | succ n ih =>
    intro t size h
    rw [«keyed_fun_bdd?/2».eq_def] at h
    split at h
    · rename_i h₀ lit c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨hl, hc⟩, hu⟩, hd⟩ := h
      obtain ⟨sl, sc, su, sd⟩ := sizeOf_children5 h₀ lit c u d
      have il := ih lit (by omega) hl
      refine ⟨fun k a b e => by simp at e, ?_⟩
      exact ⟨il.1, (ih c (by omega) hc).2, (ih u (by omega) hu).2, (ih d (by omega) hd).2⟩
    · rename_i key args ret
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      have fq : FLQ P (.tuple ⟨[key, args, ret]⟩) := fun k as r e => by
        obtain ⟨-, rfl, rfl⟩ := tuple3_eq e
        exact ⟨keyed_elements_spec hP as h.1, hP _ h.2⟩
      exact ⟨fq, fq⟩
    · rename_i other notNode notLeaf
      refine ⟨fun k a b e => absurd e (notLeaf _ _ _), ?_⟩
      unfold AllLits
      split
      · exact (notNode _ _ _ _ _ rfl).elim
      · exact (notLeaf _ _ _ rfl).elim
      · trivial

theorem keyed_arities_spec (hP : KeyedOk P depth) : ∀ es : List (Term × Term),
    «keyed_arities?/2» (Term.list (es.map fun e => .tuple #[e.1, e.2])) depth = .ok Term.true →
      ∀ e ∈ es, (∃ n : Nat, e.1 = .integer n) ∧ AllLits (FLQ P) e.2
  | [], _ => by simp
  | (k, v) :: rest, h => by
    rw [«keyed_arities?/2».eq_def] at h
    simp only [List.map_cons, Term.list, Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨hi, hge⟩, hb⟩, hr⟩ := h
    have nat : ∃ n : Nat, k = .integer n := by
      cases k <;> simp [Erlang.erlang.«is_integer/1», Term.true] at hi
      rename_i z
      simp [Erlang.erlang.«>=/2», Int.isGE_compare, Term.true] at hge
      exact ⟨z.toNat, by simp only [Term.integer.injEq]; omega⟩
    intro e me
    rcases List.mem_cons.mp me with rfl | me
    · exact ⟨nat, (keyed_fun_spec hP _ _ (Nat.le_refl _) hb).2⟩
    · exact keyed_arities_spec hP rest hr e me

/-- What `keyed_fields?/3` checks of a field. -/
def FQ (P : Term → Prop) (el : Bool) (e : Term × Term) : Prop :=
  (e.1 = .atom "fun" → el = Bool.true → FunK P e.2) ∧ (e.1 = .atom "tuple" → AllLits (TQ P) e.2) ∧
    (e.1 = .atom "map" → AllLits (MQ P) e.2) ∧ (e.1 = .atom "list" → AllLits (LQ P) e.2)

/-- One field of `keyed_fields?/3`. -/
theorem keyed_fields_step (hP : KeyedOk P depth) (el : Bool) (k v rest : Term)
    (h : «keyed_fields?/3» (.cons (.tuple #[k, v]) rest) depth (boolAtom el) = .ok Term.true) :
    FQ P el (k, v) ∧ «keyed_fields?/3» rest depth (boolAtom el) = .ok Term.true := by
  rw [«keyed_fields?/3».eq_def] at h
  simp only [boolAtom] at h
  have elT : ∀ {el : Bool}, Term.atom (if el = Bool.true then "true" else "false") = .atom "true" → el = Bool.true := by
    intro el e; cases el <;> simp_all
  split at h
  · rename_i tag R fields heq₁ heq₂
    have e₀ := elT heq₂
    subst e₀
    simp only [Term.cons.injEq, Term.tuple.injEq] at heq₁
    obtain ⟨e₁, rfl⟩ := heq₁
    have hk := congrArg (fun a : Array Term => a[0]?) e₁
    have hv := congrArg (fun a : Array Term => a[1]?) e₁
    simp at hk hv
    subst hk hv
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨htag, har⟩, hr⟩ := h
    simp only [Erlang.maps.«to_list/1», Lynx.Except.ok_bind] at har
    have each := keyed_arities_spec hP (mapEntries R) har
    refine ⟨⟨fun _ _ => ⟨tag, R, rfl, fun ht => ?_, fun q hq => ?_, fun q v hv => ?_⟩, fun e => by simp at e,
      fun e => by simp at e, fun e => by simp at e⟩, by simpa [boolAtom] using hr⟩
    · subst ht
      rintro rfl
      simp [Erlang.erlang.«==/2», Lynx.Except.orElse, Erlang.erlang.«map_size/1», Erlang.erlang.«>/2»] at htag
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
      obtain ⟨e, me, qe, -⟩ := lookup_entry hv
      obtain ⟨n, hn⟩ := (each e me).1
      rw [hn, compareExact_eq_integer] at qe
      exact ⟨n, qe⟩
    · obtain ⟨e, me, -, rfl⟩ := lookup_entry hv
      exact (each e me).2
  · simp at h
  · rename_i heq
    simp only [Term.cons.injEq, Term.tuple.injEq] at heq
    obtain ⟨e₁, rfl⟩ := heq
    have hk := congrArg (fun a : Array Term => a[0]?) e₁
    have hv := congrArg (fun a : Array Term => a[1]?) e₁
    simp at hk hv
    subst hk hv
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    exact ⟨⟨fun e => by simp at e, fun _ => (keyed_tuple_spec hP _ _ (Nat.le_refl _) h.1).2, fun e => by simp at e,
      fun e => by simp at e⟩, by simpa [boolAtom] using h.2⟩
  · rename_i heq
    simp only [Term.cons.injEq, Term.tuple.injEq] at heq
    obtain ⟨e₁, rfl⟩ := heq
    have hk := congrArg (fun a : Array Term => a[0]?) e₁
    have hv := congrArg (fun a : Array Term => a[1]?) e₁
    simp at hk hv
    subst hk hv
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    exact ⟨⟨fun e => by simp at e, fun e => by simp at e, fun _ => (keyed_map_spec hP _ _ (Nat.le_refl _) h.1).2,
      fun e => by simp at e⟩, by simpa [boolAtom] using h.2⟩
  · rename_i heq
    simp only [Term.cons.injEq, Term.tuple.injEq] at heq
    obtain ⟨e₁, rfl⟩ := heq
    have hk := congrArg (fun a : Array Term => a[0]?) e₁
    have hv := congrArg (fun a : Array Term => a[1]?) e₁
    simp at hk hv
    subst hk hv
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    exact ⟨⟨fun e => by simp at e, fun e => by simp at e, fun e => by simp at e,
      fun _ => (keyed_list_spec hP _ _ (Nat.le_refl _) h.1).2⟩, by simpa [boolAtom] using h.2⟩
  · rename_i field fields notT notM notL heq notF₁ notF
    simp only [Term.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨⟨fun e et => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩, by simpa [boolAtom] using h⟩
    · simp only at e; subst e; subst et
      exact (notF v (by simp) rfl).elim
    · simp only at e; subst e; exact (notT v rfl).elim
    · simp only at e; subst e; exact (notM v rfl).elim
    · simp only at e; subst e; exact (notL v rfl).elim
  · rename_i heq; simp at heq
  · simp at h

end

section
variable {P : Term → Prop} {depth : Term}

theorem keyed_fields_spec (hP : KeyedOk P depth) (el : Bool) :
    ∀ es : List (Term × Term), «keyed_fields?/3» (Term.list (es.map fun e => .tuple #[e.1, e.2])) depth (boolAtom el) =
      .ok Term.true → ∀ e ∈ es, FQ P el e
  | [], _ => by simp
  | (k, v) :: rest, h => by
    obtain ⟨fq, hr⟩ := keyed_fields_step hP el k v _ (by simpa [Term.list] using h)
    intro e me
    rcases List.mem_cons.mp me with rfl | me
    · exact fq
    · exact keyed_fields_spec hP el rest hr e me

/-- The fields of a map that `keyed_fields?/3` accepts. -/
theorem keyedF_of (hP : KeyedOk P depth) (el : Bool) (X : List (Term × Term))
    (h : (do
      let l ← Erlang.maps.«to_list/1» (.map X)
      «keyed_fields?/3» l depth (boolAtom el)) = .ok Term.true) : KeyedF P el X := by
  simp only [Erlang.maps.«to_list/1», Lynx.Except.ok_bind] at h
  have each := keyed_fields_spec hP el (mapEntries X) h
  have entry (q w : Term) (lookup : mapLookup X q = some w) :
      ∃ p ∈ mapEntries X, compareExact (fuel q p.1) q p.1 = .eq ∧ p.2 = w :=
    lookup_found _ q w (by rw [mapLookup_mapEntries]; exact lookup)
  refine ⟨fun et w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨p, mp, qp, rfl⟩ := entry _ w hw
    exact (each p mp).1 ((compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm qp)) et
  · obtain ⟨p, mp, qp, rfl⟩ := entry _ w hw
    exact (each p mp).2.1 ((compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm qp))
  · obtain ⟨p, mp, qp, rfl⟩ := entry _ w hw
    exact (each p mp).2.2.1 ((compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm qp))
  · obtain ⟨p, mp, qp, rfl⟩ := entry _ w hw
    exact (each p mp).2.2.2 ((compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm qp))

end

/-- What `keyed?/2` checks at each depth. -/
theorem keyed_spec : ∀ d : Nat, KeyedOk (Keyed d) (.integer d)
  | 0, _, _ => trivial
  | d + 1, e, h => by
    rw [«keyed?/2».eq_def] at h
    split at h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
    · rename_i _ _ heq; simp at heq; omega
    · rename_i e₀ _ _ _ _ _
      cases e₀ with
      | map X =>
        have sub : Erlang.erlang.«-/2» (.integer ((d + 1 : Nat) : Int)) (.integer 1) = .ok (.integer (d : Int)) := by
          rw [Erlang.erlang.«-/2_integers»]; congr 2; omega
        refine Or.inr (Or.inr ⟨X, rfl, keyedF_of (keyed_spec d) Bool.true X ?_⟩)
        simpa [sub, boolAtom] using h
      | _ => simp [Erlang.maps.«to_list/1»] at h

/-- The depths of the laws are natural numbers. -/
theorem depth_nat {depth : Term} (h : «depth?/1» depth = .ok Term.true) : ∃ n : Nat, depth = .integer n := by
  cases depth <;> simp [«depth?/1», Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.true, Erlang.erlang.«>=/2»,
    Int.isGE_compare] at h
  rename_i z
  exact ⟨z.toNat, by simp only [Term.integer.injEq]; omega⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Merging maps field by field, whatever their keys. -/

/-- The bindings of a map other than its dynamic part, as `maps:remove/2` and `maps:take/2` leave them. -/
def rmDyn (X : List (Term × Term)) : List (Term × Term) :=
  X.filter fun entry => !decide (compareExact (fuel (.atom "dynamic") entry.1) (.atom "dynamic") entry.1 = .eq)

/-- Removing the dynamic part keeps a map canonical. -/
theorem canon_rmDyn {X : List (Term × Term)} (c : Canonical (.map X)) : Canonical (.map (rmDyn X)) := by
  cases c with
  | map _ sorted keys values =>
    exact .map _ (sorted.filter _) (fun k v m => keys k v ((List.mem_filter.mp m).1))
      (fun k v m => values k v ((List.mem_filter.mp m).1))

theorem lookup_rmDyn (X : List (Term × Term)) (q : Term) :
    mapLookup (rmDyn X) q = if compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq then none else mapLookup X q := by
  simp only [rmDyn, mapLookup_remove]

theorem lookup_rmDyn_name (X : List (Term × Term)) {name : String} (h : name ≠ "dynamic") :
    mapLookup (rmDyn X) (.atom name) = mapLookup X (.atom name) := by
  simp [lookup_rmDyn, h]

theorem rmDyn_static {X : List (Term × Term)} (h : mapLookup X (.atom "dynamic") = none) : rmDyn X = X := by
  refine List.filter_eq_self.mpr fun e me => ?_
  by_cases c : compareExact (fuel (.atom "dynamic") e.1) (.atom "dynamic") e.1 = .eq <;> simp [c]
  have : (mapLookup X (.atom "dynamic")).isSome := (mapLookup_isSome X _).mpr ⟨e, me, c⟩
  rw [h] at this; cases this

theorem names_ne_dyn {name : String} (h : name ∈ names) : name ≠ "dynamic" := by
  simp [names] at h; rintro rfl; simp at h

/-- Merging maps with atom keys looks up the combined values of shared keys and the others' values. -/
theorem merge_gen (d : Dispatcher) (module name : String) (caps : Array Term)
    (f : Term → Term → Term → Except Exception Term)
    (call : ∀ q v₁ v₂, d.pure (.function false module name 3 caps) #[q, v₁, v₂] = f q v₁ v₂)
    (L R : List (Term × Term)) (keysR : ∀ q, (mapLookup R q).isSome → ∃ n, q = .atom n)
    (calls : ∀ q x y, mapLookup L q = some x → mapLookup R q = some y → ∃ u, f q x y = .ok u) :
    ∃ U, Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map L) (.map R) (.function false module name 3 caps) =
        .ok (.map U) ∧
      ∀ q, (mapLookup R q = none → mapLookup U q = mapLookup L q) ∧
        (∀ y, mapLookup R q = some y → mapLookup L q = none → mapLookup U q = some y) ∧
        (∀ x y u, mapLookup L q = some x → mapLookup R q = some y → f q x y = .ok u → mapLookup U q = some u) := by
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match f k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  have value : ∀ q x y u, f q x y = .ok u → g q x y = u := by
    intro q x y u run; simp [g, run]
  unfold Elixir.Module.Types.Descr.«symmetrical_merge/3»
  obtain ⟨out, run, look⟩ := Erlang.maps.merge_with_lookup d false module name caps L R g (by
    intro e me x hx
    have hy := mapLookup_of_mem_mapEntries me
    obtain ⟨u, ru⟩ := calls e.1 x e.2 hx hy
    rw [call, ru, value _ _ _ _ ru])
  refine ⟨out, by simpa using run, fun q => ⟨fun hR => ?_, fun y hR hL => ?_, fun x y u hL hR ru => ?_⟩⟩
  · rw [look q]
    cases hit : (mapEntries R).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
    | none => rfl
    | some e => rw [(find_entry hit).2] at hR; cases hR
  · rw [look q]
    cases hit : (mapEntries R).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
    | none => rw [find_none hit] at hR; cases hR
    | some e =>
      obtain ⟨qe, h⟩ := find_entry hit
      rw [h] at hR; cases hR
      simp [← mapLookup_congr qe, hL]
  · rw [look q]
    cases hit : (mapEntries R).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
    | none => rw [find_none hit] at hR; cases hR
    | some e =>
      obtain ⟨qe, h⟩ := find_entry hit
      rw [h] at hR; cases hR
      obtain ⟨n, hn⟩ := keysR e.1 (by rw [← mapLookup_congr qe, h]; rfl)
      rw [hn] at qe
      obtain rfl := (compareExact_eq_atom q n).mp qe
      simp [hn, hL, value _ _ _ _ ru]

/-- Intersecting maps looks up the kept combined values of shared keys. -/
theorem intersect_gen (n : Nat) (module name : String) (caps : Array Term)
    (f : Term → Term → Term → Except Exception Term)
    (call : ∀ q v₁ v₂, (D (n + 1)).pure (.function false module name 3 caps) #[q, v₁, v₂] = f q v₁ v₂)
    (L R : List (Term × Term)) (keysL : ∀ q, (mapLookup L q).isSome → ∃ n, q = .atom n)
    (calls : ∀ q x y, mapLookup L q = some x → mapLookup R q = some y → ∃ u, f q x y = .ok u) :
    ∃ I, Elixir.Module.Types.Descr.«symmetrical_intersection/3» (D (n + 1)) (.map L) (.map R) (.function false module name 3 caps) =
        .ok (.map I) ∧
      ∀ q, (mapLookup L q = none → mapLookup I q = none) ∧ (mapLookup R q = none → mapLookup I q = none) ∧
        (∀ x y u, mapLookup L q = some x → mapLookup R q = some y → f q x y = .ok u →
          mapLookup I q = if kept (q, u) then some u else none) := by
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match f k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  have value : ∀ q x y u, f q x y = .ok u → g q x y = u := by
    intro q x y u run; simp [g, run]
  obtain ⟨I, runI, lookI⟩ := Erlang.maps.intersect_with_lookup (D (n + 1)) false module name caps L R g (by
    intro e member y hy
    obtain ⟨w, run⟩ := calls e.1 e.2 y (mapLookup_of_mem_mapEntries member) hy
    rw [call, run, value _ _ _ _ run])
  have lookI' : ∀ q, mapLookup I q =
      match mapLookup L q, mapLookup R q with
      | some x, some y => some (g q x y)
      | _, _ => none := by
    intro q
    rw [lookI]
    cases hit : (mapEntries L).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
    | none => rw [find_none hit]
    | some e =>
      obtain ⟨qe, h⟩ := find_entry hit
      obtain ⟨n, hn⟩ := keysL e.1 (by rw [← mapLookup_congr qe, h]; rfl)
      rw [hn] at qe
      obtain rfl := (compareExact_eq_atom q n).mp qe
      rw [h, ← hn]
      dsimp only
      cases mapLookup R e.1 <;> rfl
  obtain ⟨out, runO, lookO⟩ := Erlang.maps.filter_lookup (D (n + 1)) false "Elixir.Module.Types.Descr"
    "-symmetrical_intersection/3-fun-0-" #[] I kept (by
      intro e _
      rw [Erlang.program.«Elixir.Module.Types.Descr:-symmetrical_intersection/3-fun-0-/2».pure, keep_field])
  refine ⟨out, ?_, fun q => ?_⟩
  · unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    simp [runI, runO]
  have look : mapLookup out q =
      match mapLookup L q, mapLookup R q with
      | some x, some y => if kept (q, g q x y) then some (g q x y) else none
      | _, _ => none := by
    rw [lookO]
    cases hit : (mapEntries I).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
    | none =>
      have := find_none hit
      rw [lookI'] at this
      revert this
      cases mapLookup L q <;> cases mapLookup R q <;> simp
    | some e =>
      obtain ⟨qe, h⟩ := find_entry hit
      rw [lookI'] at h
      revert h
      cases mapLookup L q <;> cases mapLookup R q <;> simp
      intro h
      simp only [kept]
      rw [h]
      rfl
  refine ⟨fun hL => by rw [look, hL], fun hR => by rw [look, hR]; cases mapLookup L q <;> rfl,
    fun x y w hL hR run => by rw [look, hL, hR]; simp only [value _ _ _ _ run]⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Gradual top-level types: a static part and a dynamic part that includes it. -/

section
variable {L : Level}

abbrev DC (L : Level) := DescrC (FunA L.E) (TField L.E) (LF L.E) (MField L.E)
abbrev FC (L : Level) := FieldC (FunA L.E) (TField L.E) (LF L.E) (MField L.E)

theorem denD_rmDyn (X : List (Term × Term)) (v : TP L) : denD (.map (rmDyn X)) v ↔ denD (.map X) v := by
  simp only [denD_map, lookup_rmDyn_name X (names_ne_dyn v.2.1)]

/-- Field operations a union merges fields with: they unite the points of their fields. -/
structure UnionOp (L : Level) (d : Dispatcher) (module name : String) (caps : Array Term)
    (f : Term → Term → Term → Except Exception Term) : Prop where
  call : ∀ q v₁ v₂, d.pure (.function false module name 3 caps) #[q, v₁, v₂] = f q v₁ v₂
  spec : ∀ name x y, FC L name x → FC L name y → ∃ u, f (.atom name) x y = .ok u ∧ FC L name u ∧
    ∀ p, PtOkD L.E L.den L.tl (FVal L.E L.den) name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p)

theorem DC.atoms {X : List (Term × Term)} (sX : DC L X) : ∀ q, (mapLookup X q).isSome → ∃ n, q = .atom n :=
  fun q h => let ⟨n, _, e⟩ := sX.keys q h; ⟨n, e⟩

/-- Maps whose bindings other than the dynamic one are fields have atom keys. -/
theorem rmDyn_atoms {X : List (Term × Term)} (sX : DC L (rmDyn X)) : ∀ q, (mapLookup X q).isSome → ∃ n, q = .atom n := by
  intro q h
  by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
  · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
  · exact sX.atoms q (by rw [lookup_rmDyn, ite_eq_right e]; exact h)

/-- Merging static types unites them. -/
theorem merge_descr {d : Dispatcher} {module name : String} {caps : Array Term}
    {f : Term → Term → Term → Except Exception Term} (op : UnionOp L d module name caps f)
    {A B : List (Term × Term)} (sA : DC L A) (sB : DC L B) :
    ∃ U, Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map A) (.map B) (.function false module name 3 caps) =
        .ok (.map U) ∧ DC L U ∧ ∀ v : TP L, denD (.map U) v ↔ denD (.map A) v ∨ denD (.map B) v := by
  obtain ⟨U, run, look⟩ := merge_gen d module name caps f op.call A B sB.atoms (fun q x y hx hy => by
    obtain ⟨n, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, ru, -⟩ := op.spec n x y (sA.fields n x hx) (sB.fields n y hy)
    exact ⟨u, ru⟩)
  have keysU : ∀ q, (mapLookup U q).isSome → (mapLookup A q).isSome ∨ (mapLookup B q).isSome := by
    intro q h
    cases hB : mapLookup B q with
    | none => rw [(look q).1 hB] at h; exact Or.inl h
    | some y => exact Or.inr (by simp)
  obtain ⟨cU, sem, -⟩ := union_gen (slh := False) sA sB f
    (fun n => ⟨(look _).1, (look _).2.1, (look _).2.2⟩) keysU
    (fun n x y fx fy => let ⟨u, ru, fu, su⟩ := op.spec n x y fx fy; ⟨u, ru, fu, su, False.elim⟩)
  exact ⟨U, run, cU, fun v => by simp only [denD_map, sem _ _ v.2.2, Bool.or_eq_true]⟩

/-- Unions of dynamic parts: top-level types merged field by field. -/
theorem dyn_union_tc {d : Dispatcher} {module name : String} {caps : Array Term}
    {f : Term → Term → Term → Except Exception Term} (op : UnionOp L d module name caps f)
    {a b : Term} (ha : TC L a) (hb : TC L b) :
    ∃ c, TC L c ∧ Elixir.Module.Types.Descr.«dynamic_union/3» d a b (.function false module name 3 caps) = .ok c ∧
      ∀ v : TP L, denD c v ↔ denD a v ∨ denD b v := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact ⟨_, Or.inl rfl, by unfold Elixir.Module.Types.Descr.«dynamic_union/3»; rfl, fun v => by simp [denD_term]⟩
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact ⟨_, Or.inl rfl, by unfold Elixir.Module.Types.Descr.«dynamic_union/3»; rfl, fun v => by simp [denD_term]⟩
  obtain ⟨U, run, sU, sem⟩ := merge_descr op sA sB
  refine ⟨_, Or.inr ⟨U, rfl, sU⟩, ?_, sem⟩
  unfold Elixir.Module.Types.Descr.«dynamic_union/3»
  simpa [unfold_map] using run

/-- The upper bound of a type: its dynamic part, or the type itself when it is static. -/
def upper (a : Term) : Term :=
  match a with
  | .map X => (mapLookup X (.atom "dynamic")).getD a
  | _ => a

/-- Gradual top-level types: top-level types, or maps of fields with a dynamic part, a top-level type that holds
every point of the fields, as Descr maintains. -/
def GC (L : Level) (a : Term) : Prop :=
  TC L a ∨ ∃ X Dy, a = .map X ∧ mapLookup X (.atom "dynamic") = some Dy ∧ TC L Dy ∧ DC L (rmDyn X) ∧
    ∀ v : TP L, denD a v → denD Dy v

theorem upper_tc {a : Term} (ha : TC L a) : upper a = a := by
  rcases ha with rfl | ⟨X, rfl, sX⟩
  · rfl
  · simp [upper, sX.static]

theorem upper_dyn {X : List (Term × Term)} {Dy : Term} (h : mapLookup X (.atom "dynamic") = some Dy) :
    upper (.map X) = Dy := by
  simp [upper, h]

theorem GC.tc {a : Term} (ha : TC L a) : GC L a := Or.inl ha

theorem GC.up_tc {a : Term} (ha : GC L a) : TC L (upper a) := by
  rcases ha with ha | ⟨X, Dy, rfl, hD, tD, -, -⟩
  · rwa [upper_tc ha]
  · rwa [upper_dyn hD]

theorem GC.inv {a : Term} (ha : GC L a) (v : TP L) (h : denD a v) : denD (upper a) v := by
  rcases ha with ha | ⟨X, Dy, rfl, hD, -, -, inv⟩
  · rwa [upper_tc ha]
  · rw [upper_dyn hD]; exact inv v h

/-- A static operand meets a gradual one as its own dynamic part. -/
def alignT (X : List (Term × Term)) : List (Term × Term) :=
  match mapLookup X (.atom "dynamic") with
  | some _ => X
  | none => X ++ [(.atom "dynamic", .map X)]

theorem rmDyn_cons_dyn (X : List (Term × Term)) (w : Term) : rmDyn ((.atom "dynamic", w) :: X) = rmDyn X := by
  simp [rmDyn]

theorem rmDyn_append_dyn (X : List (Term × Term)) (w : Term) : rmDyn (X ++ [(.atom "dynamic", w)]) = rmDyn X := by
  simp [rmDyn]

/-- Aligned maps of gradual types: their dynamic part is the upper bound, and their fields those of the type. -/
theorem align_gc {X : List (Term × Term)} (hX : GC L (.map X)) :
    mapLookup (alignT X) (.atom "dynamic") = some (upper (.map X)) ∧ DC L (rmDyn (alignT X)) ∧
      ∀ v : TP L, denD (.map (alignT X)) v ↔ denD (.map X) v := by
  rcases hX with (h | ⟨X', e, sX⟩) | ⟨X', Dy, e, hD, -, sX, -⟩
  · cases h
  · simp only [Term.map.injEq] at e; subst e
    have st := sX.static
    refine ⟨by rw [alignT, st, upper_tc (Or.inr ⟨X, rfl, sX⟩)]; simp only; rw [mapLookup_append, st]; simp [mapLookup],
      ?_, fun v => ?_⟩
    · rw [alignT, st]; simp only; rw [rmDyn_append_dyn, rmDyn_static st]; exact sX
    · rw [alignT, st]; simp only
      rw [← denD_rmDyn, rmDyn_append_dyn, denD_rmDyn]
  · simp only [Term.map.injEq] at e; subst e
    refine ⟨by simp [alignT, hD, upper], by simpa [alignT, hD] using sX, fun v => by simp [alignT, hD]⟩

/-- The fields of `U` merge those of `L` and `R` with `f`. -/
def MergeL (f : Term → Term → Term → Except Exception Term) (L R U : List (Term × Term)) : Prop :=
  (∀ name, (mapLookup R (.atom name) = none → mapLookup U (.atom name) = mapLookup L (.atom name)) ∧
    (∀ y, mapLookup R (.atom name) = some y → mapLookup L (.atom name) = none → mapLookup U (.atom name) = some y) ∧
    (∀ x y u, mapLookup L (.atom name) = some x → mapLookup R (.atom name) = some y → f (.atom name) x y = .ok u →
      mapLookup U (.atom name) = some u)) ∧
  ∀ q, (mapLookup U q).isSome → (mapLookup L q).isSome ∨ (mapLookup R q).isSome

theorem rmDyn_alignT (X : List (Term × Term)) : rmDyn (alignT X) = rmDyn X := by
  unfold alignT
  cases mapLookup X (.atom "dynamic") <;> simp [rmDyn_append_dyn]

/-- Merging maps with dynamic parts merges their fields and their dynamic parts. -/
theorem merge_grad {d : Dispatcher} {module name : String} {caps : Array Term}
    {f : Term → Term → Term → Except Exception Term} (op : UnionOp L d module name caps f)
    {X Y : List (Term × Term)} {Dx Dy Du : Term} (hX : mapLookup X (.atom "dynamic") = some Dx)
    (hY : mapLookup Y (.atom "dynamic") = some Dy) (sX : DC L (rmDyn X)) (sY : DC L (rmDyn Y))
    (du : f (.atom "dynamic") Dx Dy = .ok Du) :
    ∃ U, Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map X) (.map Y) (.function false module name 3 caps) =
        .ok (.map U) ∧ mapLookup U (.atom "dynamic") = some Du ∧ DC L (rmDyn U) ∧
        (∀ v : TP L, denD (.map U) v ↔ denD (.map X) v ∨ denD (.map Y) v) ∧ MergeL f (rmDyn X) (rmDyn Y) (rmDyn U) := by
  obtain ⟨U, run, look⟩ := merge_gen d module name caps f op.call X Y (rmDyn_atoms sY) (fun q x y hx hy => by
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · obtain rfl := (compareExact_eq_atom q _).mp e
      rw [hX] at hx; rw [hY] at hy; cases hx; cases hy
      exact ⟨Du, du⟩
    · have hx' : mapLookup (rmDyn X) q = some x := by rw [lookup_rmDyn, ite_eq_right e]; exact hx
      have hy' : mapLookup (rmDyn Y) q = some y := by rw [lookup_rmDyn, ite_eq_right e]; exact hy
      obtain ⟨n, -, rfl⟩ := sX.keys q (by simp [hx'])
      obtain ⟨u, ru, -⟩ := op.spec n x y (sX.fields n x hx') (sY.fields n y hy')
      exact ⟨u, ru⟩)
  have lookR : ∀ q, (mapLookup (rmDyn Y) q = none → mapLookup (rmDyn U) q = mapLookup (rmDyn X) q) ∧
      (∀ y, mapLookup (rmDyn Y) q = some y → mapLookup (rmDyn X) q = none → mapLookup (rmDyn U) q = some y) ∧
      (∀ x y u, mapLookup (rmDyn X) q = some x → mapLookup (rmDyn Y) q = some y → f q x y = .ok u →
        mapLookup (rmDyn U) q = some u) := by
    intro q
    simp only [lookup_rmDyn]
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · simp [e]
    · simp only [e, ite_false]; exact look q
  have keysU : ∀ q, (mapLookup (rmDyn U) q).isSome → (mapLookup (rmDyn X) q).isSome ∨ (mapLookup (rmDyn Y) q).isSome := by
    intro q h
    cases hB : mapLookup (rmDyn Y) q with
    | none => rw [(lookR q).1 hB] at h; exact Or.inl h
    | some y => exact Or.inr (by simp)
  obtain ⟨cU, sem, -⟩ := union_gen (slh := False) sX sY f
    (fun n => ⟨(lookR _).1, (lookR _).2.1, (lookR _).2.2⟩) keysU
    (fun n x y fx fy => let ⟨u, ru, fu, su⟩ := op.spec n x y fx fy; ⟨u, ru, fu, su, False.elim⟩)
  refine ⟨U, run, (look _).2.2 Dx Dy Du hX hY du, cU, fun v => ?_, fun n => ⟨(lookR _).1, (lookR _).2.1, (lookR _).2.2⟩,
    keysU⟩
  rw [← denD_rmDyn U, ← denD_rmDyn X, ← denD_rmDyn Y]
  simp only [denD_map, sem _ _ v.2.2, Bool.or_eq_true]

/-- Merging aligned gradual types unites their fields and their upper bounds. -/
theorem merge_aligned {d d' : Dispatcher} {module name module' name' : String} {caps caps' : Array Term}
    {f f' : Term → Term → Term → Except Exception Term} (op : UnionOp L d module name caps f)
    (op' : UnionOp L d' module' name' caps' f')
    (dyn : ∀ x y, f (.atom "dynamic") x y =
      Elixir.Module.Types.Descr.«dynamic_union/3» d' x y (.function false module' name' 3 caps'))
    {X Y : List (Term × Term)} (hX : GC L (.map X)) (hY : GC L (.map Y)) :
    ∃ c, GC L c ∧
      Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map (alignT X)) (.map (alignT Y))
        (.function false module name 3 caps) = .ok c ∧
      (∀ v : TP L, denD c v ↔ denD (.map X) v ∨ denD (.map Y) v) ∧
      (∀ v : TP L, denD (upper c) v ↔ denD (upper (.map X)) v ∨ denD (upper (.map Y)) v) ∧
      ∃ U, c = .map U ∧ MergeL f (rmDyn X) (rmDyn Y) (rmDyn U) ∧
        Elixir.Module.Types.Descr.«dynamic_union/3» d' (upper (.map X)) (upper (.map Y))
          (.function false module' name' 3 caps') = .ok (upper c) := by
  obtain ⟨dX, sX, eX⟩ := align_gc hX
  obtain ⟨dY, sY, eY⟩ := align_gc hY
  obtain ⟨Du, tu, ru, su⟩ := dyn_union_tc op' hX.up_tc hY.up_tc
  obtain ⟨U, run, dU, sU, sem, look⟩ := merge_grad op dX dY sX sY (by rw [dyn]; exact ru)
  rw [rmDyn_alignT, rmDyn_alignT] at look
  have lo : ∀ v : TP L, denD (.map U) v ↔ denD (.map X) v ∨ denD (.map Y) v := fun v => by
    rw [sem, eX, eY]
  refine ⟨_, Or.inr ⟨U, Du, rfl, dU, tu, sU, fun v h => ?_⟩, run, lo, fun v => by rw [upper_dyn dU, su],
    U, rfl, look, by rw [upper_dyn dU]; exact ru⟩
  rw [su]
  rcases (lo v).mp h with h | h
  · exact Or.inl (hX.inv v h)
  · exact Or.inr (hY.inv v h)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Unions of gradual types. -/

section
variable {L : Level}

theorem bare_union_op {n : Nat} (hm : L.K + 12 ≤ n) :
    UnionOp L (D (n + 1)) "Elixir.Module.Types.Descr" "bare_union" #[]
      (Elixir.Module.Types.Descr.«bare_union/3» (D n)) where
  call := fun q v₁ v₂ => Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure n q v₁ v₂
  spec := fun _ _ _ fx fy =>
    let ⟨u, ru, fu, su, _⟩ := fieldC_union (FV := FVal L.E L.den) (tks L).ops (tfc L).toFunCOps (by omega) fx fy; ⟨u, ru, fu, su⟩

theorem opt_union_op {n : Nat} (hm : L.K + 12 ≤ n) (S : List (Term × Term)) :
    UnionOp L (D (n + 1)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map S]
      (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) where
  call := fun q v₁ v₂ => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_union/3-anonymous-0-/3».pure]; rfl
  spec := fun _ _ _ fx fy => fieldC_opt_union (tks L) (tfc L) (by omega) fx fy S

theorem opt_union_dyn_op {n : Nat} (hm : L.K + 12 ≤ n) (S : List (Term × Term)) :
    UnionOp L (D (n + 1)) "Elixir.Module.Types.Descr" "-opt_union/4-fun-0-" #[.map S]
      (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) where
  call := fun q v₁ v₂ => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_union/4-fun-0-/3».pure]; rfl
  spec := fun _ _ _ fx fy => fieldC_opt_union (tks L) (tfc L) (by omega) fx fy S

theorem bare_union_dyn (d : Dispatcher) (x y : Term) :
    Elixir.Module.Types.Descr.«bare_union/3» d (.atom "dynamic") x y =
      Elixir.Module.Types.Descr.«dynamic_union/3» d x y (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) := by
  unfold Elixir.Module.Types.Descr.«bare_union/3»; rfl

theorem opt_union_dyn (d : Dispatcher) (x y S : Term) :
    Elixir.Module.Types.Descr.«opt_union/4» d (.atom "dynamic") x y S =
      Elixir.Module.Types.Descr.«dynamic_union/3» d x y (.function false "Elixir.Module.Types.Descr" "-opt_union/4-fun-0-" 3 #[S]) := by
  unfold Elixir.Module.Types.Descr.«opt_union/4»; rfl

theorem union_run_grad (d : Dispatcher) {X Y : List (Term × Term)} (nX : X ≠ []) (nY : Y ≠ [])
    (g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome) :
    Elixir.Module.Types.Descr.«bare_union/2» d (.map X) (.map Y) =
      Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map (alignT X)) (.map (alignT Y))
        (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) := by
  unfold Elixir.Module.Types.Descr.«bare_union/2»
  cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> rw [hX, hY] at g <;>
    simp at g <;>
    simp [getMapKeys_single, Erlang.erlang.«==/2», hX, hY, nX, nY, Erlang.maps.«put/3», alignT, mapPut_of_lookup_none]

theorem opt_union_run_grad (d : Dispatcher) {X Y : List (Term × Term)} (S : Term) (nX : X ≠ []) (nY : Y ≠ [])
    (g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome) :
    Elixir.Module.Types.Descr.«opt_union/3» d (.map X) (.map Y) S =
      Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map (alignT X)) (.map (alignT Y))
        (.function false "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" 3 #[S]) := by
  unfold Elixir.Module.Types.Descr.«opt_union/3»
  cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> rw [hX, hY] at g <;>
    simp at g <;>
    simp [getMapKeys_single, Erlang.erlang.«==/2», hX, hY, nX, nY, Erlang.maps.«put/3», alignT, mapPut_of_lookup_none]

theorem GC.shape {a : Term} (ha : GC L a) : a = .atom "term" ∨ ∃ X, a = .map X := by
  rcases ha with (h | ⟨X, rfl, -⟩) | ⟨X, -, rfl, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨X, rfl⟩
  · exact Or.inr ⟨X, rfl⟩

theorem GC.static {X : List (Term × Term)} (hX : GC L (.map X)) (st : mapLookup X (.atom "dynamic") = none) :
    TC L (.map X) := by
  rcases hX with h | ⟨X', Dy, e, hD, -⟩
  · exact h
  · simp only [Term.map.injEq] at e; subst e; rw [st] at hD; cases hD

theorem upper_term : upper (.atom "term") = .atom "term" := rfl

theorem upper_nil : upper (.map []) = .map [] := rfl

/-- Unions hold the points of either type, at both bounds. -/
def USem (L : Level) (a b c : Term) : Prop :=
  (∀ v : TP L, denD c v ↔ denD a v ∨ denD b v) ∧ ∀ v : TP L, denD (upper c) v ↔ denD (upper a) v ∨ denD (upper b) v

theorem usem_term_l (a : Term) : USem L (.atom "term") a (.atom "term") :=
  ⟨fun v => by simp [denD_term], fun v => by simp [upper_term, denD_term]⟩

theorem usem_term_r (a : Term) : USem L a (.atom "term") (.atom "term") :=
  ⟨fun v => by simp [denD_term], fun v => by simp [upper_term, denD_term]⟩

theorem usem_nil_l (a : Term) : USem L (.map []) a a :=
  ⟨fun v => by simp [denD_nil], fun v => by simp [upper_nil, denD_nil]⟩

theorem usem_nil_r (a : Term) : USem L a (.map []) a :=
  ⟨fun v => by simp [denD_nil], fun v => by simp [upper_nil, denD_nil]⟩

theorem usem_tc {a b c : Term} (ha : TC L a) (hb : TC L b) (hc : TC L c)
    (sem : ∀ v : TP L, denD c v ↔ denD a v ∨ denD b v) : USem L a b c :=
  ⟨sem, by rw [upper_tc ha, upper_tc hb, upper_tc hc]; exact sem⟩

theorem union_nil_l (d : Dispatcher) (Y : List (Term × Term)) :
    Elixir.Module.Types.Descr.«bare_union/2» d (.map []) (.map Y) = .ok (.map Y) := by
  unfold Elixir.Module.Types.Descr.«bare_union/2»; simp [Erlang.erlang.«==/2»]

theorem union_nil_r (d : Dispatcher) (X : List (Term × Term)) :
    Elixir.Module.Types.Descr.«bare_union/2» d (.map X) (.map []) = .ok (.map X) := by
  unfold Elixir.Module.Types.Descr.«bare_union/2»
  by_cases h : X = [] <;> simp [Erlang.erlang.«==/2», h]

theorem opt_union_nil_l (d : Dispatcher) (Y : List (Term × Term)) (S : Term) :
    Elixir.Module.Types.Descr.«opt_union/3» d (.map []) (.map Y) S = .ok (.map Y) := by
  unfold Elixir.Module.Types.Descr.«opt_union/3»; simp [Erlang.erlang.«==/2»]

theorem opt_union_nil_r (d : Dispatcher) (X : List (Term × Term)) (S : Term) :
    Elixir.Module.Types.Descr.«opt_union/3» d (.map X) (.map []) S = .ok (.map X) := by
  unfold Elixir.Module.Types.Descr.«opt_union/3»
  by_cases h : X = [] <;> simp [Erlang.erlang.«==/2», h]

theorem dyn_isSome {X : List (Term × Term)} (st : ¬TC L (.map X)) (hX : GC L (.map X)) :
    (mapLookup X (.atom "dynamic")).isSome := by
  cases h : mapLookup X (.atom "dynamic")
  · exact absurd (hX.static h) st
  · rfl

theorem gc_opt_union {a b : Term} (ha : GC L a) (hb : GC L b) (S : List (Term × Term)) {m : Nat} (hm : L.K + 14 ≤ m) :
    ∃ c, GC L c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧ USem L a b c := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rcases ha.shape with rfl | ⟨X, rfl⟩
  · exact ⟨_, GC.tc tc_term, opt_union_term_left _ _ _, usem_term_l _⟩
  rcases hb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨_, GC.tc tc_term, opt_union_term_r _ _ _, usem_term_r _⟩
  by_cases nX : X = []
  · subst nX; exact ⟨_, hb, opt_union_nil_l _ _ _, usem_nil_l _⟩
  by_cases nY : Y = []
  · subst nY; exact ⟨_, ha, opt_union_nil_r _ _ _, usem_nil_r _⟩
  by_cases st : TC L (.map X) ∧ TC L (.map Y)
  · obtain ⟨c, hc, run, sem⟩ := tc_opt_union st.1 st.2 S (m := k + 2) (by omega)
    exact ⟨c, GC.tc hc, run, usem_tc st.1 st.2 hc sem⟩
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    by_cases sX : TC L (.map X)
    · exact Or.inr (dyn_isSome (fun h => st ⟨sX, h⟩) hb)
    · exact Or.inl (dyn_isSome sX ha)
  obtain ⟨c, hc, run, lo, up, -⟩ := merge_aligned (opt_union_op (n := k + 1) (by omega) S)
    (opt_union_dyn_op (n := k) (by omega) S) (fun x y => opt_union_dyn _ x y _) ha hb
  exact ⟨c, hc, (opt_union_run_grad _ _ nX nY g).trans run, lo, up⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Intersections of gradual types. -/

section
variable {L : Level}

/-- Field operations an intersection combines fields with: they keep the common points of their fields. -/
structure InterOp (L : Level) (n : Nat) (module name : String) (caps : Array Term)
    (f : Term → Term → Term → Except Exception Term) : Prop where
  call : ∀ q v₁ v₂, (D (n + 1)).pure (.function false module name 3 caps) #[q, v₁, v₂] = f q v₁ v₂
  spec : ∀ name x y, FC L name x → FC L name y → ∃ w, f (.atom name) x y = .ok w ∧
    (kept (.atom name, w) = Bool.true → FC L name w) ∧
    ∀ p, PtOkD L.E L.den L.tl (FVal L.E L.den) name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p)

/-- The dynamic field of an intersection: dropped when empty. -/
def dynZero : Term → Term
  | .map [] => .integer 0
  | c => c

theorem inter_run_grad (d : Dispatcher) {X Y : List (Term × Term)}
    (g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome) :
    Elixir.Module.Types.Descr.«bare_intersection/2» d (.map X) (.map Y) =
      Elixir.Module.Types.Descr.«symmetrical_intersection/3» d (.map (alignT X)) (.map (alignT Y))
        (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) := by
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»
  cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> rw [hX, hY] at g <;>
    simp at g <;>
    simp [getMapKeys_single, hX, hY, Erlang.maps.«put/3», alignT, mapPut_of_lookup_none]

theorem opt_inter_run_grad (d : Dispatcher) {X Y : List (Term × Term)} (S : Term)
    (g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome) :
    Elixir.Module.Types.Descr.«opt_intersection/3» d (.map X) (.map Y) S =
      Elixir.Module.Types.Descr.«symmetrical_intersection/3» d (.map (alignT X)) (.map (alignT Y))
        (.function false "Elixir.Module.Types.Descr" "-opt_intersection/3-anonymous-0-" 3 #[S]) := by
  unfold Elixir.Module.Types.Descr.«opt_intersection/3»
  cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> rw [hX, hY] at g <;>
    simp at g <;>
    simp [getMapKeys_single, hX, hY, Erlang.maps.«put/3», alignT, mapPut_of_lookup_none]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Differences of gradual types. -/

section
variable {L : Level}

/-- Field operations a difference removes fields with: they keep the points of the first field outside the second. -/
structure DiffOp (L : Level) (n : Nat) (fn : Term) (f : Term → Term → Term → Except Exception Term) : Prop where
  call : ∀ q v₁ v₂, (D (n + 1)).pure fn #[q, v₁, v₂] = f q v₁ v₂
  spec : ∀ name x y, FC L name x → FC L name y → ∃ w, f (.atom name) x y = .ok w ∧
    (kept (.atom name, w) = Bool.true → FC L name w) ∧
    ∀ p, PtOkD L.E L.den L.tl (FVal L.E L.den) name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p)

/-- The static part of a type, as `pop_dynamic/1` takes it. -/
def lower (a : Term) : Term :=
  match a with
  | .map X => .map (rmDyn X)
  | _ => a

theorem GC.low_tc {a : Term} (ha : GC L a) : TC L (lower a) := by
  rcases ha with (rfl | ⟨X, rfl, sX⟩) | ⟨X, -, rfl, -, -, sX, -⟩
  · exact tc_term
  · exact Or.inr ⟨_, rfl, by rw [rmDyn_static sX.static]; exact sX⟩
  · exact Or.inr ⟨_, rfl, sX⟩

theorem denD_lower (a : Term) (v : TP L) : denD (lower a) v ↔ denD a v := by
  cases a <;> simp [lower, denD_rmDyn]

theorem pop_dyn (Y : List (Term × Term)) :
    Elixir.Map.«pop/3» (.map Y) (.atom "dynamic") (.map Y) = .ok (.tuple #[upper (.map Y), lower (.map Y)]) := by
  cases h : mapLookup Y (.atom "dynamic") <;>
    simp [Elixir.Map.«pop/3», Erlang.maps.«take/2», h, upper, lower, rmDyn]
  rw [← rmDyn, rmDyn_static h]

/-- Differences with a gradual type subtract the upper bound from the static part, and the static part from the
upper bound. -/
theorem diff_run_grad (d : Dispatcher) {a : Term} {Y : List (Term × Term)} (nY : Y ≠ [])
    (ha : a = .atom "term" ∨ ∃ X, a = .map X)
    (g : (∃ X, a = .map X ∧ (mapLookup X (.atom "dynamic")).isSome) ∨ (mapLookup Y (.atom "dynamic")).isSome) :
    Elixir.Module.Types.Descr.«bare_difference/2» d a (.map Y) = (do
      let dp ← Elixir.Module.Types.Descr.«dynamic_difference/3» d (upper a) (lower (.map Y))
        (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[])
      let sp ← Elixir.Module.Types.Descr.«dynamic_difference/3» d (lower a) (upper (.map Y))
        (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[])
      Elixir.Module.Types.Descr.«put_dynamic/2» sp dp) := by
  unfold Elixir.Module.Types.Descr.«bare_difference/2»
  rcases ha with rfl | ⟨X, rfl⟩
  · cases hY : mapLookup Y (.atom "dynamic") <;> simp [hY] at g
    simp [Erlang.erlang.«==/2», nY, unfold_map, hY, Erlang.erlang.«is_map_key/2», any_key, pop_dyn]
    rfl
  · have c : Term.compare (Term.fuel (.map X) (.atom "term")) (.map X) (.atom "term") ≠ .eq := by rw [compare_step]; simp [Compare.compareStep]
    have gr : ((mapLookup X (.atom "dynamic")).isSome || (mapLookup Y (.atom "dynamic")).isSome) = Bool.true := by
      rcases g with ⟨X', e, h⟩ | h
      · simp only [Term.map.injEq] at e; subst e; simp [h]
      · simp [h]
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp [hX, hY] at gr <;>
      simp [Erlang.erlang.«==/2», nY, c, unfold_map, hX, hY, Erlang.erlang.«is_map_key/2», any_key,
        pop_dyn, Lynx.Except.orElse]

theorem opt_diff_run_grad (d : Dispatcher) {a : Term} {Y : List (Term × Term)} (S : Term) (nY : Y ≠ [])
    (ha : a = .atom "term" ∨ ∃ X, a = .map X)
    (g : (∃ X, a = .map X ∧ (mapLookup X (.atom "dynamic")).isSome) ∨ (mapLookup Y (.atom "dynamic")).isSome) :
    Elixir.Module.Types.Descr.«opt_difference/3» d a (.map Y) S = (do
      let dp ← Elixir.Module.Types.Descr.«dynamic_difference/3» d (upper a) (lower (.map Y))
        (.function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-1-" 3 #[S])
      let sp ← Elixir.Module.Types.Descr.«dynamic_difference/3» d (lower a) (upper (.map Y))
        (.function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-2-" 3 #[S])
      Elixir.Module.Types.Descr.«put_dynamic/2» sp dp) := by
  unfold Elixir.Module.Types.Descr.«opt_difference/3»
  rcases ha with rfl | ⟨X, rfl⟩
  · cases hY : mapLookup Y (.atom "dynamic") <;> simp [hY] at g
    simp [Erlang.erlang.«==/2», nY, unfold_map, hY, Erlang.erlang.«is_map_key/2», any_key, pop_dyn]
    rfl
  · have c : Term.compare (Term.fuel (.map X) (.atom "term")) (.map X) (.atom "term") ≠ .eq := by rw [compare_step]; simp [Compare.compareStep]
    have gr : ((mapLookup X (.atom "dynamic")).isSome || (mapLookup Y (.atom "dynamic")).isSome) = Bool.true := by
      rcases g with ⟨X', e, h⟩ | h
      · simp only [Term.map.injEq] at e; subst e; simp [h]
      · simp [h]
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp [hX, hY] at gr <;>
      simp [Erlang.erlang.«==/2», nY, c, unfold_map, hX, hY, Erlang.erlang.«is_map_key/2», any_key,
        pop_dyn, Lynx.Except.orElse]

/-- Top-level types equal by comparison hold the same points. -/
theorem tc_congr {a b : Term} (ha : TC L a) (hb : TC L b) (e : Term.compare (Term.fuel a b) a b = .eq) (v : TP L) :
    denD a v ↔ denD b v := by
  rcases ha with rfl | ⟨A, rfl, sA⟩ <;> rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact Iff.rfl
  · rw [compare_step] at e; simp [Compare.compareStep] at e
  · rw [compare_step] at e; simp [Compare.compareStep] at e
  · simp only [denD_map, descr_congr (FV := FVal L.E L.den) (tks L).cg (tfc L).funF sA sB e v.1.1 v.1.2 v.2.2]

theorem diff_nil_r (d : Dispatcher) (a : Term) :
    Elixir.Module.Types.Descr.«bare_difference/2» d a (.map []) = .ok a := by
  unfold Elixir.Module.Types.Descr.«bare_difference/2»; simp [Erlang.erlang.«==/2»]

theorem opt_diff_nil_r (d : Dispatcher) (a S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/3» d a (.map []) S = .ok a := by
  unfold Elixir.Module.Types.Descr.«opt_difference/3»; simp [Erlang.erlang.«==/2»]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Negations of gradual types, and subtyping of gradual types by both bounds. -/

section
variable {L : Level}

/-- Each field of an included static type is covered by the other type. -/
theorem keysub_complete {m : Nat} (hm : L.K + 13 ≤ m) {A B : List (Term × Term)} (sA : DC L A) (sB : DC L B)
    (incl : ∀ v : TP L, denD (.map A) v → denD (.map B) v) : ∀ e ∈ mapEntries A, KeySub (D m) B e.1 e.2 := by
  intro e me
  have hx := mapLookup_of_mem_mapEntries me
  obtain ⟨name, mem, key⟩ := sA.keys e.1 (by simp [hx])
  rw [key] at hx ⊢
  have fx := sA.fields name e.2 hx
  have none : ∀ w, FC L name w → (∀ p, PtOkD L.E L.den L.tl (FVal L.E L.den) name p → dn name (some w) p = Bool.false) →
      Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) w (.map []) = .ok (.atom "true") :=
    fun w fw empty => fieldC_empty_none (tks L) (tfc L) (show L.K + 11 ≤ m by omega) fw (fun _ => trivial) empty
  have inc : ∀ p, PtOkD L.E L.den L.tl (FVal L.E L.den) name p → dn name (some e.2) p = Bool.true →
      dn name (mapLookup B (.atom name)) p = Bool.true := fun p ok h =>
    (denD_map ⟨(name, p), mem, ok⟩).mp (incl ⟨(name, p), mem, ok⟩ ((denD_map _).mpr (by rw [hx]; exact h)))
  cases hy : mapLookup B (.atom name) with
  | none =>
    refine Or.inr ⟨hy, none _ fx fun p ok => ?_⟩
    cases h : dn name (some e.2) p
    · rfl
    · have := inc p ok h; rw [hy, dn_none] at this; cases this
  | some y =>
    obtain ⟨w, run, k, sem⟩ := fieldC_diff (FV := FVal L.E L.den) (tks L).ops (tfc L).toFunCOps (show L.K + 11 + 2 ≤ m by omega) fx (sB.fields name y hy)
    refine Or.inl ⟨y, w, hy, run, ?_⟩
    cases kw : kept (.atom name, w)
    · rcases kept_of_ne kw with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (none w (k kw).1 fun p ok => ?_))
      have := sem p ok
      rw [keptO_true kw] at this
      rw [this]
      cases h : dn name (some e.2) p
      · rfl
      · have := inc p ok h; rw [hy] at this; simp [this]

/-- The subtraction check of `subtype?/2` is complete on top-level types. -/
theorem esub_complete {a b : Term} (ha : TC L a) (hb : TC L b) {m : Nat} (hm : L.K + 13 ≤ m)
    (incl : ∀ v : TP L, denD a v → denD b v) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) = .ok (.atom "true") := by
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
    rcases ha with rfl | ⟨A, rfl, sA⟩
    · simp [getMapKeys]
    · simp [getMapKeys_single, sA.static]
  have left : ∃ A, DC L A ∧ (∀ v : TP L, denD a v ↔ denD (.map A) v) ∧
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a (.map B) (.map []) =
        (do
          let it ← Erlang.maps.«next/1» (Term.list ((mapEntries A).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
          Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» (D m) it (.map B) (.map [])) := by
    rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
    rcases ha with rfl | ⟨A, rfl, sA⟩
    · obtain ⟨T, term, sT, -, all⟩ := termT L
      refine ⟨T, sT, fun v => ⟨fun _ => all v, fun _ => denD_term v⟩, ?_⟩
      simp [getMapKeys, term, Erlang.maps.«iterator/1»]
    · exact ⟨A, sA, fun v => Iff.rfl, by simp [getMapKeys_single, sA.static, Erlang.maps.«iterator/1»]⟩
  obtain ⟨A, sA, eA, rA⟩ := left
  rw [rA]
  exact iterator_sub (D m) B (mapEntries A) (keysub_complete hm sA sB fun v h => incl v ((eA v).mpr h))

theorem sstatic_complete {a b : Term} (ha : TC L a) (hb : TC L b) {m : Nat} (hm : L.K + 13 ≤ m)
    (incl : ∀ v : TP L, denD a v → denD b v) :
    Elixir.Module.Types.Descr.«subtype_static?/2» (D m) a b = .ok (.atom "true") := by
  try unfold Elixir.Module.Types.Descr.«subtype_static?/2»
  rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
  by_cases same : compareExact (fuel b a) b a = .eq
  · simp [Erlang.erlang.«=:=/2», same]
  · simp [Erlang.erlang.«=:=/2», same,
      esub_complete ha hb hm incl]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Subtyping and equality of gradual types are complete for both bounds. -/

section
variable {L : Level}

theorem map_get_dyn {X : List (Term × Term)} {Dx : Term} (h : mapLookup X (.atom "dynamic") = some Dx) :
    Elixir.Map.«get/2» (.map X) (.atom "dynamic") = .ok Dx := by
  simp [Elixir.Map.«get/2», Elixir.Map.«get/3», getMapKeys_single, h]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws on gradual types, at both bounds. -/


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Types without function fields checked empty hold no points. -/


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! A gradual type meets its negation only in its dynamic part, which `lower_bound/1` removes, and united with its
negation it covers every value in its dynamic part, which `upper_bound/1` returns. -/

theorem lower_bound_run {d : Dispatcher} {a : Term} (h : a = .atom "term" ∨ ∃ X, a = .map X) :
    Elixir.Module.Types.Descr.«lower_bound/1» d a = .ok (lower a) := by
  rcases h with rfl | ⟨X, rfl⟩
  · unfold Elixir.Module.Types.Descr.«lower_bound/1»; rfl
  · unfold Elixir.Module.Types.Descr.«lower_bound/1»
    simp [Erlang.maps.«remove/2», lower, rmDyn]

/-- Types whose dynamic part, if any, is the top type or a map. -/
def UB (a : Term) : Prop :=
  a = .atom "term" ∨ ∃ X, a = .map X ∧ ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → Dy = .atom "term" ∨ ∃ Y, Dy = .map Y

theorem upper_bound_run {d : Dispatcher} {a : Term} (h : UB a) :
    Elixir.Module.Types.Descr.«upper_bound/1» d a = .ok (upper a) := by
  rcases h with rfl | ⟨X, rfl, hd⟩
  · unfold Elixir.Module.Types.Descr.«upper_bound/1»; rfl
  · unfold Elixir.Module.Types.Descr.«upper_bound/1»
    cases e : mapLookup X (.atom "dynamic") with
    | none => simp [getMapKeys_single, e, upper]
    | some Dy =>
      rcases hd Dy e with rfl | ⟨Y, rfl⟩ <;> simp [getMapKeys_single, e, upper]

@[simp] theorem upper_bound_term (d : Dispatcher) :
    Elixir.Module.Types.Descr.«upper_bound/1» d (.atom "term") = .ok (.atom "term") := by
  unfold Elixir.Module.Types.Descr.«upper_bound/1»; rfl

theorem upper_bound_static {d : Dispatcher} {X : List (Term × Term)} (h : mapLookup X (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«upper_bound/1» d (.map X) = .ok (.map X) := by
  rw [upper_bound_run (Or.inr ⟨X, rfl, fun Dy e => by rw [h] at e; cases e⟩)]
  simp [upper, h]

section
variable {L : Level} {m : Nat}

theorem GC.ub {a : Term} (ha : GC L a) : UB a := by
  rcases ha with (h | ⟨X, rfl, sX⟩) | ⟨X, Dy, rfl, e, tc, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨X, rfl, fun Dy e' => by rw [sX.static] at e'; cases e'⟩
  · refine Or.inr ⟨X, rfl, fun Dy' e' => ?_⟩
    rw [e] at e'; cases e'
    rcases tc with h | ⟨Y, rfl, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨Y, rfl⟩

end

end Elixir.STTDescrProofsTest.Nest

-- Compatibility only checks emptiness, inclusion, and disjointness of the bounds of gradual types, which are
-- exact on the element types of the next level, whose function types are the top one.
namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Compatibility of gradual types whose function types are the top one. -/

section
variable {L : Level}

theorem de_tc {a : Term} (ha : DE L.E a) : TC L a := ha

/-- The shapes of gradual types: the top type, static maps, maps whose dynamic part is the top type, and maps whose
dynamic part is a static map. -/
theorem GC.cases {a : Term} (ha : GC L a) :
    a = .atom "term" ∨ (∃ X, a = .map X ∧ mapLookup X (.atom "dynamic") = none) ∨
      (∃ X, a = .map X ∧ mapLookup X (.atom "dynamic") = some (.atom "term")) ∨
      ∃ X Y, a = .map X ∧ mapLookup X (.atom "dynamic") = some (.map Y) ∧ mapLookup Y (.atom "dynamic") = none := by
  rcases ha with (rfl | ⟨X, rfl, sX⟩) | ⟨X, Dy, rfl, hD, tD, -, -⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨X, rfl, sX.static⟩)
  · rcases tD with rfl | ⟨Y, rfl, sY⟩
    · exact Or.inr (Or.inr (Or.inl ⟨X, rfl, hD⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨X, Y, rfl, hD, sY.static⟩))

/-- On static types, `subtype_static?/2` answers as `subtype?/2`. -/
theorem sstatic_sub {a b : Term} (ha : TC L a) (hb : TC L b) {m : Nat} (hm : L.K + 13 ≤ m) :
    Elixir.Module.Types.Descr.«subtype_static?/2» (D m) a b = Elixir.Module.Types.Descr.«subtype?/2» (D m) a b := by
  by_cases incl : ∀ v : TP L, denD a v → denD b v
  · rw [sstatic_complete ha hb hm incl, tc_sub ha hb hm incl]
  obtain ⟨T, term, sT, -, all⟩ := termT L
  have static : ∀ {X : List (Term × Term)}, DC L X → ∀ {Y : List (Term × Term)}, DC L Y →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map X) (.map Y) =
        Elixir.Module.Types.Descr.«subtype_static?/2» (D m) (.map X) (.map Y) := by
    intro X sX Y sY
    unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
    simp [unfold_map, Erlang.erlang.«is_map_key/2», sX.static, sY.static, any_key,
      Lynx.Except.andAlso, Erlang.erlang.«/=/2», Elixir.Module.Types.Descr.«subtype_static?/2»]
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact absurd (fun v _ => denD_term v) incl
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · rw [subtype_term_l term, static sT sB]
    have ne : compareExact (fuel (.map B) (.map T)) (.map B) (.map T) ≠ .eq := fun e => incl fun v _ =>
      (tc_congr (Or.inr ⟨B, rfl, sB⟩) (Or.inr ⟨T, rfl, sT⟩) (compare_eq_of_compareExact_eq _ _ e) v).mpr (all v)
    try unfold Elixir.Module.Types.Descr.«subtype_static?/2»
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def, Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    simp [Erlang.erlang.«=:=/2», ne]
    conv => lhs; rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
    conv => rhs; rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
    simp [getMapKeys_single, sT.static, sB.static, term]
    split <;> rfl
  · exact (static sA sB).symm

end

/-- `compatible?/2` checks the dynamic parts when the static part of the left type is empty, and inclusion of the
static part otherwise. -/
theorem compat_run (d : Dispatcher) {l r : Term} (hl : l = .atom "term" ∨ ∃ X, l = .map X)
    (hr : UB r) {e s j : Bool}
    (eE : Elixir.Module.Types.Descr.«empty?/1» d (lower l) = .ok (boolAtom e))
    (eS : Elixir.Module.Types.Descr.«subtype_static?/2» d (lower l) (upper r) = .ok (boolAtom s))
    (eJ : Elixir.Module.Types.Descr.«disjoint?/2» d (upper l) (upper r) = .ok (boolAtom j)) :
    Elixir.Module.Types.Descr.«compatible?/2» d l r = .ok (boolAtom (if e then !j else s)) := by
  have finish : ∀ {lo up up' : Term}, Elixir.Module.Types.Descr.«empty?/1» d lo = .ok (boolAtom e) →
      Elixir.Module.Types.Descr.«subtype_static?/2» d lo up' = .ok (boolAtom s) →
      Elixir.Module.Types.Descr.«disjoint?/2» d up up' = .ok (boolAtom j) →
      (do
        let x ← Elixir.Module.Types.Descr.«empty?/1» d lo
        Lynx.Except.guard (.ok (x.isMember [.atom "false", .atom "nil"]))
          (fun _ => Elixir.Module.Types.Descr.«subtype_static?/2» d lo up')
          fun _ => do
            let y ← Elixir.Module.Types.Descr.«disjoint?/2» d up up'
            Erlang.erlang.«not/1» y) = .ok (boolAtom (if e then !j else s)) := by
    intro lo up up' h₁ h₂ h₃
    cases e <;> cases j <;> simp [h₁, h₂, h₃, boolAtom, isMember, Erlang.erlang.«not/1»]
  rcases hl with rfl | ⟨X, rfl⟩ <;> rcases hr with rfl | ⟨Y, rfl, hd⟩
  · unfold Elixir.Module.Types.Descr.«compatible?/2»
    simp [-isMember_cons]
    exact finish eE eS eJ
  · unfold Elixir.Module.Types.Descr.«compatible?/2»
    cases hY : mapLookup Y (.atom "dynamic") with
    | none =>
      simp only [upper, hY, Option.getD_none] at eS eJ
      simp [-isMember_cons, getMapKeys_single, hY]
      exact finish eE eS eJ
    | some Dy =>
      simp only [upper, hY, Option.getD_some] at eS eJ
      rcases hd Dy hY with rfl | ⟨Z, rfl⟩ <;> simp [-isMember_cons, getMapKeys_single, hY] <;> exact finish eE eS eJ
  · unfold Elixir.Module.Types.Descr.«compatible?/2»
    simp [-isMember_cons, unfold_map, pop_dyn]
    exact finish eE eS eJ
  · unfold Elixir.Module.Types.Descr.«compatible?/2»
    cases hY : mapLookup Y (.atom "dynamic") with
    | none =>
      simp only [upper, hY, Option.getD_none] at eS eJ
      simp [-isMember_cons, unfold_map, pop_dyn, getMapKeys_single, hY]
      exact finish eE eS eJ
    | some Dy =>
      simp only [upper, hY, Option.getD_some] at eS eJ
      rcases hd Dy hY with rfl | ⟨Z, rfl⟩ <;> simp [-isMember_cons, unfold_map, pop_dyn, getMapKeys_single, hY] <;>
        exact finish eE eS eJ

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Subtyping is an order, and disjointness is exact, on types whose function types are arrows. -/

section
variable {L : Level}

/-- The fields of a gradual map other than its dynamic part are those of its lower bound. -/
theorem gc_fields {X : List (Term × Term)} (hX : GC L (.map X)) {name : String} (h : name ≠ "dynamic") {x : Term}
    (hx : mapLookup X (.atom name) = some x) : FC L name x := by
  have t := hX.low_tc
  rcases t with e | ⟨X', e, sX⟩
  · simp [lower] at e
  · simp only [lower, Term.map.injEq] at e
    subst e
    exact sX.fields name x (by rw [lookup_rmDyn_name X h]; exact hx)

/-- Gradual types equal by comparison hold the same points, at both bounds. -/
theorem gc_congr {a b : Term} (ha : GC L a) (hb : GC L b) (e : Term.compare (Term.fuel a b) a b = .eq) (v : TP L) :
    (denD a v ↔ denD b v) ∧ (denD (upper a) v ↔ denD (upper b) v) := by
  rcases ha.shape with rfl | ⟨X, rfl⟩ <;> rcases hb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [compare_step] at e; simp [Compare.compareStep] at e
  · rw [compare_step] at e; simp [Compare.compareStep] at e
  · have fields : denD (.map X) v ↔ denD (.map Y) v := by
      rw [denD_map, denD_map]
      have ne := names_ne_dyn v.2.1
      have rel := lookup_rel_cmp e (.atom v.1.1)
      cases hx : mapLookup X (.atom v.1.1) <;> cases hy : mapLookup Y (.atom v.1.1) <;> rw [hx, hy] at rel <;>
        cases rel
      rename_i x y cmp
      rw [fieldC_congr (FV := FVal L.E L.den) (tks L).cg (tfc L).funF (gc_fields ha ne hx) (gc_fields hb ne hy) cmp v.1.2 v.2.2]
    refine ⟨fields, ?_⟩
    have rel := lookup_rel_cmp e (.atom "dynamic")
    cases hx : mapLookup X (.atom "dynamic") <;> cases hy : mapLookup Y (.atom "dynamic") <;> rw [hx, hy] at rel <;>
      cases rel
    · simp only [upper, hx, hy, Option.getD_none]
      exact fields
    rename_i x y cmp
    have tx := ha.up_tc; have ty := hb.up_tc
    rw [upper_dyn hx] at tx ⊢; rw [upper_dyn hy] at ty ⊢
    exact tc_congr tx ty cmp v

end

section
variable {t : Term} {n : Nat}

/-- Points of the next level, whose function fields hold sets of functions. -/
abbrev PN (t : Term) (n : Nat) : Type :=
  PtD (level t n).E (level t n).den (level t n).tl (FVal (level t n).E (level t n).den)

/-- A point of the next level, as a point of the top-level types. -/
def toTPN (v : PN t n) : TP (level t n) := v

/-- Inclusion of types over the points of the next level. -/
def SubN (t : Term) (n : Nat) (a b : Term) : Prop := ∀ v : PN t n, denD a v → denD b v

/-- Subtyping of types whose function types are arrows is exact. -/
theorem next_sub {a b : Term} (ha : DE (level t n).E a) (hb : DE (level t n).E b) {m : Nat}
    (hm : (level t n).K + 23 ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom (bp (SubN t n a b))) := by
  have ef3 := (level t n).nxt
  obtain ⟨s, rs, ss⟩ := ef3.sub ha hb
  by_cases h : SubN t n a b
  · rw [ef3.subc ha hb h m hm, bp_true.mpr h]; rfl
  · rw [rs m hm, bp_false.mpr h]
    cases s
    · rfl
    · exact absurd (ss rfl) h

/-- The subtraction check of `subtype?/2` is exact on types whose function types are arrows. -/
theorem next_esub {a b : Term} (ha : DE (level t n).E a) (hb : DE (level t n).E b) {m : Nat}
    (hm : (level t n).K + 23 ≤ m) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) =
      .ok (boolAtom (bp (SubN t n a b))) := by
  by_cases same : compareExact (fuel b a) b a = .eq
  · have e := compare_eq_of_compareExact_eq _ _ same
    have incl : ∀ v : TP (level t n), denD a v → denD b v := fun v h =>
      (tc_congr (de_tc hb) (de_tc ha) e v).mpr h
    rw [esub_complete (de_tc ha) (de_tc hb) (by omega) incl, bp_true.mpr (show SubN t n a b from fun v h => incl (toTPN v) h)]
    rfl
  · have run := sstatic_sub (de_tc ha) (de_tc hb) (m := m) (by omega)
    unfold Elixir.Module.Types.Descr.«subtype_static?/2» at run
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def] at run
    simp [Erlang.erlang.«=:=/2», same] at run
    rw [run, next_sub ha hb hm]

/-- The lower bound of a gradual type is included in its upper bound. -/
theorem gc_inv_n {a : Term} (ga : GC (level t n) a) : SubN t n (lower a) (upper a) := fun v h =>
  ga.inv (toTPN v) ((denD_lower a (toTPN v)).mp h)

theorem bp_and (p q : Prop) : (bp p && bp q) = bp (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Gradual subtyping on maps compares both bounds exactly. -/
theorem gd_sub_maps {X Y : List (Term × Term)} (ga : GC (level t n) (.map X)) (gb : GC (level t n) (.map Y))
    (la : DE (level t n).E (lower (.map X))) (ua : DE (level t n).E (upper (.map X)))
    (lb : DE (level t n).E (lower (.map Y))) (ub : DE (level t n).E (upper (.map Y))) {m : Nat}
    (hm : (level t n).K + 23 ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map X) (.map Y) =
      .ok (boolAtom (bp (SubN t n (lower (.map X)) (lower (.map Y)) ∧ SubN t n (upper (.map X)) (upper (.map Y))))) := by
  have iX := gc_inv_n ga
  have iY := gc_inv_n gb
  cases hx : mapLookup X (.atom "dynamic") with
  | none =>
    have eX : lower (.map X) = .map X := by simp [lower, rmDyn_static hx]
    have uX : upper (.map X) = .map X := by simp [upper, hx]
    rw [eX] at la iX ⊢; rw [uX] at iX ⊢
    cases hy : mapLookup Y (.atom "dynamic") with
    | none =>
      have eY : lower (.map Y) = .map Y := by simp [lower, rmDyn_static hy]
      have uY : upper (.map Y) = .map Y := by simp [upper, hy]
      rw [eY] at lb ⊢; rw [uY]
      rw [next_sub la lb hm, bp_congr (and_self_iff (a := SubN t n (.map X) (.map Y))).symm]
    | some Dy =>
      have run := sstatic_sub (de_tc la) (de_tc lb) (m := m) (by omega)
      rw [next_sub la lb hm] at run
      have e : SubN t n (.map X) (lower (.map Y)) ∧ SubN t n (.map X) (upper (.map Y)) ↔
          SubN t n (.map X) (lower (.map Y)) := ⟨fun h => h.1, fun h => ⟨h, fun v hv => iY v (h v hv)⟩⟩
      rw [bp_congr e]
      simp only [lower] at run ⊢
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2», Erlang.maps.«remove/2»]
      simpa [rmDyn, Elixir.Module.Types.Descr.«subtype_static?/2»] using run
  | some Dx =>
    cases hy : mapLookup Y (.atom "dynamic") with
    | none =>
      have eY : lower (.map Y) = .map Y := by simp [lower, rmDyn_static hy]
      have uY : upper (.map Y) = .map Y := by simp [upper, hy]
      rw [eY] at lb ⊢; rw [uY]
      have run := sstatic_sub (de_tc ua) (de_tc lb) (m := m) (by omega)
      rw [next_sub ua lb hm, upper_dyn hx] at run
      have e : SubN t n (lower (.map X)) (.map Y) ∧ SubN t n (upper (.map X)) (.map Y) ↔
          SubN t n (upper (.map X)) (.map Y) := ⟨fun h => h.2, fun h => ⟨fun v hv => h v (iX v hv), h⟩⟩
      rw [bp_congr e, upper_dyn hx]
      unfold Elixir.Module.Types.Descr.«subtype_static?/2» at run
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2», map_get_dyn hx, run]
    | some Dy =>
      have r₁ := next_esub ua ub hm
      have r₂ := next_esub la lb hm
      rw [upper_dyn hx, upper_dyn hy] at r₁
      rw [upper_dyn hx, upper_dyn hy]
      simp only [lower] at r₂ ⊢
      unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, hy, any_key, Lynx.Except.andAlso,
        Erlang.erlang.«not/1», Erlang.erlang.«/=/2»]
      try unfold Elixir.Module.Types.Descr.«subtype_static?/2»
      rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
      by_cases same : compareExact (fuel (.map Y) (.map X)) (.map Y) (.map X) = .eq
      · have cg := fun v => gc_congr gb ga (compare_eq_of_compareExact_eq _ _ same) (toTPN v)
        have P : SubN t n (.map (rmDyn X)) (.map (rmDyn Y)) ∧ SubN t n Dx Dy := by
          refine ⟨fun v h => ?_, fun v h => ?_⟩
          · have := (cg v).1.mpr ((denD_rmDyn X (toTPN v)).mp h)
            exact (denD_rmDyn Y (toTPN v)).mpr this
          · have := (cg v).2.mpr (by rw [upper_dyn hx]; exact h)
            rw [upper_dyn hy] at this; exact this
        simp [Erlang.erlang.«=:=/2», same, bp_true.mpr P]
      · simp [Erlang.erlang.«=:=/2», same]
        rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
        simp [getMapKeys_single, hx, hy, r₁, Erlang.maps.«remove/2», Lynx.Except.andAlso]
        rw [← rmDyn, ← rmDyn, r₂]
        by_cases h₁ : SubN t n Dx Dy <;> by_cases h₂ : SubN t n (.map (rmDyn X)) (.map (rmDyn Y)) <;>
          simp [h₁, h₂, boolAtom]

/-- The unfolded top type is a static map holding every point of the next level. -/
theorem termN (t : Term) (n : Nat) : ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧
    GC (level t n) (.map T) ∧ DE (level t n).E (.map T) ∧ lower (.map T) = .map T ∧ upper (.map T) = .map T ∧
    ∀ v : PN t n, denD (.map T) v := by
  obtain ⟨T, term, sT, -, -⟩ := termT (level t n)
  obtain ⟨T', term', sT', -, -, all⟩ := termC (FV := FVal (level t n).E (level t n).den) (tks (level t n)).ops
    (Fn := FunA (level t n).E) funA_top
  rw [term] at term'
  cases term'
  exact ⟨T, term, GC.tc (Or.inr ⟨T, rfl, sT⟩), Or.inr ⟨T, rfl, sT'⟩, by simp [lower, rmDyn_static sT.static],
    upper_tc (Or.inr ⟨T, rfl, sT⟩), fun v => (denD_map v).mpr (all _ v.2.1 _ v.2.2)⟩

/-- A gradual type, with the top type as its unfolded map. -/
theorem gc_map {a : Term} (ga : GC (level t n) a) (la : DE (level t n).E (lower a)) (ua : DE (level t n).E (upper a)) :
    ∃ X, GC (level t n) (.map X) ∧ DE (level t n).E (lower (.map X)) ∧ DE (level t n).E (upper (.map X)) ∧
      (∀ v : PN t n, denD (lower a) v ↔ denD (lower (.map X)) v) ∧
      (∀ v : PN t n, denD (upper a) v ↔ denD (upper (.map X)) v) ∧
      (a = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map X) ∨ a = .map X) := by
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · obtain ⟨T, term, gT, dT, lT, uT, all⟩ := termN t n
    refine ⟨T, gT, by rw [lT]; exact dT, by rw [uT]; exact dT, fun v => ?_, fun v => ?_, Or.inl ⟨rfl, term⟩⟩
    · rw [lT]; exact ⟨fun _ => all v, fun _ => denD_term v⟩
    · rw [uT]; exact ⟨fun _ => all v, fun _ => denD_term v⟩
  · exact ⟨X, ga, la, ua, fun v => Iff.rfl, fun v => Iff.rfl, Or.inr rfl⟩

/-- Gradual subtyping compares both bounds exactly, on types whose function types are arrows. -/
theorem gd_sub {a b : Term} (ga : GC (level t n) a) (gb : GC (level t n) b)
    (la : DE (level t n).E (lower a)) (ua : DE (level t n).E (upper a))
    (lb : DE (level t n).E (lower b)) (ub : DE (level t n).E (upper b)) {m : Nat} (hm : (level t n).K + 23 ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b =
      .ok (boolAtom (bp (SubN t n (lower a) (lower b) ∧ SubN t n (upper a) (upper b)))) := by
  obtain ⟨X, gX, lX, uX, elX, euX, sa⟩ := gc_map ga la ua
  obtain ⟨Y, gY, lY, uY, elY, euY, sb⟩ := gc_map gb lb ub
  have e : SubN t n (lower a) (lower b) ∧ SubN t n (upper a) (upper b) ↔
      SubN t n (lower (.map X)) (lower (.map Y)) ∧ SubN t n (upper (.map X)) (upper (.map Y)) := by
    simp only [SubN]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun v h => (elY v).mp (h₁ v ((elX v).mpr h)), fun v h => (euY v).mp (h₂ v ((euX v).mpr h))⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun v h => (elY v).mpr (h₁ v ((elX v).mp h)), fun v h => (euY v).mpr (h₂ v ((euX v).mp h))⟩
  rw [bp_congr e, ← gd_sub_maps gX gY lX uX lY uY hm]
  rcases sa with ⟨rfl, term⟩ | rfl <;> rcases sb with ⟨rfl, term'⟩ | rfl
  · rw [subtype_term_l term, subtype_term_r term']
  · rw [subtype_term_l term]
  · rw [subtype_term_r term']
  · rfl

end

section
variable {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop} {FV : Term → (Term → Bool) → Prop}
  {FS : List (Term × Term) → Prop} {H : Prop}

end

section
variable {t : Term} {n : Nat}

/-- Emptiness of types whose function types are arrows is exact. -/
theorem next_empty {a : Term} (ha : DE (level t n).E a) {m : Nat} (hm : (level t n).K + 23 ≤ m) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (bp (∀ v : PN t n, ¬denD a v))) := by
  have ef3 := (level t n).nxt
  obtain ⟨b, run, sem⟩ := ef3.empty [] ha
  replace sem := sem rfl
  have e : b = bp (∀ v : PN t n, ¬denD a v) := by
    cases b
    · exact (bp_false.mpr fun h => absurd (sem.mpr h) (by simp)).symm
    · exact (bp_true.mpr (sem.mp rfl)).symm
  subst e
  rcases ha with rfl | ⟨X, rfl, -⟩
  · rw [empty_term_false, bp_false.mpr fun h => h ptWit (denD_term ptWit)]
  · rw [empty_map_seen]; exact run m hm

end

/-- Every type is a subtype of itself. -/
theorem subtype_refl (d : Dispatcher) {a : Term} (h : a = .atom "term" ∨ ∃ X, a = .map X) :
    Elixir.Module.Types.Descr.«subtype?/2» d a a = .ok (.atom "true") := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  have maps : ∀ X : List (Term × Term), Elixir.Module.Types.Descr.«subtype?/2» d (.map X) (.map X) = .ok (.atom "true") := by
    intro X
    unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
    cases hx : mapLookup X (.atom "dynamic") <;>
      simp [unfold_map, Erlang.erlang.«is_map_key/2», hx, any_key, Lynx.Except.andAlso, Erlang.erlang.«not/1»,
        Erlang.erlang.«/=/2»] <;>
      rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def] <;> simp [Erlang.erlang.«=:=/2»]
  rcases h with rfl | ⟨X, rfl⟩
  · rw [subtype_term_l term, subtype_term_r term]; exact maps T
  · exact maps X

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Unions and intersections of gradual types whose function types are arrows. -/

section
variable {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop} {FV : Term → (Term → Bool) → Prop}
  {FS : List (Term × Term) → Prop} {H : Prop}

/-- Merging fields keeps them in their classes. -/
theorem mergeL_descr (ks : KindsZ K TF LF MF TV LV MV) (fc : FunC K Fn FV FS H) {k : Nat} (hk : K + 1 ≤ k)
    {A B U : List (Term × Term)} (sA : DescrC Fn TF LF MF A) (sB : DescrC Fn TF LF MF B)
    (h : MergeL (Elixir.Module.Types.Descr.«bare_union/3» (D k)) A B U) : DescrC Fn TF LF MF U :=
  (union_gen (slh := False) (TV := TV) (LV := LV) (MV := MV) (FV := FV) sA sB _ h.1 h.2 fun _ _ _ fx fy =>
    let ⟨u, ru, fu, su, _⟩ := fieldC_union (FV := FV) ks.ops fc.toFunCOps hk fx fy; ⟨u, ru, fu, su, False.elim⟩).1

end

section
variable {t : Term} {n : Nat}

/-- Gradual types whose bounds are element types of the next level, so their function types are arrows. -/
def GD (t : Term) (n : Nat) (a : Term) : Prop :=
  GC (level t n) a ∧ DE (level t n).E (lower a) ∧ DE (level t n).E (upper a)

theorem de_map {X : List (Term × Term)} (h : DE (level t n).E (.map X)) :
    DescrC (FunA (level t n).E) (TField (level t n).E) (LF (level t n).E) (MField (level t n).E) X := by
  rcases h with h | ⟨X', e, sX⟩
  · cases h
  · simp only [Term.map.injEq] at e; subst e; exact sX

/-- Element types of the next level are their own bounds. -/
theorem de_gd {a : Term} (ha : DE (level t n).E a) : GD t n a ∧ lower a = a ∧ upper a = a := by
  have tc := de_tc ha
  have e : lower a = a ∧ upper a = a := by
    rcases ha with rfl | ⟨X, rfl, sX⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨by simp [lower, rmDyn_static sX.static], upper_tc tc⟩
  exact ⟨⟨GC.tc tc, by rw [e.1]; exact ha, by rw [e.2]; exact ha⟩, e⟩

/-- Unions of dynamic parts keep arrows. -/
theorem dyn_union_de {k : Nat} (hk : (level t n).K + 12 ≤ k) {a b c : Term} (ha : DE (level t n).E a)
    (hb : DE (level t n).E b)
    (run : Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) a b
      (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) = .ok c) : DE (level t n).E c := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · have e : Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) (.atom "term") b
        (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) = .ok (.atom "term") := by
      unfold Elixir.Module.Types.Descr.«dynamic_union/3»; rfl
    rw [e] at run; cases run; exact Or.inl rfl
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · have e : Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) (.map A) (.atom "term")
        (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) = .ok (.atom "term") := by
      unfold Elixir.Module.Types.Descr.«dynamic_union/3»; rfl
    rw [e] at run; cases run; exact Or.inl rfl
  obtain ⟨U, rU, look⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "bare_union" #[] _
    (fun q v₁ v₂ => Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure k q v₁ v₂) A B
    (fun q h => let ⟨n', _, e⟩ := sB.keys q h; ⟨n', e⟩) (fun q x y hx hy => by
      obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
      obtain ⟨u, ru, -⟩ := fieldC_union (FV := FVT) (tks (level t n)).ops (tfc (level t n)).toFunCOps (by omega) (sA.fields name x hx) (sB.fields name y hy)
      exact ⟨u, ru⟩)
  have e : Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) (.map A) (.map B)
      (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) = .ok (.map U) := by
    unfold Elixir.Module.Types.Descr.«dynamic_union/3»; simpa [unfold_map] using rU
  rw [e] at run; cases run
  refine Or.inr ⟨U, rfl, mergeL_descr (tks (level t n)) (tfc (level t n)) (by omega) sA sB ⟨fun name => look _, fun q h => ?_⟩⟩
  cases hB : mapLookup B q with
  | none => rw [(look q).1 hB] at h; exact Or.inl h
  | some _ => exact Or.inr rfl

/-- Unions of gradual types whose function types are arrows unite both bounds and keep arrows. -/
theorem gd_union {a b : Term} (ga : GD t n a) (gb : GD t n b) {m : Nat} (hm : (level t n).K + 25 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c ∧ GD t n c ∧
      (∀ v : PN t n, denD (lower c) v ↔ denD (lower a) v ∨ denD (lower b) v) ∧
      (∀ v : PN t n, denD (upper c) v ↔ denD (upper a) v ∨ denD (upper b) v) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨ha, la, ua⟩ := ga
  obtain ⟨hb, lb, ub⟩ := gb
  have bounds : ∀ c, USem (level t n) a b c →
      (∀ v : PN t n, denD (lower c) v ↔ denD (lower a) v ∨ denD (lower b) v) ∧
      (∀ v : PN t n, denD (upper c) v ↔ denD (upper a) v ∨ denD (upper b) v) := fun c sem =>
    ⟨fun v => (denD_lower c (toTPN v)).trans ((sem.1 _).trans
      (or_congr (denD_lower a (toTPN v)).symm (denD_lower b (toTPN v)).symm)), fun v => sem.2 (toTPN v)⟩
  rcases ha.shape with rfl | ⟨X, rfl⟩
  · exact ⟨_, union_term_l _ _, ⟨GC.tc tc_term, Or.inl rfl, Or.inl rfl⟩, bounds _ (usem_term_l _)⟩
  rcases hb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨_, union_term_r _ _, ⟨GC.tc tc_term, Or.inl rfl, Or.inl rfl⟩, bounds _ (usem_term_r _)⟩
  by_cases nX : X = []
  · subst nX; exact ⟨_, union_nil_l _ _, ⟨hb, lb, ub⟩, bounds _ (usem_nil_l _)⟩
  by_cases nY : Y = []
  · subst nY; exact ⟨_, union_nil_r _ _, ⟨ha, la, ua⟩, bounds _ (usem_nil_r _)⟩
  by_cases st : mapLookup X (.atom "dynamic") = none ∧ mapLookup Y (.atom "dynamic") = none
  · have eX : lower (.map X) = .map X ∧ upper (.map X) = .map X := by simp [lower, upper, rmDyn_static st.1, st.1]
    have eY : lower (.map Y) = .map Y ∧ upper (.map Y) = .map Y := by simp [lower, upper, rmDyn_static st.2, st.2]
    rw [eX.1] at la; rw [eY.1] at lb
    obtain ⟨c, dc, run, sem⟩ := (level t n).nxt.union la lb
    obtain ⟨gc, lc, uc⟩ := de_gd dc
    exact ⟨c, run _ (by omega), gc, fun v => by rw [lc, eX.1, eY.1]; exact sem v,
      fun v => by rw [uc, eX.2, eY.2]; exact sem v⟩
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp_all
  obtain ⟨c, hc, run, lo, up, U, rfl, look, rD⟩ := merge_aligned (bare_union_op (L := level t n) (n := k + 1) (by omega))
    (bare_union_op (n := k) (by omega)) (bare_union_dyn _) ha hb
  have dl : DE (level t n).E (lower (.map U)) :=
    Or.inr ⟨_, rfl, mergeL_descr (tks (level t n)) (tfc (level t n)) (by omega) (de_map la) (de_map lb) look⟩
  exact ⟨_, (union_run_grad _ nX nY g).trans run, ⟨hc, dl, dyn_union_de (by omega) ua ub rD⟩, bounds _ ⟨lo, up⟩⟩

theorem boolAtom_inj {p q : Bool} (h : boolAtom p = boolAtom q) : p = q := by
  cases p <;> cases q <;> simp_all [boolAtom]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Differences and negations of static types whose function types are arrows. -/

section
variable {t : Term} {n : Nat}

theorem denN_nil (v : PN t n) : ¬denD (.map []) v := by simp [denD_map, mapLookup, dn_none]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- `tuple_fetch_element/3` takes the element at an index, or the top or empty type past the elements. -/
theorem fetch_element (tag : String) (g : tag = "open" ∨ tag = "closed") :
    ∀ (l : List Term) (i : Nat), Elixir.Module.Types.Descr.«tuple_fetch_element/3» (Term.list l) (.integer i) (.atom tag) =
      .ok (if h : i < l.length then .tuple #[l[i], .atom "false"]
        else if tag = "open" then .tuple #[.atom "term", .atom "true"] else .tuple #[.map [], .atom "true"])
  | [], i => by
    rcases g with rfl | rfl <;> simp [Elixir.Module.Types.Descr.«tuple_fetch_element/3», Term.list]
  | x :: l, 0 => by simp [Elixir.Module.Types.Descr.«tuple_fetch_element/3», Term.list]
  | x :: l, j + 1 => by
    have ih := fetch_element tag g l j
    have ne : ((j + 1 : Nat) : Int) ≠ 0 := by omega
    rw [Elixir.Module.Types.Descr.«tuple_fetch_element/3».eq_def]
    simp only [Term.list] at ih ⊢
    by_cases h : j < l.length <;> simp_all
    intro h'; omega

theorem do_take : ∀ (l₁ : List Term) (x : Term) (l₂ acc : List Term),
    Elixir.Module.Types.Descr.«do_tuple_take_element/3» (Term.list (l₁ ++ x :: l₂)) (.integer l₁.length) (Term.list acc) =
      .ok (.tuple #[x, Term.list (acc.reverse ++ l₁ ++ l₂)])
  | [], x, l₂, acc => by
    simp [Elixir.Module.Types.Descr.«do_tuple_take_element/3», Term.list, reverse_list]
  | h :: l₁, x, l₂, acc => by
    have ih := do_take l₁ x l₂ (h :: acc)
    have ne : ((l₁.length + 1 : Nat) : Int) ≠ 0 := by omega
    rw [Elixir.Module.Types.Descr.«do_tuple_take_element/3».eq_def]
    simp only [Term.list] at ih ⊢
    simp_all

theorem do_take_short : ∀ (l acc : List Term) (i : Nat), l.length ≤ i →
    Elixir.Module.Types.Descr.«do_tuple_take_element/3» (Term.list l) (.integer i) (Term.list acc) = .ok (.atom "error")
  | [], acc, i, _ => by simp [Elixir.Module.Types.Descr.«do_tuple_take_element/3»]
  | h :: l, acc, 0, le => by simp at le
  | h :: l, acc, j + 1, le => by
    have ih := do_take_short l (h :: acc) j (by simp at le; omega)
    have ne : ((j + 1 : Nat) : Int) ≠ 0 := by omega
    rw [Elixir.Module.Types.Descr.«do_tuple_take_element/3».eq_def]
    simp only [Term.list] at ih ⊢
    simp_all

/-- `tuple_take_element/3` splits a literal at an index into the element there and a literal of the others. -/
theorem take_mid (tag : String) (g : tag = "open" ∨ tag = "closed") (l₁ : List Term) (x : Term) (l₂ : List Term) :
    ∃ k : Int, Elixir.Module.Types.Descr.«tuple_take_element/3» (Term.list (l₁ ++ x :: l₂)) (.integer l₁.length)
      (.atom tag) = .ok (.tuple #[x, .tuple #[.integer k, .atom tag, Term.list (l₁ ++ l₂)]]) ∧
      KeyOk (.tuple #[.integer k, .atom tag, Term.list (l₁ ++ l₂)]) := by
  obtain ⟨k, run, key⟩ := leaf_new_key tag g (l₁ ++ l₂)
  refine ⟨k, ?_, key⟩
  have := do_take l₁ x l₂ []
  simp only [List.reverse_nil, List.nil_append] at this
  simp [Elixir.Module.Types.Descr.«tuple_take_element/3», this, Elixir.Module.Types.Descr.«tuple_new/2», run]

theorem take_closed_short (l : List Term) (i : Nat) (h : l.length ≤ i) :
    Elixir.Module.Types.Descr.«tuple_take_element/3» (Term.list l) (.integer i) (.atom "closed") = .ok (.atom "empty") := by
  have := do_take_short l [] i h
  simp [Elixir.Module.Types.Descr.«tuple_take_element/3», Term.list] at this ⊢
  simp [this]

theorem take_open_short (l : List Term) (i : Nat) (h : l.length ≤ i) :
    ∃ k : Int, Elixir.Module.Types.Descr.«tuple_take_element/3» (Term.list l) (.integer i) (.atom "open") =
      .ok (.tuple #[.atom "term", .tuple #[.integer k, .atom "open",
        Term.list (l ++ List.replicate (i - l.length) (Term.atom "term"))]]) ∧
      KeyOk (.tuple #[.integer k, .atom "open", Term.list (l ++ List.replicate (i - l.length) (Term.atom "term"))]) := by
  obtain ⟨k, run, key⟩ := leaf_new_key "open" (Or.inl rfl) (l ++ List.replicate (i - l.length) (.atom "term"))
  refine ⟨k, ?_, key⟩
  have := do_take_short l [] i h
  simp [Elixir.Module.Types.Descr.«tuple_take_element/3», Term.list] at this ⊢
  simp [this, Erlang.erlang.«==/2», fill_list l i h, Elixir.Module.Types.Descr.«tuple_new/2», run]

section
variable {V : Type} {den : Term → V → Prop}

/-- Values of a literal, split at one of its elements. -/
theorem InT.split {c : Bool} : ∀ (l₁ : List Term) (x : Term) (l₂ : List Term) (v₁ : List V) (y : V) (v₂ : List V),
    l₁.length = v₁.length →
    (InT den c (l₁ ++ x :: l₂) (v₁ ++ y :: v₂) ↔ den x y ∧ InT den c (l₁ ++ l₂) (v₁ ++ v₂))
  | [], x, l₂, [], y, v₂, _ => Iff.rfl
  | [], _, _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, _, [], _, _, h => by simp at h
  | e :: l₁, x, l₂, z :: v₁, y, v₂, h => by
    have ih : InT den c (l₁ ++ x :: l₂) (v₁ ++ y :: v₂) ↔ den x y ∧ InT den c (l₁ ++ l₂) (v₁ ++ v₂) :=
      InT.split l₁ x l₂ v₁ y v₂ (by simpa using h)
    simp only [List.cons_append, InT, ih]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩

theorem InT.terms (hterm : ∀ y, den (.atom "term") y) {c : Bool} :
    ∀ (n : Nat) (w : List V), n = w.length → InT den c (List.replicate n (.atom "term")) w
  | 0, [], _ => trivial
  | n + 1, y :: w, h => ⟨hterm y, InT.terms hterm n w (by simpa using h)⟩
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem InT.open_any (hterm : ∀ y, den (.atom "term") y) :
    ∀ (n : Nat) (w : List V), n ≤ w.length → InT den Bool.false (List.replicate n (.atom "term")) w
  | 0, [], _ => trivial
  | 0, _ :: _, _ => rfl
  | n + 1, y :: w, h => ⟨hterm y, InT.open_any hterm n w (by simp at h; omega)⟩
  | _ + 1, [], h => by simp at h

/-- Values of an open literal shorter than an index, split at that index. -/
theorem InT.split_short (hterm : ∀ y, den (.atom "term") y) :
    ∀ (l : List Term) (v₁ : List V) (y : V) (v₂ : List V), l.length ≤ v₁.length →
      (InT den Bool.false l (v₁ ++ y :: v₂) ↔
        InT den Bool.false (l ++ List.replicate (v₁.length - l.length) (.atom "term")) (v₁ ++ v₂))
  | [], v₁, y, v₂, _ => by
    simp only [List.nil_append, List.length_nil, Nat.sub_zero]
    refine ⟨fun _ => InT.open_any hterm _ _ (by simp), fun _ => ?_⟩
    cases v₁ <;> exact rfl
  | e :: l, [], y, v₂, h => by simp at h
  | e :: l, z :: v₁, y, v₂, h => by
    have ih := InT.split_short hterm l v₁ y v₂ (by simpa using h)
    simp only [List.cons_append, InT, List.length_cons, Nat.add_sub_add_right, ih]

theorem InT.split_closed : ∀ {l : List Term} {v₁ : List V} {y : V} {v₂ : List V}, l.length ≤ v₁.length →
    ¬InT den Bool.true l (v₁ ++ y :: v₂) := by
  intro l v₁ y v₂ h h'
  have := h'.closed_length
  simp at this; omega

end

section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- Lines of tuple BDDs: a tag, element types, and negated literals. -/
def TLine (E : Term → Prop) (L : Term) : Prop :=
  ∃ (tag : String) (l negs : List Term), L = .tuple #[.atom tag, Term.list l, Term.list negs] ∧
    (tag = "open" ∨ tag = "closed") ∧ (∀ e ∈ l, E e) ∧ ∀ t ∈ negs, TupleLit E t

/-- Tuples of values in a line. -/
def InLine (den : Term → V → Prop) (L : Term) (v : List V) : Prop :=
  ∃ (tag : String) (l negs : List Term), L = .tuple #[.atom tag, Term.list l, Term.list negs] ∧
    InT den (tag == "closed") l v ∧ ∀ N ∈ negs, ¬LitSem den N v

theorem inLine_iff {tag : String} {l negs : List Term} {v : List V} :
    InLine den (.tuple #[.atom tag, Term.list l, Term.list negs]) v ↔
      InT den (tag == "closed") l v ∧ ∀ N ∈ negs, ¬LitSem den N v := by
  constructor
  · rintro ⟨tag', l', negs', e, h, hn⟩
    obtain ⟨e₁, e₂, e₃⟩ := tuple3_inj e
    simp only [Term.atom.injEq] at e₁
    rw [e₁, list_inj e₂, list_inj e₃]
    exact ⟨h, hn⟩
  · intro h; exact ⟨tag, l, negs, rfl, h⟩

/-- `tuple_bdd_to_dnf/4` lists the lines of a BDD: the values of the path through it, outside its negations, the
same lines at every call depth. -/
theorem dnf_tupleU (ops : ElemOk E K) (sem : ElemSem E K V den Safe) {ok : Term → Prop}
    {r : Term} (wr : Bdd ok r) (okT : ∀ t, ok t → TupleOk E t) :
    ∀ (acc : List Term) (pos : Term) (negs : List Term), TuplePos E pos → (∀ t ∈ negs, TupleLit E t) →
      ∃ lines : List Term, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "tuple")
          (Term.list acc) pos (Term.list negs) r (.map []) = .ok (Term.list (lines ++ acc))) ∧ (∀ L ∈ lines, TLine E L) ∧
        ∀ v, (∃ L ∈ lines, InLine den L v) ↔
          (InPos den pos v ∧ (∀ N ∈ negs, ¬LitSem den N v) ∧ eval (valT E den v) r = Bool.true) := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → TupleOk E t) →
    ∀ (acc : List Term) (pos : Term) (negs : List Term), TuplePos E pos → (∀ t ∈ negs, TupleLit E t) →
      ∃ lines : List Term, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "tuple")
          (Term.list acc) pos (Term.list negs) r (.map []) = .ok (Term.list (lines ++ acc))) ∧ (∀ L ∈ lines, TLine E L) ∧
        ∀ v, (∃ L ∈ lines, InLine den L v) ↔
          (InPos den pos v ∧ (∀ N ∈ negs, ¬LitSem den N v) ∧ eval (valT E den v) r = Bool.true))
    ?_ ?_ ?_ ?_ ok r wr okT
  · intro ok _ acc pos negs hp lits
    obtain ⟨tag, l, rfl, gt, el⟩ := hp
    refine ⟨[.tuple #[.atom tag, Term.list l, Term.list negs]], fun m _ => ?_, ?_, fun v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [Term.list]
    · intro L mL; simp at mL; subst mL; exact ⟨tag, l, negs, rfl, gt, el, lits⟩
    · simp [inLine_iff, inPos_iff]
  · intro ok _ acc pos negs _ _
    refine ⟨[], fun m _ => ?_, by simp, fun v => by simp⟩
    rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp
  · intro ok k x y okl okLit acc pos negs hp lits
    have hl := okLit _ okl
    rcases inter_semU ops sem.toElemSemOps hp hl.1 (.map []) with ⟨empty, none⟩ | ⟨pos', run, hp', sem'⟩
    · refine ⟨[], fun m hm => ?_, by simp, fun v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [line_inter_tuple, empty m hm]
      · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and, eval_leaf]
        intro hv _ e
        exact none v hv (valT_lit sem.toElemSemOps hl.1 e)
    obtain ⟨tag, l, rfl, gt, el⟩ := hp'
    refine ⟨[.tuple #[.atom tag, Term.list l, Term.list negs]], fun m hm => ?_, ?_, fun v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [line_inter_tuple, run m hm, Term.list]
    · intro L mL; simp at mL; subst mL; exact ⟨tag, l, negs, rfl, gt, el, lits⟩
    · simp only [List.mem_singleton, exists_eq_left, inLine_iff, eval_leaf, valT_iff sem.toElemSemOps hl.1]
      rw [← inPos_iff, sem' v]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit acc pos negs hp lits
    have hl := okLit _ okl
    have okLit' : ∀ t, Above ok lit t → TupleOk E t := fun t ht => okLit t ht.1
    obtain ⟨Lu, ru, tu, su⟩ := iu okLit' acc pos negs hp lits
    have lits' : ∀ t ∈ lit :: negs, TupleLit E t := fun t mt => by
      rcases List.mem_cons.mp mt with rfl | mt
      · exact hl.1
      · exact lits t mt
    obtain ⟨Lc, runC, tc, sc⟩ : ∃ Lc,
        (((∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_line_intersection/3» (D m) pos lit (.map []) =
            .ok (.atom "empty")) ∧ Lc = []) ∨
          ∃ tag2 l2, ∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_line_intersection/3» (D m) pos lit (.map []) =
              .ok (.tuple #[.atom tag2, Term.list l2]) ∧
            Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "tuple") (Term.list (Lu ++ acc))
              (.tuple #[.atom tag2, Term.list l2]) (Term.list negs) c (.map []) = .ok (Term.list (Lc ++ (Lu ++ acc)))) ∧
          (∀ L ∈ Lc, TLine E L) ∧
          ∀ v, (∃ L ∈ Lc, InLine den L v) ↔
            (InPos den pos v ∧ LitSem den lit v ∧ (∀ N ∈ negs, ¬LitSem den N v) ∧ eval (valT E den v) c = Bool.true) := by
      rcases inter_semU ops sem.toElemSemOps hp hl.1 (.map []) with ⟨empty, none⟩ | ⟨pos2, run, hp2, sem2⟩
      · exact ⟨[], Or.inl ⟨empty, rfl⟩, by simp, fun v => by
          simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
          exact fun hv hlit => absurd hlit (none v hv)⟩
      obtain ⟨Lc, rc, tc, sc⟩ := ic okLit' (Lu ++ acc) pos2 negs hp2 lits
      obtain ⟨tag2, l2, rfl, -⟩ := hp2
      refine ⟨Lc, Or.inr ⟨tag2, l2, fun m hm => ⟨run m hm, rc m hm⟩⟩, tc, fun v => ?_⟩
      rw [sc v, sem2 v]
      exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
    obtain ⟨Ld, rd, td, sd⟩ := idd okLit' (Lc ++ (Lu ++ acc)) pos (lit :: negs) hp lits'
    refine ⟨Ld ++ Lc ++ Lu, fun m hm => ?_, ?_, fun v => ?_⟩
    · have rd := rd m hm
      rw [list_cons] at rd
      rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]
      obtain ⟨tag, l, rfl, -⟩ := hp
      rcases runC with ⟨e, rfl⟩ | ⟨tag2, l2, e⟩
      · simp only [List.nil_append] at rd
        simp [line_inter_tuple, ru m hm, e m hm, rd]
      · simp [line_inter_tuple, ru m hm, (e m hm).1, (e m hm).2, rd]
    · intro L mL
      simp only [List.mem_append] at mL
      rcases mL with (mL | mL) | mL
      · exact td L mL
      · exact tc L mL
      · exact tu L mL
    · have split : (∃ L ∈ Ld ++ Lc ++ Lu, InLine den L v) ↔
          (∃ L ∈ Ld, InLine den L v) ∨ (∃ L ∈ Lc, InLine den L v) ∨ (∃ L ∈ Lu, InLine den L v) := by
        constructor
        · rintro ⟨L, mL, hL⟩
          simp only [List.mem_append] at mL
          rcases mL with (mL | mL) | mL
          · exact Or.inl ⟨L, mL, hL⟩
          · exact Or.inr (Or.inl ⟨L, mL, hL⟩)
          · exact Or.inr (Or.inr ⟨L, mL, hL⟩)
        · rintro (⟨L, mL, hL⟩ | ⟨L, mL, hL⟩ | ⟨L, mL, hL⟩) <;> exact ⟨L, by simp [mL], hL⟩
      rw [split, sd v, sc v, su v, eval_node]
      by_cases hlit : LitSem den lit v
      · have e : valT E den v lit = Bool.true := valT_true hl.1 hlit
        simp [e, hlit]
        exact ⟨fun h => h.elim (fun ⟨a, b, c⟩ => ⟨a, b, Or.inl c⟩) (fun ⟨a, b, c⟩ => ⟨a, b, Or.inr c⟩),
          fun ⟨a, b, c⟩ => c.elim (fun c => Or.inl ⟨a, b, c⟩) (fun c => Or.inr ⟨a, b, c⟩)⟩
      · have e : valT E den v lit = Bool.false := by
          cases h' : valT E den v lit
          · rfl
          · exact absurd (valT_lit sem.toElemSemOps hl.1 h') hlit
        simp [e, hlit]
        exact ⟨fun h => h.elim (fun ⟨a, b, c⟩ => ⟨a, b, Or.inr c⟩) (fun ⟨a, b, c⟩ => ⟨a, b, Or.inl c⟩),
          fun ⟨a, b, c⟩ => c.elim (fun c => Or.inr ⟨a, b, c⟩) (fun c => Or.inl ⟨a, b, c⟩)⟩

/-- `tuple_line_elements_empty?/2` finds an empty element, when there is one. -/
theorem elements_exact (ops : ElemOk E K) (sem : ElemSem E K V den Safe) (hS : Safe []) (l : List Term)
    (hl : ∀ e ∈ l, E e) : ∃ b, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2» (D m)
      (Term.list l) (.map []) = .ok (boolAtom b)) ∧ (b = Bool.false → ∀ e ∈ l, Full E K [] e) ∧
      (b = Bool.true → ∃ e ∈ l, ∀ y, ¬den e y) := by
  have each : ∀ e ∈ l, ∃ b, ∀ m', K ≤ m' →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m') e (.map []) = .ok (boolAtom b) :=
    fun e me => ops.empty (hl e me) []
  classical
  let res : Term → Bool := fun e => if h : e ∈ l then Classical.choose (each e h) else Bool.false
  have hres : ∀ e ∈ l, ∀ m', K ≤ m' →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m') e (.map []) = .ok (boolAtom (res e)) := by
    intro e me m' h
    simp only [res, dite_eq_left me]
    exact Classical.choose_spec (each e me) m' h
  refine ⟨l.any res, fun m hm => ?_, fun no e me => ⟨hl e me, fun m' h => ?_⟩, fun yes => ?_⟩
  · obtain ⟨n, rfl, hn⟩ := succ_of_le hm
    simp only [Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2»]
    refine any_list _ _ _ _ res l fun x mx => ?_
    rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_line_elements_empty?/2-fun-0-/1».pure]
    simp only [Elixir.Module.Types.Descr.«-tuple_line_elements_empty?/2-fun-0-/2»]
    exact hres x mx n hn
  · have := List.any_eq_false.mp no e me
    rw [hres e me m' h]
    simp_all [boolAtom]
  · obtain ⟨e, me, he⟩ := List.any_eq_true.mp yes
    refine ⟨e, me, fun y hy => ?_⟩
    have := (sem.empty (hl e me) hS (Nat.le_refl K) (hres e me K (Nat.le_refl K))).mp he
    exact this y hy

/-- Lines either hold a tuple of values or are empty. -/
theorem line_keep (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSem E K V den Safe) (hS : Safe []) {L : Term}
    (hL : TLine E L) : ∃ keep : Bool, (∀ m acc, K + 2 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-tuple_bdd_to_dnf_with_negations/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep then .cons L acc else acc)) ∧ (keep = Bool.true ↔ ∃ v, InLine den L v) := by
  obtain ⟨tag, l, negs, rfl, gt, el, lits⟩ := hL
  obtain ⟨b, check, full, empty⟩ := elements_exact ops sem hS l el
  cases b
  · have full := full rfl
    by_cases ex : ∃ v, InLine den (.tuple #[.atom tag, Term.list l, Term.list negs]) v
    · refine ⟨Bool.true, fun m acc hm => ?_, by simp [ex]⟩
      obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 1 + 1 ≤ m by omega)
      obtain ⟨v, hvL⟩ := ex
      obtain ⟨hv, hn'⟩ := inLine_iff.mp hvL
      have f := line_false ops dops sem.sound (m := n) (by omega) [] hS negs lits (tag == "closed") l el v hv hn'
      rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_bdd_to_dnf_with_negations/1-fun-0-/2».pure]
      rcases gt with rfl | rfl <;>
        simp_all [Elixir.Module.Types.Descr.«-tuple_bdd_to_dnf_with_negations/1-fun-0-/2»,
          Elixir.Module.Types.Descr.«tuple_line_negs_empty?/3», check n (by omega), Lynx.Except.orElse, Lynx.Term.isMember]
    · refine ⟨Bool.false, fun m acc hm => ?_, by simp [ex]⟩
      obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 1 + 1 ≤ m by omega)
      have t := line_complete ops dops sem (m := n) (by omega) [] hS negs lits (tag == "closed") l full
        fun v hv => Classical.byContradiction fun none => ex ⟨v, inLine_iff.mpr ⟨hv, fun N mN hN => none ⟨N, mN, hN⟩⟩⟩
      rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_bdd_to_dnf_with_negations/1-fun-0-/2».pure]
      rcases gt with rfl | rfl <;>
        simp_all [Elixir.Module.Types.Descr.«-tuple_bdd_to_dnf_with_negations/1-fun-0-/2»,
          Elixir.Module.Types.Descr.«tuple_line_negs_empty?/3», check n (by omega), Lynx.Except.orElse, Lynx.Term.isMember]
  · obtain ⟨e, me, he⟩ := empty rfl
    refine ⟨Bool.false, fun m acc hm => ?_, ?_⟩
    · obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 1 + 1 ≤ m by omega)
      rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_bdd_to_dnf_with_negations/1-fun-0-/2».pure]
      simp [Elixir.Module.Types.Descr.«-tuple_bdd_to_dnf_with_negations/1-fun-0-/2», check n (by omega),
        Lynx.Except.orElse, Lynx.Term.isMember]
    · simp only [Bool.false_eq_true, false_iff, not_exists]
      intro v hv
      obtain ⟨hv, -⟩ := inLine_iff.mp hv
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem me
      obtain ⟨v₁, y, v₂, -, -, hy, -⟩ := (InT.mid l₁ e l₂).mp hv
      exact he y hy

/-- Folds whose steps compute a function of the element and the accumulator. -/
theorem foldl1_det {K : Nat} (f : Term) (g : Term → Term → Term) :
    ∀ l : List Term, (∀ x ∈ l, ∀ a m, K ≤ m → (D m).pure f #[x, a] = .ok (g x a)) →
      ∀ acc m, K ≤ m → Erlang.lists.«foldl_1/3» (D m) f acc (Term.list l) = .ok (l.foldl (fun a x => g x a) acc) := by
  intro l
  induction l with
  | nil => intro _ acc m _; simp [Erlang.lists.«foldl_1/3»]
  | cons x xs ih =>
    intro step acc m hm
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only at ih ⊢
    simp only [step x List.mem_cons_self acc m hm, Lynx.Except.ok_bind, List.foldl_cons]
    exact ih (fun y my => step y (List.mem_cons_of_mem _ my)) _ m hm

theorem foldl_det {K : Nat} (mo nm : String) (caps : Array Term) (g : Term → Term → Term) (l : List Term)
    (step : ∀ x ∈ l, ∀ a m, K ≤ m → (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok (g x a)) (acc : Term) {m : Nat}
    (hm : K ≤ m) : Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) =
      .ok (l.foldl (fun a x => g x a) acc) := by
  have := foldl1_det (.function false mo nm 2 caps) g l step acc m hm
  cases l with
  | nil => simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at this
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using this

theorem foldl_filter (keep : Term → Bool) : ∀ (l acc : List Term),
    l.foldl (fun a x => if keep x then Term.cons x a else a) (Term.list acc) = Term.list ((l.filter keep).reverse ++ acc)
  | [], acc => by simp
  | x :: l, acc => by
    have ih := foldl_filter keep l
    cases h : keep x
    · simp [h, ih]
    · have := ih (x :: acc)
      simp only [Term.list] at this
      simp [h, this]

/-- Folds whose steps keep a relation between the elements folded so far and the accumulator. -/
theorem foldl1_rel {K : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, x ∈ l → R pre a → ∃ a', R (pre ++ [x]) a' ∧ ∀ m, K ≤ m → (D m).pure f #[x, a] = .ok a') :
    ∀ (rest pre : List Term) acc, (∀ x ∈ rest, x ∈ l) → R pre acc →
      ∃ r, R (pre ++ rest) r ∧ ∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro pre acc _ h; exact ⟨acc, by simpa using h, fun m _ => by simp [Erlang.lists.«foldl_1/3»]⟩
  | cons x xs ih =>
    intro pre acc sub h
    obtain ⟨a', h', run⟩ := step pre x acc (sub x List.mem_cons_self) h
    obtain ⟨r, hr, rest⟩ := ih (pre ++ [x]) a' (fun y my => sub y (List.mem_cons_of_mem _ my)) h'
    refine ⟨r, by simpa using hr, fun m hm => ?_⟩
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only at rest ⊢
    simp only [run m hm, Lynx.Except.ok_bind]
    exact rest m hm

theorem foldl_rel {K : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, x ∈ l → R pre a → ∃ a', R (pre ++ [x]) a' ∧ ∀ m, K ≤ m →
      (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ ∀ m, K ≤ m → Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldl1_rel (.function false mo nm 2 caps) R l step l [] acc (fun _ h => h) h
  refine ⟨r, by simpa using hr, fun m hm => ?_⟩
  have := run m hm
  cases l with
  | nil =>
    have e : acc = r := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using this
    subst e
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at this
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using this

theorem foldl1_rel_atB {m : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      (D m).pure f #[x, a] = .ok a') :
    ∀ (rest pre : List Term) acc, pre ++ rest = l → R pre acc →
      ∃ r, R (pre ++ rest) r ∧ Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro pre acc _ h; exact ⟨acc, by simpa using h, by simp [Erlang.lists.«foldl_1/3»]⟩
  | cons x xs ih =>
    intro pre acc e h
    obtain ⟨a', h', run⟩ := step pre x acc ⟨xs, e⟩ h
    obtain ⟨r, hr, rest⟩ := ih (pre ++ [x]) a' (by simpa using e) h'
    refine ⟨r, by simpa using hr, ?_⟩
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only at rest ⊢
    simp only [run, Lynx.Except.ok_bind]
    exact rest

/-- Folds at a call depth whose steps keep a relation between the elements folded so far and the accumulator, knowing
the elements still to fold. -/
theorem foldl_rel_atB {m : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldl1_rel_atB (.function false mo nm 2 caps) R l step l [] acc (by simp) h
  refine ⟨r, by simpa using hr, ?_⟩
  cases l with
  | nil =>
    have e : acc = r := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run
    subst e
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at run
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run

/-- Folds at a call depth whose steps keep a relation between the elements folded so far and the accumulator. -/
theorem foldl_rel_at {m : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, x ∈ l → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r :=
  foldl_rel_atB mo nm caps R l (fun pre x a ⟨rest, e⟩ hr => step pre x a (by rw [← e]; simp) hr) acc h

/-- Booleans exact for one proposition at every call depth from a bound are the same at all of them. -/
theorem bool_unif {f : Nat → Except Exception Term} {K : Nat} {Q : Prop}
    (h : ∀ m, K ≤ m → ∃ b : Bool, f m = .ok (boolAtom b) ∧ (b = Bool.true ↔ Q)) :
    ∃ b : Bool, (∀ m, K ≤ m → f m = .ok (boolAtom b)) ∧ (b = Bool.true ↔ Q) := by
  classical
  refine ⟨decide Q, fun m hm => ?_, by simp⟩
  obtain ⟨b, r, s⟩ := h m hm
  rw [r]
  cases b <;> by_cases q : Q <;> simp_all

theorem foldl1_rel_atBU {K : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      ∀ m, K ≤ m → (D m).pure f #[x, a] = .ok a') :
    ∀ (rest pre : List Term) acc, pre ++ rest = l → R pre acc →
      ∃ r, R (pre ++ rest) r ∧ ∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro pre acc _ h; exact ⟨acc, by simpa using h, fun m _ => by simp [Erlang.lists.«foldl_1/3»]⟩
  | cons x xs ih =>
    intro pre acc e h
    obtain ⟨a', h', run⟩ := step pre x acc ⟨xs, e⟩ h
    obtain ⟨r, hr, rest⟩ := ih (pre ++ [x]) a' (by simpa using e) h'
    refine ⟨r, by simpa using hr, fun m hm => ?_⟩
    have rest := rest m hm
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only at rest ⊢
    simp only [run m hm, Lynx.Except.ok_bind]
    exact rest

/-- Folds whose steps keep a relation between the elements folded so far and the accumulator, knowing the elements
still to fold, with the same steps at every call depth from `K`. -/
theorem foldl_rel_atBU {K : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      ∀ m, K ≤ m → (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ ∀ m, K ≤ m → Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldl1_rel_atBU (.function false mo nm 2 caps) R l step l [] acc (by simp) h
  refine ⟨r, by simpa using hr, fun m hm => ?_⟩
  have run := run m hm
  cases l with
  | nil =>
    have e : acc = r := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run
    subst e
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at run
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run

theorem foldl1_lists_at {m : Nat} (f : Term) (h : Term → List Term) :
    ∀ l : List Term, (∀ x ∈ l, ∀ (A : List Term), (D m).pure f #[x, Term.list A] = .ok (Term.list (h x ++ A))) →
      ∀ A, Erlang.lists.«foldl_1/3» (D m) f (Term.list A) (Term.list l) =
        .ok (Term.list (l.reverse.flatMap h ++ A)) := by
  intro l
  induction l with
  | nil => intro _ A; simp [Erlang.lists.«foldl_1/3»]
  | cons x xs ih =>
    intro step A
    rw [Erlang.lists.«foldl_1/3».eq_def]
    have tail := ih (fun y my => step y (List.mem_cons_of_mem _ my)) (h x ++ A)
    simp only at tail step ⊢
    simp only [step x List.mem_cons_self A, Lynx.Except.ok_bind]
    simpa using tail

/-- Folds at a call depth whose steps prepend a list to the accumulator. -/
theorem foldl_lists_at {m : Nat} (mo nm : String) (caps : Array Term) (h : Term → List Term) (l : List Term)
    (step : ∀ x ∈ l, ∀ (A : List Term),
      (D m).pure (.function false mo nm 2 caps) #[x, Term.list A] = .ok (Term.list (h x ++ A))) (A : List Term) :
    Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) (Term.list A) (Term.list l) =
      .ok (Term.list (l.reverse.flatMap h ++ A)) := by
  have := foldl1_lists_at (.function false mo nm 2 caps) h l step A
  cases l with
  | nil => simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at this
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using this

/-- Folds whose steps prepend a list to the accumulator. -/
theorem foldl1_lists {K : Nat} (f : Term) (h : Term → List Term) :
    ∀ l : List Term, (∀ x ∈ l, ∀ (A : List Term) m, K ≤ m → (D m).pure f #[x, Term.list A] = .ok (Term.list (h x ++ A))) →
      ∀ A m, K ≤ m → Erlang.lists.«foldl_1/3» (D m) f (Term.list A) (Term.list l) =
        .ok (Term.list (l.reverse.flatMap h ++ A)) := by
  intro l
  induction l with
  | nil => intro _ A m _; simp [Erlang.lists.«foldl_1/3»]
  | cons x xs ih =>
    intro step A m hm
    rw [Erlang.lists.«foldl_1/3».eq_def]
    have tail := ih (fun y my => step y (List.mem_cons_of_mem _ my)) (h x ++ A) m hm
    simp only at tail step ⊢
    simp only [step x List.mem_cons_self A m hm, Lynx.Except.ok_bind]
    simpa using tail

theorem foldl_lists {K : Nat} (mo nm : String) (caps : Array Term) (h : Term → List Term) (l : List Term)
    (step : ∀ x ∈ l, ∀ (A : List Term) m, K ≤ m →
      (D m).pure (.function false mo nm 2 caps) #[x, Term.list A] = .ok (Term.list (h x ++ A))) (A : List Term) {m : Nat}
    (hm : K ≤ m) : Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) (Term.list A) (Term.list l) =
      .ok (Term.list (l.reverse.flatMap h ++ A)) := by
  have := foldl1_lists (.function false mo nm 2 caps) h l step A m hm
  cases l with
  | nil => simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at this
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using this

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Pairs of an element type and a tuple type, as tuples split at an index. -/
def PairOk (E : Term → Prop) (p : Term) : Prop := ∃ f b, p = .tuple #[f, b] ∧ E f ∧ TField E b

/-- A value and the remaining tuple of values in a pair. -/
def PairIn (E : Term → Prop) (den : Term → V → Prop) (p : Term) (y : V) (w : List V) : Prop :=
  ∃ f b, p = .tuple #[f, b] ∧ den f y ∧ denTF E den b w = Bool.true

theorem pairIn_iff {f b : Term} {y : V} {w : List V} :
    PairIn E den (.tuple #[f, b]) y w ↔ den f y ∧ denTF E den b w = Bool.true := by
  constructor
  · rintro ⟨f', b', e, h₁, h₂⟩
    simp only [Term.tuple.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨h₁, h₂⟩
  · intro h; exact ⟨f, b, rfl, h⟩

theorem tleaf_field {k : Int} {tag : String} {l : List Term} (g : tag = "open" ∨ tag = "closed") (hl : ∀ e ∈ l, E e)
    (key : KeyOk (.tuple #[.integer k, .atom tag, Term.list l])) : TField E (.tuple #[.integer k, .atom tag, Term.list l]) := by
  by_cases top : tag = "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    exact Or.inl ⟨k, rfl⟩
  · refine Or.inr (Bdd.leaf_iff.mpr ⟨⟨⟨k, tag, l, rfl, g, hl⟩, ?_⟩, key⟩)
    rintro ⟨k', e⟩
    obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
    simp only [Term.atom.injEq] at e₂
    cases l with
    | nil => exact top ⟨e₂, rfl⟩
    | cons _ _ => simp [Term.list] at e₃

open Classical in
/-- The pair a negated literal splits into at an index, if any. -/
noncomputable def splitH (i : Nat) (N : Term) : List Term :=
  match N with
  | .tuple ⟨[_, tag, els]⟩ =>
    match Elixir.Module.Types.Descr.«tuple_take_element/3» els (.integer i) tag with
    | .ok r => if r = .atom "empty" then [] else [r]
    | .error _ => []
  | _ => []

/-- The union of the tuple types of pairs. -/
theorem union_pairs (P : List Term) (hP : ∀ p ∈ P, PairOk E p) :
    ∃ u, TField E u ∧ (∀ w, denTF E den u w = Bool.true ↔ ∃ p ∈ P, ∃ f b, p = .tuple #[f, b] ∧ denTF E den b w = Bool.true) ∧
      ∀ m, Erlang.lists.«foldl/3» (D m)
        (.function false "Elixir.Module.Types.Descr" "-tuple_pair_projection_keeps_full_fst?/2-fun-0-" 2 #[])
        (.atom "bdd_bot") (Term.list P) = .ok u := by
  obtain ⟨u, ⟨tu, su⟩, run⟩ := foldl_rel (K := 0) "Elixir.Module.Types.Descr" "-tuple_pair_projection_keeps_full_fst?/2-fun-0-" #[]
    (fun pre a => TField E a ∧ ∀ w, denTF E den a w = Bool.true ↔
      ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ denTF E den b w = Bool.true) P
    (fun pre x a mx ⟨ta, sa⟩ => by
      obtain ⟨f, b, rfl, -, fb⟩ := hP x mx
      obtain ⟨r, run, tr, sr, -⟩ := tuple_union_lh (den := den) fb ta
      refine ⟨r, ⟨tr, fun w => ?_⟩, fun m _ => ?_⟩
      · rw [sr, Bool.or_eq_true, sa]
        constructor
        · rintro (h | ⟨p, mp, h⟩)
          · exact ⟨_, by simp, f, b, rfl, h⟩
          · exact ⟨p, by simp [mp], h⟩
        · rintro ⟨p, mp, f', b', e, h⟩
          simp only [List.mem_append, List.mem_singleton] at mp
          rcases mp with mp | rfl
          · exact Or.inr ⟨p, mp, f', b', e, h⟩
          · simp only [Term.tuple.injEq] at e
            obtain ⟨rfl, rfl, -⟩ := e
            exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_pair_projection_keeps_full_fst?/2-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-tuple_pair_projection_keeps_full_fst?/2-fun-0-/2»] using run)
    (.atom "bdd_bot") ⟨Or.inr Bdd.bot, fun w => by simp [denTF_bot]⟩
  exact ⟨u, tu, su, fun m => run m (Nat.zero_le _)⟩

/-- A value and a remaining tuple of values in some pair. -/
def InPairs (E : Term → Prop) (den : Term → V → Prop) (Q : List Term) (y : V) (w : List V) : Prop :=
  ∃ p ∈ Q, PairIn E den p y w

/-- Lists of pairs whose element types have values. -/
def QF (den : Term → V → Prop) (Q : List Term) : Prop := ∀ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ ∃ y, den f y

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem fetch_step_pos (d : Dispatcher) (tag : String) (l lines : List Term) (i : Nat) (ea : Term) (ob : Bool)
    (nh : ¬(ea = .atom "term" ∧ ob = Bool.true)) {descr u : Term} {o : Bool}
    (hfe : Elixir.Module.Types.Descr.«tuple_fetch_element/3» (Term.list l) (.integer i) (.atom tag) =
      .ok (.tuple #[descr, boolAtom o]))
    (hu : Elixir.Module.Types.Descr.«opt_union/2» d descr ea = .ok u) :
    Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» d (Term.list (.tuple #[.atom tag, Term.list l, Term.list []] :: lines))
      (.integer i) (.tuple #[ea, boolAtom ob]) =
    Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» d (Term.list lines) (.integer i) (.tuple #[u, boolAtom (o || ob)]) := by
  rw [Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3».eq_def]
  simp only [Term.list]
  split
  all_goals first
    | (exfalso; simp_all [boolAtom]; done)
    | skip
  · rename_i hx heq₁ heq₂
    simp only [Term.cons.injEq, Term.tuple.injEq] at heq₁ heq₂
    obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := heq₁
    obtain ⟨rfl, rfl⟩ := heq₂
    cases o <;> cases ob <;> simp [hfe, hu, Lynx.Except.orElse, boolAtom]
  · rename_i h₁ h₂ h₃ h₄
    exact (h₃ _ _ _ _ _ rfl rfl).elim

theorem fetch_step_negs (d : Dispatcher) (tag : String) (l negs lines : List Term) (i : Nat) (ea : Term) (ob : Bool)
    (nh : ¬(ea = .atom "term" ∧ ob = Bool.true)) (nn : negs ≠ []) {res next : Term}
    (ht : Elixir.Module.Types.Descr.«tuple_take_element/3» (Term.list l) (.integer i) (.atom tag) = .ok res)
    (hn : (res = .atom "empty" ∧ next = .tuple #[ea, boolAtom ob]) ∨
      ∃ value rest u, res = .tuple #[value, rest] ∧ Elixir.Module.Types.Descr.«opt_union/2» d value ea = .ok u ∧
        ((Term.equal (Term.fuel u ea) u ea = Bool.true ∧ next = .tuple #[ea, boolAtom ob]) ∨
          (Term.equal (Term.fuel u ea) u ea = Bool.false ∧ ∃ P s,
            Elixir.Module.Types.Descr.«tuple_split_negative_pairs/2» d (Term.list negs) (.integer i) = .ok (Term.list P) ∧
            Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_fst?/2» d (Term.list P) rest = .ok (boolAtom s) ∧
            ((s = Bool.true ∧ next = .tuple #[u, boolAtom ob]) ∨ (s = Bool.false ∧ ∃ Q descr,
              Elixir.Module.Types.Descr.«tuple_project_negative_pairs/3» d (Term.list P) value rest = .ok (Term.list Q) ∧
              Erlang.lists.«foldl/3» d (.function false "Elixir.Module.Types.Descr" "-tuple_bdd_fetch_lines/3-fun-0-" 2 #[])
                ea (Term.list Q) = .ok descr ∧ next = .tuple #[descr, boolAtom ob]))))) :
    Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» d (Term.list (.tuple #[.atom tag, Term.list l, Term.list negs] :: lines))
      (.integer i) (.tuple #[ea, boolAtom ob]) =
    Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» d (Term.list lines) (.integer i) next := by
  have nnil : Term.list negs ≠ .nil := by cases negs <;> simp_all [Term.list]
  rw [Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3».eq_def]
  simp only [Term.list] at nnil ⊢
  split
  all_goals first
    | (exfalso; simp_all [boolAtom]; done)
    | skip
  · rename_i hx hneg heq₁ heq₂
    simp only [Term.cons.injEq, Term.tuple.injEq] at heq₁ heq₂
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq₁
    obtain ⟨rfl, rfl⟩ := heq₂
    rcases hn with ⟨rfl, rfl⟩ | ⟨value, rest, u, rfl, hu, ⟨he, rfl⟩ | ⟨he, P, s, hs, hk, hv⟩⟩
    · simp [ht]
    · have he' : Term.compare (Term.fuel u ea) u ea = .eq := (Term.equal_iff _ _ _).mp he
      simp [ht, hu, Erlang.erlang.«==/2», he', Term.true]
    · have he' : Term.compare (Term.fuel u ea) u ea ≠ .eq := fun h => by
        rw [(Term.equal_iff _ _ _).mpr h] at he; cases he
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, Q, descr, hq, hf, rfl⟩
      · simp [ht, hu, Erlang.erlang.«==/2», he', Term.false, hs, hk, Lynx.Term.isMember, boolAtom]
      · simp [ht, hu, Erlang.erlang.«==/2», he', Term.false, hs, hk, hq, hf, Lynx.Term.isMember, boolAtom]
  · rename_i h₁ h₂ h₃ h₄
    exact (h₄ _ _ _ _ _ _ rfl rfl).elim

section
variable {V : Type} {den : Term → V → Prop}

theorem InT.open_append : ∀ {l : List Term} {v : List V} (w : List V), InT den Bool.false l v →
    InT den Bool.false l (v ++ w)
  | [], [], [], _ => trivial
  | [], [], _ :: _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, w, h => ⟨h.1, InT.open_append w h.2⟩

theorem InT.open_ext : ∀ {l : List Term} {v : List V} (extra : List V), InT den Bool.false l v →
    InT den Bool.false l (v ++ extra)
  | [], _, _, _ => InT.open_nil _
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, extra, h => ⟨h.1, InT.open_ext extra h.2⟩

theorem InT.open_length : ∀ {l : List Term} {v : List V}, InT den Bool.false l v → l.length ≤ v.length
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => Nat.succ_le_succ (InT.open_length h.2)

theorem InT.open_take : ∀ {l : List Term} {v : List V}, InT den Bool.false l v → InT den Bool.false l (v.take l.length)
  | [], [], _ => trivial
  | [], _ :: _, _ => trivial
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => ⟨h.1, InT.open_take h.2⟩

/-- Values at an index of the tuples of a line. -/
def LongIn (den : Term → V → Prop) (L : Term) (i : Nat) (y : V) : Prop :=
  ∃ v₁ v₂, List.length v₁ = i ∧ InLine den L (v₁ ++ y :: v₂)

/-- Lines holding tuples without an index. -/
def ShortIn (den : Term → V → Prop) (L : Term) (i : Nat) : Prop := ∃ v, InLine den L v ∧ List.length v ≤ i

end

theorem fetch_nil (d : Dispatcher) (i : Nat) (acc : Term) :
    Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» d (Term.list []) (.integer i) acc = .ok acc := by
  rw [Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3».eq_def]
  simp only [Term.list]
  split <;> simp_all

theorem fetch_halt (d : Dispatcher) (lines : Term) (i : Nat) :
    Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» d lines (.integer i) (.tuple #[.atom "term", .atom "true"]) =
      .ok (.tuple #[.atom "term", .atom "true"]) := by
  rw [Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3».eq_def]
  rfl

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem ge_ints (a b : Nat) : Erlang.erlang.«>=/2» (.integer (a : Int)) (.integer (b : Int)) =
    .ok (boolAtom (decide (b ≤ a))) := by
  by_cases h : b ≤ a <;> simp [Erlang.erlang.«>=/2», h, boolAtom, Int.isGE_compare] <;> omega

theorem pos2_ne (b : Term) {n : Nat} (hn : 1 ≤ n) :
    Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/2» b (.integer n) =
      Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/3» b (.integer n) (.atom "false") := by
  unfold Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/2»
  split
  · rename_i h; simp at h; omega
  · rfl

theorem inT_terms_iff (hterm : ∀ y, den (.atom "term") y) (n : Nat) (v : List V) :
    InT den Bool.false (List.replicate n (.atom "term")) v ↔ n ≤ v.length :=
  ⟨fun h => by simpa using h.length_le, InT.open_any hterm n v⟩

theorem inT_nonempty {c : Bool} : ∀ {l : List Term} {v : List V}, InT den c l v → ∀ e ∈ l, ∃ y, den e y
  | [], _, _, e, me => by simp at me
  | _ :: _, [], h, _, _ => by simp [InT] at h
  | x :: l, y :: v, h, e, me => by
    simp only [InT] at h
    rcases List.mem_cons.mp me with rfl | me
    · exact ⟨y, h.1⟩
    · exact inT_nonempty h.2 e me

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {t : Term} {n : Nat}

/-- Tuples of values in the tuple field of a map. -/
def TT (t : Term) (n : Nat) (X : List (Term × Term)) (w : List (level t n).V) : Prop :=
  ∃ b, mapLookup X (.atom "tuple") = some b ∧ denTF (level t n).E (level t n).den b w = Bool.true

/-- The point of the next level of a tuple of values. -/
noncomputable def tpt (w : List (level t n).V) : PN t n :=
  ⟨("tuple", (0, .nil, valT (level t n).E (level t n).den w)), by simp [names],
    ⟨valT_resp w, fun h => by simp at h, fun h => by simp at h, fun _ => ⟨w, rfl⟩,
      fun h => by simp at h, fun h => by simp at h⟩⟩


/-- A map without its tuple field. -/
def rmT (X : List (Term × Term)) : List (Term × Term) :=
  X.filter fun entry => !decide (compareExact (fuel (.atom "tuple") entry.1) (.atom "tuple") entry.1 = .eq)

theorem lookup_rmT (X : List (Term × Term)) (name : String) :
    mapLookup (rmT X) (.atom name) = if name = "tuple" then none else mapLookup X (.atom name) := by
  simp only [rmT, mapLookup_remove]
  by_cases h : name = "tuple" <;> simp [h]

/-- `open_tuple/1` of static element types is the open tuple literal of them. -/
theorem open_tuple_run (l : List Term) (hl : ∀ e ∈ l, Static e) : ∃ k : Int,
    Elixir.Module.Types.Descr.«open_tuple/1» (Term.list l) =
      .ok (.map [(.atom "tuple", .tuple #[.integer k, .atom "open", Term.list l])]) ∧
    KeyOk (.tuple #[.integer k, .atom "open", Term.list l]) := by
  obtain ⟨se, run⟩ := descr_fields l hl [] [] Bool.false
  obtain ⟨k, leaf, key⟩ := leaf_new_key "open" (Or.inl rfl) l
  refine ⟨k, ?_, key⟩
  have rev : Erlang.lists.«reverse/1» (Term.list l.reverse) = .ok (Term.list l) := by
    simpa using reverse1_list l.reverse
  simp only [Term.list, List.append_nil, boolAtom_false] at run
  simp_all [Elixir.Module.Types.Descr.«open_tuple/1», Elixir.Module.Types.Descr.«open_tuple/2»,
    Elixir.Module.Types.Descr.«tuple_descr/2», Elixir.Module.Types.Descr.«tuple_descr_static/2»,
    Elixir.Module.Types.Descr.«tuple_new/2»]

/-- The top tuple type, as `tuple/0` builds it. -/
theorem tupleTop_de : DE (level t n).E (.map [(.atom "tuple", .tuple #[.integer 61102469, .atom "open", .nil])]) :=
  fused_de (l := []) (Or.inl rfl) (by simp) fun k tag l e => by
    obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
    simp only [Term.atom.injEq] at e₂
    subst e₂
    have : l = [] := by cases l <;> simp_all [Term.list]
    exact ⟨fun h => by simp at h, fun _ h => absurd this h⟩

theorem tupleTop_den (v : PN t n) :
    denD (.map [(.atom "tuple", .tuple #[.integer 61102469, .atom "open", .nil])]) v ↔ v.1.1 = "tuple" := by
  rw [denD_map]
  by_cases h : v.1.1 = "tuple"
  · simp [mapLookup, h, dn_tuple, denO_top]
  · simp [mapLookup, h, dn_none]

/-- A point of the next level outside every tuple type. -/
def bitPt : PN t n := ⟨("bitmap", (0, .nil, fun _ => Bool.false)), by simp [names],
  ⟨resp_const _, fun _ => by simp, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h,
    fun h => by simp at h⟩⟩

theorem lt_zero_false (i : Nat) : Erlang.erlang.«</2» (.integer (i : Int)) (.integer 0) = .ok (.atom "false") := by
  have : ¬(i : Int) < 0 := by omega
  simp [Erlang.erlang.«</2», Int.compare_eq_lt, this]


theorem fetch_neg (d : Dispatcher) (a : Term) {z : Int} (h : z < 0) :
    Elixir.Module.Types.Descr.«tuple_fetch/2» d a (.integer z) = .ok (.atom "badindex") := by
  rw [Elixir.Module.Types.Descr.«tuple_fetch/2».eq_def]
  simp [Erlang.erlang.«</2», Int.compare_eq_lt, h]

theorem fetch_term (d : Dispatcher) (i : Nat) :
    Elixir.Module.Types.Descr.«tuple_fetch/2» d (.atom "term") (.integer i) = .ok (.atom "badtuple") := by
  rw [Elixir.Module.Types.Descr.«tuple_fetch/2».eq_def]
  simp

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Fetching keys of map types: map literals split at a key. -/

/-- Fields without a key. -/
def eraseKey (a : String) (l : List (Term × Term)) : List (Term × Term) :=
  l.filter fun e => !decide (compareExact (fuel (.atom a) e.1) (.atom a) e.1 = .eq)

theorem lookup_eraseKey (a s : String) (l : List (Term × Term)) :
    mapLookup (eraseKey a l) (.atom s) = if s = a then none else mapLookup l (.atom s) := by
  simp only [eraseKey, mapLookup_remove]
  by_cases h : s = a <;> simp [h]

theorem eraseKey_of_absent {a : String} {l : List (Term × Term)} (h : ∀ e ∈ l, e.1 ≠ .atom a) : eraseKey a l = l :=
  List.filter_eq_self.mpr fun e me => by
    have : ¬compareExact (fuel (.atom a) e.1) (.atom a) e.1 = .eq := fun c => h e me ((atom_compareExact_eq a e.1).mp c)
    simp [this]

section
variable {E : Term → Prop}

theorem fieldsV_eraseKey {a : String} {l : List (Term × Term)} (sl : FieldsV E l) : FieldsV E (eraseKey a l) :=
  ⟨fun e me => sl.1 e (List.mem_filter.mp me).1, sl.2.filter _⟩

/-- `orddict:take/2` on the fields of value maps. -/
theorem take_val (a : String) : ∀ {l : List (Term × Term)}, FieldsV E l → ∀ (acc : List (Term × Term)),
    Erlang.orddict.«take_1/3» (.atom a) (fieldsTerm l) (fieldsTerm acc) =
      match mapLookup l (.atom a) with
      | some f => .ok (.tuple #[f, fieldsTerm (acc.reverse ++ eraseKey a l)])
      | none => .ok (.atom "error")
  | [], _, acc => by rw [Erlang.orddict.«take_1/3».eq_def]; simp [fieldsTerm, Term.list, mapLookup]
  | (k, v) :: t, sl, acc => by
    obtain ⟨b, rfl⟩ := (sl.1 _ List.mem_cons_self).1
    have st := fieldsV_tail sl
    have hd := fieldsV_head sl
    rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
    · have ne : b ≠ a := by
        rintro rfl; rw [compare_self] at cmp; cases cmp
      have none : mapLookup t (.atom a) = Option.none := lookup_none fun e me eq => by
        have := cmp_lt_trans cmp (hd e me)
        rw [eq, compare_self] at this; cases this
      rw [Erlang.orddict.«take_1/3».eq_def, lookup_cons_atom, ite_eq_right ne, none]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp]
    · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
      subst ab
      have absent : ∀ e ∈ t, e.1 ≠ .atom a := fun e me eq => by
        have := hd e me; rw [eq, compare_self] at this; cases this
      have er : eraseKey a ((.atom a, v) :: t) = t := by
        have := eraseKey_of_absent absent
        simp only [eraseKey, List.filter_cons] at this ⊢
        simp [this]
      rw [Erlang.orddict.«take_1/3».eq_def, lookup_cons_atom, ite_eq_left rfl, er]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», reverse_list]
    · have ne : b ≠ a := by
        rintro rfl; rw [compare_self] at cmp; cases cmp
      have ih := take_val a st ((.atom b, v) :: acc)
      have er : eraseKey a ((.atom b, v) :: t) = (.atom b, v) :: eraseKey a t := by
        simp [eraseKey, List.filter_cons]
        exact fun h => ne h.symm
      rw [Erlang.orddict.«take_1/3».eq_def, lookup_cons_atom, ite_eq_right ne, er]
      simp only [fieldsTerm, List.map_cons, Term.list] at ih ⊢
      simp [Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, ih]

end

theorem eraseKey_none {a : String} {l : List (Term × Term)} (h : mapLookup l (.atom a) = none) : eraseKey a l = l :=
  List.filter_eq_self.mpr fun e me => by
    have : ¬compareExact (fuel (.atom a) e.1) (.atom a) e.1 = .eq := fun c => by
      have := (mapLookup_isSome l (.atom a)).mpr ⟨e, me, c⟩
      rw [h] at this; cases this
    simp [this]

/-- The field a map literal gives a key. -/
def fieldAt (tag : Term) (l : List (Term × Term)) (a : String) : Term := (mapLookup l (.atom a)).getD (tagField tag)

/-- A map of values without a key. -/
def eraseK {V : Type} (a : String) (w : MW V) : MW V := fun k => if k = .atom a then none else w k

/-- A map of values with a key set. -/
def setK {V : Type} (a : String) (o : Option V) (w : MW V) : MW V := fun k => if k = .atom a then o else w k

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- `map_pop_key_bdd/3` splits a literal into the field of a key and a literal of the other fields. -/
theorem pop_val {tag : Term} (g : TagV E tag) {l : List (Term × Term)} (sl : FieldsV E l) (a : String) :
    ∃ k : Int, Elixir.Module.Types.Descr.«map_pop_key_bdd/3» tag (fieldsTerm l) (.atom a) =
      .ok (.tuple #[fieldAt tag l a, .tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]]) ∧
      KeyOk (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) := by
  obtain ⟨k, run, key⟩ := leaf_new_keyM g ((eraseKey a l).map fun e => .tuple #[e.1, e.2])
  refine ⟨k, ?_, key⟩
  have tk := take_val a sl []
  simp only [List.reverse_nil, List.nil_append] at tk
  have tk' : Erlang.orddict.«take/2» (.atom a) (fieldsTerm l) =
      match mapLookup l (.atom a) with
      | some f => .ok (.tuple #[f, fieldsTerm (eraseKey a l)])
      | none => .ok (.atom "error") := by
    unfold Erlang.orddict.«take/2»; exact tk
  unfold Elixir.Module.Types.Descr.«map_pop_key_bdd/3»
  rw [tk']
  cases h : mapLookup l (.atom a) with
  | none =>
    rw [eraseKey_none h] at run ⊢
    simp only [Lynx.Except.ok_bind, key_tag_field g, Elixir.Module.Types.Descr.«map_new/2»]
    rw [show fieldsTerm l = Term.list (l.map fun e => .tuple #[e.1, e.2]) from rfl, run]
    simp [fieldAt, h]
  | some f =>
    simp only [Lynx.Except.ok_bind, Elixir.Module.Types.Descr.«map_new/2»]
    rw [show fieldsTerm (eraseKey a l) = Term.list ((eraseKey a l).map fun e => .tuple #[e.1, e.2]) from rfl, run]
    simp [fieldAt, h]

theorem tagSem_field (ob : OptBase E V den K) {tag : Term} (g : TagV E tag) (o : Option V) :
    TagSem den tag "atom" o ↔ FieldSem den (tagField tag) o := by
  rcases g with rfl | rfl | ⟨dl, rfl, -⟩
  · rw [fieldSem_tag ob.mopsE ob.mdopsE ob.semR.sound (Or.inl rfl)]; rfl
  · rw [fieldSem_tag ob.mopsE ob.mdopsE ob.semR.sound (Or.inr rfl)]; rfl
  · rw [tagSem_dom]
    simp only [tagField, tagType_dom]

/-- A map literal holds the maps whose key holds a value of its field there, and whose other keys hold what the
literal of its other fields holds. -/
theorem msem_at (ob : OptBase E V den K) {tag : Term} (g : TagV E tag) (l : List (Term × Term)) (a : String)
    (w : MW V) : MSem den tag l w ↔
      FieldSem den (fieldAt tag l a) (w (.atom a)) ∧ MSem den tag (eraseKey a l) (eraseK a w) := by
  constructor
  · intro h
    refine ⟨?_, ⟨fun s => ?_, fun k i => by simpa [eraseK] using h.doms k i⟩⟩
    · have := h.atoms a
      unfold FSem at this
      unfold fieldAt
      cases hl : mapLookup l (.atom a) with
      | none => rw [hl] at this; exact (tagSem_field ob g _).mp this
      | some f => rw [hl] at this; exact this
    · unfold FSem
      rw [lookup_eraseKey]
      by_cases hs : s = a
      · subst hs; simp [eraseK, tagSem_none]
      · have := h.atoms s
        unfold FSem at this
        simpa [eraseK, hs] using this
  · rintro ⟨hf, hm⟩
    refine ⟨fun s => ?_, fun k i => by simpa [eraseK] using hm.doms k i⟩
    by_cases hs : s = a
    · subst hs
      unfold FSem
      unfold fieldAt at hf
      cases hl : mapLookup l (.atom s) with
      | none => rw [hl] at hf; exact (tagSem_field ob g _).mpr hf
      | some f => rw [hl] at hf; exact hf
    · have := hm.atoms s
      unfold FSem at this ⊢
      rw [lookup_eraseKey] at this
      simpa [eraseK, hs] using this

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {V : Type} {den : Term → V → Prop}

/-- A map of values with the value of one key moved to another, and the first key absent. -/
def mvK (a c : String) (w : MW V) : MW V :=
  fun k => if k = .atom a then none else if k = .atom c then w (.atom a) else w k

theorem mvK_in {a c : String} (ne : a ≠ c) {tag : Term} {l : List (Term × Term)} (ha : mapLookup l (.atom a) = none)
    (hc : mapLookup l (.atom c) = none) {w : MW V} (h : MSem den tag l w) : MSem den tag l (mvK a c w) := by
  refine ⟨fun s => ?_, fun k i => by simpa [mvK] using h.doms k i⟩
  by_cases hs : s = a
  · subst hs; unfold FSem; rw [ha]; simp [mvK, tagSem_none]
  · by_cases hs' : s = c
    · subst hs'
      have := h.atoms a
      unfold FSem at this ⊢
      rw [ha] at this; rw [hc]
      simpa [mvK, Ne.symm ne] using this
    · simpa [mvK, hs, hs'] using h.atoms s

theorem mvK_back {a c : String} (ne : a ≠ c) {tag : Term} {l : List (Term × Term)} (ha : mapLookup l (.atom a) = none)
    (hc : mapLookup l (.atom c) = none) {w : MW V} (h : MSem den tag l (mvK a c w))
    (tc : TagSem den tag "atom" (w (.atom c))) : MSem den tag l w := by
  refine ⟨fun s => ?_, fun k i => by simpa [mvK] using h.doms k i⟩
  by_cases hs : s = a
  · subst hs
    have := h.atoms c
    unfold FSem at this ⊢
    rw [hc] at this; rw [ha]
    simpa [mvK, Ne.symm ne] using this
  · by_cases hs' : s = c
    · subst hs'; unfold FSem; rw [hc]; exact tc
    · simpa [mvK, hs, hs'] using h.atoms s

/-- Keys of fields. -/
def keyStrs (l : List (Term × Term)) : List String := l.filterMap fun e => match e.1 with
  | .atom s => some s
  | _ => none

theorem lookup_fresh' {l : List (Term × Term)} {c : String} (h : c ∉ keyStrs l) : mapLookup l (.atom c) = none :=
  lookup_none fun e me eq => h (List.mem_filterMap.mpr ⟨e, me, by rw [eq]⟩)

/-- Strings longer than a bound, of distinct lengths. -/
def freshStrs (M n : Nat) : List String := (List.range n).map fun k => String.ofList (List.replicate (M + k + 1) 'x')

theorem freshStrs_len {M n : Nat} {c : String} (h : c ∈ freshStrs M n) : M < c.length := by
  simp only [freshStrs, List.mem_map, List.mem_range] at h
  obtain ⟨k, -, rfl⟩ := h
  simp; omega

theorem freshStrs_nodup (M n : Nat) : (freshStrs M n).Nodup := by
  unfold freshStrs List.Nodup
  rw [List.pairwise_map]
  refine (List.nodup_range).imp fun {x y} h e => h ?_
  have := congrArg String.length e
  simp at this; omega

theorem freshStrs_length (M n : Nat) : (freshStrs M n).length = n := by simp [freshStrs]

/-- Literals that do not hold maps whose key has been moved to a fresh key, for one of a list of fresh keys. -/
theorem survive (a : String) {w : MW V} (Ns : List (Term × List (Term × Term)))
    (hN : ∀ N ∈ Ns, mapLookup N.2 (.atom a) = none) (out : ∀ N ∈ Ns, ¬MSem den N.1 N.2 w) :
    ∀ (C : List String), C.Nodup → (∀ c ∈ C, c ≠ a ∧ ∀ N ∈ Ns, mapLookup N.2 (.atom c) = none) →
      Ns.length < C.length → ∃ c ∈ C, ∀ N ∈ Ns, ¬MSem den N.1 N.2 (mvK a c w) := by
  induction Ns with
  | nil =>
    intro C _ _ len
    cases C with
    | nil => simp at len
    | cons c _ => exact ⟨c, List.mem_cons_self, by simp⟩
  | cons N rest ih =>
    intro C nd fr len
    have hN' := fun N' (m : N' ∈ rest) => hN N' (List.mem_cons_of_mem _ m)
    have out' := fun N' (m : N' ∈ rest) => out N' (List.mem_cons_of_mem _ m)
    have fr' : ∀ c ∈ C, c ≠ a ∧ ∀ N' ∈ rest, mapLookup N'.2 (.atom c) = none :=
      fun c mc => ⟨(fr c mc).1, fun N' m => (fr c mc).2 N' (List.mem_cons_of_mem _ m)⟩
    by_cases killed : ∃ c₀ ∈ C, MSem den N.1 N.2 (mvK a c₀ w)
    · obtain ⟨c₀, mc₀, h₀⟩ := killed
      -- Only that key: another one would show the literal holds the map itself.
      have only : ∀ c ∈ C, c ≠ c₀ → ¬MSem den N.1 N.2 (mvK a c w) := by
        intro c mc ne hc
        have na₀ := (fr c₀ mc₀).1
        have hc₀ := (fr c₀ mc₀).2 N List.mem_cons_self
        have tc : TagSem den N.1 "atom" (w (.atom c₀)) := by
          have := hc.atoms c₀
          unfold FSem at this
          rw [hc₀] at this
          simpa [mvK, na₀, Ne.symm ne] using this
        exact out N List.mem_cons_self
          (mvK_back (Ne.symm na₀) (hN N List.mem_cons_self) hc₀ h₀ tc)
      obtain ⟨c, mc, hc⟩ := ih hN' out' (C.erase c₀) (nd.erase c₀)
        (fun c m => fr' c (List.mem_of_mem_erase m)) (by rw [List.length_erase_of_mem mc₀]; simp at len; omega)
      have ne : c ≠ c₀ := fun e => by subst e; exact (List.Nodup.not_mem_erase nd) mc
      refine ⟨c, List.mem_of_mem_erase mc, fun N' mN' => ?_⟩
      rcases List.mem_cons.mp mN' with rfl | m
      · exact only c (List.mem_of_mem_erase mc) ne
      · exact hc N' m
    · obtain ⟨c, mc, hc⟩ := ih hN' out' C nd fr' (by simp at len; omega)
      refine ⟨c, mc, fun N' mN' => ?_⟩
      rcases List.mem_cons.mp mN' with rfl | m
      · exact fun h => killed ⟨c, mc, h⟩
      · exact hc N' m

theorem le_maxLen : ∀ (L : List String), ∀ s ∈ L, s.length ≤ (L.map String.length).foldr max 0
  | [], _, h => by simp at h
  | x :: L, s, h => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxLen L s h) (Nat.le_max_right _ _)

/-- A map in a literal and outside others, none of which mention a key, can do without the key. -/
theorem aless (a : String) {tag : Term} {l : List (Term × Term)} (hB : mapLookup l (.atom a) = none)
    (Ns : List (Term × List (Term × Term))) (hN : ∀ N ∈ Ns, mapLookup N.2 (.atom a) = none) {w : MW V}
    (hb : MSem den tag l w) (out : ∀ N ∈ Ns, ¬MSem den N.1 N.2 w) :
    ∃ u : MW V, u (.atom a) = none ∧ MSem den tag l u ∧ ∀ N ∈ Ns, ¬MSem den N.1 N.2 u := by
  let L : List String := a :: keyStrs l ++ Ns.flatMap fun N => keyStrs N.2
  let M := (L.map String.length).foldr max 0
  have fresh : ∀ c ∈ freshStrs M (Ns.length + 1), c ∉ L := fun c mc mL => by
    have := le_maxLen L c mL; have := freshStrs_len mc; omega
  obtain ⟨c, mc, hc⟩ := survive a Ns hN out (freshStrs M (Ns.length + 1)) (freshStrs_nodup M _)
    (fun c mc => ⟨fun e => fresh c mc (by simp [L, e]), fun N mN => lookup_fresh' fun m =>
      fresh c mc (by simp only [L, List.mem_cons, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨N, mN, m⟩)⟩)
    (by rw [freshStrs_length]; omega)
  have na : a ≠ c := fun e => fresh c mc (by simp [L, e])
  refine ⟨mvK a c w, by simp [mvK], mvK_in na hB (lookup_fresh' fun m => fresh c mc (by simp [L, m])) hb, hc⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- Lines of map BDDs: a tag, fields, and negated literals. -/
def MLine (E : Term → Prop) (L : Term) : Prop :=
  ∃ (tag : Term) (l : List (Term × Term)) (negs : List Term), L = .tuple #[tag, fieldsTerm l, Term.list negs] ∧
    TagV E tag ∧ FieldsV E l ∧ ∀ t ∈ negs, MapLitV E t

/-- Maps of values in a line. -/
def InMLine (den : Term → V → Prop) (L : Term) (w : MW V) : Prop :=
  ∃ (tag : Term) (l : List (Term × Term)) (negs : List Term), L = .tuple #[tag, fieldsTerm l, Term.list negs] ∧
    MSem den tag l w ∧ ∀ N ∈ negs, ¬NSem den N w

theorem inMLine_iff {tag : Term} {l : List (Term × Term)} {negs : List Term} {w : MW V} :
    InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w ↔ MSem den tag l w ∧ ∀ N ∈ negs, ¬NSem den N w := by
  constructor
  · rintro ⟨tag', l', negs', e, h, hn⟩
    obtain ⟨e₁, e₂, e₃⟩ := tuple3_inj e
    rw [e₁, fieldsTerm_inj e₂, list_inj e₃]
    exact ⟨h, hn⟩
  · intro h; exact ⟨tag, l, negs, rfl, h⟩

/-- `map_bdd_to_dnf/5` lists the lines of a map BDD. -/
theorem dnf_map (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSem E K V den Safe)
    {S : List (Term × Term)} (hS : Safe S) {ok : Term → Prop} {r : Term} (wr : Bdd ok r)
    (okT : ∀ t, ok t → MapLitV E t) :
    ∀ (acc : List Term) (pos : Term) (negs : List Term), MapPosV E pos → (∀ t ∈ negs, MapLitV E t) →
      ∃ lines : List Term, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map")
          (Term.list acc) pos (Term.list negs) r (.map S) = .ok (Term.list (lines ++ acc))) ∧ (∀ L ∈ lines, MLine E L) ∧
        ∀ v, (∃ L ∈ lines, InMLine den L v) ↔
          (InPosM den pos v ∧ (∀ N ∈ negs, ¬NSem den N v) ∧ eval (valM E den v) r = Bool.true) := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MapLitV E t) →
    ∀ (acc : List Term) (pos : Term) (negs : List Term), MapPosV E pos → (∀ t ∈ negs, MapLitV E t) →
      ∃ lines : List Term, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map")
          (Term.list acc) pos (Term.list negs) r (.map S) = .ok (Term.list (lines ++ acc))) ∧ (∀ L ∈ lines, MLine E L) ∧
        ∀ v, (∃ L ∈ lines, InMLine den L v) ↔
          (InPosM den pos v ∧ (∀ N ∈ negs, ¬NSem den N v) ∧ eval (valM E den v) r = Bool.true))
    ?_ ?_ ?_ ?_ ok r wr okT
  · intro ok _ acc pos negs hp lits
    obtain ⟨tag, l, rfl, gt, el⟩ := hp
    refine ⟨[.tuple #[tag, fieldsTerm l, Term.list negs]], fun m _ => ?_, ?_, fun v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [Term.list]
    · intro L mL; simp at mL; subst mL; exact ⟨tag, l, negs, rfl, gt, el, lits⟩
    · simp [inMLine_iff, inPosM_iff]
  · intro ok _ acc pos negs _ _
    refine ⟨[], fun m _ => ?_, by simp, fun v => by simp⟩
    rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp
  · intro ok k x y okl okLit acc pos negs hp lits
    have hl := okLit _ okl
    rcases inter_val ops dops sem.sound hS hp hl with ⟨empty, none⟩ | ⟨pos', run, hp', sem'⟩
    · refine ⟨[], fun m hm => ?_, by simp, fun v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [line_inter_map, empty m hm]
      · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and, eval_leaf]
        intro hv _ e
        exact none v hv ((valM_iff ops dops sem hl).mp e)
    obtain ⟨tag, l, rfl, gt, el⟩ := hp'
    refine ⟨[.tuple #[tag, fieldsTerm l, Term.list negs]], fun m hm => ?_, ?_, fun v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [line_inter_map, run m hm, Term.list]
    · intro L mL; simp at mL; subst mL; exact ⟨tag, l, negs, rfl, gt, el, lits⟩
    · simp only [List.mem_singleton, exists_eq_left, inMLine_iff, eval_leaf, valM_iff ops dops sem hl]
      rw [← inPosM_iff, sem' v]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit acc pos negs hp lits
    have hl := okLit _ okl
    have okLit' : ∀ t, Above ok lit t → MapLitV E t := fun t ht => okLit t ht.1
    obtain ⟨Lu, ru, tu, su⟩ := iu okLit' acc pos negs hp lits
    have lits' : ∀ t ∈ lit :: negs, MapLitV E t := fun t mt => by
      rcases List.mem_cons.mp mt with rfl | mt
      · exact hl
      · exact lits t mt
    obtain ⟨Lc, runC, tc, sc⟩ : ∃ Lc,
        (((∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
            .ok (.atom "empty")) ∧ Lc = []) ∨
          ∃ tag2 l2, ∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
              .ok (.tuple #[tag2, fieldsTerm l2]) ∧
            Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") (Term.list (Lu ++ acc))
              (.tuple #[tag2, fieldsTerm l2]) (Term.list negs) c (.map S) = .ok (Term.list (Lc ++ (Lu ++ acc)))) ∧
          (∀ L ∈ Lc, MLine E L) ∧
          ∀ v, (∃ L ∈ Lc, InMLine den L v) ↔
            (InPosM den pos v ∧ NSem den lit v ∧ (∀ N ∈ negs, ¬NSem den N v) ∧ eval (valM E den v) c = Bool.true) := by
      rcases inter_val ops dops sem.sound hS hp hl with ⟨empty, none⟩ | ⟨pos2, run, hp2, sem2⟩
      · exact ⟨[], Or.inl ⟨empty, rfl⟩, by simp, fun v => by
          simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
          exact fun hv hlit => absurd hlit (none v hv)⟩
      obtain ⟨Lc, rc, tc, sc⟩ := ic okLit' (Lu ++ acc) pos2 negs hp2 lits
      obtain ⟨tag2, l2, rfl, -⟩ := hp2
      refine ⟨Lc, Or.inr ⟨tag2, l2, fun m hm => ⟨run m hm, rc m hm⟩⟩, tc, fun v => ?_⟩
      rw [sc v, sem2 v]
      exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
    obtain ⟨Ld, rd, td, sd⟩ := idd okLit' (Lc ++ (Lu ++ acc)) pos (lit :: negs) hp lits'
    refine ⟨Ld ++ Lc ++ Lu, fun m hm => ?_, ?_, fun v => ?_⟩
    · have rd := rd m hm
      rw [list_cons] at rd
      rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]
      obtain ⟨tag, l, rfl, -⟩ := hp
      rcases runC with ⟨e, rfl⟩ | ⟨tag2, l2, e⟩
      · simp only [List.nil_append] at rd
        simp [line_inter_map, ru m hm, e m hm, rd]
      · simp [line_inter_map, ru m hm, (e m hm).1, (e m hm).2, rd]
    · intro L mL
      simp only [List.mem_append] at mL
      rcases mL with (mL | mL) | mL
      · exact td L mL
      · exact tc L mL
      · exact tu L mL
    · have split : (∃ L ∈ Ld ++ Lc ++ Lu, InMLine den L v) ↔
          (∃ L ∈ Ld, InMLine den L v) ∨ (∃ L ∈ Lc, InMLine den L v) ∨ (∃ L ∈ Lu, InMLine den L v) := by
        constructor
        · rintro ⟨L, mL, hL⟩
          simp only [List.mem_append] at mL
          rcases mL with (mL | mL) | mL
          · exact Or.inl ⟨L, mL, hL⟩
          · exact Or.inr (Or.inl ⟨L, mL, hL⟩)
          · exact Or.inr (Or.inr ⟨L, mL, hL⟩)
        · rintro (⟨L, mL, hL⟩ | ⟨L, mL, hL⟩ | ⟨L, mL, hL⟩) <;> exact ⟨L, by simp [mL], hL⟩
      rw [split, sd v, sc v, su v, eval_node]
      by_cases hlit : NSem den lit v
      · have e : valM E den v lit = Bool.true := (valM_iff ops dops sem hl).mpr hlit
        simp [e, hlit]
        exact ⟨fun h => h.elim (fun ⟨a, b, c⟩ => ⟨a, b, Or.inl c⟩) (fun ⟨a, b, c⟩ => ⟨a, b, Or.inr c⟩),
          fun ⟨a, b, c⟩ => c.elim (fun c => Or.inl ⟨a, b, c⟩) (fun c => Or.inr ⟨a, b, c⟩)⟩
      · have e : valM E den v lit = Bool.false := by
          cases h' : valM E den v lit
          · rfl
          · exact absurd ((valM_iff ops dops sem hl).mp h') hlit
        simp [e, hlit]
        exact ⟨fun h => h.elim (fun ⟨a, b, c⟩ => ⟨a, b, Or.inr c⟩) (fun ⟨a, b, c⟩ => ⟨a, b, Or.inl c⟩),
          fun ⟨a, b, c⟩ => c.elim (fun c => Or.inr ⟨a, b, c⟩) (fun c => Or.inl ⟨a, b, c⟩)⟩

/-- Map lines either hold a map of values or are empty. -/
theorem mline_keep (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSemS E K V den Safe) (jops : ElemDisj E K)
    (jsem : ElemDisjSem E K V den Safe) (hS : Safe []) {L : Term}
    (hL : MLine E L) : ∃ keep : Bool, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep then .cons L acc else acc)) ∧ (keep = Bool.true ↔ ∃ w, InMLine den L w) := by
  obtain ⟨tag, l, negs, rfl, gt, sl, lits⟩ := hL
  obtain ⟨b, run⟩ := init_total ops dops jops [] gt.plain (fun e me => (sl.1 e me).2) (fun t m => (lits t m).plain)
  have sem' : b = Bool.true ↔ ∀ w, MSem den tag l w → CovM den negs w := by
    constructor
    · rintro rfl; exact init_sound ops dops sem jops (m := K + 4) (by omega) hS gt sl lits (run (K + 4) (by omega))
    · intro h
      have := (run (K + 4) (by omega)).symm.trans (init_val ops dops sem jops jsem (m := K + 4) (by omega) hS gt sl lits h)
      cases b
      · simp [boolAtom] at this
      · rfl
  refine ⟨!b, fun m acc hm => ?_, ?_⟩
  · obtain ⟨n, rfl, hn⟩ := succ_of_le (show 1 ≤ m by omega)
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_bdd_to_dnf_remove_empty/1-fun-0-/2».pure]
    cases b <;> simp [Elixir.Module.Types.Descr.«-map_bdd_to_dnf_remove_empty/1-fun-0-/2»,
      Elixir.Module.Types.Descr.«map_line_empty?/3», run n (by omega), Lynx.Term.isMember, boolAtom]
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, sem']
    constructor
    · intro h
      obtain ⟨w, hw⟩ := Classical.not_forall.mp h
      obtain ⟨hm, hc⟩ := Classical.not_imp.mp hw
      exact ⟨w, inMLine_iff.mpr ⟨hm, fun N mN hN => hc ⟨N, mN, hN⟩⟩⟩
    · rintro ⟨w, hw⟩ h
      obtain ⟨hm, hn⟩ := inMLine_iff.mp hw
      obtain ⟨N, mN, hN⟩ := h w hm
      exact hn N mN hN

/-- `map_bdd_to_dnf_remove_empty/1` lists the non-empty lines of a map BDD. -/
theorem dnf_neg_map (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSemS E K V den Safe) (jops : ElemDisj E K)
    (jsem : ElemDisjSem E K V den Safe) (hS : Safe []) {r : Term} (wr : Bdd (MLit E) r) :
    ∃ lines : List Term, (∀ m, K + 4 ≤ m → Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1» (D m) r =
        .ok (Term.list lines)) ∧ (∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w) ∧
      ∀ w, eval (valM E den w) r = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := by
  obtain ⟨all, run, tl, sl⟩ := dnf_map (den := den) ops dops sem.toElemSem hS wr (fun t h => h.1) []
    (.tuple #[.atom "open", .nil]) [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
  have keeps : ∀ L ∈ all, ∃ keep : Bool, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep then .cons L acc else acc)) ∧ (keep = Bool.true ↔ ∃ w, InMLine den L w) :=
    fun L mL => mline_keep ops dops sem jops jsem hS (tl L mL)
  classical
  let keep : Term → Bool := fun L => if h : L ∈ all then Classical.choose (keeps L h) else Bool.false
  have hk : ∀ L ∈ all, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep L then .cons L acc else acc)) ∧ (keep L = Bool.true ↔ ∃ w, InMLine den L w) := by
    intro L mL
    simp only [keep, dite_eq_left mL]
    exact Classical.choose_spec (keeps L mL)
  have e := foldl_filter keep all []
  simp only [List.append_nil] at e
  simp only [Term.list] at e
  refine ⟨(all.filter keep).reverse, fun m hm => ?_, fun L mL => ?_, fun w => ?_⟩
  · have fold := foldl_det (K := K + 4) "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" #[]
      (fun x a => if keep x then .cons x a else a) all (fun x mx a m hm => (hk x mx).1 m a hm) .nil hm
    unfold Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1»
    have run' : Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") .nil (.tuple #[.atom "open", .nil])
        .nil r (.map []) = .ok (Term.list all) := by simpa using run m (by omega)
    simp only [run', Lynx.Except.ok_bind]
    rw [show (do
        let f ← (pure (Term.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) :
          Except Exception Term)
        Erlang.lists.«foldl/3» (D m) f .nil (Term.list all)) =
        Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[])
          .nil (Term.list all) from rfl, fold, e]
  · simp only [List.mem_reverse, List.mem_filter] at mL
    exact ⟨tl L mL.1, (hk L mL.1).2.mp mL.2⟩
  · have hp : InPosM den (.tuple #[.atom "open", .nil]) w := ⟨.atom "open", [], rfl, ⟨fun s => by
      simp [FSem, TagSem, mapLookup], fun k i => by simp [TagSem]⟩⟩
    rw [← (by simpa [hp] using sl w : (∃ L ∈ all, InMLine den L w) ↔ eval (valM E den w) r = Bool.true)]
    constructor
    · rintro ⟨L, mL, hL⟩
      exact ⟨L, by simp [mL, (hk L mL).2.mpr ⟨w, hL⟩], hL⟩
    · rintro ⟨L, mL, hL⟩
      simp only [List.mem_reverse, List.mem_filter] at mL
      exact ⟨L, mL.1, hL⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The leveled family as classes with climbing operations. -/

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)

include obT sub fT fN in
theorem lbF (i : Nat) : LB (F i) Ty V den K := ⟨obT, sub, fT i, fN i⟩

include obT mono sub fT fN ops in
theorem lcF {i : Nat} (hi : i < M) : LC (F i) (F (i + 1)) Ty V den K :=
  ⟨lbF obT sub fT fN i, lbF obT sub fT fN (i + 1), fun h => mono h, fun S => ops S i hi⟩

end

end Elixir.STTDescrProofsTest.Nest
