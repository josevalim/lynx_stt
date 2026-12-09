module

public import Erlang.program
public import RecTransfer

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Checks with no seen set are exact on every semantic class of a group whose nodes and top type are under the deep
invariant of some literals covering any given terms: the types of the class under that invariant make a semantic
class with finitely many seen keys, exact by completeness, and hold the same values as in the whole class. -/

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} {Ty : Term → Prop} {K' : Nat}
  (g : GroupOk Nd L N K) (gc : GClass FunTop Nd Ty exp K')
include g gc

theorem exp_hashG {nd : Term} (mn : nd ∈ Nd) : HashD N (· ∈ L) (exp nd) := by
  obtain ⟨-, -, -, r, run, hr, -⟩ := g.nodes nd mn
  have := (run 3 (Nat.le_refl _)).symm.trans (gc.run nd mn 3 (Nat.le_refl _)); cases this; exact hr

theorem tyh_hu {x : Term} (h : Ty x ∧ HashD N (· ∈ L) x) : HU N L x := by
  refine ⟨h.2, fun nt => ?_⟩
  obtain ⟨A, uA, sA, -⟩ := eld_unf gc h.1 nt
  refine ⟨A, uA, ?_, sA.static, fun ne => eld_ne_none gc h.1 nt ne⟩
  rcases uA 3 (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x', y, z, e⟩, r, ra, rr⟩
  · exact absurd e nt
  · subst e; exact h.2
  · have mn : x ∈ Nd := by
      rcases gc.cases h.1 with h' | h' | ⟨M, h', -⟩
      · rw [e] at h'; cases h'
      · exact h'
      · rw [e] at h'; cases h'
    have er := ra.symm.trans (gc.run x mn 3 (Nat.le_refl _)); cases er
    rcases rr with ⟨-, ta⟩ | rr
    · exact g.term A ta
    · rw [← rr]; exact exp_hashG g gc mn

/-- The types of a semantic class under the deep invariant of the literals of a group make a semantic class. -/
theorem gclassHG : GClass FunTop Nd (fun x => Ty x ∧ HashD N (· ∈ L) x) exp K' := by
  have hK := gc.hK
  have inter : ∀ {a b}, (Ty a ∧ HashD N (· ∈ L) a) → (Ty b ∧ HashD N (· ∈ L) b) →
      ∃ c, (Ty c ∧ HashD N (· ∈ L) c) ∧ ∀ m, K' ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := fun ha hb =>
    let ⟨c, hc, run⟩ := gc.inter ha.1 hb.1
    ⟨c, ⟨hc, hu_inter g.hN g.leaf hK (tyh_hu g gc ha) (tyh_hu g gc hb) run⟩, run⟩
  exact {
    fn := funTop_class
    shape := gc.shape
    distinct := gc.distinct
    expd := fun nd mn => ⟨⟨(gc.expd nd mn).1, exp_hashG g gc mn⟩, (gc.expd nd mn).2⟩
    run := gc.run
    cases := fun {x} h => by
      rcases gc.cases h.1 with h' | h' | ⟨M, rfl, sM⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨M, rfl, descrC_hashD sM h.2⟩)
    node := fun nd mn => ⟨gc.node nd mn, (g.nodes nd mn).2.2.1⟩
    hK := hK
    inter := inter
    union := fun ha hb =>
      let ⟨c, hc, run⟩ := gc.union ha.1 hb.1
      ⟨c, ⟨hc, hu_union g.hN g.leaf hK (tyh_hu g gc ha) (tyh_hu g gc hb) run⟩, run⟩
    diff := fun ha hb =>
      let ⟨c, hc, run⟩ := gc.diff ha.1 hb.1
      ⟨c, ⟨hc, hu_diff g.hN g.leaf g.term hK (tyh_hu g gc ha) (tyh_hu g gc hb) run⟩, run⟩
    ops := ElemOk.restrict gc.ops (fun h => h.1) ⟨gc.ops.term, .atom _⟩ ⟨gc.ops.none, hashD_none⟩ inter
    jops := ElemDisj.restrict gc.jops (fun h => h.1)
    tail := fun {e} he => by
      obtain ⟨e', run, he'⟩ := gc.tail he.1
      refine ⟨e', run, he', ?_⟩
      by_cases te : e = .atom "term"
      · subst te
        obtain ⟨T, rT, -⟩ := tail_term
        have := (run K' (Nat.le_refl _)).symm.trans (rT _); cases this
        exact g.tail T rT
      · obtain ⟨A, uA, hA, -, -⟩ := (tyh_hu g gc he).2 te
        have := (run K' (Nat.le_refl _)).symm.trans (tail_unf_run (uA K' hK) te); cases this
        exact hashD_map.mpr ((hashD_map.mp hA).sub fun _ me => (List.mem_filter.mp me).1) }

/-- The seen keys of the checks on the types of a semantic class under the deep invariant of the literals of a group
are finitely many. -/
theorem univHG (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)) :
    GUniv Nd (fun x => Ty x ∧ HashD N (· ∈ L) x) (univ Nd L N) (HashD N (· ∈ L)) where
  node := fun _ mn => univ_node mn
  kind := fun fx lz hx => lazy_univ fx lz hx
  disj := fun fx fy lz hx hy => lazy_disj_univ fx fy lz hx hy
  inter := fun {_ _ _ _ M} _ _ hx hy _ run _ =>
    (kind3_hashD g.hN (fun v h => g.leaf v h) M).2.1 _ _ _ _ run (.atom _) hx hy
  diff := fun {_ _ _ _ M} _ _ hx hy _ run _ =>
    (kind3_hashD g.hN (fun v h => g.leaf v h) M).2.2 _ _ _ _ run (.atom _) hx hy
  unf := fun {a A} ha uA {name x} hx => by
    by_cases ta : a = .atom "term"
    · subst ta
      rcases uA 3 (Nat.le_refl _) with ⟨-, t⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
      · exact hashD_mapLookup (hashD_map.mp (g.term A t)) hx
      · cases h
      · cases h
    obtain ⟨A', uA', hA', -⟩ := (tyh_hu g gc ha).2 ta
    obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA' 3 (Nat.le_refl _))
    exact hashD_mapLookup (hashD_map.mp hA') hx
  top := fun {T} t => ⟨tyT T t, g.term T t⟩

end


/-! Exactness with no seen set. -/

/-- Groups whose nodes and top types are under the deep invariant of some literals covering any given terms. -/
def GroupCovers (Nd : List Term) : Prop :=
  ∀ extra : List Term, ∃ L N, GroupOk Nd L N 3 ∧ ∀ t ∈ extra, HashD N (· ∈ L) t

section
variable {Nd : List Term} {exp : Term → Term} {Ty : Term → Prop} {K : Nat} (gc : GClass FunTop Nd Ty exp K)
  (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)) (cov : GroupCovers Nd)
include gc tyT cov

/-- With no seen set, the checks on the given types of the class are exact. -/
theorem class_exact_nil (extra : List Term) (hx : ∀ t ∈ extra, Ty t) :
    ∃ Ty₁ : Term → Prop, (∀ t ∈ extra, Ty₁ t) ∧ (∀ {x}, Ty₁ x → Ty x) ∧ GClass FunTop Nd Ty₁ exp K ∧
      ElemSemS Ty₁ (K + 15) GW (gdw Ty₁ Nd exp) (· = []) ∧
      ElemDisjSem Ty₁ (K + 15) GW (gdw Ty₁ Nd exp) (· = []) ∧
      (∀ {x}, Ty₁ x → ∀ w, gdw Ty₁ Nd exp x w ↔ gdw Ty Nd exp x w) ∧
      (∀ {a A}, Ty₁ a → (∀ m, 3 ≤ m → Unf (D m) a A) → Ty₁ (.map A)) := by
  obtain ⟨L, N, g, hL⟩ := cov extra
  have gc₁ := gclassHG g gc
  have gu₁ := univHG g gc tyT
  exact ⟨_, fun t mt => ⟨hx t mt, hL t mt⟩, fun h => h.1, gc₁, (group_exact_nil gc₁ gu₁).1,
    (group_exact_nil gc₁ gu₁).2, fun {x} h w => gdw_transfer gc₁ gc (fun h => h.1) h w,
    fun ha uA => unf_ty gc₁ gu₁ ha uA⟩

/-- With no seen set, emptiness checks on the types of the class are exact. -/
theorem class_empty_nil {a : Term} (ha : Ty a) {m : Nat} (hm : K + 15 ≤ m) {b : Bool}
    (run : Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom b)) :
    b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp a w := by
  obtain ⟨Ty₁, h₁, -, -, sem, -, tr, -⟩ := class_exact_nil gc tyT cov [a] (by simpa using ha)
  have ha₁ := h₁ a (by simp)
  rw [sem.empty ha₁ rfl hm run]
  exact ⟨fun h w d => h w ((tr ha₁ w).mpr d), fun h w d => h w ((tr ha₁ w).mp d)⟩

/-- Inclusion checks on the types of the class are exact. -/
theorem class_sub2 {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K + 15 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w := by
  obtain ⟨L, N, g, hL⟩ := cov [a, b]
  rw [sub2_eq] at run
  have gcH := gclassHG g gc
  have guH := univHG g gc tyT
  have e := gsub_exact gcH guH allEmpty_nil ⟨ha, hL a (by simp)⟩ ⟨hb, hL b (by simp)⟩ hm run
  rw [e]
  have ta := fun w => gdw_transfer gcH gc (fun h => h.1) (x := a) ⟨ha, hL a (by simp)⟩ w
  have tb := fun w => gdw_transfer gcH gc (fun h => h.1) (x := b) ⟨hb, hL b (by simp)⟩ w
  exact ⟨fun h w d => (tb w).mp (h w ((ta w).mpr d)), fun h w d => (tb w).mpr (h w ((ta w).mp d))⟩

end

section
variable {Nd : List Term} {exp : Term → Term} {Ty : Term → Prop} {K : Nat} (gc : GClass FunTop Nd Ty exp K)
  (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T))
include gc tyT

/-- The unfoldings of the types of the class are types of the class. -/
theorem unf_in {a : Term} {A : List (Term × Term)} (ha : Ty a) (uA : ∀ m, 3 ≤ m → Unf (D m) a A) : Ty (.map A) := by
  rcases uA 3 (Nat.le_refl _) with ⟨-, t⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact tyT _ t
  · exact ha
  · rcases rr with ⟨-, t⟩ | rfl
    · exact tyT _ t
    · rcases gc.cases ha with h | mn | ⟨M, h, -⟩
      · cases h
      · rw [gc.run _ mn 3 (Nat.le_refl _)] at ra
        rw [← Except.ok.inj ra]
        exact (gc.expd _ mn).1
      · cases h

omit tyT in
theorem class_static {a : Term} (ha : Ty a) : Static a := by
  rcases gc.cases ha with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (gc.shape a mn))
  · exact Or.inr (Or.inl ⟨M, rfl, sM.static⟩)

/-- The public checks of the class run. -/
theorem class_elemFun : ElemFun Ty (K + 3) := by
  have hK := gc.hK
  refine elemFun_of (fun ha => (class_static gc ha).g) gc.union gc.ops gc.jops fun {a} ha nt => ?_
  obtain ⟨A, uA, sA, -⟩ := eld_unf gc ha nt
  exact ⟨A, fun m hm => uA m (by omega), unf_in gc tyT ha uA, sA.static⟩

variable (cov : GroupCovers Nd)
include cov

/-- Disjointness checks on the types of the class are exact. -/
theorem class_disj2 {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K + 15 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w → False := by
  have hK := gc.hK
  have tt := fun w => gden_term (E := Ty) (exp := exp) (term_notin gc) w
  -- emptiness through `empty?/1`
  have viaEmpty : ∀ {c}, Ty c → ∀ {e : Bool}, Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom e) →
      (e = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp c w) := by
    intro c hc e r
    rcases gc.cases hc with rfl | mn | ⟨M, rfl, -⟩
    · rw [empty1_term] at r
      have : e = Bool.false := by cases e <;> simp_all [boolAtom]
      subst this
      exact ⟨fun h => absurd h (by decide), fun h => absurd (tt (GVal.atm .nil)) (h ⟨GVal.atm .nil, wf_atm _⟩)⟩
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
      rw [empty1_triple] at r
      exact class_empty_nil gc tyT cov hc hm r
    · rw [empty1_map] at r
      exact class_empty_nil gc tyT cov hc hm r
  by_cases ta : a = .atom "term"
  · subst ta
    rw [disj2_term_l] at run
    rw [viaEmpty hb run]
    exact ⟨fun h w _ d => h w d, fun h w d => h w (tt w.1) d⟩
  by_cases tb : b = .atom "term"
  · subst tb
    rw [disj2_term_r] at run
    rw [viaEmpty ha run]
    exact ⟨fun h w d _ => h w d, fun h w d => h w d (tt w.1)⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
  obtain ⟨B, uB, sB, eB⟩ := eld_unf gc hb tb
  have stat : ∀ {c}, Ty c → ∀ Y, c = .map Y → mapLookup Y (.atom "dynamic") = Option.none := by
    intro c hc Y e
    rcases class_static gc hc with rfl | ⟨Z, rfl, sZ⟩ | ⟨k, x, S, rfl⟩
    · cases e
    · cases e; exact sZ
    · cases e
  rw [disj2_unf _ (uA m (by omega)) (uB m (by omega)) ta tb (stat ha) (stat hb) sA.static sB.static,
    disj2_maps _ sA.static sB.static] at run
  have hA := unf_in gc tyT ha uA
  have hB := unf_in gc tyT hb uB
  obtain ⟨Ty₁, h₁, -, -, -, jsem, tr, -⟩ := class_exact_nil gc tyT cov [.map A, .map B] (by simp [hA, hB])
  have hA₁ := h₁ (.map A) (by simp)
  have hB₁ := h₁ (.map B) (by simp)
  rw [jsem.disj hA₁ hB₁ rfl hm run]
  constructor
  · intro h w da db
    exact h w ((tr hA₁ w).mpr ((eA w).mp da)) ((tr hB₁ w).mpr ((eB w).mp db))
  · intro h w da db
    exact h w ((eA w).mpr ((tr hA₁ w).mp da)) ((eB w).mpr ((tr hB₁ w).mp db))

/-- The facts the optimized operations need of their element types hold of every semantic class of a covered group. -/
theorem class_optBase : OptBase Ty GW (gdw Ty Nd exp) (K + 15) where
  term := gc.ops.term
  den_term := fun w => gden_term (term_notin gc) w.1
  static := fun ha => class_static gc ha
  inhabited := ⟨⟨GVal.atm .nil, wf_atm _⟩⟩
  resp := fun he he' c d => gdw_resp gc he he' c _ d
  union := fun ha hb => let ⟨c, hc, run, sem⟩ := eld_union gc ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  inter := fun ha hb => let ⟨c, hc, run, sem⟩ := eld_inter gc ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  diff := fun ha hb => let ⟨c, hc, run, sem⟩ := eld_diff gc ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  empty := fun {a} S ha => by
    obtain ⟨b, run⟩ := gc.ops.empty ha S
    exact ⟨b, fun m hm => run m (by omega), fun hS => by
      subst hS; exact class_empty_nil gc tyT cov ha (Nat.le_refl _) (run _ (by omega))⟩
  sub := fun {a b} ha hb => by
    obtain ⟨s, run⟩ := (class_elemFun gc tyT).sub ha hb
    exact ⟨s, fun m hm => run m (by omega),
      fun h => (class_sub2 gc tyT cov ha hb (Nat.le_refl _) (run _ (by omega))).mp h⟩
  disj := fun {a b} ha hb => by
    obtain ⟨s, run⟩ := (class_elemFun gc tyT).disj ha hb
    exact ⟨s, fun m hm => run m (by omega),
      fun h => (class_disj2 gc tyT cov ha hb (Nat.le_refl _) (run _ (by omega))).mp h⟩
  esub := fun S ha hb => let ⟨s, run⟩ := gc.ops.sub ha hb S; ⟨s, fun m hm => run m (by omega)⟩
  gsub := fun S ha hb => let ⟨s, run⟩ := gc.ops.gsub ha hb S; ⟨s, fun m hm => run m (by omega)⟩
  none := gc.ops.none
  pos := by omega

end

/-- The unfolded top type is a type of every depth. -/
theorem td_tyT {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
    (no : NodesOk FunTop Nd L N exp) (n : Nat) (T : List (Term × Term))
    (t : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) : TD FunTop Nd L N n (.map T) := by
  obtain ⟨T', t', sT⟩ := unfC_term (Fn := FunTop) (e0_term g) (e0_shape no) rfl
  rw [t] at t'; cases t'
  have h0 : TD FunTop Nd L N 0 (.map T) := ⟨g.term T t, Or.inr (Or.inr ⟨T, rfl, sT⟩)⟩
  simpa using td_le n h0

/-! Function classes for the optimized operations. -/

/-- The types nested over a group to some depth, whose function fields are in `Fn`, under the deep invariant. -/
def TDHF (Fn : Term → Prop) (Nd L : List Term) (N n : Nat) (x : Term) : Prop :=
  TD Fn Nd L N n x ∧ HashD N (· ∈ L) x

/-- What the optimized operations need of the function fields `Fn` of the types nested over a group: they are closed
under the function operations and hold the top function type, the nested types of every depth from `c₀` on make a
semantic class, and the facts the optimized operations need hold of every semantic class between depth `c₀` and some
depth. -/
structure FnOk (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (exp : Term → Term) (c₀ : Nat) : Prop where
  ops : FunCOps 1 Fn True
  top : Fn funTopT
  gc : ∀ C, c₀ ≤ C → ∃ K, GClass Fn Nd (TD Fn Nd L N C) exp K
  base : ∀ {Ty : Term → Prop} {K C : Nat}, GClass Fn Nd Ty exp K → (∀ {x}, Ty x → TD Fn Nd L N C x) →
    (∀ {x}, TD Fn Nd L N c₀ x → Ty x) →
    (∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)) →
    OptBase Ty GW (gdw Ty Nd exp) (K + 15)

/-- The top function type alone is such a class, from depth zero, for covered groups. -/
theorem fnOk_top {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
    (no : NodesOk FunTop Nd L N exp) (cov : GroupCovers Nd) : FnOk FunTop Nd L N exp 0 where
  ops := (funTop_class (E := E0 Nd L N)).ops
  top := rfl
  gc := fun C _ => let ⟨K, gc, _⟩ := gclass_depth g no C; ⟨K, gc⟩
  base := fun gc _ _ tyT => class_optBase gc tyT cov

end Elixir.STTDescrProofsTest.Nest
