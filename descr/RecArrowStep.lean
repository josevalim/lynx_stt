module

public import Erlang.program
public import RecOptBase

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Types nested over a group whose function fields are arrows between types of the lower depths. Depth 0 is the
group's own element types under the deep invariant; depth `n + 1` adds maps, under the deep invariant, whose literals
hold types of depth `n` and whose function fields are function types of arrows between types of depth `n`. They
include the types whose function fields are only the top function type (`TDH`), the "pure" types. -/

/-- A semantic class keeps its checks with a larger class of function fields. -/
theorem GClass.fn_up {Fn Fn' : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
    (gc : GClass Fn Nd Ty exp K) (fc : FunClass Ty Fn') (h : ∀ {x}, Fn x → Fn' x) : GClass Fn' Nd Ty exp K :=
  { gc with
    fn := fc
    cases := fun hx => (gc.cases hx).imp id (Or.imp id fun ⟨M, e, sM⟩ => ⟨M, e, sM.mono_fun h⟩) }

theorem funTop_funA {E : Term → Prop} {x : Term} (h : FunTop x) : FunA E x := by
  rw [show x = funTopT from h]; exact funA_top

/-- Types of a semantic class under the deep invariant are operands whose unfoldings keep it. -/
theorem hu_of {Fn : Term → Prop} {Nd L : List Term} {N K K' : Nat} {Ty : Term → Prop} {exp : Term → Term}
    (g : GroupOk Nd L N K') (gc : GClass Fn Nd Ty exp K) (hT : ∀ {x}, Ty x → HashD N (· ∈ L) x) {x : Term}
    (h : Ty x) : HU N L x := by
  refine ⟨hT h, fun nt => ?_⟩
  obtain ⟨A, uA, sA, -⟩ := eld_unf gc h nt
  refine ⟨A, uA, ?_, sA.static, fun ne => eld_ne_none gc h nt ne⟩
  rcases uA 3 (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x', y, z, e⟩, r, ra, rr⟩
  · exact absurd e nt
  · subst e; exact hT h
  · have mn : x ∈ Nd := by
      rcases gc.cases h with h' | h' | ⟨M, h', -⟩
      · rw [e] at h'; cases h'
      · exact h'
      · rw [e] at h'; cases h'
    have er := ra.symm.trans (gc.run x mn 3 (Nat.le_refl _)); cases er
    rcases rr with ⟨-, ta⟩ | rr
    · exact g.term A ta
    · rw [← rr]; exact hT (gc.expd x mn).1

/-- Types nested over a group whose function fields are arrows between types of the lower depths, under the deep
invariant. -/
def TDA (Nd L : List Term) (N : Nat) : Nat → Term → Prop
  | 0 => TDH Nd L N 0
  | n + 1 => fun x => TDA Nd L N n x ∨ (MapC (FunA (TDA Nd L N n)) (TDA Nd L N n) x ∧ HashD N (· ∈ L) x)

section
variable {Nd L : List Term} {N : Nat}

theorem tda_hashD : ∀ {n : Nat} {x : Term}, TDA Nd L N n x → HashD N (· ∈ L) x
  | 0, _, h => h.2
  | _ + 1, _, Or.inl h => tda_hashD h
  | _ + 1, _, Or.inr h => h.2

theorem tda_le {n : Nat} {x : Term} : ∀ k, TDA Nd L N n x → TDA Nd L N (n + k) x
  | 0, h => h
  | k + 1, h => Or.inl (tda_le k h)

theorem tda_mono {n n' : Nat} (le : n ≤ n') {x : Term} (h : TDA Nd L N n x) : TDA Nd L N n' x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le; exact tda_le k h

/-- The pure types, whose function fields are only the top function type, are types of the same depth. -/
theorem tdh_tda : ∀ {n : Nat} {x : Term}, TDH Nd L N n x → TDA Nd L N n x
  | 0, _, h => h
  | n + 1, _, ⟨h, hx⟩ => by
    rcases h with h | ⟨M, rfl, sM⟩
    · exact Or.inl (tdh_tda ⟨h, hx⟩)
    · exact Or.inr ⟨⟨M, rfl, ((descrC_hashD sM hx).mono_el fun _ he => tdh_tda ⟨he.1, he.2⟩).mono_fun
        fun f => funTop_funA f⟩, hx⟩

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g

/-- A semantic class of depth `n`, inside the terminating types of depth `n`, gives one of depth `n + 1`. -/
theorem gclassA_succ {n K₀ K₂ : Nat} (gc : GClass (FunA (TDA Nd L N n)) Nd (TDA Nd L N n) exp K₀)
    (sub : ∀ {x}, TDA Nd L N n x → CN Nd L N n x) (cn : ClassOk (CN Nd L N (n + 1)) K₂) :
    GClass (FunA (TDA Nd L N (n + 1))) Nd (TDA Nd L N (n + 1)) exp (K₀ + K₂ + 3) ∧
      ∀ {x}, TDA Nd L N (n + 1) x → CN Nd L N (n + 1) x := by
  have hK := gc.hK
  have et := gc.ops.term
  have sh := fun {a} (h : TDA Nd L N n a) => (tyBase gc).shape h
  have fc : FunCOps 1 (FunA (TDA Nd L N n)) True := gc.fn.ops
  have ftop : FunA (TDA Nd L N n) funTopT := funA_top
  have up : ∀ {x}, TDA Nd L N n x → TDA Nd L N (n + 1) x := fun h => Or.inl h
  have hashA : ∀ {x}, TDA Nd L N (n + 1) x → HashD N (· ∈ L) x := fun h => tda_hashD h
  have sub' : ∀ {x}, TDA Nd L N (n + 1) x → CN Nd L N (n + 1) x := by
    intro x h
    rcases h with h | ⟨⟨M, rfl, sM⟩, -⟩
    · exact cn_succ (sub h)
    · exact Or.inr (Or.inr ⟨M, rfl, NestFields.mono (fun _ he => sub he) (descr_nestFields sM)⟩)
  have unf : ∀ {a}, TDA Nd L N (n + 1) a → a ≠ .atom "term" → UnfC (FunA (TDA Nd L N n)) (TDA Nd L N n) a := by
    intro a h nt
    rcases h with h | ⟨⟨M, rfl, sM⟩, -⟩
    · obtain ⟨A, uA, sA, -⟩ := eld_unf gc h nt
      exact ⟨A, uA, sA⟩
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩
  have ne : ∀ {a}, TDA Nd L N (n + 1) a → a ≠ .atom "term" → a ≠ .map [] →
      Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := by
    intro a h nt ne
    rcases h with h | ⟨⟨M, rfl, -⟩, -⟩
    · exact eld_ne_none gc h nt ne
    · exact map_ne_none fun e => ne (by rw [e])
  have hu : ∀ {a}, TDA Nd L N (n + 1) a → HU N L a := by
    intro a h
    rcases h with h | ⟨⟨M, rfl, sM⟩, hM⟩
    · exact hu_of g gc tda_hashD h
    · exact ⟨hM, fun _ => ⟨M, fun m _ => Or.inr (Or.inl rfl), hM, sM.static, fun ne => map_ne_none fun e => ne (by rw [e])⟩⟩
  have none : TDA Nd L N (n + 1) (.map []) :=
    Or.inr ⟨⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩, hashD_none⟩
  have lift : ∀ {M}, DescrC (FunA (TDA Nd L N n)) (TField (TDA Nd L N n)) (LF (TDA Nd L N n)) (MField (TDA Nd L N n)) M →
      DescrC (FunA (TDA Nd L N (n + 1))) (TField (TDA Nd L N (n + 1))) (LF (TDA Nd L N (n + 1)))
        (MField (TDA Nd L N (n + 1))) M :=
    fun sM => (sM.mono_el fun _ h => up h).mono_fun fun f => FunA.mono (fun _ h => up h) f
  have inter : ∀ {a b}, TDA Nd L N (n + 1) a → TDA Nd L N (n + 1) b → ∃ c, TDA Nd L N (n + 1) c ∧
      ∀ m, K₀ + K₂ + 3 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
    intro a b ha hb
    obtain ⟨c, -, run⟩ := cn.ops.inter (sub' ha) (sub' hb)
    refine ⟨c, ?_, fun m hm => run m (by omega)⟩
    rcases closed_inter (K := K₂ + 3) et sh fc (by omega) (unf ha) (unf hb)
      (fun m hm => run m (by omega)) with rfl | rfl | mc
    · exact ha
    · exact hb
    · exact Or.inr ⟨mc, hu_inter g.hN g.leaf (K := K₂ + 3) (by omega) (hu ha) (hu hb) (fun m hm => run m (by omega))⟩
  refine ⟨{
    fn := funA_class
    shape := gc.shape
    distinct := gc.distinct
    expd := fun n mn => ⟨up (gc.expd n mn).1, (gc.expd n mn).2⟩
    run := gc.run
    cases := fun {x} h => by
      rcases h with h | ⟨⟨M, rfl, sM⟩, -⟩
      · rcases gc.cases h with rfl | mn | ⟨M, rfl, sM⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl mn)
        · exact Or.inr (Or.inr ⟨M, rfl, lift sM⟩)
      · exact Or.inr (Or.inr ⟨M, rfl, lift sM⟩)
    node := fun n mn => up (gc.node n mn)
    hK := by omega
    inter := inter
    union := fun {a b} ha hb => by
      obtain ⟨c, -, run⟩ := cn.fops.union (sub' ha) (sub' hb)
      refine ⟨c, ?_, fun m hm => run m (by omega)⟩
      rcases closed_union (K := K₂ + 3) et sh fc (by omega) (unf ha) (unf hb) (ne ha) (ne hb)
        (fun m hm => run m (by omega)) with rfl | rfl | rfl | mc
      · exact ha
      · exact hb
      · exact up et
      · exact Or.inr ⟨mc, hu_union g.hN g.leaf (K := K₂ + 3) (by omega) (hu ha) (hu hb)
          (fun m hm => run m (by omega))⟩
    diff := fun {a b} ha hb => by
      obtain ⟨c, -, run⟩ := cn.dops.diff (sub' ha) (sub' hb)
      refine ⟨c, ?_, fun m hm => run m (by omega)⟩
      rcases closed_diff (K := K₂ + 3) et sh fc ftop (by omega) (unf ha) (unf hb)
        (fun m hm => run m (by omega)) with rfl | rfl | mc
      · exact ha
      · exact up et
      · exact Or.inr ⟨mc, hu_diff g.hN g.leaf g.term (K := K₂ + 3) (by omega) (hu ha) (hu hb)
          (fun m hm => run m (by omega))⟩
    ops := ElemOk.restrict (cn.ops.mono (by omega)) sub' (up et) none inter
    jops := ElemDisj.restrict (cn.jops.mono (by omega)) sub'
    tail := fun {e} he => by
      obtain ⟨e', run, mc⟩ := closed_tail et sh ftop (unf he)
      refine ⟨e', fun m hm => run m (by omega), Or.inr ⟨mc, ?_⟩⟩
      by_cases te : e = .atom "term"
      · subst te
        obtain ⟨T, rT, -⟩ := tail_term
        have := (run 3 (Nat.le_refl _)).symm.trans (rT _); cases this
        exact g.tail T rT
      · obtain ⟨A, uA, hA, -, -⟩ := (hu he).2 te
        have := (run 3 (Nat.le_refl _)).symm.trans (tail_unf_run (uA 3 (Nat.le_refl _)) te); cases this
        exact hashD_map.mpr ((hashD_map.mp hA).sub fun _ me => (List.mem_filter.mp me).1) }, sub'⟩

include no in
/-- The types nested over a group with arrows between types of the lower depths make a semantic class at every
depth, inside the terminating types of that depth. -/
theorem gclassA : ∀ n, ∃ K', GClass (FunA (TDA Nd L N n)) Nd (TDA Nd L N n) exp K' ∧
    ∀ {x}, TDA Nd L N n x → CN Nd L N n x
  | 0 =>
    let ⟨K', gc, sub⟩ := gclass_depth g no 0
    ⟨K', (gclassH g no gc).fn_up funA_class fun f => funTop_funA f, fun h => sub h.1⟩
  | n + 1 =>
    let ⟨_, gc, sub⟩ := gclassA n
    let ⟨_, cn⟩ := cn_classOk g (n + 1)
    ⟨_, gclassA_succ g gc sub cn⟩

include no in
/-- The pure types of a depth make a semantic class with the top function type. -/
theorem gclassP (n : Nat) : ∃ K', GClass FunTop Nd (TDH Nd L N n) exp K' :=
  let ⟨K', gc, _⟩ := gclass_depth g no n
  ⟨K', gclassH g no gc⟩

include no in
/-- Membership in a pure type does not depend on whether the semantics of the pure types or of the types with arrows
of any larger depth gives it. -/
theorem tdh_transfer {d d' : Nat} (le : d ≤ d') {x : Term} (hx : TDH Nd L N d x) (w : GW) :
    gdw (TDH Nd L N d) Nd exp x w ↔ gdw (TDA Nd L N d') Nd exp x w :=
  let ⟨_, gc₁⟩ := gclassP g no d
  let ⟨_, gc₂, _⟩ := gclassA g no d'
  gdw_transferA gc₁ gc₂ (fun h => tda_mono le (tdh_tda h)) hx w

end

/-! Exactness carries over to semantics that agree on the types of a class closed under the plain operations. -/

section
variable {E : Term → Prop} {K : Nat} {V : Type} {den den' : Term → V → Prop} {Safe : List (Term × Term) → Prop}

theorem _root_.Elixir.STTDescrProofsTest.ElemSemS.congrDen (sem : ElemSemS E K V den Safe) (h : ∀ {a}, E a → ∀ v, den a v ↔ den' a v)
    (term : E (.atom "term"))
    (inter : ∀ {a b c m}, E a → E b → K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → E c)
    (diff : ∀ {a b c m}, E a → E b → K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → E c) :
    ElemSemS E K V den' Safe where
  term := fun v => (h term v).mp (sem.term v)
  inter := fun ha hb hm run v => by
    rw [← h (inter ha hb hm run), ← h ha, ← h hb]; exact sem.inter ha hb hm run v
  diff := fun ha hb hm run v => by
    rw [← h (diff ha hb hm run), ← h ha, ← h hb]; exact sem.diff ha hb hm run v
  resp := fun he he' c d => (h he _).mp (sem.resp he he' c ((h he' _).mpr d))
  empty := fun ha hS hm run => by
    rw [sem.empty ha hS hm run]; exact forall_congr' fun v => not_congr (h ha v)
  inhabited := sem.inhabited
  sub := fun ha hb hS hm run => by
    rw [sem.sub ha hb hS hm run]; exact forall_congr' fun v => imp_congr (h ha v) (h hb v)

theorem ElemDisjSem.congrDen (jsem : ElemDisjSem E K V den Safe) (h : ∀ {a}, E a → ∀ v, den a v ↔ den' a v) :
    ElemDisjSem E K V den' Safe where
  disj := fun ha hb hS hm run => by
    rw [jsem.disj ha hb hS hm run]; exact forall_congr' fun v => imp_congr (h ha v) (imp_congr (h hb v) Iff.rfl)

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- At seen sets whose pure keys hold no values, the checks on pure types are exact for the semantics of the types
with arrows of any larger depth. -/
theorem pure_exact {d d' : Nat} (le : d ≤ d') : ∃ K', ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d) exp S →
    ElemSemS (TDH Nd L N d) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
      ElemDisjSem (TDH Nd L N d) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDH Nd L N d a → TDH Nd L N d b → K' ≤ m →
        Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp a w → gdw (TDA Nd L N d') Nd exp b w) := by
  obtain ⟨K', gcd, -⟩ := gclass_depth g no d
  have gc := gclassH g no gcd
  have gu := univH g no gcd
  have hK := gc.hK
  have h : ∀ {a}, TDH Nd L N d a → ∀ w, gdw (TDH Nd L N d) Nd exp a w ↔ gdw (TDA Nd L N d') Nd exp a w :=
    fun ha w => tdh_transfer g no le ha w
  refine ⟨K' + 15, fun {S} hS => ?_⟩
  obtain ⟨sem, jsem⟩ := group_exact gc gu hS
  refine ⟨sem.congrDen h gc.ops.term (fun ha hb hm run => ?_) (fun ha hb hm run => ?_), jsem.congrDen h,
    fun ha hb hm run => ?_⟩
  · obtain ⟨c', hc', run'⟩ := gc.inter ha hb
    have := (run' _ (by omega)).symm.trans run; cases this; exact hc'
  · obtain ⟨c', hc', run'⟩ := gc.diff ha hb
    have := (run' _ (by omega)).symm.trans run; cases this; exact hc'
  · rw [gsub_exact gc gu hS ha hb hm run]
    exact forall_congr' fun w => imp_congr (h ha w) (h hb w)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Function types decide whether they hold functions under any seen set that holds none of their BDDs, given element
types and domains of the function checks under the seen set with each BDD: the arity keys are the only keys
`fun_empty?/2` puts before the element checks. -/

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop}

/-- Arrows of arity `n` between types `E` whose lists of arguments, and of as many empty types, satisfy `A`. -/
def FunLitA (E : Term → Prop) (A : List Term → Prop) (n : Int) (t : Term) : Prop :=
  FunLit E n t ∧ ∀ k args ret, t = .tuple #[k, Term.list args, ret] → A args ∧ A (args.map fun _ => .map [])

/-- Emptiness of function types under a seen set without their BDDs: the literals of each BDD `b` hold types of a
class `C b` that makes element types of the function checks under the seen set with that BDD, and domains for the
lists of arguments `A b` of its arrows. -/
theorem funA_empty_at (cg : DenCongr E den) {K : Nat} {p : Bool} {R : List (Term × Term)}
    (fx : FunA E (.tuple #[.atom (if p then "union" else "negation"), .map R])) (S : List (Term × Term))
    (C : Term → Term → Prop) (hCE : ∀ b a, C b a → E a)
    (fresh : ∀ k b, mapLookup R k = some b →
      S.any (fun s => decide (Term.compareExact (Term.fuel (.cons k b) s.1) (.cons k b) s.1 = .eq)) = Bool.false)
    (A : Term → List Term → Prop)
    (hC : ∀ k b, mapLookup R k = some b → ∀ n : Nat, k = .integer n → Bdd (FunLitA (C b) (A b) n) b)
    (elem : ∀ k b, mapLookup R k = some b → ∃ (Dm : Term → Prop) (dden : Term → List V → Prop),
      FunElem (C b) den K (.map (S ++ [(.cons k b, .atom "true")])) ∧
      FunDom Dm (C b) den dden K (.map (S ++ [(.cons k b, .atom "true")])) (A b)) :
    ∃ b : Bool, (∀ m, K + 5 ≤ m → Elixir.Module.Types.Descr.«fun_empty?/2» (D m)
        (.tuple #[.atom (if p then "union" else "negation"), .map R]) (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ (n : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow n r) →
        arityOf (.tuple #[.atom (if p then "union" else "negation"), .map R]) (.integer n) (valF E den g) =
          Bool.false) := by
  obtain ⟨p', R', e, ne, bR, kR⟩ := fx
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, Term.map.injEq, and_true] at e
  obtain ⟨-, rfl⟩ := e
  cases p
  · refine ⟨Bool.false, fun m _ => by simp only [Bool.false_eq_true, ↓reduceIte]; unfold Elixir.Module.Types.Descr.«fun_empty?/2»; rfl, ?_⟩
    obtain ⟨n₀, hn₀⟩ := fresh_arities R
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    have := h n₀ [] (by simp)
    simp [arityOf, hn₀ n₀ (Nat.le_refl _)] at this
  · have hl : ∀ b (n : Nat) t, FunLitA (C b) (A b) n t → FunLit E n t :=
      fun b _ _ h => funLit_mono (fun a ha => hCE b a ha) h.1
    have hR : ∀ e ∈ mapEntries R, ∃ n : Nat, e.1 = .integer n ∧ Bdd (FunLitA (C e.2) (A e.2) n) e.2 := by
      intro e me
      have h := mapLookup_of_mem_mapEntries me
      obtain ⟨n, hn⟩ := kR e.1 (by rw [h]; rfl)
      exact ⟨n, hn, hC _ _ h n hn⟩
    obtain ⟨b₁, run₁, sem₁⟩ := fun_union_sem (K := K + 3) cg R S (fun b n t => FunLitA (C b) (A b) n t) hl hR
      (fun e me => fresh _ _ (mapLookup_of_mem_mapEntries me)) (by
        intro e me n hn P N' hP hN LP LN
        obtain ⟨Dm, dden, fe, fd⟩ := elem _ _ (mapLookup_of_mem_mapEntries me)
        exact fun_line_sem fe fd n P N' (posOk_of fun p mp => (LP p mp).1) (posOk_of fun p mp => (LN p mp).1)
          (fun p mp => ((LP p mp).2 _ _ _ rfl).1) (fun q mq => ((LN q mq).2 _ _ _ rfl).1)
          (fun q mq => ((LN q mq).2 _ _ _ rfl).2))
    refine ⟨b₁, fun m hm => run₁ m (by omega), ?_⟩
    rw [sem₁]
    exact forall_congr' fun n => forall_congr' fun g => imp_congr_right fun _ => by rw [arity_tag]; simp

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Element types of the function checks under a seen set, from a subclass of a semantic class whose checks are
exact at that seen set and at the empty one. -/

theorem bool_eq_of_iff {b b' : Bool} {P : Prop} (h : b = Bool.true ↔ P) (h' : b' = Bool.true ↔ P) : b = b' :=
  Bool.eq_iff_iff.mpr (h.trans h'.symm)

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

/-- Emptiness with no seen set, through `empty?/1`. -/
theorem empty1_gdw {C : Term → Prop} {K' : Nat} (sub : ∀ {a}, C a → Ty a) (ops : ElemOk C K')
    (sem0 : ElemSemS C K' GW (gdw Ty Nd exp) (· = [])) {a : Term} (ha : C a) {m : Nat} (hm : K' ≤ m) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (isEmpty (gdw Ty Nd exp) a)) := by
  rcases (tyBase gc).shape (sub ha) with rfl | ⟨X, rfl⟩ | ⟨k, x, S', rfl⟩
  · rw [empty1_term]
    have : isEmpty (gdw Ty Nd exp) (.atom "term") = Bool.false :=
      Bool.eq_false_iff.mpr fun h => (isEmpty_iff _ _).mp h ⟨.atm .nil, wf_atm _⟩ ((tyBase gc).den_term _)
    rw [this]; rfl
  all_goals
    first | rw [empty1_map] | rw [empty1_triple]
    obtain ⟨b, rb⟩ := ops.empty ha []
    rw [rb m hm, bool_eq_of_iff (sem0.empty ha rfl hm (rb m hm)) (isEmpty_iff _ _)]

/-- A subclass of a semantic class, closed under the plain operations, whose checks are exact at a seen set and at the
empty one, makes element types of the function checks under that seen set. -/
theorem funElem_of {C : Term → Prop} {K' : Nat} (hK : K + 3 ≤ K') (sub : ∀ {a}, C a → Ty a)
    (cterm : C (.atom "term")) (cnone : C (.map []))
    (cinter : ∀ {a b}, C a → C b → ∃ c, C c ∧ ∀ m, K' ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c)
    (cdiff : ∀ {a b}, C a → C b → ∃ c, C c ∧ ∀ m, K' ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c)
    (cunion : ∀ {a b}, C a → C b → ∃ c, C c ∧ ∀ m, K' ≤ m →
      Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c)
    (cunf : ∀ {a A}, C a → (∀ m, 3 ≤ m → Unf (D m) a A) → C (.map A))
    (ops : ElemOk C K') (jops : ElemDisj C K') {S : List (Term × Term)}
    (sem : ElemSemS C K' GW (gdw Ty Nd exp) (· = S)) (jsem : ElemDisjSem C K' GW (gdw Ty Nd exp) (· = S))
    (gsub : ∀ {a b : Term} {m : Nat} {s : Bool}, C a → C b → K' ≤ m →
      Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) →
      (s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w))
    (sem0 : ElemSemS C K' GW (gdw Ty Nd exp) (· = [])) (jsem0 : ElemDisjSem C K' GW (gdw Ty Nd exp) (· = []))
    (gsub0 : ∀ {a b : Term} {m : Nat} {s : Bool}, C a → C b → K' ≤ m →
      Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
      (s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w)) :
    FunElem C (gdw Ty Nd exp) (K' + 3) (.map S) := by
  have den_term := (tyBase gc).den_term
  have empty0 : ∀ {a}, C a → ∀ m, K' + 3 ≤ m →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom (isEmpty (gdw Ty Nd exp) a)) := by
    intro a ha m hm
    obtain ⟨b, rb⟩ := ops.empty ha []
    rw [rb m (by omega), bool_eq_of_iff (sem0.empty ha rfl (by omega) (rb m (by omega))) (isEmpty_iff _ _)]
  have stat : ∀ {c}, C c → ∀ Y, c = .map Y → mapLookup Y (.atom "dynamic") = Option.none := by
    intro c hc Y e
    subst e
    rcases gc.cases (sub hc) with h | h | ⟨M, h, sM⟩
    · cases h
    · exact absurd h (map_notin gc Y)
    · cases h; exact sM.static
  -- soundness of disjointness at the empty seen set through `disjoint?/2`
  have disj : ∀ {a b}, C a → C b → ∃ s : Bool,
      (∀ m, K' + 3 ≤ m → Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b = .ok (boolAtom s)) ∧
      (s = Bool.true → ∀ v, gdw Ty Nd exp a v → gdw Ty Nd exp b v → False) := by
    intro a b ha hb
    by_cases ta : a = .atom "term"
    · subst ta
      refine ⟨isEmpty (gdw Ty Nd exp) b, fun m hm => by
        rw [disj2_term_l]; exact empty1_gdw gc sub ops sem0 hb (by omega), fun h v _ hv => ?_⟩
      exact (isEmpty_iff _ _).mp h v hv
    by_cases tb : b = .atom "term"
    · subst tb
      refine ⟨isEmpty (gdw Ty Nd exp) a, fun m hm => by
        rw [disj2_term_r]; exact empty1_gdw gc sub ops sem0 ha (by omega), fun h v hv _ => ?_⟩
      exact (isEmpty_iff _ _).mp h v hv
    obtain ⟨A, uA, sA, eA⟩ := eld_unf gc (sub ha) ta
    obtain ⟨B, uB, sB, eB⟩ := eld_unf gc (sub hb) tb
    have xA := cunf ha uA
    have xB := cunf hb uB
    obtain ⟨s, rs⟩ := jops.disj xA xB []
    refine ⟨s, fun m hm => ?_, fun h v va vb => ?_⟩
    · rw [disj2_unf _ (uA m (by omega)) (uB m (by omega)) ta tb (stat ha) (stat hb) sA.static sB.static,
        disj2_maps _ sA.static sB.static]
      exact rs m hm
    · exact (jsem0.disj xA xB rfl (by omega) (rs (K' + 3) (Nat.le_refl _))).mp h v ((eA v).mp va) ((eB v).mp vb)
  refine {
    phi := {
      inter := fun ha hb => ?_
      diff := fun ha hb => ?_
      empty := fun {a} ha m hm => ?_
      congr := fun {a a'} ha ha' c => funext fun v => propext
        ⟨fun d => sem.resp ha' ha (Lynx.Term.compare_eq_symm c) d, fun d => sem.resp ha ha' c d⟩ }
    union := fun {a b} ha hb => ?_
    neg := fun {a} ha => ?_
    sub := fun {a b} ha hb m hm => ?_
    disj := fun ha hb => disj ha hb
    sdisj := fun {a b} ha hb => ?_
    term := ⟨cterm, den_term⟩
    none := ⟨cnone, gdw_none gc⟩
    empty0 := fun ha m hm => empty0 ha m hm
    empty1 := fun ha m hm => empty1_gdw gc sub ops sem0 ha (by omega)
    ssub := fun {a b} ha hb m hm => ?_
    gsub := fun {a b} ha hb m hm => ?_ }
  · obtain ⟨c, hc, run⟩ := cinter ha hb
    exact ⟨c, hc, fun m hm => run m (by omega), sem.inter ha hb (Nat.le_refl _) (run K' (Nat.le_refl _))⟩
  · obtain ⟨c, hc, run⟩ := cdiff ha hb
    exact ⟨c, hc, fun m hm => run m (by omega), sem.diff ha hb (Nat.le_refl _) (run K' (Nat.le_refl _))⟩
  · obtain ⟨b, rb⟩ := ops.empty ha S
    rw [rb m (by omega), bool_eq_of_iff (sem.empty ha rfl (by omega) (rb m (by omega))) (isEmpty_iff _ _)]
  · obtain ⟨c, hc, run⟩ := cunion ha hb
    obtain ⟨c', -, run', semU⟩ := eld_union gc (sub ha) (sub hb)
    have := (run K' (Nat.le_refl _)).symm.trans (run' K' hK); cases this
    exact ⟨c, hc, fun m hm => run m (by omega), semU⟩
  · rcases (tyBase gc).shape (sub ha) with rfl | ⟨X, rfl⟩ | ⟨k, x, S', rfl⟩
    · refine ⟨.map [], cnone, fun m _ => by unfold Elixir.Module.Types.Descr.«bare_negation/1»; rfl, fun v => ?_⟩
      exact ⟨fun d => absurd d (gdw_none gc v), fun d => absurd (den_term v) d⟩
    all_goals
      obtain ⟨c, hc, run⟩ := cdiff cterm ha
      refine ⟨c, hc, fun m hm => by unfold Elixir.Module.Types.Descr.«bare_negation/1»; exact run m (by omega),
        fun v => ?_⟩
      rw [sem.diff cterm ha (Nat.le_refl _) (run K' (Nat.le_refl _))]
      exact ⟨fun h => h.2, fun h => ⟨den_term v, h⟩⟩
  · obtain ⟨s, rs⟩ := ops.gsub ha hb []
    rw [sub2_eq, rs m (by omega), bool_bp (gsub0 ha hb (by omega) (rs m (by omega)))]
  · obtain ⟨s, rs⟩ := jops.disj ha hb S
    exact ⟨s, fun m hm => rs m (by omega), fun h => (jsem.disj ha hb rfl (by omega) (rs (K' + 3) (Nat.le_refl _))).mp h⟩
  · obtain ⟨s, rs⟩ := ops.sub ha hb S
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    by_cases same : compareExact (fuel b a) b a = .eq
    · simp [Erlang.erlang.«=:=/2», same, boolAtom]
      exact fun x hx hv => sem.resp hb ha (compare_eq_of_compareExact_eq _ _ same) hv
    · simp [Erlang.erlang.«=:=/2», same, rs m (by omega), bool_bp (sem.sub ha hb rfl (by omega) (rs m (by omega)))]
  · obtain ⟨s, rs⟩ := ops.gsub ha hb S
    rw [rs m (by omega), bool_bp (gsub ha hb (by omega) (rs m (by omega)))]

end

theorem _root_.Elixir.STTDescrProofsTest.ElemSemS.mono {E : Term → Prop} {K K' : Nat} {V : Type}
    {den : Term → V → Prop} {Safe : List (Term × Term) → Prop} (sem : ElemSemS E K V den Safe) (le : K ≤ K') :
    ElemSemS E K' V den Safe where
  term := sem.term
  inter := fun ha hb hm run => sem.inter ha hb (by omega) run
  diff := fun ha hb hm run => sem.diff ha hb (by omega) run
  resp := sem.resp
  empty := fun ha hS hm run => sem.empty ha hS (by omega) run
  inhabited := sem.inhabited
  sub := fun ha hb hS hm run => sem.sub ha hb hS (by omega) run

theorem ElemDisjSem.mono {E : Term → Prop} {K K' : Nat} {V : Type} {den : Term → V → Prop}
    {Safe : List (Term × Term) → Prop} (jsem : ElemDisjSem E K V den Safe) (le : K ≤ K') :
    ElemDisjSem E K' V den Safe :=
  ⟨fun ha hb hS hm run => jsem.disj ha hb hS (by omega) run⟩

theorem _root_.Elixir.STTDescrProofsTest.ElemSemS.restrict {E E' : Term → Prop} {K : Nat} {V : Type}
    {den : Term → V → Prop} {Safe : List (Term × Term) → Prop} (sem : ElemSemS E K V den Safe)
    (h : ∀ {a}, E' a → E a) : ElemSemS E' K V den Safe where
  term := sem.term
  inter := fun ha hb hm run => sem.inter (h ha) (h hb) hm run
  diff := fun ha hb hm run => sem.diff (h ha) (h hb) hm run
  resp := fun he he' c d => sem.resp (h he) (h he') c d
  empty := fun ha hS hm run => sem.empty (h ha) hS hm run
  inhabited := sem.inhabited
  sub := fun ha hb hS hm run => sem.sub (h ha) (h hb) hS hm run

theorem ElemDisjSem.restrict {E E' : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop}
    {Safe : List (Term × Term) → Prop} (jsem : ElemDisjSem E K V den Safe) (h : ∀ {a}, E' a → E a) :
    ElemDisjSem E' K V den Safe :=
  ⟨fun ha hb hS hm run => jsem.disj (h ha) (h hb) hS hm run⟩

theorem tdh_le {Nd L : List Term} {N d d₁ : Nat} (le : d ≤ d₁) {x : Term} (h : TDH Nd L N d x) : TDH Nd L N d₁ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨td_le k h.1, h.2⟩

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- At seen sets whose pure keys hold no values, the pure types of a depth are element types of the function checks,
for the semantics of the types with arrows of any larger depth. -/
theorem pure_funElem {d d₁ d' : Nat} (h₁ : d ≤ d₁) (le : d₁ ≤ d') : ∃ K', ∀ {S : List (Term × Term)},
    AllEmpty Nd (TDH Nd L N d₁) exp S → FunElem (TDH Nd L N d) (gdw (TDA Nd L N d') Nd exp) K' (.map S) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KP, gcd, -⟩ := gclass_depth g no d
  have gcP := gclassH g no gcd
  have guP := univH g no gcd
  obtain ⟨KE, ex⟩ := pure_exact g no le
  refine ⟨KA + 3 + KP + KE + 3, fun hS => ?_⟩
  obtain ⟨sem, jsem, gsub⟩ := ex hS
  obtain ⟨sem0, jsem0, gsub0⟩ := ex (allEmpty_nil (Nd := Nd) (Ty := TDH Nd L N d₁) (exp := exp))
  have sub : ∀ {a}, TDH Nd L N d a → TDH Nd L N d₁ a := fun h => tdh_le h₁ h
  have up : ∀ {X : Nat → Term → Term → Term → Prop}, (∀ {a b}, TDH Nd L N d a → TDH Nd L N d b → ∃ c, TDH Nd L N d c ∧ ∀ m, KP ≤ m → X m a b c) →
      ∀ {a b}, TDH Nd L N d a → TDH Nd L N d b → ∃ c, TDH Nd L N d c ∧ ∀ m, KA + 3 + KP + KE ≤ m → X m a b c :=
    fun h _ _ ha hb => let ⟨c, hc, run⟩ := h ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
  exact funElem_of gcA (K' := KA + 3 + KP + KE) (by omega) (fun h => tda_mono (Nat.le_trans h₁ le) (tdh_tda h)) gcP.ops.term
    gcP.ops.none (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) gcP.inter)
    (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) gcP.diff)
    (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) gcP.union)
    (fun ha uA => unf_ty gcP guP ha uA) (gcP.ops.mono (by omega)) (gcP.jops.mono (by omega))
    ((sem.restrict sub).mono (by omega)) ((jsem.restrict sub).mono (by omega))
    (fun ha hb hm run => gsub (sub ha) (sub hb) (by omega) run)
    ((sem0.restrict sub).mono (by omega)) ((jsem0.restrict sub).mono (by omega))
    (fun ha hb hm run => gsub0 (sub ha) (sub hb) (by omega) run)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Domains of arrows between pure types: closed tuple types of their arguments, which hold only tuples. -/

/-- Maps whose only field is the tuple field. -/
def TupOnly (t : Term) : Prop := ∃ X, t = .map X ∧ ∀ q, (mapLookup X q).isSome → q = .atom "tuple"

/-- Lists of arguments whose domain is under the deep invariant. -/
def DomH (N : Nat) (L : List Term) (l : List Term) : Prop :=
  ∀ T, Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list l) = .ok T → HashD N (· ∈ L) T

theorem FunDom.mono {V : Type} {Dm E : Term → Prop} {den : Term → V → Prop} {dden : Term → List V → Prop}
    {K K' : Nat} {seen : Term} {Args : List Term → Prop} (fd : FunDom Dm E den dden K seen Args) (le : K ≤ K') :
    FunDom Dm E den dden K' seen Args where
  dom := fd.dom
  none := fd.none
  isMap := fd.isMap
  union := fun ha hb => let ⟨c, hc, run, sem⟩ := fd.union ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  inter := fun ha hb => let ⟨c, hc, run, sem⟩ := fd.inter ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  diff := fun ha hb => let ⟨c, hc, run, sem⟩ := fd.diff ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  empty := fun ha m hm => fd.empty ha m (by omega)
  emptySeen := fun ha m hm => fd.emptySeen ha m (by omega)
  ssub := fun ha hb m hm => fd.ssub ha hb m (by omega)

theorem gw_tuple {Ty : Term → Prop} {Nd : List Term} {exp : Term → Term} {w : GW}
    (h : (gptW Ty Nd exp w).1.1 = "tuple") : ∃ vs, w = gwTup vs := by
  obtain ⟨vs, hv, -⟩ := point_tuple h
  refine ⟨vs.map toW, Subtype.ext ?_⟩
  simp only [gwTup, hv, List.map_map]
  congr 1
  conv => lhs; rw [← List.map_id vs]
  exact List.map_congr_left fun y my => (toW_val (w.2.comp (by rw [hv]; exact my))).symm

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

theorem tupOnly_tuple {t : Term} (ht : TupOnly t) {w : GW} (hw : gdw Ty Nd exp t w) : ∃ vs, w = gwTup vs := by
  obtain ⟨X, rfl, keys⟩ := ht
  rw [gdw_map_iff gc] at hw
  apply gw_tuple
  cases h : mapLookup X (.atom (gptW Ty Nd exp w).1.1) with
  | none => rw [h, dn_none] at hw; cases hw
  | some x =>
    have := keys _ (by rw [h]; rfl)
    simpa using this

theorem tupOnly_empty {t : Term} (ht : TupOnly t) :
    (∀ w, ¬gdw Ty Nd exp t w) ↔ ∀ x, ¬gdw Ty Nd exp t (gwTup x) := by
  refine ⟨fun h x => h _, fun h w hw => ?_⟩
  obtain ⟨vs, rfl⟩ := tupOnly_tuple gc ht hw
  exact h vs hw

theorem tupOnly_sub {a b : Term} (ha : TupOnly a) :
    (∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w) ↔ ∀ x, gdw Ty Nd exp a (gwTup x) → gdw Ty Nd exp b (gwTup x) := by
  refine ⟨fun h x => h _, fun h w hw => ?_⟩
  obtain ⟨vs, rfl⟩ := tupOnly_tuple gc ha hw
  exact h vs hw

omit gc in
theorem lookup_single_tuple (v : Term) (q : Term) :
    mapLookup [(Term.atom "tuple", v)] q =
      if compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq then some v else Option.none := by
  by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq <;> simp [mapLookup, e]

/-- The domain of arguments holds the tuples of values of the arguments. -/
theorem dom_gdw {l : List Term} (hl : ∀ a ∈ l, Ty a) {k : Int}
    (lit : TLit Ty (.tuple #[.integer k, .atom "closed", Term.list l])) (x : List GW) :
    gdw Ty Nd exp (.map [(.atom "tuple", .tuple #[.integer k, .atom "closed", Term.list l])]) (gwTup x) ↔
      FunSem.InDomR (l.map (gdw Ty Nd exp)) x := by
  rw [gdw_map_iff gc, gptW_tup, lookup_single_tuple]
  simp only [atom_compareExact_eq, ↓reduceIte, dn_tuple]
  rw [denO_bdd tlit_not (Bdd.leaf_iff.mpr lit), eval_leaf,
    vT_litR (fun e e' v he he' c d => gdw_resp gc he he' c v d) (Or.inr rfl) hl]
  exact inT_dom l x

end

/-- Pure maps nest their fields over pure types. -/
theorem tdh_nest {Nd L : List Term} {N d : Nat} {exp : Term → Term} {K' : Nat}
    (gc : GClass FunTop Nd (TDH Nd L N d) exp K') {X : List (Term × Term)} (h : TDH Nd L N d (.map X)) :
    NestFields (TDH Nd L N d) X := by
  rcases gc.cases h with e | mn | ⟨M, e, sM⟩
  · cases e
  · exact absurd mn (map_notin gc X)
  · cases e; exact descr_nestFields (sM.mono_fun fun f => funTop_funA f)

/-- Seen sets without BDDs keyed by an arity. -/
def NoArity (S : List (Term × Term)) : Prop := ∀ e ∈ S, ∀ (i : Int) (y : Term), e.1 ≠ .cons (.integer i) y

theorem noArity_fresh {S : List (Term × Term)} (hS : NoArity S) (i : Int) (b : Term) :
    S.any (fun s => decide (Term.compareExact (Term.fuel (.cons (.integer i) b) s.1) (.cons (.integer i) b) s.1 = .eq)) =
      Bool.false := by
  simp only [List.any_eq_false, decide_eq_true_eq]
  intro e me hit
  obtain ⟨y, ys, e₁, ey, -⟩ := cons_exact hit
  exact hS e me i ys (by rw [e₁, ← (int_exact ey).mp rfl])

/-- BDDs keyed by an arity are never the keys of a group. -/
theorem allEmpty_put_arity {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} (shape : ∀ n ∈ Nd, IsNode n)
    {S : List (Term × Term)} (hS : AllEmpty Nd Ty exp S) (i : Int) (b : Term) :
    AllEmpty Nd Ty exp (S ++ [(.cons (.integer i) b, .atom "true")]) := by
  intro n e me k gk c w hw
  rcases mem_put_seen.mp me with rfl | me
  · exfalso
    rcases gk with mn | ⟨K₀, x, rfl, -⟩ | ⟨K₀, x, y, rfl, -⟩
    · obtain ⟨k', x', S', rfl⟩ := shape k mn
      obtain ⟨ys, e', -⟩ := tuple_exact c
      cases e'
    · obtain ⟨y, ys, e', ey, -⟩ := cons_exact c
      cases e'
      have := (atom_exact ey).mp rfl
      cases this
    · obtain ⟨y', ys, e', ey, -⟩ := cons_exact c
      cases e'
      obtain ⟨zs, e'', -⟩ := tuple_exact ey
      cases e''
  · exact hS n e me k gk c w hw

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Function types whose arrows are between pure types: exact emptiness under seen sets whose pure keys hold no
values and that hold no BDD keyed by an arity, when the domains of the arrows are under the deep invariant. -/

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- At seen sets whose pure keys hold no values, the domains of arrows between pure types, under the deep invariant,
are domains of the function checks. -/
theorem pure_funDom {d d₁ d' : Nat} (h₁ : d + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K', ∀ {S : List (Term × Term)},
    AllEmpty Nd (TDH Nd L N d₁) exp S →
    FunDom (fun t => TDH Nd L N (d + 1) t ∧ TupOnly t) (TDH Nd L N d) (gdw (TDA Nd L N d') Nd exp)
      (fun t x => gdw (TDA Nd L N d') Nd exp t (gwTup x)) K' (.map S) (DomH N L) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K1, gcd1, -⟩ := gclass_depth g no (d + 1)
  have gc1 := gclassH g no gcd1
  obtain ⟨Kd, gcdd, -⟩ := gclass_depth g no d
  have gcd := gclassH g no gcdd
  obtain ⟨KE, ex⟩ := pure_exact g no le
  have hK1 := gc1.hK
  have hKA := gcA.hK
  have toA : ∀ {a}, TDH Nd L N (d + 1) a → TDA Nd L N d' a := fun h => tda_mono (by omega) (tdh_tda h)
  have toA0 : ∀ {a}, TDH Nd L N d a → TDA Nd L N d' a := fun h => tda_mono (by omega) (tdh_tda h)
  have toD : ∀ {a}, TDH Nd L N (d + 1) a → TDH Nd L N d₁ a := fun h => tdh_le h₁ h
  have emptyAt : ∀ {S'}, AllEmpty Nd (TDH Nd L N d₁) exp S' → ∀ {a}, TDH Nd L N (d + 1) a ∧ TupOnly a →
      ∀ m, KA + 3 + K1 + KE + 2 ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S') =
        .ok (boolAtom (bp (∀ x, ¬gdw (TDA Nd L N d') Nd exp a (gwTup x)))) := by
    intro S' hS' a ha m hm
    obtain ⟨b, rb⟩ := gc1.ops.empty ha.1 S'
    rw [rb m (by omega)]
    congr 2
    apply bool_bp
    rw [(ex hS').1.empty (toD ha.1) rfl (by omega) (rb m (by omega))]
    exact tupOnly_empty gcA ha.2
  refine ⟨KA + 3 + K1 + KE + 2, fun {S} hS => ?_⟩
  refine {
    dom := fun l hA hl => ?_
    none := ⟨⟨gc1.ops.none, [], rfl, fun q h => by simp [mapLookup] at h⟩, fun x => gdw_none gcA _⟩
    isMap := fun ⟨_, X, e, _⟩ => ⟨X, e⟩
    union := fun {a b} ha hb => ?_
    inter := fun {a b} ha hb => ?_
    diff := fun {a b} ha hb => ?_
    empty := fun ha m hm => emptyAt allEmpty_nil ha m hm
    emptySeen := fun ha m hm => emptyAt hS ha m hm
    ssub := fun {a b} ha hb m hm => ?_ }
  · have stat : ∀ e ∈ l, Static e := fun e me => by
      rcases gcd.cases (hl e me) with h | h | ⟨M, h, sM⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (gcd.shape e h))
      · exact Or.inr (Or.inl ⟨M, h, sM.static⟩)
    obtain ⟨k, run, key⟩ := args_domain_key l stat
    have lit : ∀ {E : Term → Prop}, (∀ e ∈ l, E e) → TLit E (.tuple #[.integer k, .atom "closed", Term.list l]) :=
      fun hE => ⟨⟨⟨k, "closed", l, rfl, Or.inr rfl, hE⟩, fun ⟨_, e⟩ => by simp at e⟩, key⟩
    refine ⟨_, ⟨⟨Or.inr ⟨_, rfl, ⟨fun q h => ?_, fun name w h => ?_⟩⟩, hA _ run⟩, _, rfl, fun q h => ?_⟩, run,
      fun x => dom_gdw gcA (fun a ma => toA0 (hl a ma)) (lit fun a ma => toA0 (hl a ma)) x⟩
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e; exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
      · simp at h
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e
        simp only [atom_compareExact_eq, Term.atom.injEq] at e
        subst e
        simp at h; subst h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Bdd.leaf_iff.mpr (lit fun e me => (hl e me).1))⟩))))
      · simp at h
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e; exact (compareExact_eq_atom _ _).mp e
      · simp at h
  · obtain ⟨c, hc, run⟩ := gc1.union ha.1 hb.1
    obtain ⟨c', -, run', semU⟩ := eld_union gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + 3 + K1) (by omega)).symm.trans (run (KA + 3 + K1) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_union A B (tdh_nest gc1 ha.1) (tdh_nest gc1 hb.1)
    have := (run (K1 + 2) (by omega)).symm.trans (runU (K1 + 2) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => (keys q h).elim (tA q) (tB q)⟩, fun m hm => run m (by omega),
      fun x => semU _⟩
  · obtain ⟨c, hc, run⟩ := gc1.inter ha.1 hb.1
    obtain ⟨c', -, run', semI⟩ := eld_inter gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + 3 + K1) (by omega)).symm.trans (run (KA + 3 + K1) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_inter A B (tdh_nest gc1 ha.1) (tdh_nest gc1 hb.1)
    have := (run (K1 + 2) (by omega)).symm.trans (runU (K1 + 2) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega), fun x => semI _⟩
  · obtain ⟨c, hc, run⟩ := gc1.diff ha.1 hb.1
    obtain ⟨c', -, run', semD⟩ := eld_diff gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + 3 + K1) (by omega)).symm.trans (run (KA + 3 + K1) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_diff_fold gc1.ops.term (.map A) A B (tdh_nest gc1 ha.1) (tdh_nest gc1 hb.1)
      (Or.inl rfl)
    have := (run (K1 + 3) (by omega)).symm.trans (runU (K1 + 3) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega), fun x => semD _⟩
  · show Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map S) = Except.ok (boolAtom (bp (∀ x, gdw (TDA Nd L N d') Nd exp a (gwTup x) → gdw (TDA Nd L N d') Nd exp b (gwTup x))))
    obtain ⟨s, rs⟩ := gc1.ops.sub ha.1 hb.1 S
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    by_cases same : compareExact (fuel b a) b a = .eq
    · have h : bp (∀ x, gdw (TDA Nd L N d') Nd exp a (gwTup x) → gdw (TDA Nd L N d') Nd exp b (gwTup x)) =
          Bool.true :=
        bp_true.mpr fun x hx => gdw_resp gcA (toA hb.1) (toA ha.1) (compare_eq_of_compareExact_eq _ _ same) _ hx
      rw [h]; simp [Erlang.erlang.«=:=/2», same, boolAtom]
    · have e : s = bp (∀ x, gdw (TDA Nd L N d') Nd exp a (gwTup x) → gdw (TDA Nd L N d') Nd exp b (gwTup x)) :=
        bool_bp (((ex hS).1.sub (toD ha.1) (toD hb.1) rfl (by omega) (rs m (by omega))).trans (tupOnly_sub gcA ha.2))
      simp [Erlang.erlang.«=:=/2», same, rs m (by omega), ← e]

/-- Function types whose arrows are between pure types, with domains under the deep invariant, decide whether they hold
functions, under seen sets whose pure keys hold no values and that hold no BDD keyed by an arity. -/
theorem pure_fun_exact {d d₁ d' : Nat} (h₁ : d + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K', ∀ {S : List (Term × Term)},
    AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S → ∀ {p : Bool} {R : List (Term × Term)},
    FunA (TDH Nd L N d) (.tuple #[.atom (if p then "union" else "negation"), .map R]) →
    (∀ k b, mapLookup R k = some b → ∀ n : Nat, k = .integer n → Bdd (FunLitA (TDH Nd L N d) (DomH N L) n) b) →
    ∃ b : Bool, (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«fun_empty?/2» (D m)
        (.tuple #[.atom (if p then "union" else "negation"), .map R]) (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ (n : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow n r) →
        arityOf (.tuple #[.atom (if p then "union" else "negation"), .map R]) (.integer n)
          (valF (TDH Nd L N d) (gdw (TDA Nd L N d') Nd exp) g) = Bool.false) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨Ke, fe⟩ := pure_funElem g no (d := d) (d₁ := d₁) (by omega) le
  obtain ⟨Kd, fd⟩ := pure_funDom g no h₁ le
  have toA0 : ∀ {a}, TDH Nd L N d a → TDA Nd L N d' a := fun h => tda_mono (by omega) (tdh_tda h)
  refine ⟨Ke + Kd + 5, fun {S} hS hN {p R} fx hC => ?_⟩
  have kR : NatKeys R := by
    obtain ⟨p', R', e, -, -, kR⟩ := fx
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, Term.map.injEq, and_true] at e
    obtain ⟨-, rfl⟩ := e
    exact kR
  have cg : DenCongr (TDH Nd L N d) (gdw (TDA Nd L N d') Nd exp) := fun {a a'} ha ha' c => funext fun v => propext
    ⟨fun h => gdw_resp gcA (toA0 ha') (toA0 ha) (Lynx.Term.compare_eq_symm c) v h,
      fun h => gdw_resp gcA (toA0 ha) (toA0 ha') c v h⟩
  exact funA_empty_at (K := Ke + Kd) cg fx S (fun _ => TDH Nd L N d) (fun _ _ h => h)
    (fun k b hb => by
      obtain ⟨n, rfl⟩ := kR k (by rw [hb]; rfl)
      exact noArity_fresh hN n b)
    (fun _ => DomH N L) hC
    (fun k b hb => by
      obtain ⟨n, rfl⟩ := kR k (by rw [hb]; rfl)
      have hS' := allEmpty_put_arity gcA.shape hS n b
      exact ⟨_, _, (fe hS').mono (by omega), (fd hS').mono (by omega)⟩)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Function values: every arity with valid rows of values is the point of a value, and function fields hold the
function values whose arity they hold under the valuation of the rows. -/

theorem map_none_replicate {A B : Type} (f : A → B) :
    ∀ (l : List (Option A)) (k : Nat), l.map (Option.map f) = List.replicate k none → l = List.replicate k none
  | [], k, h => by cases k <;> simp_all
  | o :: os, k, h => by
    cases k with
    | zero => simp at h
    | succ k =>
      simp [List.replicate_succ] at h ⊢
      exact ⟨h.1, map_none_replicate f os k h.2⟩

/-- The function of arity `n` with the given rows of well-formed values. -/
def gwFn' (n : Nat) (g : List (FunSem.Row GW)) (hg : ∀ r ∈ g, FunSem.ValidRow n r) : GW :=
  ⟨.fn n (g.map (rowMap Subtype.val)), GVal.wf_of (fun r mr => by
    obtain ⟨r', mr', rfl⟩ := List.mem_map.mp mr
    obtain ⟨len, nn⟩ := hg r' mr'
    refine ⟨by simp [rowMap, len], fun ⟨h₁, h₂⟩ => nn ⟨map_none_replicate _ _ _ h₁, ?_⟩⟩
    simpa [rowMap] using h₂) fun c hc => by
    obtain ⟨r, mr, h⟩ := (show ∃ r ∈ g.map (rowMap Subtype.val), some c ∈ r.1 ∨ r.2 = some c from hc)
    obtain ⟨r', -, rfl⟩ := List.mem_map.mp mr
    rcases h with h | h
    · obtain ⟨o, -, ho⟩ := List.mem_map.mp h
      cases o with
      | none => cases ho
      | some w => simp at ho; rw [← ho]; exact w.2
    · cases e : r'.2 with
      | none => simp [rowMap, e] at h
      | some w => simp [rowMap, e] at h; rw [← h]; exact w.2⟩

theorem gptW_fn' {Ty : Term → Prop} {Nd : List Term} {exp : Term → Term} (n : Nat) (g : List (FunSem.Row GW))
    (hg : ∀ r ∈ g, FunSem.ValidRow n r) :
    (gptW Ty Nd exp (gwFn' n g hg)).1 = ("fun", (0, .integer n, valF Ty (gdw Ty Nd exp) g)) := by
  simp only [gptW, gwFn', gpoint]
  rw [valF_map]
  rfl

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

theorem gdw_cg : DenCongr Ty (gdw Ty Nd exp) := fun ha ha' c => funext fun v => propext
  ⟨fun h => gdw_resp gc ha' ha (Lynx.Term.compare_eq_symm c) v h, fun h => gdw_resp gc ha ha' c v h⟩

/-- A function field holds no function value exactly when, for every arity and valid rows of values, it does not
hold the valuation of arrows the rows induce, for any class of the arrows' types inside the class. -/
theorem fun_field_empty {C : Term → Prop} (sub : ∀ {a}, C a → Ty a) {p : Bool} {R : List (Term × Term)}
    (fx : FunA C (.tuple #[.atom (if p then "union" else "negation"), .map R])) :
    (∀ w, ¬((gptW Ty Nd exp w).1.1 = "fun" ∧
        dn "fun" (some (.tuple #[.atom (if p then "union" else "negation"), .map R])) (gptW Ty Nd exp w).1.2 =
          Bool.true)) ↔
      ∀ (n : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow n r) →
        arityOf (.tuple #[.atom (if p then "union" else "negation"), .map R]) (.integer n)
          (valF C (gdw Ty Nd exp) g) = Bool.false := by
  obtain ⟨p', R', e, -, bR, kR⟩ := fx
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, Term.map.injEq, and_true] at e
  obtain ⟨-, rfl⟩ := e
  have cgC : DenCongr C (gdw Ty Nd exp) := fun ha ha' c => gdw_cg gc (sub ha) (sub ha') c
  -- the valuations of the two classes agree on the arrows of the field
  have agree : ∀ (n : Nat) (g : List (FunSem.Row GW)),
      arityOf (.tuple #[.atom (if p then "union" else "negation"), .map R]) (.integer n) (valF Ty (gdw Ty Nd exp) g) =
        arityOf (.tuple #[.atom (if p then "union" else "negation"), .map R]) (.integer n) (valF C (gdw Ty Nd exp) g) := by
    intro n g
    rw [arity_tag, arity_tag]
    congr 1
    simp only [evalR]
    cases hb : mapLookup R (.integer n) with
    | none => rfl
    | some b =>
      simp only [Option.elim]
      refine eval_ext (bR _ _ hb) fun t ht => ?_
      obtain ⟨n', -, k, args, ret, rfl, -, hargs, hret⟩ := ht
      apply Bool.eq_iff_iff.mpr
      rw [valF_iff cgC g hargs hret, valF_iff (gdw_cg gc) g (fun a ma => sub (hargs a ma)) (sub hret)]
  constructor
  · intro h n g hg
    rw [← agree]
    cases hv : arityOf (.tuple #[.atom (if p then "union" else "negation"), .map R]) (.integer n)
      (valF Ty (gdw Ty Nd exp) g)
    · rfl
    · exact absurd ⟨by rw [gptW_fn'], by rw [gptW_fn', dn_fun]; exact hv⟩ (h (gwFn' n g hg))
  · rintro h w ⟨hn, hd⟩
    obtain ⟨n, g, ea, hg, eρ⟩ := (gptW Ty Nd exp w).2.2.2.2.2.2.2 hn
    rw [dn_fun, ea, eρ, agree, h n g hg] at hd
    cases hd

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Emptiness of maps field by field: a map type is empty exactly when each of its fields, as a map type of its own,
is empty. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

theorem single_gdw {name : String} {x : Term} (w : GW) :
    gdw Ty Nd exp (.map [(.atom name, x)]) w ↔
      (gptW Ty Nd exp w).1.1 = name ∧ dn name (some x) (gptW Ty Nd exp w).1.2 = Bool.true := by
  rw [gdw_map_iff gc]
  by_cases e : (gptW Ty Nd exp w).1.1 = name
  · rw [e]; simp [mapLookup]
  · have : mapLookup [(.atom name, x)] (.atom (gptW Ty Nd exp w).1.1) = Option.none := by
      simp [mapLookup, atom_compareExact_eq]; exact e
    rw [this, dn_none]; simp [e]

theorem map_empty_fields {M : List (Term × Term)} :
    (∀ w, ¬gdw Ty Nd exp (.map M) w) ↔
      ∀ name x, mapLookup M (.atom name) = some x → ∀ w, ¬gdw Ty Nd exp (.map [(.atom name, x)]) w := by
  constructor
  · intro h name x hx w hw
    obtain ⟨hn, hd⟩ := (single_gdw gc w).mp hw
    exact h w (by rw [gdw_map_iff gc, hn, hx]; exact hd)
  · intro h w hw
    rw [gdw_map_iff gc] at hw
    cases hx : mapLookup M (.atom (gptW Ty Nd exp w).1.1) with
    | none => rw [hx, dn_none] at hw; cases hw
    | some x =>
      rw [hx] at hw
      exact h _ x hx w ((single_gdw gc w).mpr ⟨rfl, hw⟩)

/-- The structural fields of the types of a semantic class decide their emptiness at any seen set. -/
theorem field_kind_run {name : String} {x : Term} (fx : FieldC Fn (TField Ty) (LF Ty) (MField Ty) name x)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") (S : List (Term × Term)) :
    ∃ b, ∀ m, K + 4 ≤ m →
      Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b) := by
  rcases lz with rfl | rfl | rfl
  · obtain ⟨b, run⟩ := tuple_total gc.ops ⟨gc.diff⟩ S (w := x)
      ((fieldC_tuple fx).imp id fun wx => wx.mono fun t ht => ht.1)
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩
  · obtain ⟨b, run⟩ := map_total gc.ops ⟨gc.diff⟩ gc.jops S (w := x)
      ((fieldC_map fx).imp id fun wx => wx.mono fun t ht => mlit_ok ht)
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩
  · obtain ⟨b, run⟩ := list_total gc.ops ⟨gc.diff⟩
      (fun e he => let ⟨e', run, he', _⟩ := eld_tail gc he; ⟨e', run, he'⟩) S (w := x)
      ((fieldC_list fx).mono fun t ht => by
        obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
        exact ⟨k, a, b, rfl, ha, hb⟩)
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩

end

/-- The emptiness check of a map field by field: given, for each field, a Boolean that its emptiness check gives
(none for the basic fields) and that answers whether the field is empty, the check of the map gives the conjunction. -/
theorem descr_empty_fields {M : List (Term × Term)} (static : mapLookup M (.atom "dynamic") = Option.none)
    (ne : M ≠ []) (keys : ∀ name x, mapLookup M (.atom name) = some x → name ∈ names) {S : Term} {m : Nat}
    (FE : String → Term → Prop) (b : String → Term → Bool)
    (run : ∀ name x, mapLookup M (.atom name) = some x → (name = "tuple" ∨ name = "map" ∨ name = "list" ∨ name = "fun") →
      Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x S = .ok (boolAtom (b name x)))
    (basic : ∀ name x, mapLookup M (.atom name) = some x → (name = "atom" ∨ name = "bitmap") → ¬FE name x)
    (sem : ∀ name x, mapLookup M (.atom name) = some x → (b name x = Bool.true ↔ FE name x)) :
    ∃ bM, Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) S = .ok (boolAtom bM) ∧
      (bM = Bool.true ↔ ∀ name x, mapLookup M (.atom name) = some x → FE name x) := by
  have pick : ∀ name, ∃ bk : Bool, (∀ x, mapLookup M (.atom name) = some x → b name x = bk) := by
    intro name
    cases h : mapLookup M (.atom name) with
    | none => exact ⟨Bool.true, fun x hx => by cases hx⟩
    | some x => exact ⟨b name x, fun x' hx => by cases hx; rfl⟩
  obtain ⟨bt, et⟩ := pick "tuple"
  obtain ⟨bm, em⟩ := pick "map"
  obtain ⟨bl, el⟩ := pick "list"
  obtain ⟨bf, ef⟩ := pick "fun"
  have r := descr_empty_run (D m) static ne (S := S) (bt := bt) (bm := bm) (bl := bl) (bf := bf)
    (fun x hx => by
      have := run "tuple" x hx (by simp); rw [et x hx] at this
      simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using this)
    (fun x hx => by
      have := run "map" x hx (by simp); rw [em x hx] at this
      simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using this)
    (fun x hx => by
      have := run "list" x hx (by simp); rw [el x hx] at this
      simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using this)
    (fun x hx => by
      have := run "fun" x hx (by simp); rw [ef x hx] at this
      simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using this)
  refine ⟨_, r, ?_⟩
  -- each field's conjunct
  have conj : ∀ name, name = "tuple" ∨ name = "map" ∨ name = "list" ∨ name = "fun" → ∀ bk : Bool,
      (∀ x, mapLookup M (.atom name) = some x → b name x = bk) →
      (((mapLookup M (.atom name)).isNone || bk) = Bool.true ↔
        ∀ x, mapLookup M (.atom name) = some x → FE name x) := by
    intro name hn bk ek
    cases hx : mapLookup M (.atom name) with
    | none => simp
    | some x =>
      simp only [Option.isNone_some, Bool.false_or]
      rw [← ek x hx, sem name x hx]
      exact ⟨fun h x' e => by cases e; exact h, fun h => h x rfl⟩
  have bas : ∀ name, name = "atom" ∨ name = "bitmap" →
      ((!(mapLookup M (.atom name)).isSome) = Bool.true ↔ ∀ x, mapLookup M (.atom name) = some x → FE name x) := by
    intro name hn
    cases hx : mapLookup M (.atom name) with
    | none => simp
    | some x =>
      simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, false_iff]
      exact fun h => basic name x hx hn (h x rfl)
  simp only [Bool.and_eq_true]
  rw [bas "atom" (by simp), bas "bitmap" (by simp), conj "tuple" (by simp) bt et, conj "map" (by simp) bm em,
    conj "list" (by simp) bl el, conj "fun" (by simp) bf ef]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hm⟩, hl⟩, hf⟩ name x hx
    rcases names_mem (keys name x hx) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb x hx
    · exact ha x hx
    · exact hf x hx
    · exact hl x hx
    · exact ht x hx
    · exact hm x hx
  · intro h
    exact ⟨⟨⟨⟨⟨h _, h _⟩, h _⟩, h _⟩, h _⟩, h _⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Types with arrows between the group's own element types: the maps of depth 1, whose only non-pure field is the
function field. Their emptiness is exact under seen sets whose pure keys hold no values and without arity keys. -/

/-- The arrows of the deep invariant with static arguments have domains under it, as do the arrows of as many empty
types. -/
def DomClosed (N : Nat) (L : List Term) : Prop :=
  ∀ (k : Int) (args : List Term) (ret : Term), Term.tuple #[.integer k, Term.list args, ret] ∈ L →
    (∀ a ∈ args, StaticG a) → DomH N L args ∧ DomH N L (args.map fun _ => .map [])

theorem funLitA_of {N : Nat} {L : List Term} (dc : DomClosed N L) {E : Term → Prop}
    (stat : ∀ {a}, E a → StaticG a) {q b : Term} (wb : Bdd (FunArityN E q) b) (hb : HashD N (· ∈ L) b) {n : Nat} (hq : q = .integer n) :
    Bdd (FunLitA E (DomH N L) n) b := by
  refine (bdd_hashD wb hb).mono fun t ⟨⟨n', e, lit⟩, ht⟩ => ?_
  have hn : n' = n := by rw [hq] at e; simp only [Term.integer.injEq] at e; omega
  subst hn
  refine ⟨lit, fun k args ret et => ?_⟩
  obtain ⟨k', args', ret', rfl, -, hargs, -⟩ := lit
  obtain ⟨-, rfl, rfl⟩ := enc_inj et
  exact dc k' args' ret' ((hashD_tuple3.mp ht).2.2.2 k' rfl) fun a ma => stat (hargs a ma)

/-- The types of a semantic class are static. -/
theorem tdh_static {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
    (gc : GClass Fn Nd Ty exp K) {a : Term} (ha : Ty a) : StaticG a := by
  rcases gc.cases ha with h | h | ⟨M, h, sM⟩
  · exact Or.inl h
  · obtain ⟨k, x, S, e⟩ := gc.shape a h; exact Or.inr (Or.inr ⟨k, x, S, e⟩)
  · exact Or.inr (Or.inl ⟨M, h, sM.static⟩)

/-- The emptiness check of a map with one structural or function field is the check of that field. -/
theorem single_kind_run {name : String} {x : Term} {S : Term} {m : Nat} {bk : Bool}
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list" ∨ name = "fun")
    (run : Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x S = .ok (boolAtom bk)) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map [(.atom name, x)]) S = .ok (boolAtom bk) := by
  rcases lz with rfl | rfl | rfl | rfl <;>
  · rw [descr_empty_run (D m) (by simp [mapLookup]) (by simp) (bt := bk) (bm := bk) (bl := bk) (bf := bk)
      (fun x' h => by simp [mapLookup] at h <;> (subst h; simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run))
      (fun x' h => by simp [mapLookup] at h <;> (subst h; simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run))
      (fun x' h => by simp [mapLookup] at h <;> (subst h; simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run))
      (fun x' h => by simp [mapLookup] at h <;> (subst h; simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run))]
    simp [mapLookup]

/-- A map with one basic field is not empty for its emptiness check. -/
theorem single_basic_run {name : String} {x : Term} {S : Term} {m : Nat} (lz : name = "atom" ∨ name = "bitmap") :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map [(.atom name, x)]) S = .ok (boolAtom Bool.false) := by
  rcases lz with rfl | rfl <;>
  · rw [descr_empty_run (D m) (by simp [mapLookup]) (by simp) (bt := Bool.true) (bm := Bool.true) (bl := Bool.true)
      (bf := Bool.true) (fun x' h => by simp [mapLookup] at h) (fun x' h => by simp [mapLookup] at h)
      (fun x' h => by simp [mapLookup] at h) (fun x' h => by simp [mapLookup] at h)]
    simp [mapLookup]

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The types with arrows between the group's own element types decide their emptiness exactly, under seen sets whose
pure keys hold no values and that hold no BDD keyed by an arity, when the arrows of the deep invariant have domains
under it. -/
theorem arrow_empty1 (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S → ∀ {a : Term}, TDA Nd L N 1 a →
    ∃ b : Bool, (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp a w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KE, ex⟩ := pure_exact g no le
  obtain ⟨KF, fex⟩ := pure_fun_exact g no (d := 0) (by omega : 0 + 1 ≤ d₁) le
  obtain ⟨KD, gcdD, -⟩ := gclass_depth g no d₁
  have gcD := gclassH g no gcdD
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no 0
  have gc0 := gclassH g no gcd0
  have hKA := gcA.hK
  refine ⟨KA + KE + KF + KD + 4, fun {S} hS hN {a} ha => ?_⟩
  rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
  · have hD : TDH Nd L N d₁ a := tdh_le (by omega) ha
    obtain ⟨b, rb⟩ := gcD.ops.empty hD S
    exact ⟨b, fun m hm => rb m (by omega), (ex hS).1.empty hD rfl (by omega) (rb (KE + KD) (by omega))⟩
  by_cases ne : M = []
  · subst ne
    exact ⟨Bool.true, fun m _ => by rw [empty_none_seen]; rfl, ⟨fun _ w => gdw_none gcA w, fun _ => rfl⟩⟩
  have toA0 : ∀ {x}, TDA Nd L N 0 x → TDA Nd L N d' x := fun h => tda_mono (by omega) h
  have sMA := (sM.mono_el fun _ h => toA0 h).mono_fun fun f => FunA.mono (fun _ h => toA0 h) f
  have sMD := sM.mono_el (E' := TD FunTop Nd L N 0) fun _ h => h.1
  have keys : ∀ name x, mapLookup M (.atom name) = some x → name ∈ names := fun name x hx => by
    obtain ⟨name', m', e⟩ := sM.keys _ (by rw [hx]; rfl)
    simp only [Term.atom.injEq] at e; subst e; exact m'
  -- the single maps of the non-function fields are pure
  have single : ∀ name x, mapLookup M (.atom name) = some x → name ≠ "fun" →
      TDH Nd L N d₁ (.map [(.atom name, x)]) := by
    intro name x hx nf
    have fx : FieldC FunTop (TField (TD FunTop Nd L N 0)) (LF (TD FunTop Nd L N 0)) (MField (TD FunTop Nd L N 0))
        name x := by
      rcases sMD.fields name x hx with h | h | ⟨rfl, -⟩ | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd rfl nf
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    refine tdh_le (d := 1) h₁ ⟨Or.inr ⟨_, rfl, ⟨fun q h => ?_, fun name' w h => ?_⟩⟩, ?_⟩
    · simp only [mapLookup, List.find?] at h
      split at h
      · rename_i e
        exact ⟨name, keys name x hx, ((compareExact_eq_atom _ _).mp (by simpa [equalExact_eq_decide] using e))⟩
      · simp at h
    · simp only [mapLookup, List.find?] at h
      split at h
      · rename_i e
        have en : name' = name := by simpa [equalExact_eq_decide] using e
        subst en
        simp at h; subst h; exact fx
      · simp at h
    · exact hashD_map.mpr fun e me => by
        simp only [List.mem_singleton] at me; subst me
        exact ⟨.atom _, hashD_mapLookup (hashD_map.mp hM) hx, keyB_atom⟩
  let FE : String → Term → Prop := fun name x => ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w
  -- the fields decide their emptiness at every call depth from the bound
  have field : ∀ name x, mapLookup M (.atom name) = some x →
      (name = "tuple" ∨ name = "map" ∨ name = "list" ∨ name = "fun") → ∀ m, KA + KE + KF + KD + 4 ≤ m →
      Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom (bp (FE name x))) := by
    intro name x hx lz m hm
    by_cases nf : name = "fun"
    · subst nf
      obtain ⟨p, R, ef, -, bR, kR⟩ := fieldC_fun (sM.fields "fun" x hx)
      subst ef
      have hx' := hashD_mapLookup (hashD_map.mp hM) hx
      have hR : HashD N (· ∈ L) (.map R) := by
        have := (hashD_tuple (l := [.atom (if p then "union" else "negation"), .map R])).mp hx'
        exact this.1 _ (by simp)
      obtain ⟨b, rb, sb⟩ := fex hS hN (fieldC_fun (sM.fields "fun" _ hx)) (fun k b hb n hn =>
        funLitA_of dc (fun ha => tdh_static gc0 ha) (bR k b hb) (hashD_mapLookup (hashD_map.mp hR) hb) hn)
      have e : b = bp (FE "fun" (.tuple #[.atom (if p then "union" else "negation"), .map R])) := by
        apply bool_bp
        rw [sb, ← fun_field_empty gcA (C := TDH Nd L N 0) (fun h => toA0 h)
          (show FunA (TDH Nd L N 0) _ from fieldC_fun (sM.fields "fun" _ hx))]
        exact forall_congr' fun w => not_congr (single_gdw gcA w).symm
      rw [← e]
      simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using rb m (by omega)
    · have lz' : name = "tuple" ∨ name = "map" ∨ name = "list" := by
        rcases lz with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h nf
      obtain ⟨bk, rk⟩ := field_kind_run gcA (sMA.fields name x hx) lz' S
      have hs := single name x hx nf
      have sr := single_kind_run lz (rk m (by omega))
      have e := bool_bp ((ex hS).1.empty hs rfl (by omega) sr)
      rw [rk m (by omega), e]
  have basic : ∀ name x, mapLookup M (.atom name) = some x → (name = "atom" ∨ name = "bitmap") → ¬FE name x := by
    intro name x hx hn
    have hs := single name x hx (by rcases hn with rfl | rfl <;> simp)
    have := (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) hn)
    exact fun h => absurd (this.mpr h) (by simp)
  have per : ∀ m, KA + KE + KF + KD + 4 ≤ m → ∃ bM,
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (boolAtom bM) ∧
        (bM = Bool.true ↔ ∀ name x, mapLookup M (.atom name) = some x → FE name x) := fun m hm =>
    descr_empty_fields sM.static ne keys FE (fun name x => bp (FE name x))
      (fun name x hx lz => field name x hx lz m hm) basic (fun name x _ => bp_true)
  refine ⟨bp (∀ name x, mapLookup M (.atom name) = some x → FE name x), fun m hm => ?_, ?_⟩
  · obtain ⟨bM, r, s⟩ := per m hm
    rw [r, bool_bp s]
  · rw [bp_true, map_empty_fields gcA]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! A deep invariant whose arrows have domains under it: add the domain literals of its arrows. -/

theorem hashD_list_of {N : Nat} {Lf : Term → Prop} : ∀ {l : List Term}, (∀ x ∈ l, HashD N Lf x) →
    HashD N Lf (Term.list l)
  | [], _ => .nil
  | x :: _, h => .cons _ _ (h x List.mem_cons_self) (hashD_list_of fun y m => h y (List.mem_cons_of_mem _ m))

/-- Literals of arrows with static arguments. -/
def ArrowS (t : Term) : Prop :=
  ∃ (k : Int) (args : List Term) (ret : Term), t = .tuple #[.integer k, Term.list args, ret] ∧ ∀ a ∈ args, StaticG a

open Classical in
/-- The closed tuple literal of the domain of static arguments. -/
noncomputable def domLit (l : List Term) : Term :=
  if h : ∀ a ∈ l, StaticG a then .tuple #[.integer (Classical.choose (args_domainG l h)), .atom "closed", Term.list l]
  else .nil

theorem domLit_run {l : List Term} (h : ∀ a ∈ l, StaticG a) :
    Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list l) = .ok (.map [(.atom "tuple", domLit l)]) := by
  rw [domLit, dite_eq_left_of_eq_true (eq_true h)]; exact Classical.choose_spec (args_domainG l h)

open Classical in
/-- The arguments of an arrow literal with static arguments. -/
noncomputable def arrowArgs (t : Term) : List Term :=
  if h : ArrowS t then Classical.choose (Classical.choose_spec h) else []

theorem arrowArgs_eq {k : Int} {args : List Term} {ret : Term} (h : ∀ a ∈ args, StaticG a) :
    arrowArgs (.tuple #[.integer k, Term.list args, ret]) = args := by
  have hs : ArrowS (.tuple #[.integer k, Term.list args, ret]) := ⟨k, args, ret, rfl, h⟩
  rw [arrowArgs, dite_eq_left_of_eq_true (eq_true hs)]
  obtain ⟨ret', e, -⟩ := Classical.choose_spec (Classical.choose_spec hs)
  exact (enc_inj e).2.1.symm

open Classical in
/-- The domain literals of the arrows of a list of literals, and of the arrows of as many empty types. -/
noncomputable def domLits (L : List Term) : List Term :=
  L.flatMap fun t => if ArrowS t then [domLit (arrowArgs t), domLit ((arrowArgs t).map fun _ => .map [])] else []

theorem domLit_mem {L : List Term} {k : Int} {args : List Term} {ret : Term}
    (mt : Term.tuple #[.integer k, Term.list args, ret] ∈ L) (h : ∀ a ∈ args, StaticG a) :
    domLit args ∈ domLits L ∧ domLit (args.map fun _ => .map []) ∈ domLits L := by
  have hs : ArrowS (.tuple #[.integer k, Term.list args, ret]) := ⟨k, args, ret, rfl, h⟩
  constructor <;> refine List.mem_flatMap.mpr ⟨_, mt, ?_⟩ <;> simp [hs, arrowArgs_eq h]

theorem mem_domLits {L : List Term} {t : Term} (h : t ∈ domLits L) :
    ∃ s ∈ L, ArrowS s ∧ (t = domLit (arrowArgs s) ∨ t = domLit ((arrowArgs s).map fun _ => .map [])) := by
  obtain ⟨s, ms, ht⟩ := List.mem_flatMap.mp h
  by_cases hs : ArrowS s
  · simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
    exact ⟨s, ms, hs, ht⟩
  · simp [hs] at ht

theorem domLit_not_arrow {l : List Term} {k : Int} {args : List Term} {ret : Term} :
    domLit l ≠ .tuple #[.integer k, Term.list args, ret] := by
  by_cases h : ∀ a ∈ l, StaticG a
  · rw [domLit, dite_eq_left_of_eq_true (eq_true h)]
    intro e
    simp only [Term.tuple.injEq] at e
    have e₁ := congrArg (fun a : Array Term => a[1]?) e
    cases args <;> simp [Term.list] at e₁
  · rw [domLit, dite_eq_right_of_eq_false (eq_false h)]; intro e; cases e

theorem hashD_domLit {N : Nat} {L : List Term} {l : List Term} (hl : ∀ a ∈ l, HashD N (· ∈ L) a)
    (mem : domLit l ∈ L) : HashD N (· ∈ L) (domLit l) := by
  by_cases h : ∀ a ∈ l, StaticG a
  · rw [domLit, dite_eq_left_of_eq_true (eq_true h)] at mem ⊢
    exact hashD_tuple3.mpr ⟨.integer _, .atom _, hashD_list_of hl, fun _ _ => mem⟩
  · rw [domLit, dite_eq_right_of_eq_false (eq_false h)]; exact .nil

/-- Adding the domain literals of its arrows to a deep invariant keeps the group terminating and gives arrows whose
domains are under the invariant. -/
theorem group_dom {Nd L : List Term} {N K : Nat} (g : GroupOk Nd L N K) :
    GroupOk Nd (L ++ domLits L) N K ∧ DomClosed N (L ++ domLits L) := by
  have sub : ∀ x ∈ L, x ∈ L ++ domLits L := fun x m => List.mem_append_left _ m
  have up : ∀ {t}, HashD N (· ∈ L) t → HashD N (· ∈ L ++ domLits L) t := fun h => closed_mono sub (Nat.le_refl _) h
  have argsH : ∀ s ∈ L, ArrowS s → ∀ a ∈ arrowArgs s, HashD N (· ∈ L) a := by
    intro s ms ⟨k, args, ret, e, hargs⟩ a ma
    subst e
    rw [arrowArgs_eq hargs] at ma
    exact hashD_list_mem (hashD_tuple3.mp (g.lits _ ms)).2.1 a ma
  have domH : ∀ t ∈ domLits L, HashD N (· ∈ L ++ domLits L) t := by
    intro t mt
    have mt' := List.mem_append_right L mt
    obtain ⟨s, ms, hs, e | e⟩ := mem_domLits mt
    · subst e; exact hashD_domLit (fun a ma => up (argsH s ms hs a ma)) mt'
    · subst e
      exact hashD_domLit (fun a ma => by obtain ⟨_, -, rfl⟩ := List.mem_map.mp ma; exact hashD_none) mt'
  refine ⟨⟨g.hN, g.hK, fun t mt => ?_, fun v h => sub _ (g.leaf v h), fun T h => up (g.term T h),
    fun T h => up (g.tail T h), fun nd mn => ?_⟩, fun k args ret mt hargs => ?_⟩
  · rcases List.mem_append.mp mt with m | m
    · exact up (g.lits t m)
    · exact domH t m
  · obtain ⟨tr, st, hn, r, run, hr, rr⟩ := g.nodes nd mn
    exact ⟨tr, st, up hn, r, run, up hr, rr.imp id fun ⟨R, e, nR⟩ =>
      ⟨R, e, NestFields.mono (fun _ he => ⟨up he.1, he.2⟩) nR⟩⟩
  · have mL : Term.tuple #[.integer k, Term.list args, ret] ∈ L := by
      rcases List.mem_append.mp mt with m | m
      · exact m
      · obtain ⟨s, -, -, e | e⟩ := mem_domLits m <;> exact absurd e.symm domLit_not_arrow
    obtain ⟨m₁, m₂⟩ := domLit_mem mL hargs
    have dh : ∀ {l : List Term}, (∀ a ∈ l, StaticG a) → domLit l ∈ domLits L → DomH N (L ++ domLits L) l := by
      intro l hl ml T run
      rw [domLit_run hl] at run; cases run
      exact hashD_map.mpr fun e me => by
        simp only [List.mem_singleton] at me; subst me
        exact ⟨.atom _, domH _ ml, keyB_atom⟩
    refine ⟨dh hargs m₁, dh (fun a ma => ?_) m₂⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ma
    exact Or.inr (Or.inl ⟨[], rfl, by simp [mapLookup]⟩)

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them such that the emptiness check, with no seen set, of
the types whose function fields are arrows between the group's own element types decides whether they hold values, for
the semantics of the types with arrows of any depth. -/
theorem arrow_empty1_nil {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d', 1 ≤ d' → ∃ K, ∀ {a : Term}, TDA (groupNodes k S A n) L N 1 a →
      ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom b)) ∧
        (b = Bool.true ↔ ∀ w, ¬gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp a w) := by
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨L₀ ++ domLits L₀, N, fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt),
    fun d' hd => ?_⟩
  obtain ⟨K, h⟩ := arrow_empty1 g no dc (d₁ := 1) (Nat.le_refl _) hd
  exact ⟨K, fun ha => h allEmpty_nil (fun e me => by simp at me) ha⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Walks over the fields of maps that decide, field by field, a property: inclusion walks whose checks on each field
decide whether the field is covered, and disjointness walks whose checks on each common field decide whether the
fields share a point. -/

/-- The inclusion walk gives a Boolean answering whether every field is covered, when each field's check decides
whether it is covered. -/
theorem iterator_sub_exact (m : Nat) (B : List (Term × Term)) (Sm : Term) (P : Term × Term → Prop) :
    ∀ es : List (Term × Term),
      (∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → ∃ r,
        Elixir.Module.Types.Descr.«bare_difference/3» (D m) e.1 e.2 y = .ok r ∧
        (kept (e.1, r) = Bool.false → P e) ∧
        (kept (e.1, r) = Bool.true → ∃ b : Bool,
          Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 r Sm = .ok (boolAtom b) ∧ (b = Bool.true ↔ P e))) →
      (∀ e ∈ es, mapLookup B e.1 = Option.none → ∃ b : Bool,
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 e.2 Sm = .ok (boolAtom b) ∧ (b = Bool.true ↔ P e)) →
      ∃ b : Bool, (do
        let it ← Erlang.maps.«next/1» (Term.list (es.map fun (e : Term × Term) => .tuple #[e.1, e.2]))
        Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» (D m) it (.map B) Sm) = .ok (boolAtom b) ∧
        (b = Bool.true ↔ ∀ e ∈ es, P e) := by
  intro es
  induction es with
  | nil =>
    intro _ _
    refine ⟨Bool.true, ?_, by simp⟩
    simp [Term.list, Erlang.maps.«next/1»]
    unfold Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3»
    rfl
  | cons e rest ih =>
    intro both alone
    obtain ⟨bt, ht, st⟩ := ih (fun e' m => both e' (List.mem_cons_of_mem _ m))
      (fun e' m => alone e' (List.mem_cons_of_mem _ m))
    obtain ⟨b₁, h₁, s₁⟩ : ∃ b₁ : Bool, ((do
        let it ← Erlang.maps.«next/1» (Term.list ((e :: rest).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
        Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» (D m) it (.map B) Sm) =
          Lynx.Except.andAlso (.ok (boolAtom b₁)) (do
            let it ← Erlang.maps.«next/1» (Term.list (rest.map fun (e : Term × Term) => .tuple #[e.1, e.2]))
            Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» (D m) it (.map B) Sm) true) ∧
          (b₁ = Bool.true ↔ P e) := by
      cases hb : mapLookup B e.1 with
      | none =>
        obtain ⟨b₁, e₁, s₁⟩ := alone e List.mem_cons_self hb
        refine ⟨b₁, ?_, s₁⟩
        simp only [List.map, Term.list, next_cons, Lynx.Except.ok_bind]
        rw [Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3».eq_def]
        simp [getMapKeys_single, hb, e₁]
      | some y =>
        obtain ⟨r, rr, kf, kk⟩ := both e List.mem_cons_self y hb
        by_cases k : kept (e.1, r) = Bool.true
        · obtain ⟨eb, e₁, seb⟩ := kk k
          have ⟨z, b0⟩ : compareExact (fuel r (.integer 0)) r (.integer 0) ≠ .eq ∧
              compareExact (fuel r (.atom "bdd_bot")) r (.atom "bdd_bot") ≠ .eq := by
            simpa [kept] using k
          refine ⟨eb, ?_, seb⟩
          simp only [List.map, Term.list, next_cons, Lynx.Except.ok_bind]
          rw [Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3».eq_def]
          simp [getMapKeys_single, hb, rr, z, b0, e₁, Lynx.Except.orElse]
        · refine ⟨Bool.true, ?_, by simpa using kf (by simpa using k)⟩
          simp only [List.map, Term.list, next_cons, Lynx.Except.ok_bind]
          rw [Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3».eq_def]
          rcases dropped (by simpa using k) with h | h <;> rw [h] at rr <;>
            simp [getMapKeys_single, hb, rr, Lynx.Except.orElse]
    refine ⟨b₁ && bt, ?_, ?_⟩
    · rw [h₁, ht, andAlso_bool]
    · simp only [Bool.and_eq_true, s₁, st, List.forall_mem_cons]

/-- The disjointness walk over common fields answers false exactly when the checks on each common field find it
disjoint, when these checks decide a property of the fields. -/
theorem walk_disj_exact (K' : Nat) (B : List (Term × Term)) (Sm : Term) (Q : Term → Term → Term → Prop)
    (es : List (Term × Term)) (keys : ∀ e ∈ es, ∃ s : String, e.1 = .atom s)
    (tot : ∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → DisjTot K' Sm e.1 e.2 y)
    (out : ∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → DisjOut K' Sm e.1 e.2 y → Q e.1 e.2 y)
    (all : ∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → Q e.1 e.2 y → ∀ d', K' ≤ d' → DisjAll d' Sm e.1 e.2 y)
    {m : Nat} (hm : K' + es.length ≤ m) {b : Bool}
    (run : (do
        let it ← Erlang.maps.«next/1» (Term.list (es.map fun (e : Term × Term) => .tuple #[e.1, e.2]))
        Elixir.Module.Types.Descr.«iterator_non_disjoint_intersection?/3» (D m) it (.map B) Sm) = .ok (boolAtom b)) :
    b = Bool.false ↔ ∀ e ∈ es, ∀ y, mapLookup B e.1 = some y → Q e.1 e.2 y := by
  constructor
  · intro hb
    subst hb
    exact fun e me y hy => out e me y hy (iter_disj_gen K' B Sm es keys tot m hm run e me y hy)
  · intro h
    have f := iter_disj_false_seen K' B Sm es keys (fun e me y hy => all e me y hy (h e me y hy)) m hm
    rw [run] at f
    cases b <;> simp_all [boolAtom]

/-- `disjoint_seen?/3` of static maps walks the map with fewer fields over the other. -/
theorem disj_seen_walk_le (d : Dispatcher) {A B : List (Term × Term)} (Sm : Term)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none)
    {sa sb : Int} (hsa : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa))
    (hsb : Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb)) (le : ¬sa > sb) :
    Elixir.Module.Types.Descr.«disjoint_seen?/3» d (.map A) (.map B) Sm = (do
      let it ← Erlang.maps.«next/1» (Term.list ((mapEntries A).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
      Elixir.Module.Types.Descr.«iterator_non_disjoint_intersection?/3» d it (.map B) Sm).bind
        fun r => Erlang.erlang.«not/1» r := by
  rw [disj_seen_maps _ _ _ _ sA sB, Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def]
  simp [hsa, hsb, le, Erlang.maps.«iterator/1»]

theorem disj_seen_walk_gt (d : Dispatcher) {A B : List (Term × Term)} (Sm : Term)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none)
    {sa sb : Int} (hsa : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa))
    (hsb : Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb)) (gt : sa > sb) :
    Elixir.Module.Types.Descr.«disjoint_seen?/3» d (.map A) (.map B) Sm = (do
      let it ← Erlang.maps.«next/1» (Term.list ((mapEntries B).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
      Elixir.Module.Types.Descr.«iterator_non_disjoint_intersection?/3» d it (.map A) Sm).bind
        fun r => Erlang.erlang.«not/1» r := by
  rw [disj_seen_maps _ _ _ _ sA sB, Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def]
  simp [hsa, hsb, gt, Erlang.maps.«iterator/1»]

theorem not_bool_run {c : Except Exception Term} {s : Bool}
    (h : (do let w ← c; Erlang.erlang.«not/1» w) = .ok (boolAtom s)) : c = .ok (boolAtom !s) := by
  cases c with
  | error e => simp at h
  | ok w =>
    change Erlang.erlang.«not/1» w = _ at h
    unfold Erlang.erlang.«not/1» at h
    cases s <;> split at h <;> simp_all [boolAtom, Term.true, Term.false]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Types with arrows between pure types: the pure types of a depth `j`, and maps, under the deep invariant, whose
structural fields hold pure types of depth `j` and whose function field holds arrows between them. They are types with
arrows of depth `j + 1`; for `j = 0` they are the types with arrows of depth 1. -/

/-- The pure types of depth `j` and the maps over them whose function fields are arrows between them. -/
def TDQ (Nd L : List Term) (N j : Nat) (x : Term) : Prop :=
  TDH Nd L N j x ∨ (MapC (FunA (TDH Nd L N j)) (TDH Nd L N j) x ∧ HashD N (· ∈ L) x)

section
variable {Nd L : List Term} {N j : Nat}

theorem tdq_hashD {x : Term} (h : TDQ Nd L N j x) : HashD N (· ∈ L) x := h.elim (·.2) (·.2)

theorem tdq_tda {x : Term} (h : TDQ Nd L N j x) : TDA Nd L N (j + 1) x := by
  rcases h with h | ⟨⟨M, rfl, sM⟩, hM⟩
  · exact Or.inl (tdh_tda h)
  · exact Or.inr ⟨⟨M, rfl, (sM.mono_el fun _ h => tdh_tda h).mono_fun fun f => FunA.mono (fun _ h => tdh_tda h) f⟩,
      hM⟩

/-- The types with arrows of depth 1 are the types with arrows between the group's own element types. -/
theorem tda1_tdq {x : Term} : TDA Nd L N 1 x ↔ TDQ Nd L N 0 x := Iff.rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Fields of the maps with arrows between pure types of depth `j`: fields over these pure types whose function field
holds arrows between them. Each field, as a map with that field only, is such a type, a pure one of depth `j + 1` when it
is not the function field. -/

/-- Fields over the pure types of depth `j` with arrows between them. -/
abbrev FieldAj (Nd L : List Term) (N j : Nat) (name : String) (x : Term) : Prop :=
  FieldC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) name x

theorem fieldC_names {Fn TF LF MF : Term → Prop} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x) :
    name ∈ names := by
  rcases fieldC_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [names]

theorem fieldC_funTop_of {Fn TF LF MF : Term → Prop} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x)
    (nf : name ≠ "fun") : FieldC FunTop TF LF MF name x := by
  rcases h with h | h | ⟨rfl, -⟩ | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd rfl nf
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem lookup_single_self (name : String) (x : Term) : mapLookup [(.atom name, x)] (.atom name) = some x := by
  simp [mapLookup]

/-- A map with a single field. -/
theorem single_descrC {Fn TF LF MF : Term → Prop} {name : String} {x : Term} (fx : FieldC Fn TF LF MF name x) :
    DescrC Fn TF LF MF [(.atom name, x)] := by
  refine ⟨fun q h => ?_, fun name' w h => ?_⟩
  · simp only [mapLookup, List.find?] at h
    split at h
    · rename_i e
      exact ⟨name, fieldC_names fx, ((compareExact_eq_atom _ _).mp (by simpa [equalExact_eq_decide] using e))⟩
    · simp at h
  · simp only [mapLookup, List.find?] at h
    split at h
    · rename_i e
      have en : name' = name := by simpa [equalExact_eq_decide] using e
      subst en
      simp at h; subst h; exact fx
    · simp at h

theorem single_hashD {N : Nat} {L : List Term} {name : String} {x : Term} (hx : HashD N (· ∈ L) x) :
    HashD N (· ∈ L) (.map [(.atom name, x)]) :=
  hashD_map.mpr fun e me => by
    simp only [List.mem_singleton] at me; subst me
    exact ⟨.atom _, hx, keyB_atom⟩

section
variable {Nd L : List Term} {N j : Nat}

theorem single_tdq {name : String} {x : Term} (fx : FieldAj Nd L N j name x) (hx : HashD N (· ∈ L) x) :
    TDQ Nd L N j (.map [(.atom name, x)]) :=
  Or.inr ⟨⟨_, rfl, single_descrC fx⟩, single_hashD hx⟩

theorem single_tdh {name : String} {x : Term} (fx : FieldAj Nd L N j name x) (nf : name ≠ "fun")
    (hx : HashD N (· ∈ L) x) : TDH Nd L N (j + 1) (.map [(.atom name, x)]) :=
  ⟨Or.inr ⟨_, rfl, (single_descrC (fieldC_funTop_of fx nf)).mono_el (E' := TD FunTop Nd L N j) fun _ h => h.1⟩,
    single_hashD hx⟩

/-- These fields are fields of the types with arrows of any depth from `j`. -/
theorem fieldAj_up {d' : Nat} (le : j ≤ d') {name : String} {x : Term} (fx : FieldAj Nd L N j name x) :
    FieldC (FunA (TDA Nd L N d')) (TField (TDA Nd L N d')) (LF (TDA Nd L N d')) (MField (TDA Nd L N d')) name x := by
  have toA : ∀ {y}, TDH Nd L N j y → TDA Nd L N d' y := fun h => tda_mono le (tdh_tda h)
  exact (((single_descrC fx).mono_el (E' := TDA Nd L N d') fun _ h => toA h).mono_fun
    fun f => FunA.mono (fun _ h => toA h) f).fields name x (lookup_single_self name x)

/-- The maps with arrows between pure types of depth `j` are maps over their fields. -/
theorem tdq_map {A : List (Term × Term)} {K' : Nat} {exp : Term → Term}
    (gc0 : GClass FunTop Nd (TDH Nd L N j) exp K') (h : TDQ Nd L N j (.map A)) :
    DescrC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) A ∧
      HashD N (· ∈ L) (.map A) := by
  refine ⟨?_, tdq_hashD h⟩
  rcases h with h | ⟨⟨M, ee, sM⟩, -⟩
  · rcases gc0.cases h with ee | mn | ⟨M, ee, sM⟩
    · cases ee
    · exact absurd mn (map_notin gc0 A)
    · cases ee; exact sM.mono_fun fun f => funTop_funA f
  · cases ee; exact sM

end

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The fields with arrows between pure types decide their emptiness, as maps with that field only, under seen sets
whose pure keys hold no values and that hold no BDD keyed by an arity. -/
theorem field_exactQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S → ∀ {name : String} {x : Term},
    FieldAj Nd L N j name x → HashD N (· ∈ L) x →
    ∃ b : Bool, (∀ m, K' ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KE, ex⟩ := pure_exact g no le
  obtain ⟨KF, fex⟩ := pure_fun_exact g no (d := j) h₁ le
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  have hKA := gcA.hK
  refine ⟨KA + KE + KF + 4, fun {S} hS hN {name x} fx hx => ?_⟩
  have toA0 : ∀ {y}, TDH Nd L N j y → TDA Nd L N d' y := fun h => tda_mono (by omega) (tdh_tda h)
  by_cases nf : name = "fun"
  · subst nf
    obtain ⟨p, R, ef, -, bR, kR⟩ := fieldC_fun fx
    subst ef
    have hR : HashD N (· ∈ L) (.map R) := by
      have := (hashD_tuple (l := [.atom (if p then "union" else "negation"), .map R])).mp hx
      exact this.1 _ (by simp)
    obtain ⟨b, rb, sb⟩ := fex hS hN (fieldC_fun fx) (fun k b hb n hn =>
      funLitA_of dc (fun ha => tdh_static gc0 ha) (bR k b hb) (hashD_mapLookup (hashD_map.mp hR) hb) hn)
    refine ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using rb m (by omega), ?_⟩
    rw [sb, ← fun_field_empty gcA (C := TDH Nd L N j) (fun h => toA0 h)
      (show FunA (TDH Nd L N j) _ from fieldC_fun fx)]
    exact forall_congr' fun w => not_congr (single_gdw gcA w).symm
  have hs : TDH Nd L N d₁ (.map [(.atom name, x)]) := tdh_le h₁ (single_tdh fx nf hx)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) (Or.inr rfl))⟩
  · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) (Or.inl rfl))⟩
  · exact absurd rfl nf
  all_goals
    obtain ⟨bk, rk⟩ := field_kind_run gcA (fieldAj_up (by omega) fx) (by simp) S
    exact ⟨bk, fun m hm => rk m (by omega),
      (ex hS).1.empty hs rfl (by omega) (single_kind_run (by simp) (rk (KA + KE + 4) (by omega)))⟩

/-- The types with arrows between pure types unfold to such maps holding the same values. -/
theorem unfQ {d' : Nat} (le : j ≤ d') {a : Term} (ha : TDQ Nd L N j a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) A ∧
      HashD N (· ∈ L) (.map A) ∧ (∀ w, gdw (TDA Nd L N d') Nd exp a w ↔ gdw (TDA Nd L N d') Nd exp (.map A) w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨-, sT⟩ := gdw_unfolded_term gc0 term ⟨GVal.atm .nil, wf_atm _⟩
    exact ⟨T, fun m _ => Or.inl ⟨rfl, term⟩, sT.mono_fun fun f => funTop_funA f, g.term T term, fun w =>
      ⟨fun _ => (gdw_unfolded_term gcA term w).1, fun _ => (tyBase gcA).den_term w⟩⟩
  rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
  · obtain ⟨A, uA, sA, -⟩ := eld_unf gc0 ha ta
    obtain ⟨A', uA', hA', -⟩ := (tdh_hu g no gcd0 ha).2 ta
    obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA' 3 (Nat.le_refl _))
    obtain ⟨A'', uA'', -, eA⟩ := eld_unf gcA (tda_mono le (tdh_tda ha)) ta
    obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA'' 3 (Nat.le_refl _))
    exact ⟨A, uA, sA.mono_fun fun f => funTop_funA f, hA', eA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM, hM, fun w => Iff.rfl⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The types with arrows between pure types of a depth intersect into such types. -/
theorem tdq_inter : ∃ K', ∀ {a b : Term}, TDQ Nd L N j a → TDQ Nd L N j b → ∃ c, TDQ Nd L N j c ∧
    ∀ m, K' ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
  obtain ⟨KB, gcB, -⟩ := gclassA g no (j + 1)
  obtain ⟨Kj, gcdj, -⟩ := gclass_depth g no j
  have gcj := gclassH g no gcdj
  refine ⟨KB + 3, fun {a b} ha hb => ?_⟩
  obtain ⟨c, hc, run⟩ := gcB.inter (tdq_tda ha) (tdq_tda hb)
  have unf : ∀ {x}, TDQ Nd L N j x → x ≠ .atom "term" → UnfC (FunA (TDH Nd L N j)) (TDH Nd L N j) x :=
    fun hx _ => let ⟨A, uA, sA, _, _⟩ := unfQ g no (d' := j) (Nat.le_refl _) hx; ⟨A, uA, sA⟩
  refine ⟨c, ?_, fun m hm => run m (by omega)⟩
  rcases closed_inter (K := KB + 3) (E := TDH Nd L N j) (Fn := FunA (TDH Nd L N j)) gcj.ops.term
    (fun h => (tyBase gcj).shape h) (funOps 0) (by omega) (unf ha) (unf hb) (fun m hm => run m (by omega))
    with rfl | rfl | mc
  · exact ha
  · exact hb
  · exact Or.inr ⟨mc, tda_hashD hc⟩

/-- The types with arrows between pure types of depth `j` decide their emptiness exactly, under seen sets whose pure
keys hold no values and that hold no BDD keyed by an arity, when the arrows of the deep invariant have domains under
it. -/
theorem arrow_emptyQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S → ∀ {a : Term}, TDQ Nd L N j a →
    ∃ b : Bool, (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp a w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KE, ex⟩ := pure_exact g no le
  obtain ⟨KD, gcdD, -⟩ := gclass_depth g no d₁
  have gcD := gclassH g no gcdD
  obtain ⟨KF, fe⟩ := field_exactQ g no dc h₁ le
  refine ⟨KE + KD + KF, fun {S} hS hN {a} ha => ?_⟩
  rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
  · have hD : TDH Nd L N d₁ a := tdh_le (by omega) ha
    obtain ⟨b, rb⟩ := gcD.ops.empty hD S
    exact ⟨b, fun m hm => rb m (by omega), (ex hS).1.empty hD rfl (by omega) (rb (KE + KD) (by omega))⟩
  by_cases ne : M = []
  · subst ne
    exact ⟨Bool.true, fun m _ => by rw [empty_none_seen]; rfl, ⟨fun _ w => gdw_none gcA w, fun _ => rfl⟩⟩
  have keys : ∀ name x, mapLookup M (.atom name) = some x → name ∈ names :=
    fun name x hx => fieldC_names (sM.fields name x hx)
  let FE : String → Term → Prop := fun name x => ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w
  have per : ∀ m, KE + KD + KF ≤ m → ∃ bM,
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (boolAtom bM) ∧
        (bM = Bool.true ↔ ∀ name x, mapLookup M (.atom name) = some x → FE name x) := fun m hm =>
    descr_empty_fields sM.static ne keys FE (fun name x => bp (FE name x))
      (fun name x hx _ => by
        obtain ⟨b, rb, sb⟩ := fe hS hN (sM.fields name x hx) (hashD_mapLookup (hashD_map.mp hM) hx)
        rw [← bool_bp sb]; exact rb m (by omega))
      (fun name x hx hn h => by
        obtain ⟨b, rb, sb⟩ := fe hS hN (sM.fields name x hx) (hashD_mapLookup (hashD_map.mp hM) hx)
        have e : Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom Bool.false) := by
          rcases hn with rfl | rfl <;> (rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl)
        have e' := (rb m (by omega)).symm.trans e
        have := sb.mpr h
        subst this
        simp [boolAtom] at e')
      (fun name x _ => bp_true)
  refine ⟨bp (∀ name x, mapLookup M (.atom name) = some x → FE name x), fun m hm => ?_, ?_⟩
  · obtain ⟨bM, r, s⟩ := per m hm
    rw [r, bool_bp s]
  · rw [bp_true, map_empty_fields gcA]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Inclusion and disjointness of maps, field by field. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

/-- A map is included in another exactly when each of its fields, as a map with that field only, is. -/
theorem entries_sub_iff {A B : List (Term × Term)}
    (keys : ∀ q, (mapLookup A q).isSome → ∃ name ∈ names, q = .atom name) :
    (∀ e ∈ mapEntries A, ∀ w, gdw Ty Nd exp (.map [e]) w → gdw Ty Nd exp (.map B) w) ↔
      ∀ w, gdw Ty Nd exp (.map A) w → gdw Ty Nd exp (.map B) w := by
  constructor
  · intro h w hw
    rw [gdw_map_iff gc] at hw
    cases hx : mapLookup A (.atom (gptW Ty Nd exp w).1.1) with
    | none => rw [hx, dn_none] at hw; cases hw
    | some x =>
      obtain ⟨e, me, qe, ex⟩ := lookup_entry hx
      have e1 : e.1 = .atom (gptW Ty Nd exp w).1.1 := by simpa using Lynx.Term.compareExact_eq_symm qe
      apply h e me w
      obtain ⟨k, v⟩ := e
      simp only at e1 ex
      subst e1 ex
      rw [single_gdw gc]
      rw [hx] at hw
      exact ⟨rfl, hw⟩
  · intro h e me w hw
    obtain ⟨k, v⟩ := e
    have hx : mapLookup A k = some v := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, rfl⟩ := keys k (by simp [hx])
    obtain ⟨hn, hd⟩ := (single_gdw gc w).mp hw
    apply h w
    rw [gdw_map_iff gc, hn, hx]
    exact hd

/-- Two maps are disjoint exactly when each common field, as maps with that field only, is. -/
theorem entries_disj_iff {X Y : List (Term × Term)}
    (keys : ∀ q, (mapLookup X q).isSome → ∃ name ∈ names, q = .atom name) :
    (∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y →
      ∀ w, gdw Ty Nd exp (.map [(e.1, e.2)]) w → gdw Ty Nd exp (.map [(e.1, y)]) w → False) ↔
      ∀ w, gdw Ty Nd exp (.map X) w → gdw Ty Nd exp (.map Y) w → False := by
  constructor
  · intro h w hX hY
    rw [gdw_map_iff gc] at hX hY
    cases hx : mapLookup X (.atom (gptW Ty Nd exp w).1.1) with
    | none => rw [hx, dn_none] at hX; cases hX
    | some x =>
    cases hy : mapLookup Y (.atom (gptW Ty Nd exp w).1.1) with
    | none => rw [hy, dn_none] at hY; cases hY
    | some y =>
      obtain ⟨e, me, qe, ex⟩ := lookup_entry hx
      have e1 : e.1 = .atom (gptW Ty Nd exp w).1.1 := by simpa using Lynx.Term.compareExact_eq_symm qe
      obtain ⟨k, v⟩ := e
      simp only at e1 ex
      subst e1 ex
      rw [hx] at hX
      rw [hy] at hY
      exact h _ me y hy w ((single_gdw gc w).mpr ⟨rfl, hX⟩) ((single_gdw gc w).mpr ⟨rfl, hY⟩)
  · intro h e me y hy w hx hy'
    obtain ⟨k, v⟩ := e
    have hxv : mapLookup X k = some v := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, rfl⟩ := keys k (by simp [hxv])
    obtain ⟨hn, hd⟩ := (single_gdw gc w).mp hx
    obtain ⟨-, hd'⟩ := (single_gdw gc w).mp hy'
    exact h w (by rw [gdw_map_iff gc, hn, hxv]; exact hd) (by rw [gdw_map_iff gc, hn, hy]; exact hd')

end

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- `empty_difference_subtype?/3` decides inclusion of the types with arrows between pure types, under seen sets whose
pure keys hold no values and that hold no BDD keyed by an arity, when the arrows of the deep invariant have domains
under it. -/
theorem arrow_subQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S →
    ∀ {a b : Term} {m : Nat} {s : Bool}, TDQ Nd L N j a → TDQ Nd L N j b → K' ≤ m →
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp a w → gdw (TDA Nd L N d') Nd exp b w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  obtain ⟨KF, fe⟩ := field_exactQ g no dc h₁ le
  refine ⟨KF + 3, fun {S} hS hN {a b m s} ha hb hm run => ?_⟩
  by_cases tb : b = .atom "term"
  · subst tb
    have r : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a (.atom "term") (.map S) =
        .ok (.atom "true") := by
      rcases gcA.cases (tda_mono (by omega) (tdq_tda ha)) with rfl | mn | ⟨A, rfl, sA⟩
      · exact edsub_term_right _ _ (Or.inl rfl)
      · obtain ⟨k, x, S', e⟩ := gcA.shape a mn; rw [e]; exact edsub_node_term _ _
      · exact edsub_term_right _ _ (Or.inr ⟨A, rfl, sA.static⟩)
    rw [r] at run
    have : s = Bool.true := by cases s <;> simp_all [boolAtom]
    subst this
    exact ⟨fun _ w _ => (tyBase gcA).den_term w, fun _ => rfl⟩
  obtain ⟨A, uA, sA, hA, eA⟩ := unfQ g no (d' := d') (by omega) ha
  obtain ⟨B, uB, sB, hB, eB⟩ := unfQ g no (d' := d') (by omega) hb
  rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) tb sA.static sB.static, edsub_walk _ A B _ sA.static] at run
  obtain ⟨b', rb, sb⟩ := iterator_sub_exact m B (.map S)
    (fun e => ∀ w, gdw (TDA Nd L N d') Nd exp (.map [e]) w → gdw (TDA Nd L N d') Nd exp (.map B) w) (mapEntries A)
    (fun e me y hy => by
      obtain ⟨k, x⟩ := e
      have hx : mapLookup A k = some x := mapLookup_of_mem_mapEntries me
      obtain ⟨name, -, rfl⟩ := sA.keys k (by simp [hx])
      simp only at hy ⊢
      have fx := sA.fields name x hx
      have fy := sB.fields name y hy
      have hxH := hashD_mapLookup (hashD_map.mp hA) hx
      have hyH := hashD_mapLookup (hashD_map.mp hB) hy
      obtain ⟨r, run0, k0, -⟩ := fieldC_diff (FV := fun _ _ => True)
        (shapeOps gc0.ops.term (fun h => (tyBase gc0).shape h) 1) (funOps 0) (m := m) (by omega) fx fy
      obtain ⟨r', run1, -, sem⟩ := fieldC_diff (FV := FVal (TDA Nd L N d') (gdw (TDA Nd L N d') Nd exp))
        (groupOps gcA 1) gcA.fn.ops (m := m) (by omega) (fieldAj_up (by omega) fx) (fieldAj_up (by omega) fy)
      rw [run0] at run1; cases run1
      have semW : ∀ w, (gptW (TDA Nd L N d') Nd exp w).1.1 = name →
          dn name (keptO name r) (gptW (TDA Nd L N d') Nd exp w).1.2 =
            (dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2 &&
              !dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2) :=
        fun w hn => sem _ (by rw [← hn]; exact (gptW _ _ _ w).2.2)
      have inB : ∀ w, (gptW (TDA Nd L N d') Nd exp w).1.1 = name →
          (gdw (TDA Nd L N d') Nd exp (.map B) w ↔ dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.true) :=
        fun w hn => by rw [gdw_map_iff gcA, hn, hy]
      refine ⟨r, run0, fun kf w hw => ?_, fun kt => ?_⟩
      · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
        have hs := semW w hn
        rw [keptO_false kf, dn_none, hd] at hs
        rw [inB w hn]
        cases h : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
        · rw [h] at hs; simp at hs
        · rfl
      · have fr := (k0 kt).1
        have hr : HashD N (· ∈ L) r := (kind3_hashD g.hN (fun v h => g.leaf v h) m).2.2 _ _ _ _ run0 (.atom _) hxH hyH
        obtain ⟨bb, rbb, sbb⟩ := fe hS hN fr hr
        refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h w hw => ?_, fun h w hw => ?_⟩⟩
        · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
          rw [inB w hn]
          cases hyv : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
          · exfalso
            apply h w
            rw [single_gdw gcA]
            refine ⟨hn, ?_⟩
            have hs := semW w hn
            rw [keptO_true kt] at hs
            rw [hs, hd, hyv]
            rfl
          · rfl
        · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
          have hs := semW w hn
          rw [keptO_true kt, hd] at hs
          have dx : dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.true := by
            cases h₁ : dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2
            · rw [h₁] at hs; simp at hs
            · rfl
          have dy : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.false := by
            cases h₁ : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
            · rfl
            · rw [h₁] at hs; simp at hs
          have := (inB w hn).mp (h w ((single_gdw gcA w).mpr ⟨hn, dx⟩))
          rw [dy] at this
          cases this)
    (fun e me hnone => by
      obtain ⟨k, x⟩ := e
      have hx : mapLookup A k = some x := mapLookup_of_mem_mapEntries me
      obtain ⟨name, -, rfl⟩ := sA.keys k (by simp [hx])
      simp only at hnone ⊢
      obtain ⟨bb, rbb, sbb⟩ := fe hS hN (sA.fields name x hx) (hashD_mapLookup (hashD_map.mp hA) hx)
      refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h w hw => absurd hw (h w), fun h w hw => ?_⟩⟩
      have := h w hw
      obtain ⟨hn, -⟩ := (single_gdw gcA w).mp hw
      rw [gdw_map_iff gcA, hn, hnone, dn_none] at this
      cases this)
  rw [rb] at run
  have es : s = b' := by
    cases s <;> cases b' <;> simp_all [boolAtom]
  subst es
  rw [sb, entries_sub_iff gcA sA.keys]
  exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem map_size_single (k v : Term) : Erlang.erlang.«map_size/1» (.map [(k, v)]) = .ok (.integer 1) := by
  simp [Erlang.erlang.«map_size/1», List.eraseDupsBy, List.eraseDupsBy.loop]

theorem lazyKey_iff {name : String} : LazyKey (.atom name) ↔ name = "map" ∨ name = "tuple" ∨ name = "list" := by
  simp [LazyKey]

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The intersection of two fields with arrows between pure types is dropped or decides its emptiness exactly as
whether the fields, as maps with that field only, are disjoint. -/
theorem field_inter_exactQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S → ∀ {name : String} {x y : Term},
    FieldAj Nd L N j name x → FieldAj Nd L N j name y → HashD N (· ∈ L) x → HashD N (· ∈ L) y → ∀ m, K' ≤ m →
    ∃ w, Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w ∧
      (kept (.atom name, w) = Bool.false → ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) ∧
      (kept (.atom name, w) = Bool.true → ∃ bb : Bool,
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) w (.map S) = .ok (boolAtom bb) ∧
        (bb = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
          gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False)) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  obtain ⟨KF, fe⟩ := field_exactQ g no dc h₁ le
  refine ⟨KF + 2, fun {S} hS hN {name x y} fx fy hx hy m hm => ?_⟩
  obtain ⟨w, run0, k0, -⟩ := fieldC_inter (FV := fun _ _ => True)
    (shapeOps gc0.ops.term (fun h => (tyBase gc0).shape h) 1) (funOps 0) (m := m) (by omega) fx fy
  obtain ⟨w', run1, -, sem⟩ := fieldC_inter (FV := FVal (TDA Nd L N d') (gdw (TDA Nd L N d') Nd exp))
    (groupOps gcA 1) gcA.fn.ops (m := m) (by omega) (fieldAj_up (by omega) fx) (fieldAj_up (by omega) fy)
  rw [run0] at run1; cases run1
  have semW : ∀ v, (gptW (TDA Nd L N d') Nd exp v).1.1 = name →
      dn name (keptO name w) (gptW (TDA Nd L N d') Nd exp v).1.2 =
        (dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2 &&
          dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2) :=
    fun v hn => sem _ (by rw [← hn]; exact (gptW _ _ _ v).2.2)
  refine ⟨w, run0, fun kf v hvx hvy => ?_, fun kt => ?_⟩
  · obtain ⟨hn, dx⟩ := (single_gdw gcA v).mp hvx
    obtain ⟨-, dy⟩ := (single_gdw gcA v).mp hvy
    have hs := semW v hn
    rw [keptO_false kf, dn_none, dx, dy] at hs
    cases hs
  · have hw : HashD N (· ∈ L) w := (kind3_hashD g.hN (fun v h => g.leaf v h) m).2.1 _ _ _ _ run0 (.atom _) hx hy
    obtain ⟨bb, rbb, sbb⟩ := fe hS hN (k0 kt).1 hw
    refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h v hvx hvy => ?_, fun h v hv => ?_⟩⟩
    · obtain ⟨hn, dx⟩ := (single_gdw gcA v).mp hvx
      obtain ⟨-, dy⟩ := (single_gdw gcA v).mp hvy
      have hs := semW v hn
      rw [keptO_true kt, dx, dy] at hs
      exact h v ((single_gdw gcA v).mpr ⟨hn, hs⟩)
    · obtain ⟨hn, dw⟩ := (single_gdw gcA v).mp hv
      have hs := semW v hn
      rw [keptO_true kt, dw] at hs
      have dx : dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      have dy : dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      exact h v ((single_gdw gcA v).mpr ⟨hn, dx⟩) ((single_gdw gcA v).mpr ⟨hn, dy⟩)

/-- The lazy disjointness check of two pure structural fields decides whether they, as maps with that field only,
are disjoint, under seen sets whose pure keys hold no values. -/
theorem lazy_single_exact {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → ∀ {name : String} {x y : Term},
    LazyKey (.atom name) → FieldAj Nd L N j name x → FieldAj Nd L N j name y → HashD N (· ∈ L) x →
    HashD N (· ∈ L) y →
    ∃ b : Bool, (∀ m, K' ≤ m →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) := by
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  obtain ⟨KD, gcdD, -⟩ := gclass_depth g no d₁
  have gcD := gclassH g no gcdD
  obtain ⟨KE, ex⟩ := pure_exact g no le
  refine ⟨K0 + 5, fun {S} hS {name x y} lz fx fy hx hy => ?_⟩
  have nf : name ≠ "fun" := by rcases lazyKey_iff.mp lz with rfl | rfl | rfl <;> simp
  obtain ⟨b, rb⟩ := lazy_disj_total gc0 gc0.ops ⟨gc0.diff⟩ gc0.jops (fieldC_funTop_of fx nf)
    (fieldC_funTop_of fy nf) lz S
  refine ⟨b, rb, ?_⟩
  have hX : TDH Nd L N d₁ (.map [(.atom name, x)]) := tdh_le h₁ (single_tdh fx nf hx)
  have hY : TDH Nd L N d₁ (.map [(.atom name, y)]) := tdh_le h₁ (single_tdh fy nf hy)
  obtain ⟨s₁, rs⟩ := gcD.jops.disj hX hY S
  let m := K0 + 5 + KD + 3 + KE + 6
  have ss := (ex hS).2.1.disj hX hY rfl (by omega) (rs m (by omega))
  rw [← ss]
  have sX := single_descrC fx
  have sY := single_descrC fy
  have walk := rs m (by omega)
  dsimp only at walk
  rw [disj_seen_walk_le _ _ sX.static sY.static (map_size_single _ _) (map_size_single _ _) (by omega)] at walk
  have walk' := not_bool_run walk
  have ex' := walk_disj_exact (K0 + 5) [(.atom name, y)] (.map S)
    (fun k x' y' => ∀ d'', K0 + 5 ≤ d'' →
      Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D d'') k x' y' (.map S) = .ok (.atom "true"))
    (mapEntries [(.atom name, x)]) (descrC_keys sX)
    (fun e me y' hy' => by
      have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
      subst he
      simp only at hy' ⊢
      rw [lookup_single_self] at hy'
      cases hy'
      exact ⟨fun _ => ⟨b, rb⟩, fun nl => absurd lz nl⟩)
    (fun e me y' hy' o => by
      have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
      subst he
      simp only at hy' o ⊢
      rw [lookup_single_self] at hy'
      cases hy'
      obtain ⟨d'', hd'', r⟩ := o.1 lz
      have r' : Except.ok (boolAtom b) = Except.ok (Term.atom "true") := (rb d'' hd'').symm.trans r
      have : b = Bool.true := by cases b <;> simp_all [boolAtom]
      subst this
      exact fun d₂ hd₂ => rb d₂ hd₂)
    (fun e me y' hy' q d'' hd'' => ⟨fun _ => q d'' hd'', fun nl => by
      have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
      subst he
      exact absurd lz nl⟩)
    (m := m) (by have := descrC_six sX; omega) walk'
  obtain ⟨e, me, qe, exv⟩ := lookup_entry (lookup_single_self name x)
  have e1 : e.1 = .atom name := by simpa using Lynx.Term.compareExact_eq_symm qe
  constructor
  · intro hb
    subst hb
    have := ex'.mpr (fun e' me' y' hy' => by
      have he := List.mem_singleton.mp (mem_of_mem_mapEntries me')
      subst he
      simp only at hy' ⊢
      rw [lookup_single_self] at hy'
      cases hy'
      exact fun d₂ hd₂ => rb d₂ hd₂)
    cases s₁ <;> simp_all
  · intro hs
    subst hs
    have q := ex'.mp rfl e me y (by rw [e1, lookup_single_self])
    rw [e1, exv] at q
    have := (rb m (by omega)).symm.trans (q m (by omega))
    cases b <;> simp_all [boolAtom]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N K j : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- `disjoint_seen?/3` decides disjointness of the types with arrows between pure types, under seen sets whose pure
keys hold no values and that hold no BDD keyed by an arity, when the arrows of the deep invariant have domains under
it. -/
theorem arrow_disjQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S →
    ∀ {a b : Term} {m : Nat} {s : Bool}, TDQ Nd L N j a → TDQ Nd L N j b → K' ≤ m →
    Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp a v → gdw (TDA Nd L N d') Nd exp b v → False) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K1, qi⟩ := tdq_inter g no (j := j)
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no j
  have gc0 := gclassH g no gcd0
  obtain ⟨KM, em⟩ := arrow_emptyQ g no dc h₁ le
  obtain ⟨KI, fi⟩ := field_inter_exactQ g no dc h₁ le
  obtain ⟨KL, ls⟩ := lazy_single_exact g no h₁ le
  have hKA := gcA.hK
  refine ⟨KA + K1 + KM + KI + KL + 10, fun {S} hS hN {a b m s} ha hb hm run => ?_⟩
  have up : ∀ {x}, TDQ Nd L N j x → TDA Nd L N d' x := fun h => tda_mono (by omega) (tdq_tda h)
  have viaInter : (Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b).bind
      (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c (.map S)) = .ok (boolAtom s) →
      (s = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp a v → gdw (TDA Nd L N d') Nd exp b v → False) := by
    intro r
    obtain ⟨c, hc, runc⟩ := qi ha hb
    obtain ⟨c', -, runc', semc⟩ := eld_inter gcA (up ha) (up hb)
    have : c = c' := by have := (runc m (by omega)).symm.trans (runc' m (by omega)); cases this; rfl
    subst this
    rw [runc m (by omega)] at r
    obtain ⟨bE, rE, sE⟩ := em hS hN hc
    have e := (rE m (by omega)).symm.trans r
    have : bE = s := by cases bE <;> cases s <;> simp_all [boolAtom]
    subst this
    rw [sE]
    exact ⟨fun h v hva hvb => h v ((semc v).mpr ⟨hva, hvb⟩), fun h v hv => h v ((semc v).mp hv).1 ((semc v).mp hv).2⟩
  rcases gcA.cases (up ha) with ea | mn | ⟨A, rfl, -⟩
  · subst ea; rw [disj_seen_nonmap_l _ _ _ (fun X h => by cases h)] at run; exact viaInter run
  · obtain ⟨k, x, S', e⟩ := gcA.shape _ mn
    rw [disj_seen_nonmap_l _ _ _ (fun X h => by rw [e] at h; cases h)] at run; exact viaInter run
  rcases gcA.cases (up hb) with eb | mn | ⟨B, rfl, -⟩
  · subst eb; rw [disj_seen_nonmap_r _ _ _ (fun X h => by cases h)] at run; exact viaInter run
  · obtain ⟨k, x, S', e⟩ := gcA.shape _ mn
    rw [disj_seen_nonmap_r _ _ _ (fun X h => by rw [e] at h; cases h)] at run; exact viaInter run
  obtain ⟨sA, hA⟩ := tdq_map gc0 ha
  obtain ⟨sB, hB⟩ := tdq_map gc0 hb
  let Q : Term → Term → Term → Prop := fun k x y => ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(k, x)]) v →
    gdw (TDA Nd L N d') Nd exp (.map [(k, y)]) v → False
  have calls : ∀ {X Y : List (Term × Term)},
      DescrC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) X →
      HashD N (· ∈ L) (.map X) →
      DescrC (FunA (TDH Nd L N j)) (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) Y →
      HashD N (· ∈ L) (.map Y) → ∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y →
      DisjTot (KI + KL) (.map S) e.1 e.2 y ∧ (DisjOut (KI + KL) (.map S) e.1 e.2 y → Q e.1 e.2 y) ∧
        (Q e.1 e.2 y → ∀ d'', KI + KL ≤ d'' → DisjAll d'' (.map S) e.1 e.2 y) := by
    intro X Y sX hX sY hY e me y hy
    obtain ⟨k, x⟩ := e
    have hx : mapLookup X k = some x := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, rfl⟩ := sX.keys k (by simp [hx])
    simp only at hy ⊢
    have fx := sX.fields name x hx
    have fy := sY.fields name y hy
    have hxH := hashD_mapLookup (hashD_map.mp hX) hx
    have hyH := hashD_mapLookup (hashD_map.mp hY) hy
    by_cases lz : LazyKey (.atom name)
    · obtain ⟨b, rb, sb⟩ := ls hS lz fx fy hxH hyH
      refine ⟨⟨fun _ => ⟨b, fun d'' hd => rb d'' (by omega)⟩, fun nl => absurd lz nl⟩, fun o => ?_,
        fun q d'' hd => ⟨fun _ => ?_, fun nl => absurd lz nl⟩⟩
      · obtain ⟨d'', hd, r⟩ := o.1 lz
        have r' : Except.ok (boolAtom b) = Except.ok (Term.atom "true") := (rb d'' (by omega)).symm.trans r
        have : b = Bool.true := by cases b <;> simp_all [boolAtom]
        exact sb.mp this
      · have := rb d'' (by omega)
        rw [sb.mpr q] at this
        exact this
    · refine ⟨⟨fun l => absurd l lz, fun _ d'' hd => ?_⟩, fun o => ?_,
        fun q d'' hd => ⟨fun l => absurd l lz, fun _ => ?_⟩⟩
      · obtain ⟨w, rw, -, kt⟩ := fi hS hN fx fy hxH hyH d'' (by omega)
        exact ⟨w, rw, fun k => let ⟨bb, r, _⟩ := kt k; ⟨bb, r⟩⟩
      · obtain ⟨d'', hd, w, r, o'⟩ := o.2 lz
        obtain ⟨w', r', kf, kt⟩ := fi hS hN fx fy hxH hyH d'' (by omega)
        rw [r] at r'; cases r'
        cases kw : kept (.atom name, w)
        · exact kf kw
        · obtain ⟨bb, rbb, sbb⟩ := kt kw
          rcases o' with o' | o'
          · rw [kw] at o'; cases o'
          · rw [rbb] at o'
            exact sbb.mp (by cases bb <;> simp_all [boolAtom])
      · obtain ⟨w, r, kf, kt⟩ := fi hS hN fx fy hxH hyH d'' (by omega)
        refine ⟨w, r, ?_⟩
        cases kw : kept (.atom name, w)
        · exact Or.inl rfl
        · obtain ⟨bb, rbb, sbb⟩ := kt kw
          rw [sbb.mpr q] at rbb
          exact Or.inr rbb
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  have flip : ∀ (s : Bool), (!s) = Bool.false ↔ s = Bool.true := fun s => by cases s <;> simp
  by_cases gt : sa > sb
  · rw [disj_seen_walk_gt _ _ sA.static sB.static hsa hsb gt] at run
    have walk := not_bool_run run
    have ex' := walk_disj_exact (KI + KL) A (.map S) Q (mapEntries B) (descrC_keys sB)
      (fun e me y hy => (calls sB hB sA hA e me y hy).1) (fun e me y hy => (calls sB hB sA hA e me y hy).2.1)
      (fun e me y hy => (calls sB hB sA hA e me y hy).2.2) (m := m) (by have := descrC_six sB; omega) walk
    rw [← flip, ex']
    exact (entries_disj_iff gcA sB.keys).trans
      ⟨fun h v va vb => h v vb va, fun h v vb va => h v va vb⟩
  · rw [disj_seen_walk_le _ _ sA.static sB.static hsa hsb gt] at run
    have walk := not_bool_run run
    have ex' := walk_disj_exact (KI + KL) B (.map S) Q (mapEntries A) (descrC_keys sA)
      (fun e me y hy => (calls sA hA sB hB e me y hy).1) (fun e me y hy => (calls sA hA sB hB e me y hy).2.1)
      (fun e me y hy => (calls sA hA sB hB e me y hy).2.2) (m := m) (by have := descrC_six sA; omega) walk
    rw [← flip, ex']
    exact entries_disj_iff gcA sA.keys

/-- The types whose function fields are arrows between pure types of depth `j` are exact element types under
seen sets whose pure keys hold no values and that hold no BDD keyed by an arity, for the semantics of the types with
arrows of any larger depth, when the arrows of the deep invariant have domains under it: emptiness, inclusion,
`subtype?/3`, and disjointness decide what values they hold. -/
theorem arrow_exactQ (dc : DomClosed N L) {d₁ d' : Nat} (h₁ : j + 1 ≤ d₁) (le : d₁ ≤ d') : ∃ K',
    ∀ {S : List (Term × Term)}, AllEmpty Nd (TDH Nd L N d₁) exp S → NoArity S →
    ElemSemS (TDQ Nd L N j) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
      ElemDisjSem (TDQ Nd L N j) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDQ Nd L N j a → TDQ Nd L N j b → K' ≤ m →
        Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp a w → gdw (TDA Nd L N d') Nd exp b w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KM, em⟩ := arrow_emptyQ g no dc h₁ le
  obtain ⟨KS, es⟩ := arrow_subQ g no dc h₁ le
  obtain ⟨KJ, ej⟩ := arrow_disjQ g no dc h₁ le
  have hKA := gcA.hK
  have up : ∀ {x}, TDQ Nd L N j x → TDA Nd L N d' x := fun h => tda_mono (by omega) (tdq_tda h)
  refine ⟨KA + KM + KS + KJ + 3, fun {S} hS hN => ?_⟩
  have sem : ElemSemS (TDQ Nd L N j) (KA + KM + KS + KJ + 3) GW (gdw (TDA Nd L N d') Nd exp) (· = S) := {
    term := fun v => (tyBase gcA).den_term v
    inter := fun {a b c m} ha hb hm run v => by
      obtain ⟨c', -, runc', semc⟩ := eld_inter gcA (up ha) (up hb)
      have := run.symm.trans (runc' m (by omega)); cases this
      exact semc v
    diff := fun {a b c m} ha hb hm run v => by
      obtain ⟨c', -, runc', semc⟩ := eld_diff gcA (up ha) (up hb)
      have := run.symm.trans (runc' m (by omega)); cases this
      exact semc v
    resp := fun he he' c d => gdw_resp gcA (up he) (up he') c _ d
    empty := fun {a S' m b} ha hS' hm run => by
      subst hS'
      obtain ⟨bE, rE, sE⟩ := em hS hN ha
      have e := (rE m (by omega)).symm.trans run
      have : bE = b := by cases bE <;> cases b <;> simp_all [boolAtom]
      subst this
      exact sE
    inhabited := ⟨⟨.atm .nil, wf_atm _⟩⟩
    sub := fun {a b S' m s} ha hb hS' hm run => by
      subst hS'
      exact es hS hN ha hb (by omega) run }
  refine ⟨sem, ⟨fun {a b S' m s} ha hb hS' hm run => by subst hS'; exact ej hS hN ha hb (by omega) run⟩,
    fun {a b m s} ha hb hm run => ?_⟩
  obtain ⟨A, uA, sA, hA, eA⟩ := unfQ g no (d' := d') (by omega) ha
  obtain ⟨B, uB, sB, hB, eB⟩ := unfQ g no (d' := d') (by omega) hb
  rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) sA.static sB.static] at run
  rw [sem.static_sub (a := .map A) (b := .map B) (Or.inr ⟨⟨A, rfl, sA⟩, hA⟩) (Or.inr ⟨⟨B, rfl, sB⟩, hB⟩) rfl hm run]
  exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩

end

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them such that, with no seen set, the emptiness,
inclusion, `subtype?/3`, and disjointness checks of the types whose function fields are arrows between pure types of
any depth `j` decide what values they hold, for the semantics of the types with arrows of any larger depth. -/
theorem arrow_exactQ_nil {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ j d', j + 1 ≤ d' → ∃ K,
      ElemSemS (TDQ (groupNodes k S A n) L N j) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (TDQ (groupNodes k S A n) L N j) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDQ (groupNodes k S A n) L N j a → TDQ (groupNodes k S A n) L N j b →
        K ≤ m → Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp a w →
          gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp b w) := by
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨L₀ ++ domLits L₀, N, fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt),
    fun j d' hd => ?_⟩
  obtain ⟨K, h⟩ := arrow_exactQ g no dc (j := j) (d₁ := j + 1) (Nat.le_refl _) hd
  exact ⟨K, h allEmpty_nil (fun e me => by simp at me)⟩

/-- The types whose function fields are arrows between the group's own element types, with no seen set, for the
semantics of the types with arrows of any depth: the case `j = 0` of `arrow_exactQ_nil`. -/
theorem arrow_exact1_nil {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d', 1 ≤ d' → ∃ K,
      ElemSemS (TDA (groupNodes k S A n) L N 1) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (TDA (groupNodes k S A n) L N 1) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDA (groupNodes k S A n) L N 1 a → TDA (groupNodes k S A n) L N 1 b →
        K ≤ m → Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp a w →
          gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp b w) := by
  obtain ⟨L, N, hx, h⟩ := arrow_exactQ_nil (k := k) env hn dis extra
  exact ⟨L, N, hx, fun d' hd => h 0 d' hd⟩

end Elixir.STTDescrProofsTest.Nest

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

theorem tda_shape (_shape : ∀ n ∈ Nd, IsNode n) {b : Nat} {x : Term} (h : TDA Nd L N b x) :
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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The structural fields over a subclass of a semantic class whose checks are exact under the seen set with the
field's key: the kind check of the field, under a seen set without that key, decides whether the field, as a map with
that field only, holds values; and the lazy disjointness check of two such fields decides whether they share one. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K) {C : Term → Prop} (sub : ∀ {a}, C a → Ty a)
include gc sub

theorem valT_subC (v : List GW) {t : Term} (ht : TupleLit C t) :
    valT C (gdw Ty Nd exp) v t = valT Ty (gdw Ty Nd exp) v t := by
  obtain ⟨k, tag, l, e, g, hl⟩ := ht
  have ht' : TupleLit Ty t := ⟨k, tag, l, e, g, fun a ma => sub (hl a ma)⟩
  exact Bool.eq_iff_iff.mpr ((valT_iffR (fun e e' v he he' c d => gdw_resp gc (sub he) (sub he') c v d)
    ⟨k, tag, l, e, g, hl⟩).trans (valT_iffR (fun e e' v he he' c d => gdw_resp gc he he' c v d) ht').symm)

theorem valL_subC (v : LV GW) {t : Term} (ht : LLit C t) :
    valL C (gdw Ty Nd exp) v t = valL Ty (gdw Ty Nd exp) v t :=
  Bool.eq_iff_iff.mpr ((valL_iffR (fun _e _e' v he he' c d => gdw_resp gc (sub he) (sub he') c v d) ht).trans
    (valL_iffR (fun _e _e' v he he' c d => gdw_resp gc he he' c v d) (LLit.mono (fun _ h => sub h) ht)).symm)

/-- The plain operations on the subclass, with emptiness sound under no seen set. -/
theorem semGWC {K' : Nat} (hK : K + 3 ≤ K') : ElemSound C K' GW (gdw Ty Nd exp) (fun _ => False) where
  term := (semGW gc hK).term
  inter := fun ha hb hm run v => (semGW gc hK).inter (sub ha) (sub hb) hm run v
  diff := fun ha hb hm run v => (semGW gc hK).diff (sub ha) (sub hb) hm run v
  resp := fun he he' c d => (semGW gc hK).resp (sub he) (sub he') c d
  sound := fun _ h => h.elim

theorem valM_subC {K' : Nat} (hK : K + 3 ≤ K') (opsC : ElemOk C K') (dopsC : ElemDiff C K') (w : MW GW) {t : Term}
    (ht : MapLitV C t) : valM C (gdw Ty Nd exp) w t = valM Ty (gdw Ty Nd exp) w t := by
  have ht' : MapLitV Ty t := mapLitV_mono (fun _ h => sub h) ht
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h; exact valM_true ht' (valM_lit opsC dopsC (semGWC gc sub hK) ht h)
  · intro h; exact valM_true ht (valM_lit (gc.ops.mono (by omega)) ((⟨gc.diff⟩ : ElemDiff Ty K).mono (by omega)) (semGW gc hK) ht' h)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem gw_list {Ty : Term → Prop} {Nd : List Term} {exp : Term → Term} {w : GW}
    (h : (gptW Ty Nd exp w).1.1 = "list") : ∃ xs last ne nl, w = gwLst xs last ne nl := by
  obtain ⟨xs, last, hv, -⟩ := point_list h
  have lv := w.2.local
  rw [hv] at lv
  have wf : ∀ y, (y ∈ xs ∨ y = last) → GVal.WF y := fun y h => w.2.comp (by rw [hv]; exact h)
  refine ⟨xs.map toW, toW last, by simpa using lv.1, by simpa [tlw, toW_val (wf last (Or.inr rfl))] using lv.2,
    Subtype.ext ?_⟩
  simp only [gwLst, hv, List.map_map]
  congr 1
  · conv => lhs; rw [← List.map_id xs]
    exact List.map_congr_left fun y my => (toW_val (wf y (Or.inl my))).symm
  · exact (toW_val (wf last (Or.inr rfl))).symm

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

/-- Map fields hold some finite map of values exactly when their walks' valuation satisfies them. -/
theorem map_point_evalG (w : MW GW) (xs : List Term) (hxs : ∀ x ∈ xs, MField Ty x) :
    ∃ fs, ∀ x ∈ xs, dn "map" (some x) (gptW Ty Nd exp (gwMp fs)).1.2 =
      eval (valM Ty (gdw Ty Nd exp) w) x := by
  classical
  have fin : ∀ x ∈ xs, ∃ Ts : List Term, (∀ t ∈ Ts, MapLitV Ty t) ∧
      ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → denO x ρ = denO x ρ' := by
    intro x mx
    rcases hxs x mx with ⟨k, rfl⟩ | wx
    · exact ⟨[], by simp, fun ρ ρ' _ => by rw [denO_top, denO_top]⟩
    · obtain ⟨Ts, oT, eT⟩ := bdd_finite wx
      exact ⟨Ts, fun t mt => (oT t mt).1, fun ρ ρ' h => by rw [denO_bdd mlit_not wx, denO_bdd mlit_not wx]; exact eT ρ ρ' h⟩
  let Ts : List Term := xs.attach.flatMap fun x => Classical.choose (fin x.1 x.2)
  have sub : ∀ x (mx : x ∈ xs), ∀ t ∈ Classical.choose (fin x mx), t ∈ Ts := fun x mx t mt =>
    List.mem_flatMap.mpr ⟨⟨x, mx⟩, List.mem_attach _ _, mt⟩
  have oT : ∀ t ∈ Ts, MapLitV Ty t := fun t mt => by
    obtain ⟨⟨x, mx⟩, -, mt⟩ := List.mem_flatMap.mp mt
    exact (Classical.choose_spec (fin x mx)).1 t mt
  obtain ⟨Q, hQ⟩ := finite_nsem (den := gdw Ty Nd exp) Ts oT w
  refine ⟨keepMW w Q, fun x mx => ?_⟩
  rw [gptW_mp, dn_map]
  dsimp only
  rw [gmwW_keep]
  have agree : ∀ t ∈ Ts, valM Ty (gdw Ty Nd exp) (restrictMW w Q) t =
      valM Ty (gdw Ty Nd exp) w t := fun t mt => by
    have i := hQ t mt
    have sGW := semGW gc (Nat.le_refl _)
    have v₁ : ∀ w' : MW GW, valM Ty (gdw Ty Nd exp) w' t = Bool.true →
        NSem (gdw Ty Nd exp) t w' := fun w' h =>
      valM_lit (gc.ops.mono (by omega)) ((⟨gc.diff⟩ : ElemDiff Ty K).mono (by omega)) sGW
        (mapLitV_mono (fun e he => id he) (oT t mt)) h
    cases h₁ : valM Ty (gdw Ty Nd exp) (restrictMW w Q) t <;>
      cases h₂ : valM Ty (gdw Ty Nd exp) w t <;> try rfl
    · rw [valM_true (oT t mt) (i.mpr (v₁ _ h₂))] at h₁; cases h₁
    · rw [valM_true (oT t mt) (i.mp (v₁ _ h₁))] at h₂; cases h₂
  rw [(Classical.choose_spec (fin x mx)).2 _ _ fun t mt => agree t (sub x mx t mt)]
  rcases hxs x mx with ⟨k, rfl⟩ | wx
  · rw [denO_top, eval_leaf]
    exact (valM_true (E := Ty) ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      (by rw [nsem_lit]; exact msem_open_top _)).symm
  · rw [denO_bdd mlit_not wx]

variable {C : Term → Prop} (sub : ∀ {a}, C a → Ty a)
include sub

theorem tuple_evalC (v : List GW) {x : Term} (fx : TField C x) :
    dn "tuple" (some x) (gptW Ty Nd exp (gwTup v)).1.2 = eval (valT C (gdw Ty Nd exp) v) x := by
  rw [gptW_tup, dn_tuple]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [denO_top, eval_leaf, vT_top]
  · rw [denO_bdd tlit_not (wx.mono fun t ht => TLit.mono (fun _ h => sub h) ht)]
    exact eval_ext wx fun t ht => (valT_subC gc sub v ht.1.1).symm

theorem list_evalC (xs : List GW) (last : GW) (ne : xs ≠ []) (nl : ¬tlw last) {x : Term} (fx : LF C x) :
    dn "list" (some x) (gptW Ty Nd exp (gwLst xs last ne nl)).1.2 =
      eval (valL C (gdw Ty Nd exp) ⟨xs, last⟩) x := by
  have fx' : LF Ty x := fx.mono fun t ht => LLit.mono (fun _ h => sub h) ht
  rw [gptW_lst, dn_listL (tyBase gc) fx' rfl, dL]
  exact eval_ext fx fun t ht => (valL_subC gc sub _ ht).symm

theorem map_evalC {K' : Nat} (hK : K + 3 ≤ K') (opsC : ElemOk C K') (dopsC : ElemDiff C K') (w : MW GW)
    (xs : List Term) (hxs : ∀ x ∈ xs, MField C x) :
    ∃ fs, ∀ x ∈ xs, dn "map" (some x) (gptW Ty Nd exp (gwMp fs)).1.2 = eval (valM C (gdw Ty Nd exp) w) x := by
  obtain ⟨fs, hfs⟩ := map_point_evalG gc w xs fun x mx => (hxs x mx).imp id fun wx =>
    wx.mono fun t ht => MLit.mono (fun _ h => sub h) ht
  refine ⟨fs, fun x mx => ?_⟩
  rw [hfs x mx]
  rcases hxs x mx with ⟨k, rfl⟩ | wx
  · rw [eval_leaf, eval_leaf]
    exact (valM_subC gc sub hK opsC dopsC w (t := .tuple #[.integer k, .atom "open", .nil])
      ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩).symm
  · exact eval_ext wx fun t ht => (valM_subC gc sub hK opsC dopsC w ht.1).symm

/-- The value of a map field's point, through the valuation of its components. -/
theorem map_valC {K' : Nat} (hK : K + 3 ≤ K') (opsC : ElemOk C K') (dopsC : ElemDiff C K') {w : GW}
    (hn : (gptW Ty Nd exp w).1.1 = "map") : ∃ w' : MW GW, ∀ x, MField C x →
      dn "map" (some x) (gptW Ty Nd exp w).1.2 = eval (valM C (gdw Ty Nd exp) w') x := by
  obtain ⟨fs, hv, hρ⟩ := point_map hn
  obtain ⟨-, e₂, -⟩ := map_lift hv
  refine ⟨fun k => (gmw fs k).map toW, fun x fx => ?_⟩
  rw [dn_map, hρ, e₂]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [denO_top, eval_leaf]
    exact (valM_true (E := C) ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      (by rw [nsem_lit]; exact msem_open_top _)).symm
  · rw [denO_bdd mlit_not (wx.mono fun t ht => MLit.mono (fun _ h => sub h) ht)]
    exact (eval_ext wx fun t ht => valM_subC gc sub hK opsC dopsC _ ht.1).symm

theorem tuple_singleC {x : Term} (fx : TField C x) :
    (∀ w, ¬gdw Ty Nd exp (.map [(.atom "tuple", x)]) w) ↔
      ∀ v : List GW, eval (valT C (gdw Ty Nd exp) v) x = Bool.false := by
  constructor
  · intro h v
    cases e : eval (valT C (gdw Ty Nd exp) v) x
    · rfl
    · exact absurd ((single_gdw gc (gwTup v)).mpr ⟨by rw [gptW_tup], by rw [tuple_evalC gc sub v fx]; exact e⟩) (h _)
  · intro h w hw
    obtain ⟨hn, hd⟩ := (single_gdw gc w).mp hw
    obtain ⟨vs, rfl⟩ := gw_tuple hn
    rw [tuple_evalC gc sub vs fx, h] at hd
    cases hd

theorem tuple_pairC {x y : Term} (fx : TField C x) (fy : TField C y) :
    (∀ w, gdw Ty Nd exp (.map [(.atom "tuple", x)]) w → gdw Ty Nd exp (.map [(.atom "tuple", y)]) w → False) ↔
      ∀ v : List GW, (eval (valT C (gdw Ty Nd exp) v) x && eval (valT C (gdw Ty Nd exp) v) y) = Bool.false := by
  constructor
  · intro h v
    cases e₁ : eval (valT C (gdw Ty Nd exp) v) x <;> cases e₂ : eval (valT C (gdw Ty Nd exp) v) y <;> try rfl
    exact (h _ ((single_gdw gc (gwTup v)).mpr ⟨by rw [gptW_tup], by rw [tuple_evalC gc sub v fx]; exact e₁⟩)
      ((single_gdw gc (gwTup v)).mpr ⟨by rw [gptW_tup], by rw [tuple_evalC gc sub v fy]; exact e₂⟩)).elim
  · intro h w hx hy
    obtain ⟨hn, dx⟩ := (single_gdw gc w).mp hx
    obtain ⟨-, dy⟩ := (single_gdw gc w).mp hy
    obtain ⟨vs, rfl⟩ := gw_tuple hn
    have := h vs
    rw [← tuple_evalC gc sub vs fx, ← tuple_evalC gc sub vs fy, dx, dy] at this
    cases this

theorem list_singleC {x : Term} (fx : LF C x) :
    (∀ w, ¬gdw Ty Nd exp (.map [(.atom "list", x)]) w) ↔
      ∀ v : LV GW, v.xs ≠ [] → ¬tlw v.last → eval (valL C (gdw Ty Nd exp) v) x = Bool.false := by
  constructor
  · rintro h ⟨xs, last⟩ ne nl
    cases e : eval (valL C (gdw Ty Nd exp) ⟨xs, last⟩) x
    · rfl
    · exact absurd ((single_gdw gc (gwLst xs last ne nl)).mpr ⟨by rw [gptW_lst], by rw [list_evalC gc sub xs last ne nl fx]; exact e⟩)
        (h _)
  · intro h w hw
    obtain ⟨hn, hd⟩ := (single_gdw gc w).mp hw
    obtain ⟨xs, last, ne, nl, rfl⟩ := gw_list hn
    rw [list_evalC gc sub xs last ne nl fx, h ⟨xs, last⟩ ne nl] at hd
    cases hd

theorem list_pairC {x y : Term} (fx : LF C x) (fy : LF C y) :
    (∀ w, gdw Ty Nd exp (.map [(.atom "list", x)]) w → gdw Ty Nd exp (.map [(.atom "list", y)]) w → False) ↔
      ∀ v : LV GW, v.xs ≠ [] → ¬tlw v.last →
        (eval (valL C (gdw Ty Nd exp) v) x && eval (valL C (gdw Ty Nd exp) v) y) = Bool.false := by
  constructor
  · rintro h ⟨xs, last⟩ ne nl
    cases e₁ : eval (valL C (gdw Ty Nd exp) ⟨xs, last⟩) x <;>
      cases e₂ : eval (valL C (gdw Ty Nd exp) ⟨xs, last⟩) y <;> try rfl
    exact (h _ ((single_gdw gc (gwLst xs last ne nl)).mpr ⟨by rw [gptW_lst], by rw [list_evalC gc sub xs last ne nl fx]; exact e₁⟩)
      ((single_gdw gc (gwLst xs last ne nl)).mpr ⟨by rw [gptW_lst], by rw [list_evalC gc sub xs last ne nl fy]; exact e₂⟩)).elim
  · intro h w hx hy
    obtain ⟨hn, dx⟩ := (single_gdw gc w).mp hx
    obtain ⟨-, dy⟩ := (single_gdw gc w).mp hy
    obtain ⟨xs, last, ne, nl, rfl⟩ := gw_list hn
    have := h ⟨xs, last⟩ ne nl
    rw [← list_evalC gc sub xs last ne nl fx, ← list_evalC gc sub xs last ne nl fy, dx, dy] at this
    cases this

theorem map_singleC {K' : Nat} (hK : K + 3 ≤ K') (opsC : ElemOk C K') (dopsC : ElemDiff C K') {x : Term}
    (fx : MField C x) :
    (∀ w, ¬gdw Ty Nd exp (.map [(.atom "map", x)]) w) ↔
      ∀ w' : MW GW, eval (valM C (gdw Ty Nd exp) w') x = Bool.false := by
  constructor
  · intro h w'
    cases e : eval (valM C (gdw Ty Nd exp) w') x
    · rfl
    · obtain ⟨fs, hfs⟩ := map_evalC gc sub hK opsC dopsC w' [x] (by simpa using fx)
      exact absurd ((single_gdw gc (gwMp fs)).mpr ⟨by rw [gptW_mp], by rw [hfs x (by simp)]; exact e⟩) (h _)
  · intro h w hw
    obtain ⟨hn, hd⟩ := (single_gdw gc w).mp hw
    obtain ⟨w', hw'⟩ := map_valC gc sub hK opsC dopsC hn
    rw [hw' x fx, h] at hd
    cases hd

theorem map_pairC {K' : Nat} (hK : K + 3 ≤ K') (opsC : ElemOk C K') (dopsC : ElemDiff C K') {x y : Term}
    (fx : MField C x) (fy : MField C y) :
    (∀ w, gdw Ty Nd exp (.map [(.atom "map", x)]) w → gdw Ty Nd exp (.map [(.atom "map", y)]) w → False) ↔
      ∀ w' : MW GW, (eval (valM C (gdw Ty Nd exp) w') x && eval (valM C (gdw Ty Nd exp) w') y) = Bool.false := by
  constructor
  · intro h w'
    cases e₁ : eval (valM C (gdw Ty Nd exp) w') x <;> cases e₂ : eval (valM C (gdw Ty Nd exp) w') y <;> try rfl
    obtain ⟨fs, hfs⟩ := map_evalC gc sub hK opsC dopsC w' [x, y] (by simp [fx, fy])
    exact (h _ ((single_gdw gc (gwMp fs)).mpr ⟨by rw [gptW_mp], by rw [hfs x (by simp)]; exact e₁⟩)
      ((single_gdw gc (gwMp fs)).mpr ⟨by rw [gptW_mp], by rw [hfs y (by simp)]; exact e₂⟩)).elim
  · intro h w hx hy
    obtain ⟨hn, dx⟩ := (single_gdw gc w).mp hx
    obtain ⟨-, dy⟩ := (single_gdw gc w).mp hy
    obtain ⟨w', hw'⟩ := map_valC gc sub hK opsC dopsC hn
    have := h w'
    rw [← hw' x fx, ← hw' y fy, dx, dy] at this
    cases this

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K) {C : Term → Prop} (sub : ∀ {a}, C a → Ty a) {K' : Nat} (hK : K + 3 ≤ K')
  (ops : ElemOk C K') (dops : ElemDiff C K')
include gc sub hK ops dops

omit hK ops dops in
/-- The tails of the types of the subclass, when it is closed under them. -/
theorem tailC (ctail : ∀ {e}, C e → ∃ e', (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ C e') :
    TailSem C (gdw Ty Nd exp) tlw :=
  ⟨fun {e} he => by
    obtain ⟨e', run, -, sem'⟩ := eld_tail gc (sub he)
    obtain ⟨e'', run', he''⟩ := ctail he
    have := (run (K' + 3) (by omega)).symm.trans (run' (K' + 3) (by omega)); cases this
    exact ⟨e', run, he'', sem'⟩⟩

omit hK in
theorem tuple_kind_exactC {x : Term} (fx : TField C x) {S : List (Term × Term)}
    (fresh : seenK S (.cons (.atom "tuple") x) = Bool.false)
    (sem : ElemSemS C K' GW (gdw Ty Nd exp) (· = S ++ [(.cons (.atom "tuple") x, .atom "true")])) :
    ∃ b : Bool, (∀ m, K' + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp (.map [(.atom "tuple", x)]) w) := by
  simp only [seenK] at fresh
  rw [tuple_singleC gc sub fx]
  have lit : ∀ t, TLit C t → TupleOk C t := fun t ht => ht.1
  rcases fx with ⟨k, rfl⟩ | wx
  · refine ⟨Bool.false, fun m hm => by rw [tuple_empty_step fresh]; exact tuple_walk_top_leaf _ _ _,
      ⟨(fun h => by cases h), fun h => ?_⟩⟩
    have := h []
    rw [eval_leaf, vT_top] at this
    cases this
  obtain ⟨b, run⟩ := tuple_total ops dops S (w := x) (Or.inr (wx.mono lit))
  have r := run (K' + 1) (Nat.le_refl _)
  dsimp only at r
  rw [tuple_empty_step fresh] at r
  refine ⟨b, fun m hm => run m hm, ⟨fun hb v => ?_, fun h => ?_⟩⟩
  · cases ev : eval (valT C (gdw Ty Nd exp) v) x
    · rfl
    · have f := tuple_bdd_false ops dops sem.toElemSem.sound (m := K' + 1) (Nat.le_refl _) _ rfl wx lit _ []
        ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp) v ⟨"open", [], rfl, InT.open_nil v⟩ (by simp) ev
      simp only [Term.list] at f
      rw [f] at r
      subst hb
      simp [boolAtom] at r
  · have t := tuple_bdd_val ops dops sem.toElemSem (m := K' + 1) (Nat.le_refl _) _ rfl wx lit _ []
      ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp) fun v _ _ => h v
    simp only [Term.list] at t
    rw [t] at r
    cases b <;> simp_all [boolAtom]

omit hK in
theorem list_kind_exactC
    (ctail : ∀ {e}, C e → ∃ e', (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ C e')
    {x : Term} (fx : LF C x) {S : List (Term × Term)}
    (fresh : seenK S (.cons (.atom "list") x) = Bool.false)
    (sem : ElemSemS C K' GW (gdw Ty Nd exp) (· = S ++ [(.cons (.atom "list") x, .atom "true")])) :
    ∃ b : Bool, (∀ m, K' + 2 ≤ m → Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp (.map [(.atom "list", x)]) w) := by
  have tsem := tailC gc sub ctail
  have put : Erlang.maps.«put/3» (.cons (.atom "list") x) (.atom "true") (.map S) =
      .ok (.map (S ++ [(.cons (.atom "list") x, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh fresh]
  have fresh' := fresh
  simp only [seenK] at fresh'
  rw [list_singleC gc sub fx]
  obtain ⟨b, run⟩ := list_total ops dops tsem.ok S fx
  have r := run (K' + 2) (Nat.le_refl _)
  dsimp only at r
  refine ⟨b, fun m hm => run m hm, ⟨fun hb v ne nl => ?_, fun h => ?_⟩⟩
  · subst hb
    exact nl_list_sound ops dops sem.soundS tsem (m := K' + 2) (Nat.le_refl _) fx S fresh' rfl
      (by simpa [boolAtom] using r) v ne nl
  · have t := list_empty_val ops dops sem tsem ⟨⟨.atm .nil, wf_atm _⟩, by simp [tlw, GVal.IsList]⟩ (m := K' + 2)
      (Nat.le_refl _) fx S (fun S' put' => by rw [put] at put'; cases put'; rfl) fun v ne nl => h v ne nl
    rw [t] at r
    cases b <;> simp_all [boolAtom]

theorem map_kind_exactC (jops : ElemDisj C K') {x : Term} (fx : MField C x) {S : List (Term × Term)}
    (fresh : seenK S (.cons (.atom "map") x) = Bool.false)
    (sem : ElemSemS C K' GW (gdw Ty Nd exp) (· = S ++ [(.cons (.atom "map") x, .atom "true")]))
    (jsem : ElemDisjSem C K' GW (gdw Ty Nd exp) (· = S ++ [(.cons (.atom "map") x, .atom "true")])) :
    ∃ b : Bool, (∀ m, K' + 4 ≤ m → Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp (.map [(.atom "map", x)]) w) := by
  simp only [seenK] at fresh
  rw [map_singleC gc sub hK ops dops fx]
  have lit : ∀ t, MLit C t → MapLitV C t := fun t ht => ht.1
  rcases fx with ⟨k, rfl⟩ | wx
  · refine ⟨Bool.false, fun m hm => ?_, ⟨(fun h => by cases h), fun h => ?_⟩⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [map_empty_step fresh, map_walk_top_leaf]; rfl
    · have := h fun _ => Option.none
      rw [eval_leaf, valM_true (E := C) (den := gdw Ty Nd exp) (w := fun _ => Option.none)
        (t := .tuple #[.integer k, .atom "open", .nil]) ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
        (by rw [show (Term.nil) = fieldsTerm [] by simp [fieldsTerm, Term.list], nsem_lit]; exact msem_open_top _)] at this
      cases this
  obtain ⟨b, run⟩ := map_total ops dops jops S (w := x) (Or.inr (wx.mono fun t ht => mlit_ok ht))
  have r := run (K' + 4) (Nat.le_refl _)
  dsimp only at r
  rw [map_empty_step fresh] at r
  refine ⟨b, fun m hm => run m hm, ⟨fun hb w => ?_, fun h => ?_⟩⟩
  · subst hb
    exact map_bdd_sound ops dops sem.soundS jops (m := K' + 4) (Nat.le_refl _) _ rfl wx lit _ []
      ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
      (by simpa [boolAtom, Term.list, fieldsTerm] using r) w
      (inPosM_iff.mpr ⟨fun s => fsem_nil.mpr (Or.inl rfl), fun k i => Or.inl rfl⟩) (by simp)
  · have t := map_bdd_val ops dops sem jops jsem (m := K' + 4) (Nat.le_refl _) _ rfl wx lit _ []
      ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp) fun w _ _ => h w
    have t' : Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (K' + 4)) (.atom "map") (.tuple #[.atom "open", .nil])
        .nil x (.atom "bdd_top") (.map (S ++ [(.cons (.atom "map") x, .atom "true")])) = .ok (.atom "true") := by
      simpa [Term.list, fieldsTerm] using t
    rw [t'] at r
    cases b <;> simp_all [boolAtom]

/-- The kind check of a structural field over the subclass, under a seen set without its key, decides whether the
field, as a map with that field only, holds values, when the checks of the subclass are exact under the seen set with
the key. -/
theorem kind_exactC (jops : ElemDisj C K')
    (ctail : ∀ {e}, C e → ∃ e', (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ C e')
    {Fn' : Term → Prop} {name : String} {x : Term} (fx : FieldC Fn' (TField C) (LF C) (MField C) name x)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") {S : List (Term × Term)}
    (fresh : seenK S (.cons (.atom name) x) = Bool.false)
    (sem : ElemSemS C K' GW (gdw Ty Nd exp) (· = S ++ [(.cons (.atom name) x, .atom "true")]))
    (jsem : ElemDisjSem C K' GW (gdw Ty Nd exp) (· = S ++ [(.cons (.atom name) x, .atom "true")])) :
    ∃ b : Bool, (∀ m, K' + 4 ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp (.map [(.atom name, x)]) w) := by
  rcases lz with rfl | rfl | rfl
  · obtain ⟨b, r, s⟩ := tuple_kind_exactC gc sub ops dops (fieldC_tuple fx) fresh sem
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using r m (by omega), s⟩
  · obtain ⟨b, r, s⟩ := map_kind_exactC gc sub hK ops dops jops (fieldC_map fx) fresh sem jsem
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using r m (by omega), s⟩
  · obtain ⟨b, r, s⟩ := list_kind_exactC gc sub ops dops ctail (fieldC_list fx) fresh sem
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using r m (by omega), s⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem disj_bot_l (d : Dispatcher) (kind y S : Term) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» d kind (.atom "bdd_bot") y S = .ok (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; rfl

theorem disj_bot_r (d : Dispatcher) (kind x S : Term) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» d kind x (.atom "bdd_bot") S = .ok (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; split <;> simp_all

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K) {C : Term → Prop} (sub : ∀ {a}, C a → Ty a) {K' : Nat} (hK : K + 3 ≤ K')
  (ops : ElemOk C K') (dops : ElemDiff C K') (jops : ElemDisj C K')
  (ctail : ∀ {e}, C e → ∃ e', (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ C e')
include gc sub hK ops dops jops ctail

omit jops ctail in
/-- Valuation-level disjointness of two fields of a structural kind, and emptiness of the first when exactly equal to
the second. -/
theorem pair_singleC {Fn' : Term → Prop} {name : String} {x y : Term}
    (fx : FieldC Fn' (TField C) (LF C) (MField C) name x) (fy : FieldC Fn' (TField C) (LF C) (MField C) name y)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") (e : ExEq y x) :
    (∀ w, gdw Ty Nd exp (.map [(.atom name, x)]) w → gdw Ty Nd exp (.map [(.atom name, y)]) w → False) ↔
      ∀ w, ¬gdw Ty Nd exp (.map [(.atom name, x)]) w := by
  have tf : ∀ {z}, TField C z → Bdd (TupleLit C) z := fun {z} f => by
    rcases f with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
    · exact wz.mono fun t ht => ht.1.1
  have mf : ∀ {z}, MField C z → Bdd (MapLitV C) z := fun {z} f => by
    rcases f with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
    · exact wz.mono fun t ht => ht.1
  rcases lz with rfl | rfl | rfl
  · rw [tuple_pairC gc sub (fieldC_tuple fx) (fieldC_tuple fy), tuple_singleC gc sub (fieldC_tuple fx)]
    refine forall_congr' fun v => ?_
    rw [eval_exact (tf (fieldC_tuple fx)) (valT_resp v) e, Bool.and_self]
  · rw [map_pairC gc sub hK ops dops (fieldC_map fx) (fieldC_map fy),
      map_singleC gc sub hK ops dops (fieldC_map fx)]
    refine forall_congr' fun v => ?_
    rw [eval_exact (mf (fieldC_map fx)) (valM_resp v) e, Bool.and_self]
  · rw [list_pairC gc sub (fieldC_list fx) (fieldC_list fy), list_singleC gc sub (fieldC_list fx)]
    refine forall_congr' fun v => forall_congr' fun _ => forall_congr' fun _ => ?_
    rw [eval_exact (fieldC_list fx) (valL_resp v) e, Bool.and_self]

/-- The lazy disjointness check of two structural fields over the subclass decides whether they share a value, when
exactly equal fields decide their emptiness and, otherwise, the disjointness key is not in the seen set and the checks
of the subclass are exact under the seen set with it. -/
theorem lazy_disj_exactC {Fn' : Term → Prop} {name : String} {x y : Term}
    (fx : FieldC Fn' (TField C) (LF C) (MField C) name x) (fy : FieldC Fn' (TField C) (LF C) (MField C) name y)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") {S : List (Term × Term)} {K₀ : Nat}
    (hsame : ExEq y x → ∃ b : Bool, (∀ m, K₀ ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp (.map [(.atom name, x)]) w))
    (fresh : ¬ExEq y x → seenK S (disjKey name x y) = Bool.false)
    (sem : ¬ExEq y x → ElemSemS C K' GW (gdw Ty Nd exp) (· = S ++ [(disjKey name x y, .atom "true")]))
    (jsem : ¬ExEq y x → ElemDisjSem C K' GW (gdw Ty Nd exp) (· = S ++ [(disjKey name x y, .atom "true")])) :
    ∃ b : Bool, (∀ m, K₀ + K' + 4 ≤ m →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, gdw Ty Nd exp (.map [(.atom name, x)]) w → gdw Ty Nd exp (.map [(.atom name, y)]) w →
        False) := by
  have tf : ∀ {z}, TField C z → Bdd (TupleLit C) z := fun {z} f => by
    rcases f with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
    · exact wz.mono fun t ht => ht.1.1
  have mf : ∀ {z}, MField C z → Bdd (MapLitV C) z := fun {z} f => by
    rcases f with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
    · exact wz.mono fun t ht => ht.1
  -- the pair of fields when one of them is the empty BDD
  have botPair : ∀ {z₁ z₂ : Term}, FieldC Fn' (TField C) (LF C) (MField C) name z₁ →
      FieldC Fn' (TField C) (LF C) (MField C) name z₂ → (z₁ = .atom "bdd_bot" ∨ z₂ = .atom "bdd_bot") →
      ∀ w, gdw Ty Nd exp (.map [(.atom name, z₁)]) w → gdw Ty Nd exp (.map [(.atom name, z₂)]) w → False := by
    intro z₁ z₂ f₁ f₂ hb w h₁ h₂
    rcases lz with rfl | rfl | rfl
    · refine (tuple_pairC gc sub (fieldC_tuple f₁) (fieldC_tuple f₂)).mpr (fun v => ?_) w h₁ h₂
      rcases hb with rfl | rfl <;> simp
    · refine (map_pairC gc sub hK ops dops (fieldC_map f₁) (fieldC_map f₂)).mpr (fun v => ?_) w h₁ h₂
      rcases hb with rfl | rfl <;> simp
    · refine (list_pairC gc sub (fieldC_list f₁) (fieldC_list f₂)).mpr (fun v _ _ => ?_) w h₁ h₂
      rcases hb with rfl | rfl <;> simp
  by_cases xb : x = .atom "bdd_bot"
  · subst xb
    exact ⟨Bool.true, fun m _ => disj_bot_l _ _ _ _, ⟨fun _ => botPair fx fy (Or.inl rfl), fun _ => rfl⟩⟩
  by_cases yb : y = .atom "bdd_bot"
  · subst yb
    exact ⟨Bool.true, fun m _ => disj_bot_r _ _ _ _, ⟨fun _ => botPair fx fy (Or.inr rfl), fun _ => rfl⟩⟩
  by_cases same : ExEq y x
  · obtain ⟨b, rb, sb⟩ := hsame same
    refine ⟨b, fun m hm => by rw [disjoint_same _ _ _ _ _ same xb yb]; exact rb m (by omega), ?_⟩
    rw [sb, pair_singleC gc sub hK ops dops fx fy lz same]
  have fr := fresh same
  have fr' := fr
  simp only [seenK] at fr'
  have semS := sem same
  have jsemS := jsem same
  rcases lz with rfl | rfl | rfl
  · obtain ⟨b, run, ex⟩ := tuple_walk_exact ops dops semS.toElemSem rfl (m := K₀ + K' + 4) (by omega)
      (tf (fieldC_tuple fx)) (fun _ h => h) (tf (fieldC_tuple fy)) (fun _ h => h)
    refine ⟨b, fun m hm => ?_, ?_⟩
    · rw [disj_step rfl xb yb same fr']
      obtain ⟨b', run', ex'⟩ := tuple_walk_exact ops dops semS.toElemSem rfl (m := m) (by omega)
        (tf (fieldC_tuple fx)) (fun _ h => h) (tf (fieldC_tuple fy)) (fun _ h => h)
      rw [run', bool_eq_of_iff ex' ex]
    · rw [ex, tuple_pairC gc sub (fieldC_tuple fx) (fieldC_tuple fy)]
  · obtain ⟨b, run, ex⟩ := map_walk_exact ops dops semS jops jsemS rfl (m := K₀ + K' + 4) (by omega)
      (mf (fieldC_map fx)) (fun _ h => h) (mf (fieldC_map fy)) (fun _ h => h)
    refine ⟨b, fun m hm => ?_, ?_⟩
    · rw [disj_step rfl xb yb same fr']
      obtain ⟨b', run', ex'⟩ := map_walk_exact ops dops semS jops jsemS rfl (m := m) (by omega)
        (mf (fieldC_map fx)) (fun _ h => h) (mf (fieldC_map fy)) (fun _ h => h)
      rw [run', bool_eq_of_iff ex' ex]
    · rw [ex, map_pairC gc sub hK ops dops (fieldC_map fx) (fieldC_map fy)]
  · have tsem := tailC gc sub ctail
    obtain ⟨b, run, ex⟩ := nl_walk_exact ops dops semS tsem rfl (m := K₀ + K' + 4) (by omega)
      (fieldC_list fx) (fun _ h => h) (fieldC_list fy) (fun _ h => h)
    refine ⟨b, fun m hm => ?_, ?_⟩
    · rw [disj_step rfl xb yb same fr']
      obtain ⟨b', run', ex'⟩ := nl_walk_exact ops dops semS tsem rfl (m := m) (by omega)
        (fieldC_list fx) (fun _ h => h) (fieldC_list fy) (fun _ h => h)
      rw [run', bool_eq_of_iff ex' ex]
    · rw [ex, list_pairC gc sub (fieldC_list fx) (fieldC_list fy)]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Maps decide their checks field by field: given fields of a predicate closed under the field operations whose
emptiness checks decide whether they hold values, and whose lazy disjointness checks decide whether they share one,
the emptiness, inclusion and disjointness checks of maps of such fields decide what values they hold. -/

/-- The fields of the semantic class of the types with arrows of depth `d`. -/
abbrev FieldT (Nd L : List Term) (N d : Nat) (name : String) (x : Term) : Prop :=
  FieldC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) name x

/-- Maps of the semantic class of the types with arrows of depth `d`. -/
abbrev DescrT (Nd L : List Term) (N d : Nat) (A : List (Term × Term)) : Prop :=
  DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) A

section
variable {Nd L : List Term} {N KA : Nat} {exp : Term → Term} {d' : Nat}
  (gcA : GClass (FunA (TDA Nd L N d')) Nd (TDA Nd L N d') exp KA) {FP : String → Term → Prop}
  (up : ∀ {name x}, FP name x → FieldT Nd L N d' name x) {S : List (Term × Term)} {K₀ : Nat}
  (fe : ∀ {name x}, FP name x → ∃ b : Bool, (∀ m, K₀ ≤ m →
      Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w))
include gcA up fe

omit up in
/-- Emptiness of maps of such fields. -/
theorem emptyG {M : List (Term × Term)} (sM : DescrT Nd L N d' M)
    (fM : ∀ name x, mapLookup M (.atom name) = some x → FP name x) {m : Nat} (hm : K₀ ≤ m) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map M) w) := by
  by_cases ne : M = []
  · subst ne
    exact ⟨Bool.true, by rw [empty_none_seen]; rfl, ⟨fun _ w => gdw_none gcA w, fun _ => rfl⟩⟩
  have keys : ∀ name x, mapLookup M (.atom name) = some x → name ∈ names :=
    fun name x hx => fieldC_names (sM.fields name x hx)
  let FE : String → Term → Prop := fun name x => ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w
  obtain ⟨bM, r, s⟩ := descr_empty_fields sM.static ne keys FE (fun name x => bp (FE name x))
    (fun name x hx _ => by
      obtain ⟨b, rb, sb⟩ := fe (fM name x hx)
      rw [← bool_bp sb]; exact rb m hm)
    (fun name x hx hn h => by
      obtain ⟨b, rb, sb⟩ := fe (fM name x hx)
      have e : Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom Bool.false) := by
        rcases hn with rfl | rfl <;> (rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl)
      have e' := (rb m hm).symm.trans e
      have := sb.mpr h
      subst this
      simp [boolAtom] at e')
    (fun name x _ => bp_true) (S := .map S) (m := m)
  exact ⟨bM, r, s.trans (map_empty_fields gcA).symm⟩

/-- Inclusion of maps of such fields, when the fields are closed under differences. -/
theorem subG
    (fpDiff : ∀ {name x y w m}, FP name x → FP name y → 3 ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w)
    {A B : List (Term × Term)} (sA : DescrT Nd L N d' A) (fA : ∀ name x, mapLookup A (.atom name) = some x → FP name x)
    (fB : ∀ name x, mapLookup B (.atom name) = some x → FP name x) {m : Nat} (hm : K₀ + 3 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) (.map A) (.map B) (.map S) =
      .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp (.map A) w → gdw (TDA Nd L N d') Nd exp (.map B) w := by
  rw [edsub_walk _ A B _ sA.static] at run
  obtain ⟨b', rb, sb⟩ := iterator_sub_exact m B (.map S)
    (fun e => ∀ w, gdw (TDA Nd L N d') Nd exp (.map [e]) w → gdw (TDA Nd L N d') Nd exp (.map B) w) (mapEntries A)
    (fun e me y hy => by
      obtain ⟨k, x⟩ := e
      have hx : mapLookup A k = some x := mapLookup_of_mem_mapEntries me
      obtain ⟨name, -, rfl⟩ := sA.keys k (by simp [hx])
      simp only at hy ⊢
      have fx := fA name x hx
      have fy := fB name y hy
      obtain ⟨r, run1, -, sem⟩ := fieldC_diff (FV := FVal (TDA Nd L N d') (gdw (TDA Nd L N d') Nd exp))
        (groupOps gcA 1) gcA.fn.ops (m := m) (by omega) (up fx) (up fy)
      have semW : ∀ w, (gptW (TDA Nd L N d') Nd exp w).1.1 = name →
          dn name (keptO name r) (gptW (TDA Nd L N d') Nd exp w).1.2 =
            (dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2 &&
              !dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2) :=
        fun w hn => sem _ (by rw [← hn]; exact (gptW _ _ _ w).2.2)
      have inB : ∀ w, (gptW (TDA Nd L N d') Nd exp w).1.1 = name →
          (gdw (TDA Nd L N d') Nd exp (.map B) w ↔
            dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.true) :=
        fun w hn => by rw [gdw_map_iff gcA, hn, hy]
      refine ⟨r, run1, fun kf w hw => ?_, fun kt => ?_⟩
      · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
        have hs := semW w hn
        rw [keptO_false kf, dn_none, hd] at hs
        rw [inB w hn]
        cases h : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
        · rw [h] at hs; simp at hs
        · rfl
      · obtain ⟨bb, rbb, sbb⟩ := fe (fpDiff fx fy (by omega) run1 kt)
        refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h w hw => ?_, fun h w hw => ?_⟩⟩
        · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
          rw [inB w hn]
          cases hyv : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
          · exfalso
            apply h w
            rw [single_gdw gcA]
            refine ⟨hn, ?_⟩
            have hs := semW w hn
            rw [keptO_true kt] at hs
            rw [hs, hd, hyv]
            rfl
          · rfl
        · obtain ⟨hn, hd⟩ := (single_gdw gcA w).mp hw
          have hs := semW w hn
          rw [keptO_true kt, hd] at hs
          have dx : dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.true := by
            cases h₁ : dn name (some x) (gptW (TDA Nd L N d') Nd exp w).1.2
            · rw [h₁] at hs; simp at hs
            · rfl
          have dy : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2 = Bool.false := by
            cases h₁ : dn name (some y) (gptW (TDA Nd L N d') Nd exp w).1.2
            · rfl
            · rw [h₁] at hs; simp at hs
          have := (inB w hn).mp (h w ((single_gdw gcA w).mpr ⟨hn, dx⟩))
          rw [dy] at this
          cases this)
    (fun e me hnone => by
      obtain ⟨k, x⟩ := e
      have hx : mapLookup A k = some x := mapLookup_of_mem_mapEntries me
      obtain ⟨name, -, rfl⟩ := sA.keys k (by simp [hx])
      simp only at hnone ⊢
      obtain ⟨bb, rbb, sbb⟩ := fe (fA name x hx)
      refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h w hw => absurd hw (h w), fun h w hw => ?_⟩⟩
      have := h w hw
      obtain ⟨hn, -⟩ := (single_gdw gcA w).mp hw
      rw [gdw_map_iff gcA, hn, hnone, dn_none] at this
      cases this)
  rw [rb] at run
  have es : s = b' := by
    cases s <;> cases b' <;> simp_all [boolAtom]
  subst es
  rw [sb, entries_sub_iff gcA sA.keys]

/-- The intersection of two such fields is dropped or decides its emptiness exactly as whether the fields, as maps with
that field only, are disjoint, when the fields are closed under intersections. -/
theorem field_interG
    (fpInter : ∀ {name x y w m}, FP name x → FP name y → 2 ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w)
    {name : String} {x y : Term} (fx : FP name x) (fy : FP name y) {m : Nat} (hm : K₀ + 2 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w ∧
      (kept (.atom name, w) = Bool.false → ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) ∧
      (kept (.atom name, w) = Bool.true → ∃ bb : Bool,
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) w (.map S) = .ok (boolAtom bb) ∧
        (bb = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
          gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False)) := by
  obtain ⟨w, run1, -, sem⟩ := fieldC_inter (FV := FVal (TDA Nd L N d') (gdw (TDA Nd L N d') Nd exp))
    (groupOps gcA 1) gcA.fn.ops (m := m) (by omega) (up fx) (up fy)
  have semW : ∀ v, (gptW (TDA Nd L N d') Nd exp v).1.1 = name →
      dn name (keptO name w) (gptW (TDA Nd L N d') Nd exp v).1.2 =
        (dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2 &&
          dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2) :=
    fun v hn => sem _ (by rw [← hn]; exact (gptW _ _ _ v).2.2)
  refine ⟨w, run1, fun kf v hvx hvy => ?_, fun kt => ?_⟩
  · obtain ⟨hn, dx⟩ := (single_gdw gcA v).mp hvx
    obtain ⟨-, dy⟩ := (single_gdw gcA v).mp hvy
    have hs := semW v hn
    rw [keptO_false kf, dn_none, dx, dy] at hs
    cases hs
  · obtain ⟨bb, rbb, sbb⟩ := fe (fpInter fx fy (by omega) run1 kt)
    refine ⟨bb, rbb m (by omega), sbb.trans ⟨fun h v hvx hvy => ?_, fun h v hv => ?_⟩⟩
    · obtain ⟨hn, dx⟩ := (single_gdw gcA v).mp hvx
      obtain ⟨-, dy⟩ := (single_gdw gcA v).mp hvy
      have hs := semW v hn
      rw [keptO_true kt, dx, dy] at hs
      exact h v ((single_gdw gcA v).mpr ⟨hn, hs⟩)
    · obtain ⟨hn, dw⟩ := (single_gdw gcA v).mp hv
      have hs := semW v hn
      rw [keptO_true kt, dw] at hs
      have dx : dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some x) (gptW (TDA Nd L N d') Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      have dy : dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some y) (gptW (TDA Nd L N d') Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      exact h v ((single_gdw gcA v).mpr ⟨hn, dx⟩) ((single_gdw gcA v).mpr ⟨hn, dy⟩)

/-- Disjointness of maps of such fields, when the fields are closed under intersections and their lazy disjointness
checks decide whether they share values. -/
theorem disjG
    (fpInter : ∀ {name x y w m}, FP name x → FP name y → 2 ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w)
    (ld : ∀ {name x y}, LazyKey (.atom name) → FP name x → FP name y → ∃ b : Bool, (∀ m, K₀ ≤ m →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False))
    {A B : List (Term × Term)} (sA : DescrT Nd L N d' A) (fA : ∀ name x, mapLookup A (.atom name) = some x → FP name x)
    (sB : DescrT Nd L N d' B) (fB : ∀ name x, mapLookup B (.atom name) = some x → FP name x)
    {m : Nat} (hm : K₀ + 10 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) (.map A) (.map B) (.map S) = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map A) v → gdw (TDA Nd L N d') Nd exp (.map B) v → False := by
  let Q : Term → Term → Term → Prop := fun k x y => ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(k, x)]) v →
    gdw (TDA Nd L N d') Nd exp (.map [(k, y)]) v → False
  have calls : ∀ {X Y : List (Term × Term)}, DescrT Nd L N d' X →
      (∀ name x, mapLookup X (.atom name) = some x → FP name x) →
      (∀ name x, mapLookup Y (.atom name) = some x → FP name x) → ∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y →
      DisjTot (K₀ + 2) (.map S) e.1 e.2 y ∧ (DisjOut (K₀ + 2) (.map S) e.1 e.2 y → Q e.1 e.2 y) ∧
        (Q e.1 e.2 y → ∀ d'', K₀ + 2 ≤ d'' → DisjAll d'' (.map S) e.1 e.2 y) := by
    intro X Y sX fX fY e me y hy
    obtain ⟨k, x⟩ := e
    have hx : mapLookup X k = some x := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, rfl⟩ := sX.keys k (by simp [hx])
    simp only at hy ⊢
    have fx := fX name x hx
    have fy := fY name y hy
    by_cases lz : LazyKey (.atom name)
    · obtain ⟨b, rb, sb⟩ := ld lz fx fy
      refine ⟨⟨fun _ => ⟨b, fun d'' hd => rb d'' (by omega)⟩, fun nl => absurd lz nl⟩, fun o => ?_,
        fun q d'' hd => ⟨fun _ => ?_, fun nl => absurd lz nl⟩⟩
      · obtain ⟨d'', hd, r⟩ := o.1 lz
        have r' : Except.ok (boolAtom b) = Except.ok (Term.atom "true") := (rb d'' (by omega)).symm.trans r
        have : b = Bool.true := by cases b <;> simp_all [boolAtom]
        exact sb.mp this
      · have := rb d'' (by omega)
        rw [sb.mpr q] at this
        exact this
    · refine ⟨⟨fun l => absurd l lz, fun _ d'' hd => ?_⟩, fun o => ?_,
        fun q d'' hd => ⟨fun l => absurd l lz, fun _ => ?_⟩⟩
      · obtain ⟨w, rw, -, kt⟩ := field_interG gcA up fe fpInter fx fy (m := d'') (by omega)
        exact ⟨w, rw, fun k => let ⟨bb, r, _⟩ := kt k; ⟨bb, r⟩⟩
      · obtain ⟨d'', hd, w, r, o'⟩ := o.2 lz
        obtain ⟨w', r', kf, kt⟩ := field_interG gcA up fe fpInter fx fy (m := d'') (by omega)
        rw [r] at r'; cases r'
        cases kw : kept (.atom name, w)
        · exact kf kw
        · obtain ⟨bb, rbb, sbb⟩ := kt kw
          rcases o' with o' | o'
          · rw [kw] at o'; cases o'
          · rw [rbb] at o'
            exact sbb.mp (by cases bb <;> simp_all [boolAtom])
      · obtain ⟨w, r, kf, kt⟩ := field_interG gcA up fe fpInter fx fy (m := d'') (by omega)
        refine ⟨w, r, ?_⟩
        cases kw : kept (.atom name, w)
        · exact Or.inl rfl
        · obtain ⟨bb, rbb, sbb⟩ := kt kw
          rw [sbb.mpr q] at rbb
          exact Or.inr rbb
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  have flip : ∀ (s : Bool), (!s) = Bool.false ↔ s = Bool.true := fun s => by cases s <;> simp
  by_cases gt : sa > sb
  · rw [disj_seen_walk_gt _ _ sA.static sB.static hsa hsb gt] at run
    have walk := not_bool_run run
    have ex' := walk_disj_exact (K₀ + 2) A (.map S) Q (mapEntries B) (descrC_keys sB)
      (fun e me y hy => (calls sB fB fA e me y hy).1) (fun e me y hy => (calls sB fB fA e me y hy).2.1)
      (fun e me y hy => (calls sB fB fA e me y hy).2.2) (m := m) (by have := descrC_six sB; omega) walk
    rw [← flip, ex']
    exact (entries_disj_iff gcA sB.keys).trans
      ⟨fun h v va vb => h v vb va, fun h v vb va => h v va vb⟩
  · rw [disj_seen_walk_le _ _ sA.static sB.static hsa hsb gt] at run
    have walk := not_bool_run run
    have ex' := walk_disj_exact (K₀ + 2) B (.map S) Q (mapEntries A) (descrC_keys sA)
      (fun e me y hy => (calls sA fA fB e me y hy).1) (fun e me y hy => (calls sA fA fB e me y hy).2.1)
      (fun e me y hy => (calls sA fA fB e me y hy).2.2) (m := m) (by have := descrC_six sA; omega) walk
    rw [← flip, ex']
    exact entries_disj_iff gcA sA.keys

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Exactness of the types with arrows of every depth, by induction on the depth. The walks of a type of depth `n`
put keys of the structural fields and BDDs of arrows of depth below `n` only, and look them up only while checking
types of the same depths; so their checks are exact under seen sets whose pure keys hold no values, and whose other
keys of the fields and arrows of depths below `n` are not there, unless pure. A field of a type of depth `n + 1` is
pure (and decided as a pure type), or of a least depth `j ≤ n`: its key is fresh, and putting it keeps the invariant
of depth `j` (exact equality keeps the depth and purity of fields), where the types of depth `j` are exact. -/

/-- Kind and disjointness keys of the fields over the types with arrows of depth `j`. -/
def KeyK (Nd L : List Term) (N j : Nat) (k : Term) : Prop :=
  (∃ (name : String) (x : Term), k = .cons (.atom name) x ∧ FieldT Nd L N j name x) ∨
    ∃ (name : String) (x y : Term), k = disjKey name x y ∧ FieldT Nd L N j name x ∧ FieldT Nd L N j name y

/-- Arity keys of the BDDs of arrows between types with arrows of depth `j`. -/
def KeyA (Nd L : List Term) (N j : Nat) (k : Term) : Prop :=
  ∃ (i : Nat) (b : Term), k = .cons (.integer i) b ∧ Bdd (FunArityN (TDA Nd L N j) (.integer i)) b

/-- Seen sets whose entries are exactly equal to kind and disjointness keys of depth `j` only when they are pure. -/
def FreshK (Nd L : List Term) (N D j : Nat) (S : List (Term × Term)) : Prop :=
  ∀ e ∈ S, ∀ k, KeyK Nd L N j k → ExEq k e.1 → GrpKey FunTop Nd (TDH Nd L N D) k

/-- Seen sets without entries exactly equal to arity keys of depth `j`. -/
def FreshA (Nd L : List Term) (N j : Nat) (S : List (Term × Term)) : Prop :=
  ∀ e ∈ S, ∀ k, KeyA Nd L N j k → ¬ExEq k e.1

/-- The invariant of the checks of the types with arrows of depth `n`. -/
def InvA (Nd L : List Term) (N D : Nat) (exp : Term → Term) (n : Nat) (S : List (Term × Term)) : Prop :=
  AllEmpty Nd (TDH Nd L N D) exp S ∧ ∀ j, j < n → FreshK Nd L N D j S ∧ FreshA Nd L N j S

/-- Exact checks of the types with arrows of depth `n` under a seen set. -/
def ExactA (Nd L : List Term) (N d' : Nat) (exp : Term → Term) (n K' : Nat) (S : List (Term × Term)) : Prop :=
  ElemSemS (TDA Nd L N n) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
    ElemDisjSem (TDA Nd L N n) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
    ∀ {a b : Term} {m : Nat} {s : Bool}, TDA Nd L N n a → TDA Nd L N n b → K' ≤ m →
      Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) →
      (s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp a w → gdw (TDA Nd L N d') Nd exp b w)

/-- The types with arrows of depth `n` are exact under the seen sets of their invariant. -/
def ClaimA (Nd L : List Term) (N d' : Nat) (exp : Term → Term) (n : Nat) : Prop :=
  ∃ K', ∀ S, InvA Nd L N d' exp n S → ExactA Nd L N d' exp n K' S

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} {d' : Nat}

theorem ExactA.mono {n K' K'' : Nat} {S : List (Term × Term)} (h : ExactA Nd L N d' exp n K' S) (le : K' ≤ K'') :
    ExactA Nd L N d' exp n K'' S :=
  ⟨h.1.mono le, h.2.1.mono le, fun ha hb hm run => h.2.2 ha hb (by omega) run⟩

theorem invA_mono {n j : Nat} {S : List (Term × Term)} (h : InvA Nd L N d' exp n S) (le : j ≤ n) :
    InvA Nd L N d' exp j S :=
  ⟨h.1, fun i hi => h.2 i (by omega)⟩

theorem invA_nil (n : Nat) : InvA Nd L N d' exp n [] :=
  ⟨allEmpty_nil, fun _ _ => ⟨fun e me => by simp at me, fun e me => by simp at me⟩⟩

theorem claims_uniform : ∀ (m : Nat), (∀ j, j ≤ m → ClaimA Nd L N d' exp j) →
    ∃ K', ∀ j, j ≤ m → ∀ S, InvA Nd L N d' exp j S → ExactA Nd L N d' exp j K' S
  | 0, h => let ⟨K', hK⟩ := h 0 (Nat.le_refl _); ⟨K', fun j hj S hS => by
      obtain rfl : j = 0 := by omega
      exact hK S hS⟩
  | m + 1, h =>
    let ⟨K₁, h₁⟩ := claims_uniform m fun j hj => h j (by omega)
    let ⟨K₂, h₂⟩ := h (m + 1) (Nat.le_refl _)
    ⟨K₁ + K₂, fun j hj S hS => by
      by_cases e : j = m + 1
      · subst e; exact (h₂ S hS).mono (by omega)
      · exact (h₁ j (by omega) S hS).mono (by omega)⟩

end

theorem GClass.monoK {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K K' : Nat}
    (gc : GClass Fn Nd Ty exp K) (le : K ≤ K') : GClass Fn Nd Ty exp K' :=
  { gc with
    hK := by have := gc.hK; omega
    inter := fun ha hb => let ⟨c, hc, run⟩ := gc.inter ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
    union := fun ha hb => let ⟨c, hc, run⟩ := gc.union ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
    diff := fun ha hb => let ⟨c, hc, run⟩ := gc.diff ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
    ops := gc.ops.mono le
    jops := gc.jops.mono le
    tail := fun he => let ⟨e', run, he'⟩ := gc.tail he; ⟨e', fun m hm => run m (by omega), he'⟩ }

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

theorem gclassA_uniform (m : Nat) : ∃ K', ∀ j, j ≤ m → GClass (FunA (TDA Nd L N j)) Nd (TDA Nd L N j) exp K' := by
  induction m with
  | zero =>
    obtain ⟨K', gc, -⟩ := gclassA g no 0
    refine ⟨K', fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact gc
  | succ m ih =>
    obtain ⟨K₁, h₁⟩ := ih
    obtain ⟨K₂, gc, -⟩ := gclassA g no (m + 1)
    refine ⟨K₁ + K₂, fun j hj => ?_⟩
    by_cases e : j = m + 1
    · subst e; exact gc.monoK (by omega)
    · exact (h₁ j (by omega)).monoK (by omega)

end

/-! Exactly equal fields and arrows keep their least depth, and their purity. -/

section
variable {Nd L : List Term} {N : Nat} (shape : ∀ n ∈ Nd, IsNode n)
include shape

/-- Pure fields of depth `j`. -/
abbrev FieldP (Nd L : List Term) (N j : Nat) (name : String) (x : Term) : Prop :=
  FieldC FunTop (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) name x

theorem fieldP_of {m D : Nat} {name : String} {x x' : Term} (fx : FieldT Nd L N m name x)
    (fx' : FieldP Nd L N D name x') (e : ExEq x x') : FieldP Nd L N m name x :=
  fieldC_exEq (fun _a _a' ha ha' ea => tdh_le (Nat.min_le_left _ _) (tda_tdh_exEq shape m ha ha'.1 ea)) fx fx' e
    fun _ hf' => funTop_exEq hf' e

theorem fieldT_low {m j : Nat} {name : String} {x y : Term} (fx : FieldT Nd L N m name x)
    (fy : FieldT Nd L N j name y) (e : ExEq x y) : FieldT Nd L N (min m j) name x :=
  fieldC_exEq (fun _a _a' ha ha' ea => tda_exEq shape m ha ha' ea) fx fy e
    fun hf hf' => funA_exEq (fun _a _a' ha ha' ea => tda_exEq shape m ha ha' ea) hf hf' e

theorem bddA_low {m j : Nat} {q b b' : Term} (hb : Bdd (FunArityN (TDA Nd L N m) q) b)
    (hb' : Bdd (FunArityN (TDA Nd L N j) q) b') (e : ExEq b b') : Bdd (FunArityN (TDA Nd L N (min m j)) q) b :=
  bdd_exEq hb hb' e fun _l _l' h h' el => funArityN_exEq (fun _a _a' ha ha' ea => tda_exEq shape m ha ha' ea) h h' el

end

theorem exEq_cons {h t h' t' : Term} (e : ExEq (.cons h t) (.cons h' t')) : ExEq h h' ∧ ExEq t t' := by
  obtain ⟨y, ys, ey, e₁, e₂⟩ := cons_exact e
  cases ey
  exact ⟨e₁, e₂⟩

theorem exEq_atom_int {s : String} {i : Int} (e : ExEq (.atom s) (.integer i)) : False := by
  have := (atom_exact e).mp rfl; cases this

theorem exEq_int_atom {s : String} {i : Int} (e : ExEq (.integer i) (.atom s)) : False := by
  have := (int_exact e).mp rfl; cases this

theorem exEq_atom_tuple {s : String} {xs : Array Term} (e : ExEq (.atom s) (.tuple xs)) : False := by
  have := (atom_exact e).mp rfl; cases this

theorem exEq_tuple_atom' {s : String} {xs : Array Term} (e : ExEq (.tuple xs) (.atom s)) : False :=
  exEq_tuple_atom e

theorem exEq_int_tuple {i : Int} {xs : Array Term} (e : ExEq (.integer i) (.tuple xs)) : False := by
  have := (int_exact e).mp rfl; cases this

theorem exEq_tuple_int {i : Int} {xs : Array Term} (e : ExEq (.tuple xs) (.integer i)) : False :=
  exEq_int_tuple e.symm

/-! Putting keys of fields and arrows of a least depth keeps the invariant of that depth. -/

section
variable {Nd L : List Term} {N D : Nat} {exp : Term → Term} (shape : ∀ n ∈ Nd, IsNode n)
include shape

theorem node_not_cons {k h t : Term} (mk : k ∈ Nd) (e : ExEq k (.cons h t)) : False := by
  obtain ⟨a, b, c, rfl⟩ := shape k mk
  obtain ⟨ys, ey, -⟩ := tuple_exact e
  cases ey

/-- A kind key of a field that is not pure is not exactly equal to a pure key. -/
theorem grpKey_kind {j : Nat} {name : String} {x : Term} (fx : FieldT Nd L N j name x)
    (np : ¬FieldP Nd L N j name x) {k : Term} (gk : GrpKey FunTop Nd (TDH Nd L N D) k)
    (e : ExEq k (.cons (.atom name) x)) : False := by
  rcases gk with mk | ⟨K₀, x', rfl, fx'⟩ | ⟨K₀, x', y', rfl, -, -⟩
  · exact node_not_cons shape mk e
  · obtain ⟨e₁, e₂⟩ := exEq_cons e
    obtain rfl : K₀ = name := by
      have h := (atom_compareExact_eq _ _).mp e₁; simp only [Term.atom.injEq] at h; exact h.symm
    exact np (fieldP_of shape fx fx' e₂.symm)
  · obtain ⟨e₁, -⟩ := exEq_cons e
    exact exEq_tuple_atom e₁

/-- A disjointness key of fields not both pure is not exactly equal to a pure key. -/
theorem grpKey_disj {j : Nat} {name : String} {x y : Term} (fx : FieldT Nd L N j name x)
    (fy : FieldT Nd L N j name y) (np : ¬(FieldP Nd L N j name x ∧ FieldP Nd L N j name y)) {k : Term}
    (gk : GrpKey FunTop Nd (TDH Nd L N D) k) (e : ExEq k (disjKey name x y)) : False := by
  rcases gk with mk | ⟨K₀, x', rfl, -⟩ | ⟨K₀, x', y', rfl, fx', fy'⟩
  · exact node_not_cons shape mk e
  · obtain ⟨e₁, -⟩ := exEq_cons e
    exact exEq_atom_tuple e₁
  · obtain ⟨e₁, e₂⟩ := exEq_cons e
    obtain ⟨-, e₁'⟩ := exEq_tuple2 e₁
    obtain rfl : K₀ = name := by
      have h := (atom_compareExact_eq _ _).mp e₁'; simp only [Term.atom.injEq] at h; exact h.symm
    obtain ⟨ex, ey⟩ := exEq_cons e₂
    exact np ⟨fieldP_of shape fx fx' ex.symm, fieldP_of shape fy fy' ey.symm⟩

theorem allEmpty_put_kindA {S : List (Term × Term)} (hS : AllEmpty Nd (TDH Nd L N D) exp S) {j : Nat} {name : String}
    {x : Term} (fx : FieldT Nd L N j name x) (np : ¬FieldP Nd L N j name x) :
    AllEmpty Nd (TDH Nd L N D) exp (S ++ [(.cons (.atom name) x, .atom "true")]) := by
  intro n e me k gk c w hw
  rcases mem_put_seen.mp me with rfl | me
  · exact (grpKey_kind shape fx np gk c).elim
  · exact hS n e me k gk c w hw

theorem allEmpty_put_disjA {S : List (Term × Term)} (hS : AllEmpty Nd (TDH Nd L N D) exp S) {j : Nat} {name : String}
    {x y : Term} (fx : FieldT Nd L N j name x) (fy : FieldT Nd L N j name y)
    (np : ¬(FieldP Nd L N j name x ∧ FieldP Nd L N j name y)) :
    AllEmpty Nd (TDH Nd L N D) exp (S ++ [(disjKey name x y, .atom "true")]) := by
  intro n e me k gk c w hw
  rcases mem_put_seen.mp me with rfl | me
  · exact (grpKey_disj shape fx fy np gk c).elim
  · exact hS n e me k gk c w hw

theorem freshK_put_kind {S : List (Term × Term)} {i j : Nat} (hS : FreshK Nd L N D i S) (le : i ≤ j) {name : String}
    {x : Term} (fx : FieldT Nd L N j name x) (nl : ¬FieldT Nd L N i name x) :
    FreshK Nd L N D i (S ++ [(.cons (.atom name) x, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · exfalso
    rcases hk with ⟨name', y, rfl, fy⟩ | ⟨name', y, z, rfl, -, -⟩
    · obtain ⟨e₁, e₂⟩ := exEq_cons c
      obtain rfl : name' = name := by
        have h := (atom_compareExact_eq _ _).mp e₁; simp only [Term.atom.injEq] at h; exact h.symm
      have := fieldT_low shape fx fy e₂.symm
      rw [Nat.min_eq_right le] at this
      exact nl this
    · obtain ⟨e₁, -⟩ := exEq_cons c
      exact exEq_tuple_atom e₁
  · exact hS e me k hk c

omit shape in
theorem freshA_put_kind {S : List (Term × Term)} {i : Nat} (hS : FreshA Nd L N i S) {name : String} {x : Term} :
    FreshA Nd L N i (S ++ [(.cons (.atom name) x, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · obtain ⟨i', b, rfl, -⟩ := hk
    exact exEq_int_atom (exEq_cons c).1
  · exact hS e me k hk c

theorem freshK_put_disj {S : List (Term × Term)} {i j : Nat} (hS : FreshK Nd L N D i S) (le : i ≤ j) {name : String}
    {x y : Term} (fx : FieldT Nd L N j name x) (fy : FieldT Nd L N j name y)
    (nl : ¬(FieldT Nd L N i name x ∧ FieldT Nd L N i name y)) :
    FreshK Nd L N D i (S ++ [(disjKey name x y, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · exfalso
    rcases hk with ⟨name', y', rfl, -⟩ | ⟨name', x', y', rfl, fx', fy'⟩
    · exact exEq_atom_tuple (exEq_cons c).1
    · obtain ⟨e₁, e₂⟩ := exEq_cons c
      obtain ⟨-, e₁'⟩ := exEq_tuple2 e₁
      obtain rfl : name' = name := by
        have h := (atom_compareExact_eq _ _).mp e₁'; simp only [Term.atom.injEq] at h; exact h.symm
      obtain ⟨ex, ey⟩ := exEq_cons e₂
      have hx := fieldT_low shape fx fx' ex.symm
      have hy := fieldT_low shape fy fy' ey.symm
      rw [Nat.min_eq_right le] at hx hy
      exact nl ⟨hx, hy⟩
  · exact hS e me k hk c

omit shape in
theorem freshA_put_disj {S : List (Term × Term)} {i : Nat} (hS : FreshA Nd L N i S) {name : String} {x y : Term} :
    FreshA Nd L N i (S ++ [(disjKey name x y, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · obtain ⟨i', b, rfl, -⟩ := hk
    exact exEq_int_tuple (exEq_cons c).1
  · exact hS e me k hk c

omit shape in
theorem freshK_put_arity {S : List (Term × Term)} {i : Nat} (hS : FreshK Nd L N D i S) (n : Int) (b : Term) :
    FreshK Nd L N D i (S ++ [(.cons (.integer n) b, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · exfalso
    rcases hk with ⟨name', y', rfl, -⟩ | ⟨name', x', y', rfl, -, -⟩
    · exact exEq_atom_int (exEq_cons c).1
    · exact exEq_tuple_int (exEq_cons c).1
  · exact hS e me k hk c

theorem freshA_put_arity {S : List (Term × Term)} {i j : Nat} (hS : FreshA Nd L N i S) (le : i ≤ j) {n : Nat}
    {b : Term} (hb : Bdd (FunArityN (TDA Nd L N j) (.integer n)) b)
    (nl : ¬Bdd (FunArityN (TDA Nd L N i) (.integer n)) b) :
    FreshA Nd L N i (S ++ [(.cons (.integer n) b, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · obtain ⟨i', b', rfl, hb'⟩ := hk
    obtain ⟨e₁, e₂⟩ := exEq_cons c
    obtain ⟨n', hn'⟩ : ∃ n' : Nat, (i' : Int) = n' := ⟨i', rfl⟩
    have := (integer_compareExact_eq _ _).mp e₁
    simp only [Term.integer.injEq] at this
    have ii : i' = n := by omega
    subst ii
    have := bddA_low shape hb hb' e₂.symm
    rw [Nat.min_eq_right le] at this
    exact nl this
  · exact hS e me k hk c

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N : Nat}

theorem fieldP_up {j d : Nat} (le : j ≤ d) {name : String} {x : Term} (fx : FieldP Nd L N j name x) :
    FieldT Nd L N d name x := by
  have toA : ∀ {y}, TDH Nd L N j y → TDA Nd L N d y := fun h => tda_mono le (tdh_tda h)
  exact (((single_descrC fx).mono_el (E' := TDA Nd L N d) fun _ h => toA h).mono_fun
    fun f => funTop_funA f).fields name x (lookup_single_self name x)

theorem fieldT_up {j d : Nat} (le : j ≤ d) {name : String} {x : Term} (fx : FieldT Nd L N j name x) :
    FieldT Nd L N d name x := by
  have toA : ∀ {y}, TDA Nd L N j y → TDA Nd L N d y := fun h => tda_mono le h
  exact (((single_descrC fx).mono_el (E' := TDA Nd L N d) fun _ h => toA h).mono_fun
    fun f => FunA.mono (fun _ h => toA h) f).fields name x (lookup_single_self name x)

theorem fieldP_mono {j d : Nat} (le : j ≤ d) {name : String} {x : Term} (fx : FieldP Nd L N j name x) :
    FieldP Nd L N d name x :=
  ((single_descrC fx).mono_el (E' := TDH Nd L N d) fun _ h => tdh_le le h).fields name x (lookup_single_self name x)

theorem single_tdhP {j : Nat} {name : String} {x : Term} (fx : FieldP Nd L N j name x) (hx : HashD N (· ∈ L) x) :
    TDH Nd L N (j + 1) (.map [(.atom name, x)]) :=
  ⟨Or.inr ⟨_, rfl, (single_descrC fx).mono_el (E' := TD FunTop Nd L N j) fun _ h => h.1⟩, single_hashD hx⟩

theorem single_tdaT {j : Nat} {name : String} {x : Term} (fx : FieldT Nd L N j name x) (hx : HashD N (· ∈ L) x) :
    TDA Nd L N (j + 1) (.map [(.atom name, x)]) :=
  Or.inr ⟨⟨_, rfl, single_descrC fx⟩, single_hashD hx⟩

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- Pure fields decide their emptiness, as maps with that field only, under seen sets whose pure keys hold no
values. -/
theorem pure_field_exact {Dd d' : Nat} (le : Dd ≤ d') : ∃ K', ∀ {S : List (Term × Term)},
    AllEmpty Nd (TDH Nd L N Dd) exp S → ∀ {j : Nat} {name : String} {x : Term}, j + 1 ≤ Dd → FieldP Nd L N j name x →
    HashD N (· ∈ L) x →
    ∃ b : Bool, (∀ m, K' ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KE, ex⟩ := pure_exact g no le
  have hKA := gcA.hK
  refine ⟨KA + KE + 4, fun {S} hS {j name x} hj fx hx => ?_⟩
  have hs : TDH Nd L N Dd (.map [(.atom name, x)]) := tdh_le hj (single_tdhP fx hx)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) (Or.inr rfl))⟩
  · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) (Or.inl rfl))⟩
  · have fx' := fieldC_fun fx
    have e : ∀ m, Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom "fun") x (.map S) =
        .ok (boolAtom Bool.false) := fun m => by
      rw [show x = funTopT from fx']
      simp [Elixir.Module.Types.Descr.«empty_key?/3», funTopT, Elixir.Module.Types.Descr.«fun_empty?/2», boolAtom]
    exact ⟨Bool.false, fun m _ => e m,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_kind_run (by simp) (e KE))⟩
  all_goals
    obtain ⟨bk, rk⟩ := field_kind_run gcA (fieldP_up (by omega : j ≤ d') fx) (by simp) S
    exact ⟨bk, fun m hm => rk m (by omega),
      (ex hS).1.empty hs rfl (by omega) (single_kind_run (by simp) (rk (KA + KE + 4) (by omega)))⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem least_nat {P : Nat → Prop} : ∀ {n : Nat}, P n → ∃ j, P j ∧ j ≤ n ∧ ∀ i, i < j → ¬P i
  | 0, h => ⟨0, h, Nat.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    classical
    by_cases h' : ∃ i, i ≤ n ∧ P i
    · obtain ⟨i, hi, pi⟩ := h'
      obtain ⟨j, pj, le, min⟩ := least_nat pi
      exact ⟨j, pj, by omega, min⟩
    · exact ⟨n + 1, h, Nat.le_refl _, fun i hi pi => h' ⟨i, by omega, pi⟩⟩

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp) {d' : Nat}
include g no

/-- The structural fields of the types with arrows of depth `m + 1` decide their emptiness, as maps with that field
only, under the seen sets of the invariant of depth `m` without impure kind keys of depth `m`. -/
theorem field_exactT {m : Nat} (hm : m + 1 ≤ d') (IH : ∀ j, j ≤ m → ClaimA Nd L N d' exp j) : ∃ K₁,
    ∀ {T : List (Term × Term)}, InvA Nd L N d' exp m T → FreshK Nd L N d' m T →
    ∀ {name : String} {x : Term}, FieldT Nd L N m name x → (name = "tuple" ∨ name = "map" ∨ name = "list") →
    HashD N (· ∈ L) x →
    ∃ b : Bool, (∀ M, K₁ ≤ M →
        Elixir.Module.Types.Descr.«empty_key?/3» (D M) (.atom name) x (.map T) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) := by
  classical
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KP, pf⟩ := pure_field_exact g no (Nat.le_refl d')
  obtain ⟨Kc, hc⟩ := claims_uniform m IH
  obtain ⟨Kg, gu⟩ := gclassA_uniform g no m
  have hKA := gcA.hK
  have shape := gcA.shape
  refine ⟨KP + KA + Kc + Kg + 8, fun {T} hT hFm {name x} fx lz hx => ?_⟩
  by_cases pure : FieldP Nd L N m name x
  · obtain ⟨b, rb, sb⟩ := pf hT.1 hm pure hx
    exact ⟨b, fun M hM => rb M (by omega), sb⟩
  obtain ⟨j0, hj0, le0, min0⟩ := least_nat (P := fun j => FieldT Nd L N j name x) fx
  have np0 : ¬FieldP Nd L N (j0) name x := fun h => pure (fieldP_mono le0 h)
  have fresh : seenK T (.cons (.atom name) x) = Bool.false := by
    cases h : seenK T (.cons (.atom name) x)
    · rfl
    · exfalso
      obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
      have kk : KeyK Nd L N (j0) (.cons (.atom name) x) := Or.inl ⟨name, x, rfl, hj0⟩
      have fr : FreshK Nd L N d' (j0) T := by
        rcases Nat.lt_or_ge (j0) m with lt | ge
        · exact (hT.2 _ lt).1
        · rw [show j0 = m by omega]; exact hFm
      exact grpKey_kind shape hj0 np0 (fr e me _ kk (of_decide_eq_true c)) (compareExact_self _)
  have hT' : InvA Nd L N d' exp (j0) (T ++ [(.cons (.atom name) x, .atom "true")]) :=
    ⟨allEmpty_put_kindA shape hT.1 hj0 np0, fun i hi =>
      ⟨freshK_put_kind shape (hT.2 i (by omega)).1 (Nat.le_of_lt hi) hj0 (min0 i hi),
        freshA_put_kind (hT.2 i (by omega)).2⟩⟩
  obtain ⟨sem, jsem, -⟩ := hc _ le0 _ hT'
  have gcj := gu _ le0
  have sub : ∀ {a}, TDA Nd L N (j0) a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  obtain ⟨b, rb, sb⟩ := kind_exactC gcA sub (K' := KA + Kc + Kg + 3) (by omega) (gcj.ops.mono (by omega))
    ((⟨gcj.diff⟩ : ElemDiff (TDA Nd L N (j0)) Kg).mono (by omega)) (gcj.jops.mono (by omega))
    (fun he => let ⟨e', run, he'⟩ := gcj.tail he; ⟨e', fun M hM => run M (by omega), he'⟩) hj0 lz fresh
    (sem.mono (by omega)) (jsem.mono (by omega))
  exact ⟨b, fun M hM => rb M (by omega), sb⟩

omit g no in
theorem lazy_names {name : String} (lz : LazyKey (.atom name)) : name = "tuple" ∨ name = "map" ∨ name = "list" := by
  rcases lazyKey_iff.mp lz with rfl | rfl | rfl <;> simp

/-- The lazy disjointness checks of the structural fields of the types with arrows of depth `m + 1` decide whether
they share values, under the seen sets of the invariant of depth `m` without impure kind keys of depth `m`. -/
theorem lazy_exactT {m : Nat} (hm : m + 1 ≤ d') (IH : ∀ j, j ≤ m → ClaimA Nd L N d' exp j) : ∃ K₂,
    ∀ {T : List (Term × Term)}, InvA Nd L N d' exp m T → FreshK Nd L N d' m T →
    ∀ {name : String} {x y : Term}, LazyKey (.atom name) → FieldT Nd L N m name x → FieldT Nd L N m name y →
    HashD N (· ∈ L) x → HashD N (· ∈ L) y →
    ∃ b : Bool, (∀ M, K₂ ≤ M →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D M) (.atom name) x y (.map T) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) := by
  classical
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K1, fe⟩ := field_exactT g no hm IH
  obtain ⟨Kc, hc⟩ := claims_uniform m IH
  obtain ⟨Kg, gu⟩ := gclassA_uniform g no m
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no m
  have gc0 := gclassH g no gcd0
  obtain ⟨KD, gcdD, -⟩ := gclass_depth g no d'
  have gcD := gclassH g no gcdD
  obtain ⟨KE, ex⟩ := pure_exact g no (Nat.le_refl d')
  have hKA := gcA.hK
  have shape := gcA.shape
  refine ⟨K0 + 5 + K1 + KA + Kc + Kg + 8, fun {T} hT hFm {name x y} lz fx fy hx hy => ?_⟩
  by_cases pure : FieldP Nd L N m name x ∧ FieldP Nd L N m name y
  · obtain ⟨px, py⟩ := pure
    obtain ⟨b, rb⟩ := lazy_disj_total gc0 gc0.ops ⟨gc0.diff⟩ gc0.jops px py lz T
    refine ⟨b, fun M hM => rb M (by omega), ?_⟩
    have hX : TDH Nd L N d' (.map [(.atom name, x)]) := tdh_le hm (single_tdhP px hx)
    have hY : TDH Nd L N d' (.map [(.atom name, y)]) := tdh_le hm (single_tdhP py hy)
    obtain ⟨s₁, rs⟩ := gcD.jops.disj hX hY T
    let mm := K0 + 5 + KD + 3 + KE + 6
    have ss := (ex hT.1).2.1.disj hX hY rfl (by omega) (rs mm (by omega))
    rw [← ss]
    have sX := single_descrC px
    have sY := single_descrC py
    have walk := rs mm (by omega)
    dsimp only at walk
    rw [disj_seen_walk_le _ _ sX.static sY.static (map_size_single _ _) (map_size_single _ _) (by omega)] at walk
    have walk' := not_bool_run walk
    have ex' := walk_disj_exact (K0 + 5) [(.atom name, y)] (.map T)
      (fun k x' y' => ∀ d'', K0 + 5 ≤ d'' →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D d'') k x' y' (.map T) = .ok (.atom "true"))
      (mapEntries [(.atom name, x)]) (descrC_keys sX)
      (fun e me y' hy' => by
        have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
        subst he
        simp only at hy' ⊢
        rw [lookup_single_self] at hy'
        cases hy'
        exact ⟨fun _ => ⟨b, rb⟩, fun nl => absurd lz nl⟩)
      (fun e me y' hy' o => by
        have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
        subst he
        simp only at hy' o ⊢
        rw [lookup_single_self] at hy'
        cases hy'
        obtain ⟨d'', hd'', r⟩ := o.1 lz
        have r' : Except.ok (boolAtom b) = Except.ok (Term.atom "true") := (rb d'' hd'').symm.trans r
        have : b = Bool.true := by cases b <;> simp_all [boolAtom]
        subst this
        exact fun d₂ hd₂ => rb d₂ hd₂)
      (fun e me y' hy' q d'' hd'' => ⟨fun _ => q d'' hd'', fun nl => by
        have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
        subst he
        exact absurd lz nl⟩)
      (m := mm) (by have := descrC_six sX; omega) walk'
    obtain ⟨e, me, qe, exv⟩ := lookup_entry (lookup_single_self name x)
    have e1 : e.1 = .atom name := by simpa using Lynx.Term.compareExact_eq_symm qe
    constructor
    · intro hb
      subst hb
      have := ex'.mpr (fun e' me' y' hy' => by
        have he := List.mem_singleton.mp (mem_of_mem_mapEntries me')
        subst he
        simp only at hy' ⊢
        rw [lookup_single_self] at hy'
        cases hy'
        exact fun d₂ hd₂ => rb d₂ hd₂)
      cases s₁ <;> simp_all
    · intro hs
      subst hs
      have q := ex'.mp rfl e me y (by rw [e1, lookup_single_self])
      rw [e1, exv] at q
      have := (rb mm (by omega)).symm.trans (q mm (by omega))
      cases b <;> simp_all [boolAtom]
  obtain ⟨j0, hj0, le0, min0⟩ := least_nat (P := fun j => FieldT Nd L N j name x ∧ FieldT Nd L N j name y)
    (n := m) ⟨fx, fy⟩
  have np0 : ¬(FieldP Nd L N (j0) name x ∧ FieldP Nd L N (j0) name y) :=
    fun h => pure ⟨fieldP_mono le0 h.1, fieldP_mono le0 h.2⟩
  have hT' : InvA Nd L N d' exp (j0) (T ++ [(disjKey name x y, .atom "true")]) :=
    ⟨allEmpty_put_disjA shape hT.1 hj0.1 hj0.2 np0, fun i hi =>
      ⟨freshK_put_disj shape (hT.2 i (by omega)).1 (Nat.le_of_lt hi) hj0.1 hj0.2 (min0 i hi),
        freshA_put_disj (hT.2 i (by omega)).2⟩⟩
  have gcj := gu _ le0
  have sub : ∀ {a}, TDA Nd L N (j0) a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  obtain ⟨b, rb, sb⟩ := lazy_disj_exactC gcA sub (K' := KA + Kc + Kg + 3) (by omega) (gcj.ops.mono (by omega))
    ((⟨gcj.diff⟩ : ElemDiff (TDA Nd L N (j0)) Kg).mono (by omega)) (gcj.jops.mono (by omega))
    (fun he => let ⟨e', run, he'⟩ := gcj.tail he; ⟨e', fun M hM => run M (by omega), he'⟩) hj0.1 hj0.2
    (lazy_names lz) (K₀ := K1) (fun _ => fe hT hFm fx (lazy_names lz) hx)
    (fun _ => by
      cases h : seenK T (disjKey name x y)
      · rfl
      · exfalso
        obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
        have kk : KeyK Nd L N (j0) (disjKey name x y) := Or.inr ⟨name, x, y, rfl, hj0.1, hj0.2⟩
        have fr : FreshK Nd L N d' (j0) T := by
          rcases Nat.lt_or_ge (j0) m with lt | ge
          · exact (hT.2 _ lt).1
          · rw [show j0 = m by omega]; exact hFm
        exact grpKey_disj shape hj0.1 hj0.2 np0 (fr e me _ kk (of_decide_eq_true c)) (compareExact_self _))
    (fun _ => ((hc _ le0 _ hT').1).mono (by omega)) (fun _ => ((hc _ le0 _ hT').2.1).mono (by omega))
  exact ⟨b, fun M hM => rb M (by omega), sb⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem uniformK {P : Nat → Nat → Prop} (mono : ∀ j K K', P j K → K ≤ K' → P j K') (m : Nat)
    (h : ∀ j, j ≤ m → ∃ K, P j K) : ∃ K, ∀ j, j ≤ m → P j K := by
  induction m with
  | zero =>
    obtain ⟨K, hK⟩ := h 0 (Nat.le_refl _)
    refine ⟨K, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hK
  | succ m ih =>
    obtain ⟨K₁, h₁⟩ := ih fun j hj => h j (by omega)
    obtain ⟨K₂, h₂⟩ := h (m + 1) (Nat.le_refl _)
    refine ⟨K₁ + K₂, fun j hj => ?_⟩
    by_cases e : j = m + 1
    · subst e; exact mono _ _ _ h₂ (by omega)
    · exact mono _ _ _ (h₁ j (by omega)) (by omega)

theorem bdd_and {ok₁ : Term → Prop} {b : Term} (w₁ : Bdd ok₁ b) :
    ∀ {ok₂ : Term → Prop}, Bdd ok₂ b → Bdd (fun t => ok₁ t ∧ ok₂ t) b := by
  refine Bdd.induction (P := fun ok₁ b => ∀ {ok₂ : Term → Prop}, Bdd ok₂ b → Bdd (fun t => ok₁ t ∧ ok₂ t) b)
    ?_ ?_ ?_ ?_ ok₁ b w₁
  · intros; exact Bdd.top
  · intros; exact Bdd.bot
  · intro ok k x y h ok₂ w₂; exact Bdd.leaf_iff.mpr ⟨h, Bdd.leaf_iff.mp w₂⟩
  · intro ok h lit c u d isLeaf okLit _ _ _ ihc ihu ihd ok₂ w₂
    obtain ⟨-, ol₂, wc₂, wu₂, wd₂⟩ := Bdd.node_iff.mp w₂
    refine Bdd.node_iff.mpr ⟨isLeaf, ⟨okLit, ol₂⟩, ?_, ?_, ?_⟩
    · exact (ihc wc₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩
    · exact (ihu wu₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩
    · exact (ihd wd₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩

section
variable {Nd L : List Term} {N : Nat}

theorem e0_tda {a : Term} (h : E0 Nd L N a) : TDA Nd L N 0 a := ⟨e0_eld h, h.1⟩

/-- Maps with arrows of depth `j + 1` have the fields of depth `j`. -/
theorem tda_succ_fields (shape : ∀ n ∈ Nd, IsNode n) {j : Nat} {A : List (Term × Term)}
    (h : TDA Nd L N (j + 1) (.map A)) : DescrT Nd L N j A := by
  rcases tda_cases h with ⟨⟨-, h | h | ⟨M, e, sM⟩⟩, -⟩ | ⟨c, hc, ⟨M, e, sM⟩, -⟩
  · cases h
  · obtain ⟨k, x, S, e⟩ := shape _ h; cases e
  · cases e
    exact (sM.mono_el fun a ha => tda_mono (Nat.zero_le _) (e0_tda ha)).mono_fun fun f => funTop_funA f
  · cases e
    exact (sM.mono_el fun a ha => tda_mono (by omega) ha).mono_fun
      fun f => FunA.mono (fun _ h => tda_mono (by omega) h) f

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp) {d' : Nat}
include g no

/-- Types with arrows unfold to maps of the same depth. -/
theorem unfA {j : Nat} : ∀ {a : Term} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N j (.map A) := by
  induction j with
  | zero =>
    intro a A ha uA
    obtain ⟨K0, gcd0, -⟩ := gclass_depth g no 0
    exact unf_ty (gclassH g no gcd0) (univH g no gcd0) ha uA
  | succ j ih =>
    intro a A ha uA
    rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
    · exact Or.inl (ih ha uA)
    · rcases uA 3 (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x', y, z, e⟩, -⟩
      · cases e
      · cases e; exact Or.inr ⟨⟨_, rfl, sM⟩, hM⟩
      · cases e

omit no in
/-- Fields of depth `j` are closed under differences. -/
theorem fieldT_diff {j Kj : Nat} (gcj : GClass (FunA (TDA Nd L N j)) Nd (TDA Nd L N j) exp Kj) {name : String}
    {x y w : Term} {m : Nat} (fx : FieldT Nd L N j name x) (fy : FieldT Nd L N j name y) (hx : HashD N (· ∈ L) x)
    (hy : HashD N (· ∈ L) y) (hm : 3 ≤ m)
    (run : Elixir.Module.Types.Descr.«bare_difference/3» (D m) (.atom name) x y = .ok w)
    (kt : kept (.atom name, w) = Bool.true) : FieldT Nd L N j name w ∧ HashD N (· ∈ L) w := by
  obtain ⟨w', run', k', -⟩ := fieldC_diff (FV := fun _ _ => True)
    (shapeOps gcj.ops.term (fun h => (tyBase gcj).shape h) 1) (funOps 0) (m := m) (by omega) fx fy
  rw [run] at run'; cases run'
  exact ⟨(k' kt).1, (kind3_hashD g.hN (fun v h => g.leaf v h) m).2.2 _ _ _ _ run (.atom _) hx hy⟩

omit no in
/-- Fields of depth `j` are closed under intersections. -/
theorem fieldT_inter {j Kj : Nat} (gcj : GClass (FunA (TDA Nd L N j)) Nd (TDA Nd L N j) exp Kj) {name : String}
    {x y w : Term} {m : Nat} (fx : FieldT Nd L N j name x) (fy : FieldT Nd L N j name y) (hx : HashD N (· ∈ L) x)
    (hy : HashD N (· ∈ L) y) (hm : 2 ≤ m)
    (run : Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w)
    (kt : kept (.atom name, w) = Bool.true) : FieldT Nd L N j name w ∧ HashD N (· ∈ L) w := by
  obtain ⟨w', run', k', -⟩ := fieldC_inter (FV := fun _ _ => True)
    (shapeOps gcj.ops.term (fun h => (tyBase gcj).shape h) 1) (funOps 0) (m := m) (by omega) fx fy
  rw [run] at run'; cases run'
  exact ⟨(k' kt).1, (kind3_hashD g.hN (fun v h => g.leaf v h) m).2.1 _ _ _ _ run (.atom _) hx hy⟩

/-- The domains of arrows between types with arrows of depth `j` are domains of the function checks under the seen
sets of the invariant of depth `j` without impure kind keys of depth `j`. -/
theorem domA {j : Nat} (hj : j + 1 ≤ d') (IH : ∀ i, i ≤ j → ClaimA Nd L N d' exp i) : ∃ K₃,
    ∀ {T : List (Term × Term)}, InvA Nd L N d' exp j T → FreshK Nd L N d' j T →
    FunDom (fun t => TDA Nd L N (j + 1) t ∧ TupOnly t) (TDA Nd L N j) (gdw (TDA Nd L N d') Nd exp)
      (fun t x => gdw (TDA Nd L N d') Nd exp t (gwTup x)) K₃ (.map T) (DomH N L) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K1, fe⟩ := field_exactT g no hj IH
  obtain ⟨Kj, gcj, -⟩ := gclassA g no j
  obtain ⟨KB, gcB, -⟩ := gclassA g no (j + 1)
  have hKA := gcA.hK
  have hKB := gcB.hK
  have shape := gcA.shape
  have toA : ∀ {a}, TDA Nd L N (j + 1) a → TDA Nd L N d' a := fun h => tda_mono hj h
  have toA0 : ∀ {a}, TDA Nd L N j a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  let FP : String → Term → Prop := fun name x => name = "tuple" ∧ FieldT Nd L N j name x ∧ HashD N (· ∈ L) x
  have upFP : ∀ {name x}, FP name x → FieldT Nd L N d' name x := fun h => fieldT_up (by omega) h.2.1
  have fpDiff : ∀ {name x y w m}, FP name x → FP name y → 3 ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w := fun hx hy hm run kt =>
    ⟨hx.1, fieldT_diff g gcj hx.2.1 hy.2.1 hx.2.2 hy.2.2 hm run kt⟩
  have domF : ∀ {a}, TDA Nd L N (j + 1) a ∧ TupOnly a → ∃ A, a = .map A ∧ DescrT Nd L N d' A ∧
      ∀ name x, mapLookup A (.atom name) = some x → FP name x := by
    rintro a ⟨ha, A, rfl, tA⟩
    have sA := tda_succ_fields shape ha
    have hA := tda_hashD ha
    refine ⟨A, rfl, (sA.mono_el fun _ h => toA0 h).mono_fun fun f => FunA.mono (fun _ h => toA0 h) f,
      fun name x hx => ⟨?_, sA.fields name x hx, hashD_mapLookup (hashD_map.mp hA) hx⟩⟩
    have := tA (.atom name) (by rw [hx]; rfl)
    simpa using this
  have feT : ∀ {T}, InvA Nd L N d' exp j T → FreshK Nd L N d' j T → ∀ {name x}, FP name x →
      ∃ b : Bool, (∀ m, K1 ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map T) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) :=
    fun {_} hT hF {_ _} h => fe hT hF h.2.1 (Or.inl h.1) h.2.2
  have emptyAt : ∀ {T}, InvA Nd L N d' exp j T → FreshK Nd L N d' j T → ∀ {a}, TDA Nd L N (j + 1) a ∧ TupOnly a →
      ∀ m, K1 ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map T) =
        .ok (boolAtom (bp (∀ x, ¬gdw (TDA Nd L N d') Nd exp a (gwTup x)))) := by
    intro T hT hF a ha m hm
    obtain ⟨A, rfl, sA, fA⟩ := domF ha
    obtain ⟨b, r, s⟩ := emptyG gcA (feT hT hF) sA fA hm
    rw [r, bool_bp (s.trans (tupOnly_empty gcA ha.2))]
  refine ⟨K1 + KA + KB + Kj + 8, fun {T} hT hF => ?_⟩
  refine {
    dom := fun l hA hl => ?_
    none := ⟨⟨gcB.ops.none, [], rfl, fun q h => by simp [mapLookup] at h⟩, fun x => gdw_none gcA _⟩
    isMap := fun ⟨_, X, e, _⟩ => ⟨X, e⟩
    union := fun {a b} ha hb => ?_
    inter := fun {a b} ha hb => ?_
    diff := fun {a b} ha hb => ?_
    empty := fun ha m hm => emptyAt (invA_nil j) (fun e me => by simp at me) ha m (by omega)
    emptySeen := fun ha m hm => emptyAt hT hF ha m (by omega)
    ssub := fun {a b} ha hb m hm => ?_ }
  · have stat : ∀ e ∈ l, Static e := fun e me => by
      rcases gcj.cases (hl e me) with h | h | ⟨M, h, sM⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (gcj.shape e h))
      · exact Or.inr (Or.inl ⟨M, h, sM.static⟩)
    obtain ⟨k, run, key⟩ := args_domain_key l stat
    have lit : ∀ {E : Term → Prop}, (∀ e ∈ l, E e) → TLit E (.tuple #[.integer k, .atom "closed", Term.list l]) :=
      fun hE => ⟨⟨⟨k, "closed", l, rfl, Or.inr rfl, hE⟩, fun ⟨_, e⟩ => by simp at e⟩, key⟩
    refine ⟨_, ⟨Or.inr ⟨⟨_, rfl, ⟨fun q h => ?_, fun name w h => ?_⟩⟩, hA _ run⟩, _, rfl, fun q h => ?_⟩, run,
      fun x => dom_gdw gcA (fun a ma => toA0 (hl a ma)) (lit fun a ma => toA0 (hl a ma)) x⟩
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e; exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
      · simp at h
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e
        simp only [atom_compareExact_eq, Term.atom.injEq] at e
        subst e
        simp at h; subst h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Bdd.leaf_iff.mpr (lit fun e me => hl e me))⟩))))
      · simp at h
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e; exact (compareExact_eq_atom _ _).mp e
      · simp at h
  · obtain ⟨c, hc, run⟩ := gcB.union ha.1 hb.1
    obtain ⟨c', -, run', semU⟩ := eld_union gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + KB + 3) (by omega)).symm.trans (run (KA + KB + 3) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_union A B (descr_nestFields (tda_succ_fields shape ha.1))
      (descr_nestFields (tda_succ_fields shape hb.1))
    have := (run (KB + 2) (by omega)).symm.trans (runU (KB + 2) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => (keys q h).elim (tA q) (tB q)⟩, fun m hm => run m (by omega),
      fun x => semU _⟩
  · obtain ⟨c, hc, run⟩ := gcB.inter ha.1 hb.1
    obtain ⟨c', -, run', semI⟩ := eld_inter gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + KB + 3) (by omega)).symm.trans (run (KA + KB + 3) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_inter A B (descr_nestFields (tda_succ_fields shape ha.1))
      (descr_nestFields (tda_succ_fields shape hb.1))
    have := (run (KB + 2) (by omega)).symm.trans (runU (KB + 2) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega), fun x => semI _⟩
  · obtain ⟨c, hc, run⟩ := gcB.diff ha.1 hb.1
    obtain ⟨c', -, run', semD⟩ := eld_diff gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + KB + 3) (by omega)).symm.trans (run (KA + KB + 3) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_diff_fold gcj.ops.term (.map A) A B
      (descr_nestFields (tda_succ_fields shape ha.1)) (descr_nestFields (tda_succ_fields shape hb.1)) (Or.inl rfl)
    have := (run (KB + 3) (by omega)).symm.trans (runU (KB + 3) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega), fun x => semD _⟩
  · show Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map T) = Except.ok (boolAtom (bp (∀ x,
      gdw (TDA Nd L N d') Nd exp a (gwTup x) → gdw (TDA Nd L N d') Nd exp b (gwTup x))))
    obtain ⟨s, rs⟩ := gcB.ops.sub ha.1 hb.1 T
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    by_cases same : compareExact (fuel b a) b a = .eq
    · have h : bp (∀ x, gdw (TDA Nd L N d') Nd exp a (gwTup x) → gdw (TDA Nd L N d') Nd exp b (gwTup x)) =
          Bool.true :=
        bp_true.mpr fun x hx => gdw_resp gcA (toA hb.1) (toA ha.1) (compare_eq_of_compareExact_eq _ _ same) _ hx
      rw [h]; simp [Erlang.erlang.«=:=/2», same, boolAtom]
    · obtain ⟨A, rfl, sA, fA⟩ := domF ha
      obtain ⟨B, rfl, sB, fB⟩ := domF hb
      have e : s = bp (∀ x, gdw (TDA Nd L N d') Nd exp (.map A) (gwTup x) →
          gdw (TDA Nd L N d') Nd exp (.map B) (gwTup x)) :=
        bool_bp ((subG gcA upFP (feT hT hF) fpDiff sA fA fB (m := m) (by omega) (rs m (by omega))).trans
          (tupOnly_sub gcA ha.2))
      simp [Erlang.erlang.«=:=/2», same, rs m (by omega), ← e]

/-- The types with arrows of depth `j` are element types of the function checks under the seen sets of their
invariant. -/
theorem funElemA {j : Nat} (hj : j ≤ d') (IH : ClaimA Nd L N d' exp j) : ∃ K₅,
    ∀ {T : List (Term × Term)}, InvA Nd L N d' exp j T →
    FunElem (TDA Nd L N j) (gdw (TDA Nd L N d') Nd exp) K₅ (.map T) := by
  obtain ⟨Kc, hc⟩ := IH
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨Kj, gcj, -⟩ := gclassA g no j
  refine ⟨KA + 3 + Kj + Kc + 3, fun {T} hT => ?_⟩
  obtain ⟨sem, jsem, gsub⟩ := hc T hT
  obtain ⟨sem0, jsem0, gsub0⟩ := hc [] (invA_nil j)
  have up : ∀ {X : Nat → Term → Term → Term → Prop}, (∀ {a b}, TDA Nd L N j a → TDA Nd L N j b → ∃ c,
      TDA Nd L N j c ∧ ∀ m, Kj ≤ m → X m a b c) →
      ∀ {a b}, TDA Nd L N j a → TDA Nd L N j b → ∃ c, TDA Nd L N j c ∧ ∀ m, KA + 3 + Kj + Kc ≤ m → X m a b c :=
    fun h _ _ ha hb => let ⟨c, hc, run⟩ := h ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
  exact funElem_of gcA (K' := KA + 3 + Kj + Kc) (by omega) (fun h => tda_mono hj h) gcj.ops.term gcj.ops.none
    (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) gcj.inter)
    (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) gcj.diff)
    (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) gcj.union)
    (fun ha uA => unfA g no ha uA) (gcj.ops.mono (by omega)) (gcj.jops.mono (by omega))
    (sem.mono (by omega)) (jsem.mono (by omega)) (fun ha hb hm run => gsub ha hb (by omega) run)
    (sem0.mono (by omega)) (jsem0.mono (by omega)) (fun ha hb hm run => gsub0 ha hb (by omega) run)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp) {d' : Nat}
include g no

/-- The function fields of the types with arrows of depth `n + 1` decide their emptiness, as maps with that field
only, under the seen sets of the invariant of depth `n + 1`, when the arrows of the deep invariant have domains under
it. -/
theorem fun_exactT (dc : DomClosed N L) {n : Nat} (hn : n + 1 ≤ d') (IH : ∀ j, j ≤ n → ClaimA Nd L N d' exp j) :
    ∃ K₄, ∀ {S : List (Term × Term)}, InvA Nd L N d' exp (n + 1) S → ∀ {f : Term}, FunA (TDA Nd L N n) f →
    HashD N (· ∈ L) f →
    ∃ b : Bool, (∀ M, K₄ ≤ M → Elixir.Module.Types.Descr.«fun_empty?/2» (D M) f (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom "fun", f)]) w) := by
  classical
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  have shape := gcA.shape
  obtain ⟨Kg, gu⟩ := gclassA_uniform g no n
  obtain ⟨Kd, hd⟩ := uniformK (P := fun j K => ∀ {T : List (Term × Term)}, InvA Nd L N d' exp j T →
      FreshK Nd L N d' j T → FunDom (fun t => TDA Nd L N (j + 1) t ∧ TupOnly t) (TDA Nd L N j)
        (gdw (TDA Nd L N d') Nd exp) (fun t x => gdw (TDA Nd L N d') Nd exp t (gwTup x)) K (.map T) (DomH N L))
    (fun j K K' h le T hT hF => (h hT hF).mono le) n
    (fun j hj => domA g no (by omega) fun i hi => IH i (by omega))
  obtain ⟨Ke, he⟩ := uniformK (P := fun j K => ∀ {T : List (Term × Term)}, InvA Nd L N d' exp j T →
      FunElem (TDA Nd L N j) (gdw (TDA Nd L N d') Nd exp) K (.map T))
    (fun j K K' h le T hT => (h hT).mono le) n (fun j hj => funElemA g no (by omega) (IH j hj))
  refine ⟨Kd + Ke + 5, fun {S} hS {f} fx hf => ?_⟩
  obtain ⟨p, R, rfl, ne, bR, kR⟩ := fx
  have hR : HashD N (· ∈ L) (.map R) := by
    have := (hashD_tuple (l := [.atom (if p then "union" else "negation"), .map R])).mp hf
    exact this.1 _ (by simp)
  -- the least depth of the arrows of each BDD
  let ArrB : Nat → Term → Prop := fun j b => ∃ i : Nat, Bdd (FunArityN (TDA Nd L N j) (.integer i)) b
  let J : Term → Nat := fun b =>
    if h : ArrB n b then Classical.choose (least_nat (P := fun j => ArrB j b) h) else n
  have hJn : ∀ b, J b ≤ n := fun b => by
    by_cases h : ArrB n b
    · simp only [J, dite_eq_left h]; exact (Classical.choose_spec (least_nat (P := fun j => ArrB j b) h)).2.1
    · simp only [J, dite_eq_right h]; exact Nat.le_refl _
  have hJ : ∀ b, ArrB n b → ArrB (J b) b ∧ ∀ i, i < J b → ¬ArrB i b := fun b h => by
    simp only [J, dite_eq_left h]
    exact ⟨(Classical.choose_spec (least_nat (P := fun j => ArrB j b) h)).1,
      (Classical.choose_spec (least_nat (P := fun j => ArrB j b) h)).2.2⟩
  have info : ∀ k b, mapLookup R k = some b → ∃ i : Nat, k = .integer i ∧
      Bdd (FunArityN (TDA Nd L N (J b)) (.integer i)) b ∧
      ∀ i', i' < J b → ¬Bdd (FunArityN (TDA Nd L N i') (.integer i)) b := by
    intro k b hb
    obtain ⟨i, rfl⟩ := kR k (by rw [hb]; rfl)
    have wb : Bdd (FunArityN (TDA Nd L N n) (.integer i)) b := bR _ _ hb
    obtain ⟨⟨i₂, w₂⟩, min⟩ := hJ b ⟨i, wb⟩
    have conv : ∀ t, (FunArityN (TDA Nd L N n) (.integer i) t ∧ FunArityN (TDA Nd L N (J b)) (.integer i₂) t) →
        FunArityN (TDA Nd L N (J b)) (.integer i) t := by
      rintro t ⟨⟨n₁, e₁, k₁, args, ret, et, len, -, -⟩, ⟨n₂, e₂, k₂, args₂, ret₂, et₂, -, ha₂, hr₂⟩⟩
      obtain ⟨-, rfl, rfl⟩ := enc_inj (et.symm.trans et₂)
      exact ⟨n₁, e₁, k₂, args, ret, et₂, len, ha₂, hr₂⟩
    exact ⟨i, rfl, (bdd_and wb w₂).mono conv, fun i' hi' h' => min i' hi' ⟨i, h'⟩⟩
  have toA : ∀ {a}, TDA Nd L N n a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  have cg : DenCongr (TDA Nd L N n) (gdw (TDA Nd L N d') Nd exp) := fun ha ha' c => gdw_cg gcA (toA ha) (toA ha') c
  obtain ⟨b, rb, sb⟩ := funA_empty_at (K := Kd + Ke) cg ⟨p, R, rfl, ne, bR, kR⟩ S
    (fun b => TDA Nd L N (J b)) (fun b a h => tda_mono (hJn b) h)
    (fun k b hb => by
      obtain ⟨i, rfl, -, -⟩ := info k b hb
      simp only [List.any_eq_false, decide_eq_true_eq]
      intro e me c
      exact (hS.2 n (Nat.lt_succ_self _)).2 e me _ ⟨i, b, rfl, bR _ _ hb⟩ c)
    (fun _ => DomH N L)
    (fun k b hb n' hn' => by
      obtain ⟨i, rfl, wJ, -⟩ := info k b hb
      exact funLitA_of dc (fun ha => tdh_static (gu (J b) (hJn b)) ha) wJ (hashD_mapLookup (hashD_map.mp hR) hb) hn')
    (fun k b hb => by
      obtain ⟨i, rfl, wJ, min⟩ := info k b hb
      have hS'' : InvA Nd L N d' exp (J b) (S ++ [(.cons (.integer i) b, .atom "true")]) :=
        ⟨allEmpty_put_arity shape hS.1 i b, fun i' hi' =>
          ⟨freshK_put_arity (hS.2 i' (by have := hJn b; omega)).1 i b,
            freshA_put_arity shape (hS.2 i' (by have := hJn b; omega)).2 (Nat.le_of_lt hi') wJ (min i' hi')⟩⟩
      have hF'' : FreshK Nd L N d' (J b) (S ++ [(.cons (.integer i) b, .atom "true")]) :=
        freshK_put_arity (hS.2 (J b) (by have := hJn b; omega)).1 i b
      exact ⟨_, _, (he (J b) (hJn b) hS'').mono (by omega), (hd (J b) (hJn b) hS'' hF'').mono (by omega)⟩)
  refine ⟨b, fun M hM => rb M (by omega), ?_⟩
  rw [sb, ← fun_field_empty gcA (C := TDA Nd L N n) (fun h => toA h) ⟨p, R, rfl, ne, bR, kR⟩]
  exact forall_congr' fun w => not_congr (single_gdw gcA w).symm

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp) {d' : Nat}
include g no

/-- The types with arrows of depth `n + 1` are exact under the seen sets of their invariant, when those of the lower
depths are and the arrows of the deep invariant have domains under it. -/
theorem claim_succ (dc : DomClosed N L) {n : Nat} (hn : n + 1 ≤ d') (IH : ∀ j, j ≤ n → ClaimA Nd L N d' exp j) :
    ClaimA Nd L N d' exp (n + 1) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨Kn, gcn, -⟩ := gclassA g no n
  obtain ⟨KB, gcB, -⟩ := gclassA g no (n + 1)
  obtain ⟨KP, pf⟩ := pure_field_exact g no (Nat.le_refl d')
  obtain ⟨K1, fe⟩ := field_exactT g no hn IH
  obtain ⟨K2, ld⟩ := lazy_exactT g no hn IH
  obtain ⟨K4, fx⟩ := fun_exactT g no dc hn IH
  obtain ⟨Kc, hc⟩ := IH n (Nat.le_refl _)
  have hKA := gcA.hK
  have hKB := gcB.hK
  have hKn := gcn.hK
  have shape := gcA.shape
  have toA : ∀ {a}, TDA Nd L N (n + 1) a → TDA Nd L N d' a := fun h => tda_mono hn h
  have toAn : ∀ {a}, TDA Nd L N n a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  let FP : String → Term → Prop := fun name x => FieldT Nd L N n name x ∧ HashD N (· ∈ L) x
  have upFP : ∀ {name x}, FP name x → FieldT Nd L N d' name x := fun h => fieldT_up (by omega) h.1
  have fpDiff : ∀ {name x y w m}, FP name x → FP name y → 3 ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w := fun hx hy hm run kt =>
    fieldT_diff g gcn hx.1 hy.1 hx.2 hy.2 hm run kt
  have fpInter : ∀ {name x y w m}, FP name x → FP name y → 2 ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w := fun hx hy hm run kt =>
    fieldT_inter g gcn hx.1 hy.1 hx.2 hy.2 hm run kt
  have liftD : ∀ {A}, DescrT Nd L N n A → DescrT Nd L N d' A := fun sA =>
    (sA.mono_el fun _ h => toAn h).mono_fun fun f => FunA.mono (fun _ h => toAn h) f
  have fieldsOf : ∀ {A}, TDA Nd L N (n + 1) (.map A) → DescrT Nd L N d' A ∧
      ∀ name x, mapLookup A (.atom name) = some x → FP name x := fun {A} hA =>
    ⟨liftD (tda_succ_fields shape hA), fun name x hx =>
      ⟨(tda_succ_fields shape hA).fields name x hx, hashD_mapLookup (hashD_map.mp (tda_hashD hA)) hx⟩⟩
  let K₀ := KP + K1 + K2 + K4 + KA + KB + Kn + Kc + 8
  refine ⟨K₀ + 20, fun S hS => ?_⟩
  have hSn : InvA Nd L N d' exp n S := invA_mono hS (Nat.le_succ n)
  have hFn : FreshK Nd L N d' n S := (hS.2 n (Nat.lt_succ_self n)).1
  have feS : ∀ {name x}, FP name x → ∃ b : Bool, (∀ m, K₀ ≤ m →
      Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) := by
    intro name x h
    obtain ⟨fxn, hx⟩ := h
    rcases fieldC_cases fxn with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨b, rb, sb⟩ := pf hS.1 (j := n) hn (Or.inl ⟨rfl, fieldC_bitmap fxn⟩) hx
      exact ⟨b, fun m hm => rb m (by omega), sb⟩
    · obtain ⟨b, rb, sb⟩ := pf hS.1 (j := n) hn (Or.inr (Or.inl ⟨rfl, fieldC_atom fxn⟩)) hx
      exact ⟨b, fun m hm => rb m (by omega), sb⟩
    · obtain ⟨b, rb, sb⟩ := fx hS (fieldC_fun fxn) hx
      exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using rb m (by omega), sb⟩
    all_goals
      obtain ⟨b, rb, sb⟩ := fe hSn hFn fxn (by simp) hx
      exact ⟨b, fun m hm => rb m (by omega), sb⟩
  have ldS : ∀ {name x y}, LazyKey (.atom name) → FP name x → FP name y → ∃ b : Bool, (∀ m, K₀ ≤ m →
      Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) := fun lz hx hy => by
    obtain ⟨b, rb, sb⟩ := ld hSn hFn lz hx.1 hy.1 hx.2 hy.2
    exact ⟨b, fun m hm => rb m (by omega), sb⟩
  -- unfolding to maps of the fields of depth `n`
  have unfT : ∀ {a}, TDA Nd L N (n + 1) a → ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ TDA Nd L N (n + 1) (.map A) ∧
      ∀ w, gdw (TDA Nd L N d') Nd exp a w ↔ gdw (TDA Nd L N d') Nd exp (.map A) w := by
    intro a ha
    by_cases ta : a = .atom "term"
    · subst ta
      obtain ⟨T, term, -⟩ := unfolded_term_fields
      have uT : ∀ m, 3 ≤ m → Unf (D m) (.atom "term") T := fun m _ => Or.inl ⟨rfl, term⟩
      exact ⟨T, uT, unfA g no ha uT, fun w =>
        ⟨fun _ => (gdw_unfolded_term gcA term w).1, fun _ => (tyBase gcA).den_term w⟩⟩
    · obtain ⟨A, uA, -, eA⟩ := eld_unf gcA (toA ha) ta
      exact ⟨A, uA, unfA g no ha uA, eA⟩
  have emptyS : ∀ {a}, TDA Nd L N (n + 1) a → ∃ b : Bool, (∀ m, K₀ + 3 ≤ m →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp a w) := by
    intro a ha
    rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
    · obtain ⟨b, rb⟩ := gcn.ops.empty ha S
      exact ⟨b, fun m hm => rb m (by omega), (hc S hSn).1.empty ha rfl (by omega) (rb (Kc + Kn) (by omega))⟩
    · obtain ⟨sM', fM⟩ := fieldsOf (Or.inr ⟨⟨M, rfl, sM⟩, hM⟩)
      refine ⟨bp (∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map M) w), fun m hm => ?_, bp_true⟩
      obtain ⟨b, r, s⟩ := emptyG gcA feS sM' fM (m := m) (by omega)
      rw [r, bool_bp s]
  have sem : ElemSemS (TDA Nd L N (n + 1)) (K₀ + 20) GW (gdw (TDA Nd L N d') Nd exp) (· = S) := {
    term := fun v => (tyBase gcA).den_term v
    inter := fun {a b c m} ha hb hm run v => by
      obtain ⟨c', -, runc', semc⟩ := eld_inter gcA (toA ha) (toA hb)
      have := run.symm.trans (runc' m (by omega)); cases this
      exact semc v
    diff := fun {a b c m} ha hb hm run v => by
      obtain ⟨c', -, runc', semc⟩ := eld_diff gcA (toA ha) (toA hb)
      have := run.symm.trans (runc' m (by omega)); cases this
      exact semc v
    resp := fun he he' c d => gdw_resp gcA (toA he) (toA he') c _ d
    empty := fun {a S' m b} ha hS' hm run => by
      subst hS'
      obtain ⟨bE, rE, sE⟩ := emptyS ha
      have e := (rE m (by omega)).symm.trans run
      have : bE = b := by cases bE <;> cases b <;> simp_all [boolAtom]
      subst this
      exact sE
    inhabited := ⟨⟨.atm .nil, wf_atm _⟩⟩
    sub := fun {a b S' m s} ha hb hS' hm run => by
      rw [hS'] at run
      by_cases tb : b = .atom "term"
      · subst tb
        have r : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a (.atom "term") (.map S) =
            .ok (.atom "true") := by
          rcases gcA.cases (toA ha) with rfl | mn | ⟨A, rfl, sA⟩
          · exact edsub_term_right _ _ (Or.inl rfl)
          · obtain ⟨k, x, S', e⟩ := gcA.shape a mn; rw [e]; exact edsub_node_term _ _
          · exact edsub_term_right _ _ (Or.inr ⟨A, rfl, sA.static⟩)
        rw [r] at run
        have : s = Bool.true := by cases s <;> simp_all [boolAtom]
        subst this
        exact ⟨fun _ w _ => (tyBase gcA).den_term w, fun _ => rfl⟩
      obtain ⟨A, uA, hA, eA⟩ := unfT ha
      obtain ⟨B, uB, hB, eB⟩ := unfT hb
      obtain ⟨sA, fA⟩ := fieldsOf hA
      obtain ⟨sB, fB⟩ := fieldsOf hB
      rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) tb sA.static sB.static] at run
      rw [subG gcA upFP feS fpDiff sA fA fB (m := m) (by omega) run]
      exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩ }
  have jsem : ElemDisjSem (TDA Nd L N (n + 1)) (K₀ + 20) GW (gdw (TDA Nd L N d') Nd exp) (· = S) := by
    refine ⟨fun {a b S' m s} ha hb hS' hm run => ?_⟩
    rw [hS'] at run
    have viaInter : (Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b).bind
        (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c (.map S)) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp a v → gdw (TDA Nd L N d') Nd exp b v → False) := by
      intro r
      obtain ⟨c, hc', runc⟩ := gcB.inter ha hb
      obtain ⟨c', -, runc', semc⟩ := eld_inter gcA (toA ha) (toA hb)
      have : c = c' := by have := (runc m (by omega)).symm.trans (runc' m (by omega)); cases this; rfl
      subst this
      rw [runc m (by omega)] at r
      obtain ⟨bE, rE, sE⟩ := emptyS hc'
      have e := (rE m (by omega)).symm.trans r
      have : bE = s := by cases bE <;> cases s <;> simp_all [boolAtom]
      subst this
      rw [sE]
      exact ⟨fun h v hva hvb => h v ((semc v).mpr ⟨hva, hvb⟩), fun h v hv => h v ((semc v).mp hv).1 ((semc v).mp hv).2⟩
    rcases gcB.cases ha with ea | mn | ⟨A, rfl, -⟩
    · subst ea; rw [disj_seen_nonmap_l _ _ _ (fun X h => by cases h)] at run; exact viaInter run
    · obtain ⟨k, x, S', e⟩ := gcB.shape _ mn
      rw [disj_seen_nonmap_l _ _ _ (fun X h => by rw [e] at h; cases h)] at run; exact viaInter run
    rcases gcB.cases hb with eb | mn | ⟨B, rfl, -⟩
    · subst eb; rw [disj_seen_nonmap_r _ _ _ (fun X h => by cases h)] at run; exact viaInter run
    · obtain ⟨k, x, S', e⟩ := gcB.shape _ mn
      rw [disj_seen_nonmap_r _ _ _ (fun X h => by rw [e] at h; cases h)] at run; exact viaInter run
    obtain ⟨sA, fA⟩ := fieldsOf ha
    obtain ⟨sB, fB⟩ := fieldsOf hb
    exact disjG gcA upFP feS fpInter ldS sA fA sB fB (m := m) (by omega) run
  refine ⟨sem, jsem, fun {a b m s} ha hb hm run => ?_⟩
  obtain ⟨A, uA, hA, eA⟩ := unfT ha
  obtain ⟨B, uB, hB, eB⟩ := unfT hb
  obtain ⟨sA, -⟩ := fieldsOf hA
  obtain ⟨sB, -⟩ := fieldsOf hB
  rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) sA.static sB.static] at run
  rw [sem.static_sub (a := .map A) (b := .map B) hA hB rfl hm run]
  exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩

/-- The pure types of depth 0, the types with arrows of depth 0, are exact under the seen sets whose pure keys hold no
values. -/
theorem claim_zero : ClaimA Nd L N d' exp 0 := by
  obtain ⟨KE, ex⟩ := pure_exact g no (Nat.le_refl d')
  refine ⟨KE, fun S hS => ?_⟩
  obtain ⟨sem, jsem, gsub⟩ := ex hS.1
  have sub : ∀ {a}, TDA Nd L N 0 a → TDH Nd L N d' a := fun h => tdh_le (Nat.zero_le _) h
  exact ⟨sem.restrict sub, jsem.restrict sub, fun ha hb hm run => gsub (sub ha) (sub hb) hm run⟩

/-- The types with arrows of every depth up to `d'` are exact under the seen sets of their invariant, when the arrows of
the deep invariant have domains under it. -/
theorem claim_all (dc : DomClosed N L) : ∀ n, n ≤ d' → ClaimA Nd L N d' exp n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    cases n with
    | zero => exact claim_zero g no
    | succ n => exact claim_succ g no dc hn fun j hj => ih j (by omega) (by omega)

end

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them such that, with no seen set, the emptiness,
inclusion, `subtype?/3`, and disjointness checks of the types whose function fields are arrows at every depth decide
what values they hold, for the semantics of the types with arrows of any larger depth. -/
theorem arrow_exact_nil {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d d', d ≤ d' → ∃ K,
      ElemSemS (TDA (groupNodes k S A n) L N d) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (TDA (groupNodes k S A n) L N d) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDA (groupNodes k S A n) L N d a → TDA (groupNodes k S A n) L N d b →
        K ≤ m → Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp a w →
          gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp b w) := by
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨L₀ ++ domLits L₀, N, fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt),
    fun d d' hd => ?_⟩
  obtain ⟨K, h⟩ := claim_all g no dc d hd
  exact ⟨K, h [] (invA_nil d)⟩

end Elixir.STTDescrProofsTest.Nest
