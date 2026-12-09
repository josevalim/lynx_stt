module

public import Erlang.program
public import RecOptNest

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
    · exact cn_succ g (sub h)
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
  gdw_transfer_gen gc₁ gc₂ (fun h => tda_mono le (tdh_tda h)) hx w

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
