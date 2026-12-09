module

public import Erlang.program
public import RecOptNest

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized differences, as a part of the optimized operations. -/

/-- The optimized differences of elements at the seen set `S` (the part of `OptAt` differences need). -/
structure OptDAt (A B E : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) (S : List (Term × Term)) : Prop where
  opt_diff : ∀ {a b m}, A a → B b → K ≤ m → ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ ¬den b v

theorem OptAt.toD {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (oa : OptAt A B E V den K S) : OptDAt A B E V den K S := ⟨oa.opt_diff⟩

theorem OptDAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptDAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptDAt A' B' E' V den K' S where
  opt_diff := fun {a b m} pa pb hm => let ⟨c, hc, run, sem⟩ := oa.opt_diff (ha pa) (hb pb) (by omega)
    ⟨c, he hc, run, sem⟩

/-- The optimized operations from their three parts. -/
theorem OptAt.mk3 {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (ou : OptUAt A B E V den K S) (oi : OptIAt A B E V den K S) (od : OptDAt A B E V den K S) :
    OptAt A B E V den K S := ⟨ou.opt_union, oi.opt_inter, od.opt_diff⟩

/-! Optimized differences of fields without map literals, over elements whose optimized operations run at every seen
set. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Ein : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (inty : ∀ {a}, Ein a → Ty a)
include gc ef hKe inty

omit ef hKe in
theorem fieldN_up {name : String} {x : Term} (h : FieldC Fn (TField Ein) (LF Ein) (MField TN) name x) :
    FieldC Fn (TField Ty) (LF Ty) (MField Ty) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h)
    (OField.mono fun _ h => MLit.mono (fun _ h => tn_ty gc h) h)

/-- Optimized differences of fields without map literals: list differences call the operations of the literal
elements, tuple differences and map differences of top fields call none. -/
theorem ff_opt_diff (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : FieldC Fn (TField Ein) (LF Ein) (MField TN) name x)
    (fy : FieldC Fn (TField Ein) (LF Ein) (MField TN) name y)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField TN) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 2 + 1 ≤ m by omega)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inl rfl)]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inr (Or.inl rfl))]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inr (Or.inr rfl))]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · have wx := fieldC_list (fieldN_up gc inty fx)
    have wy := fieldC_list (fieldN_up gc inty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_diff ef inty (P := LLit Ein) id (m := n + 1) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oa S')
    refine ⟨w, run, fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · have tx := fieldC_tuple (fieldN_up gc inty fx)
    have ty := fieldC_tuple (fieldN_up gc inty fy)
    obtain ⟨w, run, fw, sem⟩ := opt_tuple_diff_val ef (show Ke ≤ n by omega) tx ty
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, k, d⟩ := tn_opt_diff gc ef (fieldC_map fx) (fieldC_map fy) S (show Ke ≤ n by omega)
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run,
      fun kw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (k kw).1⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases kw : kept (.atom "map", w)
    · rw [keptO_false kw, dn_none, dn_mapW hv, dn_mapW hv, d kw v]
    · rw [keptO_true kw, dn_mapW hv, dn_mapW hv, dn_mapW hv, (k kw).2]

end


/-- Optimized differences into a class also give their results in any class containing it. -/
theorem OptDAt.liftG {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty₁ Ty₂ : Term → Prop}
    {K₁ K₂ Ke : Nat} (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
    {A : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) {S : List (Term × Term)}
    (od : OptDAt A A Ty₁ GW (gdw Ty₁ Nd exp) Ke S) : OptDAt A A Ty₂ GW (gdw Ty₂ Nd exp) Ke S where
  opt_diff := fun {a b m} pa pb hm => by
    obtain ⟨c, hc, run, sem⟩ := od.opt_diff pa pb hm
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transferA gc₁ gc₂ sub hc w, sem, gdw_transferA gc₁ gc₂ sub (hA pa) w,
      gdw_transferA gc₁ gc₂ sub (hA pb) w]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-- Classes indexed by levels that grow with the level grow along any climb. -/
theorem okL_le {ok : Nat → Term → Prop} (mono : ∀ {i t}, ok i t → ok (i + 1) t) {i j : Nat} {t : Term} (le : i ≤ j)
    (h : ok i t) : ok j t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih => exact mono (ih (by omega))

end Elixir.STTDescrProofsTest
