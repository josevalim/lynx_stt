module

public import Erlang.program
public import RecArrowInv

@[expose] public section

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
  Bool.eq_iff_iff.mpr ((valL_iffR (fun e e' v he he' c d => gdw_resp gc (sub he) (sub he') c v d) ht).trans
    (valL_iffR (fun e e' v he he' c d => gdw_resp gc he he' c v d) (LLit.mono (fun _ h => sub h) ht)).symm)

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
  obtain ⟨-, e₂, -⟩ := map_lift gc hv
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

/-- The tails of the types of the subclass, when it is closed under them. -/
theorem tailC (ctail : ∀ {e}, C e → ∃ e', (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ C e') :
    TailSem C (gdw Ty Nd exp) tlw :=
  ⟨fun {e} he => by
    obtain ⟨e', run, -, sem'⟩ := eld_tail gc (sub he)
    obtain ⟨e'', run', he''⟩ := ctail he
    have := (run (K' + 3) (by omega)).symm.trans (run' (K' + 3) (by omega)); cases this
    exact ⟨e', run, he'', sem'⟩⟩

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

theorem list_kind_exactC
    (ctail : ∀ {e}, C e → ∃ e', (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ C e')
    {x : Term} (fx : LF C x) {S : List (Term × Term)}
    (fresh : seenK S (.cons (.atom "list") x) = Bool.false)
    (sem : ElemSemS C K' GW (gdw Ty Nd exp) (· = S ++ [(.cons (.atom "list") x, .atom "true")])) :
    ∃ b : Bool, (∀ m, K' + 2 ≤ m → Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp (.map [(.atom "list", x)]) w) := by
  have tsem := tailC gc sub hK ops dops ctail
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
  · obtain ⟨b, r, s⟩ := tuple_kind_exactC gc sub hK ops dops (fieldC_tuple fx) fresh sem
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using r m (by omega), s⟩
  · obtain ⟨b, r, s⟩ := map_kind_exactC gc sub hK ops dops jops (fieldC_map fx) fresh sem jsem
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using r m (by omega), s⟩
  · obtain ⟨b, r, s⟩ := list_kind_exactC gc sub hK ops dops ctail (fieldC_list fx) fresh sem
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
      rcases hb with rfl | rfl <;> simp [eval]
    · refine (map_pairC gc sub hK ops dops (fieldC_map f₁) (fieldC_map f₂)).mpr (fun v => ?_) w h₁ h₂
      rcases hb with rfl | rfl <;> simp [eval]
    · refine (list_pairC gc sub (fieldC_list f₁) (fieldC_list f₂)).mpr (fun v _ _ => ?_) w h₁ h₂
      rcases hb with rfl | rfl <;> simp [eval]
  by_cases xb : x = .atom "bdd_bot"
  · subst xb
    exact ⟨Bool.true, fun m _ => disj_bot_l _ _ _ _, ⟨fun _ => botPair fx fy (Or.inl rfl), fun _ => rfl⟩⟩
  by_cases yb : y = .atom "bdd_bot"
  · subst yb
    exact ⟨Bool.true, fun m _ => disj_bot_r _ _ _ _, ⟨fun _ => botPair fx fy (Or.inr rfl), fun _ => rfl⟩⟩
  by_cases same : ExEq y x
  · obtain ⟨b, rb, sb⟩ := hsame same
    refine ⟨b, fun m hm => by rw [disjoint_same _ _ _ _ _ same xb yb]; exact rb m (by omega), ?_⟩
    rw [sb, pair_singleC gc sub hK ops dops jops ctail fx fy lz same]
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
  · have tsem := tailC gc sub hK ops dops ctail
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
