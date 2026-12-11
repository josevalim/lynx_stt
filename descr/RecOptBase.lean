module

public import Erlang.program
public import RecDepth

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Membership in types of a semantic class does not depend on the class used for the semantics: types of a class
included in another hold the same values in both. -/

/-! Literals hold the same values under memberships that agree on their element types. -/

section
variable {V : Type} {E : Term → Prop} {den den' : Term → V → Prop}

theorem inT_congrOn {c : Bool} : ∀ {l : List Term} {vs : List V}, (∀ e ∈ l, ∀ w ∈ vs, den e w ↔ den' e w) →
    (InT den c l vs ↔ InT den' c l vs)
  | [], [], _ => Iff.rfl
  | [], _ :: _, _ => Iff.rfl
  | _ :: _, [], _ => Iff.rfl
  | e :: es, x :: xs, h => by
    simp only [InT]
    rw [h e List.mem_cons_self x List.mem_cons_self,
      inT_congrOn fun e' me w mw => h e' (List.mem_cons_of_mem _ me) w (List.mem_cons_of_mem _ mw)]

theorem litSem_congrOn {t : Term} {vs : List V} (ht : TupleLit E t)
    (h : ∀ e, E e → ∀ w ∈ vs, den e w ↔ den' e w) : LitSem den t vs ↔ LitSem den' t vs := by
  obtain ⟨k, tag, l, rfl, -, hl⟩ := ht
  have key : ∀ {d : Term → V → Prop}, LitSem d (.tuple #[.integer k, .atom tag, Term.list l]) vs ↔
      InT d (tag == "closed") l vs := by
    intro d
    constructor
    · rintro ⟨k', tag', l', e, hin⟩
      simp only [Term.tuple.injEq] at e
      have t₁ : Term.atom tag = Term.atom tag' := by
        have := congrArg (fun a : Array Term => a[1]?) e; simpa using this
      have t₂ : Term.list l = Term.list l' := by
        have := congrArg (fun a : Array Term => a[2]?) e; simpa using this
      simp only [Term.atom.injEq] at t₁
      subst t₁
      rw [list_inj t₂]; exact hin
    · intro hin; exact ⟨k, tag, l, rfl, hin⟩
  rw [key, key]
  exact inT_congrOn fun e me w mw => h e (hl e me) w mw

theorem llitSem_congrOn {t : Term} {v : LV V} (ht : LLit E t)
    (h : ∀ e, E e → ∀ w, (w ∈ v.xs ∨ w = v.last) → (den e w ↔ den' e w)) :
    LLitSem den t v ↔ LLitSem den' t v := by
  obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
  rw [llitSem_iff, llitSem_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x m => (h a ha x (Or.inl m)).mp (h₁ x m), (h b hb _ (Or.inr rfl)).mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun x m => (h a ha x (Or.inl m)).mpr (h₁ x m), (h b hb _ (Or.inr rfl)).mpr h₂⟩

theorem fieldSem_congrOn {f : Term} {o : Option V} (hf : FieldValue E f)
    (h : ∀ e, E e → ∀ x, o = some x → (den e x ↔ den' e x)) : FieldSem den f o ↔ FieldSem den' f o := by
  obtain ⟨t, opt, rfl, ht⟩ := hf
  rw [fieldSem_mk, fieldSem_mk]
  constructor
  · rintro (n | ⟨x, ex, hx⟩)
    · exact Or.inl n
    · exact Or.inr ⟨x, ex, (h t ht x ex).mp hx⟩
  · rintro (n | ⟨x, ex, hx⟩)
    · exact Or.inl n
    · exact Or.inr ⟨x, ex, (h t ht x ex).mpr hx⟩

theorem tagSem_congrOn {tag : Term} {kind : String} {o : Option V} (g : TagV E tag) (none : E (.map []))
    (h : ∀ e, E e → ∀ x, o = some x → (den e x ↔ den' e x)) : TagSem den tag kind o ↔ TagSem den' tag kind o := by
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · rw [tagSem_dom, tagSem_dom]
    refine fieldSem_congrOn ⟨_, Bool.true, rfl, ?_⟩ h
    cases hT : mapLookup dl (.atom kind) with
    | none => exact none
    | some T =>
      obtain ⟨x, mx, -, rfl⟩ := lookup_mem_key hT
      exact (dv.1 x mx).2

theorem msem_congrOn {tag : Term} {l : List (Term × Term)} {w : MW V} (g : TagV E tag) (sl : FieldsV E l)
    (none : E (.map [])) (h : ∀ e, E e → ∀ k x, w k = some x → (den e x ↔ den' e x)) :
    MSem den tag l w ↔ MSem den' tag l w := by
  have fs : ∀ s, FSem den tag l s (w (.atom s)) ↔ FSem den' tag l s (w (.atom s)) := by
    intro s
    cases hf : mapLookup l (.atom s) with
    | some f =>
      rw [fsem_lookup hf, fsem_lookup hf]
      obtain ⟨x, mx, -, rfl⟩ := lookup_mem_key hf
      exact fieldSem_congrOn (sl.1 x mx).2 fun e he y ey => h e he _ y ey
    | none =>
      simp only [FSem, hf]
      exact tagSem_congrOn g none fun e he y ey => h e he _ y ey
  constructor <;> rintro ⟨ha, hd⟩
  · exact ⟨fun s => (fs s).mp (ha s), fun k i => (tagSem_congrOn g none fun e he y ey => h e he _ y ey).mp (hd k i)⟩
  · exact ⟨fun s => (fs s).mpr (ha s), fun k i => (tagSem_congrOn g none fun e he y ey => h e he _ y ey).mpr (hd k i)⟩

theorem nsem_congrOn {t : Term} {w : MW V} (ht : MapLitV E t) (none : E (.map []))
    (h : ∀ e, E e → ∀ k x, w k = some x → (den e x ↔ den' e x)) : NSem den t w ↔ NSem den' t w := by
  obtain ⟨k, tag, l, rfl, g, sl⟩ := ht
  rw [nsem_lit, nsem_lit]
  exact msem_congrOn g sl none h

end


/-! The valuations of the components of well-formed values, as well-formed values. -/

section
variable (E : Term → Prop) (Nd : List Term) (exp : Term → Term)

theorem valT_toW {vs : List GVal} (hv : GVal.WF (.tup vs)) :
    valT E (fun a x => gden E Nd exp x a) vs = valT E (gdw E Nd exp) (vs.map toW) := by
  rw [valT_map, valT_congr fun x m t => agree_comp E Nd exp hv m t]

theorem valL_toW {xs : List GVal} {last : GVal} (hv : GVal.WF (.lst xs last)) :
    valL E (fun a x => gden E Nd exp x a) ⟨xs, last⟩ = valL E (gdw E Nd exp) ⟨xs.map toW, toW last⟩ := by
  rw [valL_map, valL_congr (v := ⟨xs, last⟩) fun x m t => agree_comp E Nd exp hv m t]

theorem valM_toW {fs : List (MKey × GVal)} (hv : GVal.WF (.mp fs)) :
    valM E (fun a x => gden E Nd exp x a) (gmw fs) = valM E (gdw E Nd exp) (fun k => (gmw fs k).map toW) := by
  rw [valM_map, valM_congr fun k x e t => agree_comp E Nd exp hv (gmw_comp e) t]

end


/-! Valuations of two classes, the first included in the second, agree on the literals of the first, when the
values they hold agree on the types of the first. -/

section
variable {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {Ty₁ Ty₂ : Term → Prop} {exp : Term → Term} {K₁ K₂ : Nat}
  (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
include gc₁ gc₂ sub

theorem valT_transfer {ws : List GW} (h : ∀ e, Ty₁ e → ∀ w ∈ ws, gdw Ty₁ Nd exp e w ↔ gdw Ty₂ Nd exp e w)
    {t : Term} (ht : TLit Ty₁ t) : valT Ty₂ (gdw Ty₂ Nd exp) ws t = valT Ty₁ (gdw Ty₁ Nd exp) ws t := by
  have lt := ht.1.1
  have lt₂ := (TLit.mono (fun _ he => sub he) ht).1.1
  apply Bool.eq_iff_iff.mpr
  rw [valT_iffR (fun e e' v he he' c d => gdw_resp gc₂ he he' c v d) lt₂,
    valT_iffR (fun e e' v he he' c d => gdw_resp gc₁ he he' c v d) lt]
  exact (litSem_congrOn lt h).symm

theorem valL_transfer {v : LV GW}
    (h : ∀ e, Ty₁ e → ∀ w, (w ∈ v.xs ∨ w = v.last) → (gdw Ty₁ Nd exp e w ↔ gdw Ty₂ Nd exp e w))
    {t : Term} (ht : LLit Ty₁ t) : valL Ty₂ (gdw Ty₂ Nd exp) v t = valL Ty₁ (gdw Ty₁ Nd exp) v t := by
  apply Bool.eq_iff_iff.mpr
  rw [valL_iffR (fun e e' v he he' c d => gdw_resp gc₂ he he' c v d) (LLit.mono (fun _ he => sub he) ht),
    valL_iffR (fun e e' v he he' c d => gdw_resp gc₁ he he' c v d) ht]
  exact (llitSem_congrOn ht h).symm

theorem valM_transfer {w : MW GW}
    (h : ∀ e, Ty₁ e → ∀ k x, w k = some x → (gdw Ty₁ Nd exp e x ↔ gdw Ty₂ Nd exp e x))
    {t : Term} (ht : MLit Ty₁ t) : valM Ty₂ (gdw Ty₂ Nd exp) w t = valM Ty₁ (gdw Ty₁ Nd exp) w t := by
  have iff : ∀ {Fn Ty K} (gc : GClass Fn Nd Ty exp K) (t : Term), MapLitV Ty t →
      (valM Ty (gdw Ty Nd exp) w t = Bool.true ↔ NSem (gdw Ty Nd exp) t w) := fun gc _ ht =>
    ⟨valM_lit (gc.ops.mono (Nat.le_add_right _ 3)) (ElemDiff.mono ⟨gc.diff⟩ (Nat.le_add_right _ 3))
      (semGW gc (Nat.le_refl _)) ht, valM_true ht⟩
  apply Bool.eq_iff_iff.mpr
  rw [iff gc₂ t (MapLitV.mono (fun _ he => sub he) ht.1), iff gc₁ t ht.1]
  exact (nsem_congrOn ht.1 gc₁.ops.none h).symm

end


/-! Membership transfers between semantic classes with any function classes: maps over the fields of a class hold the
same values in any class containing it. -/

section
variable {V : Type} {den den' : Term → V → Prop}

theorem allows_congrOn {args : List Term} {ret : Term} {r : FunSem.Row V}
    (h : ∀ x, (some x ∈ r.1 ∨ r.2 = some x) → ∀ t, (t ∈ args ∨ t = ret) → (den t x ↔ den' t x)) :
    FunSem.Allows (args.map den, den ret) r ↔ FunSem.Allows (args.map den', den' ret) r := by
  unfold FunSem.Allows
  have dom : FunSem.InDom (args.map den) r.1 ↔ FunSem.InDom (args.map den') r.1 :=
    inDom_congr (by simp) fun i hi hi' x e => by
      simp only [List.getElem_map]
      exact h x (Or.inl (List.mem_of_getElem? e)) _ (Or.inl (List.getElem_mem _))
  rw [dom]
  constructor <;> intro hh d <;> obtain ⟨y, ey, hy⟩ := hh d <;>
    exact ⟨y, ey, by first | exact (h y (Or.inr ey) ret (Or.inr rfl)).mp hy |
      exact (h y (Or.inr ey) ret (Or.inr rfl)).mpr hy⟩

end

theorem valF_toW (E : Term → Prop) (Nd : List Term) (exp : Term → Term) {k : Nat} {g : List (FunSem.Row GVal)}
    (hv : GVal.WF (.fn k g)) :
    valF E (fun a x => gden E Nd exp x a) g = valF E (gdw E Nd exp) (g.map (rowMap toW)) := by
  rw [valF_map, valF_congr fun r mr x m t => agree_comp E Nd exp hv ⟨r, mr, m⟩ t]

theorem gdw_cgA {Fn : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty : Term → Prop} {K : Nat}
    (gc : GClass Fn Nd Ty exp K) : DenCongr Ty (gdw Ty Nd exp) := fun ha ha' c => funext fun v => propext
  ⟨fun h => gdw_resp gc ha' ha (Lynx.Term.compare_eq_symm c) v h, fun h => gdw_resp gc ha ha' c v h⟩

section
variable {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {Ty₁ Ty₂ : Term → Prop} {exp : Term → Term} {K₁ K₂ : Nat}
  (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
include gc₁ gc₂ sub

/-- Maps over the fields of the first class hold the same values in both, given the values of their components. -/
theorem gdw_mapA {v : GVal} (hv : GVal.WF v)
    (ih : ∀ c, GVal.Comp c v → ∀ e, Ty₁ e → (gdw Ty₁ Nd exp e (toW c) ↔ gdw Ty₂ Nd exp e (toW c)))
    {M : List (Term × Term)} (sM : DescrC Fn₁ (TField Ty₁) (LF Ty₁) (MField Ty₁) M) :
    gdw Ty₁ Nd exp (.map M) ⟨v, hv⟩ ↔ gdw Ty₂ Nd exp (.map M) ⟨v, hv⟩ := by
  rw [gdw_map_iff gc₁, gdw_map_iff gc₂]
  cases v with
  | bit i => exact Iff.rfl
  | atm t => exact Iff.rfl
  | fn k g =>
    show dn "fun" (mapLookup M (.atom "fun")) (0, .integer k, valF Ty₁ (fun a x => gden Ty₁ Nd exp x a) g) =
        Bool.true ↔
      dn "fun" (mapLookup M (.atom "fun")) (0, .integer k, valF Ty₂ (fun a x => gden Ty₂ Nd exp x a) g) = Bool.true
    rw [valF_toW _ _ _ hv, valF_toW _ _ _ hv]
    cases hl : mapLookup M (.atom "fun") with
    | none => simp only [dn_none]
    | some f =>
      obtain ⟨p, R, rfl, -, bR, -⟩ := gc₁.fn.funA (fieldC_fun (sM.fields _ f hl))
      rw [dn_fun, dn_fun, arity_tag, arity_tag]
      simp only [evalR]
      cases hb : mapLookup R (.integer k) with
      | none => rfl
      | some b =>
        simp only [Option.elim]
        rw [eval_ext (bR _ _ hb) fun t ht => ?_]
        obtain ⟨n', -, k', args, ret, rfl, -, hargs, hret⟩ := ht
        apply Bool.eq_iff_iff.mpr
        rw [valF_iff (gdw_cgA gc₁) _ hargs hret, valF_iff (gdw_cgA gc₂) _ (fun a ma => sub (hargs a ma)) (sub hret)]
        refine forall₂_congr fun r mr => ?_
        obtain ⟨r', mr', rfl⟩ := List.mem_map.mp mr
        refine (allows_congrOn fun x mx t mt => ?_).symm
        have ht : Ty₁ t := mt.elim (hargs t) (fun e => e ▸ hret)
        obtain ⟨c, mc, rfl⟩ : ∃ c, (some c ∈ r'.1 ∨ r'.2 = some c) ∧ toW c = x := by
          rcases mx with mx | mx
          · simp only [rowMap, List.mem_map] at mx
            obtain ⟨o, mo, eo⟩ := mx
            cases o with
            | none => cases eo
            | some c => exact ⟨c, Or.inl mo, by simpa using eo⟩
          · simp only [rowMap] at mx
            cases h : r'.2 with
            | none => rw [h] at mx; cases mx
            | some c => rw [h] at mx; exact ⟨c, Or.inr rfl, by simpa using mx⟩
        exact (ih c ⟨r', mr', mc⟩ t ht).symm
  | tup vs =>
    show dn "tuple" (mapLookup M (.atom "tuple")) (0, .nil, valT Ty₁ (fun a x => gden Ty₁ Nd exp x a) vs) =
        Bool.true ↔
      dn "tuple" (mapLookup M (.atom "tuple")) (0, .nil, valT Ty₂ (fun a x => gden Ty₂ Nd exp x a) vs) = Bool.true
    rw [valT_toW _ _ _ hv, valT_toW _ _ _ hv]
    cases hl : mapLookup M (.atom "tuple") with
    | none => simp only [dn_none]
    | some f =>
      rw [dn_tuple, dn_tuple]
      rcases fieldC_tuple (sM.fields _ f hl) with ⟨k, rfl⟩ | wf
      · rw [denO_top, denO_top]
      · rw [denO_bdd tlit_not wf, denO_bdd tlit_not wf,
          eval_ext wf fun t ht => valT_transfer gc₁ gc₂ sub (fun e he w mw => by
            obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mw
            exact ih c mc e he) ht]
  | lst xs last =>
    show dn "list" (mapLookup M (.atom "list")) (0, .nil, valL Ty₁ (fun a x => gden Ty₁ Nd exp x a) ⟨xs, last⟩) =
        Bool.true ↔
      dn "list" (mapLookup M (.atom "list")) (0, .nil, valL Ty₂ (fun a x => gden Ty₂ Nd exp x a) ⟨xs, last⟩) =
        Bool.true
    rw [valL_toW _ _ _ hv, valL_toW _ _ _ hv]
    cases hl : mapLookup M (.atom "list") with
    | none => simp only [dn_none]
    | some f =>
      have wf := fieldC_list (sM.fields _ f hl)
      rw [dn_list, dn_list, denL, denL,
        eval_ext wf fun t ht => valL_transfer gc₁ gc₂ sub (fun e he w mw => by
          rcases mw with mw | rfl
          · obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mw
            exact ih c (Or.inl mc) e he
          · exact ih last (Or.inr rfl) e he) ht]
  | mp fs =>
    show dn "map" (mapLookup M (.atom "map")) (0, .nil, valM Ty₁ (fun a x => gden Ty₁ Nd exp x a) (gmw fs)) =
        Bool.true ↔
      dn "map" (mapLookup M (.atom "map")) (0, .nil, valM Ty₂ (fun a x => gden Ty₂ Nd exp x a) (gmw fs)) =
        Bool.true
    rw [valM_toW _ _ _ hv, valM_toW _ _ _ hv]
    cases hl : mapLookup M (.atom "map") with
    | none => simp only [dn_none]
    | some f =>
      rw [dn_map, dn_map]
      rcases fieldC_map (sM.fields _ f hl) with ⟨k, rfl⟩ | wf
      · rw [denO_top, denO_top]
      · rw [denO_bdd mlit_not wf, denO_bdd mlit_not wf,
          eval_ext wf fun t ht => valM_transfer gc₁ gc₂ sub (fun e he k y ey => by
            obtain ⟨c, ec, rfl⟩ := Option.map_eq_some_iff.mp ey
            exact ih c (gmw_comp ec) e he) ht]

theorem gdw_transferA_lt : ∀ (n : Nat) (w : GW), sizeOf w.1 < n → ∀ {x : Term}, Ty₁ x →
    (gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, ⟨v, hv⟩, hs, x, hx => by
    have ih : ∀ c, GVal.Comp c v → ∀ e, Ty₁ e → (gdw Ty₁ Nd exp e (toW c) ↔ gdw Ty₂ Nd exp e (toW c)) :=
      fun c cc e he => gdw_transferA_lt n (toW c) (by
        rw [toW_val (hv.comp cc)]; have := GVal.sizeOf_comp cc; simp only at hs; omega) he
    have notNode : ∀ {y}, Ty₁ y → y ∉ Nd → (gdw Ty₁ Nd exp y ⟨v, hv⟩ ↔ gdw Ty₂ Nd exp y ⟨v, hv⟩) := by
      intro y hy ny
      rcases gc₁.cases hy with rfl | mn | ⟨M, rfl, sM⟩
      · exact ⟨fun _ => gden_term (term_notin gc₂) v, fun _ => gden_term (term_notin gc₁) v⟩
      · exact absurd mn ny
      · exact gdw_mapA gc₁ gc₂ sub hv ih sM
    by_cases mx : x ∈ Nd
    · obtain ⟨he, ne⟩ := gc₁.expd x mx
      have := notNode he ne
      simp only [gdw] at this ⊢
      rw [gden_node mx ne, gden_node mx ne]
      exact this
    · exact notNode hx mx

/-- Membership in a type of a class included in another does not depend on which of the two classes gives the
semantics, whatever their function classes. -/
theorem gdw_transferA {x : Term} (hx : Ty₁ x) (w : GW) : gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w :=
  gdw_transferA_lt gc₁ gc₂ sub _ w (Nat.lt_succ_self _) hx

theorem gdw_transfer_map {M : List (Term × Term)} (sM : DescrC Fn₁ (TField Ty₁) (LF Ty₁) (MField Ty₁) M) (w : GW) :
    gdw Ty₁ Nd exp (.map M) w ↔ gdw Ty₂ Nd exp (.map M) w :=
  gdw_mapA gc₁ gc₂ sub w.2 (fun c _ _e he => gdw_transferA gc₁ gc₂ sub he (toW c)) sM

end

end Elixir.STTDescrProofsTest.Nest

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
    (group_exact_nil gc₁ gu₁).2, fun {x} h w => gdw_transferA gc₁ gc (fun h => h.1) h w,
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
  have ta := fun w => gdw_transferA gcH gc (fun h => h.1) (x := a) ⟨ha, hL a (by simp)⟩ w
  have tb := fun w => gdw_transferA gcH gc (fun h => h.1) (x := b) ⟨hb, hL b (by simp)⟩ w
  exact ⟨fun h w d => (tb w).mp (h w ((ta w).mpr d)), fun h w d => (tb w).mpr (h w ((ta w).mp d))⟩

end

section
variable {Fn : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty : Term → Prop} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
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

end

section
variable {Nd : List Term} {exp : Term → Term} {Ty : Term → Prop} {K : Nat} (gc : GClass FunTop Nd Ty exp K)
  (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T))
include gc tyT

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
  obtain ⟨T', t', sT⟩ := unfC_term (Fn := FunTop) e0_term (e0_shape no) rfl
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
