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


/-! The transfer of membership, by induction on the size of values. -/

section
variable {Fn₂ : Term → Prop} {Nd : List Term} {Ty₁ Ty₂ : Term → Prop} {exp : Term → Term} {K₁ K₂ : Nat}
  (gc₁ : GClass FunTop Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
include gc₁ gc₂ sub

theorem gdw_transfer_lt : ∀ (n : Nat) (w : GW), sizeOf w.1 < n → ∀ {x : Term}, Ty₁ x →
    (gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, ⟨v, hv⟩, hs, x, hx => by
    have ih : ∀ c, GVal.Comp c v → ∀ e, Ty₁ e → (gdw Ty₁ Nd exp e (toW c) ↔ gdw Ty₂ Nd exp e (toW c)) :=
      fun c cc e he => gdw_transfer_lt n (toW c) (by
        rw [toW_val (hv.comp cc)]; have := GVal.sizeOf_comp cc; simp only at hs; omega) he
    have mapCase : ∀ {M}, DescrC FunTop (TField Ty₁) (LF Ty₁) (MField Ty₁) M →
        (gdw Ty₁ Nd exp (.map M) ⟨v, hv⟩ ↔ gdw Ty₂ Nd exp (.map M) ⟨v, hv⟩) := by
      intro M sM
      rw [gdw_map_iff gc₁, gdw_map_iff gc₂]
      cases v with
      | bit i => exact Iff.rfl
      | atm t => exact Iff.rfl
      | fn k g =>
        show dn "fun" (mapLookup M (.atom "fun")) _ = Bool.true ↔ dn "fun" (mapLookup M (.atom "fun")) _ = Bool.true
        cases hl : mapLookup M (.atom "fun") with
        | none => simp only [dn_none]
        | some f =>
          have hf : f = funTopT := (fieldC_fun (sM.fields _ f hl) : FunTop f)
          subst hf
          rw [dn_funTop, dn_funTop]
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
    have notNode : ∀ {y}, Ty₁ y → y ∉ Nd → (gdw Ty₁ Nd exp y ⟨v, hv⟩ ↔ gdw Ty₂ Nd exp y ⟨v, hv⟩) := by
      intro y hy ny
      rcases gc₁.cases hy with rfl | mn | ⟨M, rfl, sM⟩
      · exact ⟨fun _ => gden_term (term_notin gc₂) v, fun _ => gden_term (term_notin gc₁) v⟩
      · exact absurd mn ny
      · exact mapCase sM
    by_cases mx : x ∈ Nd
    · obtain ⟨he, ne⟩ := gc₁.expd x mx
      have := notNode he ne
      simp only [gdw] at this ⊢
      rw [gden_node mx ne, gden_node mx ne]
      exact this
    · exact notNode hx mx

/-- Membership in a type of a class included in another does not depend on which of the two classes gives the
semantics. -/
theorem gdw_transfer_gen {x : Term} (hx : Ty₁ x) (w : GW) : gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w :=
  gdw_transfer_lt gc₁ gc₂ sub _ w (Nat.lt_succ_self _) hx

end

/-- Membership in a type of a class included in another does not depend on which of the two classes gives the
semantics. -/
theorem gdw_transfer {Nd : List Term} {Ty₁ Ty₂ : Term → Prop} {exp : Term → Term} {K₁ K₂ : Nat}
    (gc₁ : GClass FunTop Nd Ty₁ exp K₁) (gc₂ : GClass FunTop Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
    {x : Term} (hx : Ty₁ x) (w : GW) : gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w :=
  gdw_transfer_gen gc₁ gc₂ sub hx w

end Elixir.STTDescrProofsTest.Nest
