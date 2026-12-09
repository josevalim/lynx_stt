module

public import Erlang.program
public import RecGroupLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Function fields of arrows for the optimized operations. The types nested over a group whose function fields are
arrows between the types with arrows of a depth `dA` (`FA`): from depth `dA + 1` on they make semantic classes, their
checks are exact at the empty seen set (under a deep invariant covering them they are types with arrows, whose checks
are exact), so they give the function classes the optimized operations need (`FnOk`). -/

/-! Fields under other classes, given the deep invariant. -/

section
variable {E : Term → Prop} {N : Nat} {Lf : Term → Prop}

/-- Function types under the deep invariant are arrows between types under it. -/
theorem funA_hashD {f : Term} (hf : FunA E f) (h : HashD N Lf f) : FunA (fun e => E e ∧ HashD N Lf e) f := by
  obtain ⟨pos, R, rfl, ne, b, nk⟩ := hf
  have hR : HashD N Lf (.map R) := (hashD_tuple.mp h).1 _ (by simp)
  refine ⟨pos, R, rfl, ne, fun q v hv => (bdd_hashD (b q v hv) (hashD_of_lookup hR hv)).mono
    fun t ⟨⟨n, eq, k, args, ret, et, len, ha, hr⟩, ht⟩ => ?_, nk⟩
  subst et
  have hx := hashD_tuple3.mp ht
  exact ⟨n, eq, k, args, ret, rfl, len, fun a ma => ⟨ha a ma, hashD_list_mem hx.2.1 a ma⟩, ⟨hr, hx.2.2.1⟩⟩

/-- Maps under the deep invariant are maps over the fields of any classes their hashed fields belong to. -/
theorem descrC_conv {Fn Fn' E' : Term → Prop} {M : List (Term × Term)} (sM : DescrC Fn (TField E) (LF E) (MField E) M)
    (hM : HashD N Lf (.map M)) (hf : ∀ {x}, Fn x → HashD N Lf x → Fn' x) (he : ∀ {e}, E e → HashD N Lf e → E' e) :
    DescrC Fn' (TField E') (LF E') (MField E') M := by
  have s2 := descrC_hashD sM hM
  refine ⟨s2.keys, fun name w hw => ?_⟩
  have hw' := hashD_mapLookup (hashD_map.mp hM) hw
  rcases s2.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hf f hw'⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, l.mono fun _ => LLit.mono fun _ h => he h.1 h.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, OField.mono (fun _ => TLit.mono fun _ h => he h.1 h.2) t⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, OField.mono (fun _ => MLit.mono fun _ h => he h.1 h.2) m⟩))))

end

/-! Membership transfers between semantic classes with any function classes. -/

section
variable {V : Type} {den den' : Term → V → Prop}

theorem allows_congrOnFA {args : List Term} {ret : Term} {r : FunSem.Row V}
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

theorem valF_toWFA (E : Term → Prop) (Nd : List Term) (exp : Term → Term) {k : Nat} {g : List (FunSem.Row GVal)}
    (hv : GVal.WF (.fn k g)) :
    valF E (fun a x => gden E Nd exp x a) g = valF E (gdw E Nd exp) (g.map (rowMap toW)) := by
  rw [valF_map, valF_congr fun r mr x m t => agree_comp E Nd exp hv ⟨r, mr, m⟩ t]

theorem gdw_cgFA {Fn : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty : Term → Prop} {K : Nat}
    (gc : GClass Fn Nd Ty exp K) : DenCongr Ty (gdw Ty Nd exp) := fun ha ha' c => funext fun v => propext
  ⟨fun h => gdw_resp gc ha' ha (Lynx.Term.compare_eq_symm c) v h, fun h => gdw_resp gc ha ha' c v h⟩

section
variable {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {Ty₁ Ty₂ : Term → Prop} {exp : Term → Term} {K₁ K₂ : Nat}
  (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
include gc₁ gc₂ sub

/-- Maps over the fields of the first class hold the same values in both, given the values of their components. -/
theorem gdw_mapFA {v : GVal} (hv : GVal.WF v)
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
    rw [valF_toWFA _ _ _ hv, valF_toWFA _ _ _ hv]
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
        rw [valF_iff (gdw_cgFA gc₁) _ hargs hret, valF_iff (gdw_cgFA gc₂) _ (fun a ma => sub (hargs a ma)) (sub hret)]
        refine forall₂_congr fun r mr => ?_
        obtain ⟨r', mr', rfl⟩ := List.mem_map.mp mr
        refine (allows_congrOnFA fun x mx t mt => ?_).symm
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

theorem gdw_transferFA_lt : ∀ (n : Nat) (w : GW), sizeOf w.1 < n → ∀ {x : Term}, Ty₁ x →
    (gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, ⟨v, hv⟩, hs, x, hx => by
    have ih : ∀ c, GVal.Comp c v → ∀ e, Ty₁ e → (gdw Ty₁ Nd exp e (toW c) ↔ gdw Ty₂ Nd exp e (toW c)) :=
      fun c cc e he => gdw_transferFA_lt n (toW c) (by
        rw [toW_val (hv.comp cc)]; have := GVal.sizeOf_comp cc; simp only at hs; omega) he
    have notNode : ∀ {y}, Ty₁ y → y ∉ Nd → (gdw Ty₁ Nd exp y ⟨v, hv⟩ ↔ gdw Ty₂ Nd exp y ⟨v, hv⟩) := by
      intro y hy ny
      rcases gc₁.cases hy with rfl | mn | ⟨M, rfl, sM⟩
      · exact ⟨fun _ => gden_term (term_notin gc₂) v, fun _ => gden_term (term_notin gc₁) v⟩
      · exact absurd mn ny
      · exact gdw_mapFA gc₁ gc₂ sub hv ih sM
    by_cases mx : x ∈ Nd
    · obtain ⟨he, ne⟩ := gc₁.expd x mx
      have := notNode he ne
      simp only [gdw] at this ⊢
      rw [gden_node mx ne, gden_node mx ne]
      exact this
    · exact notNode hx mx

/-- Membership in a type of a class included in another does not depend on which of the two classes gives the
semantics, whatever their function classes. -/
theorem gdw_transferFA {x : Term} (hx : Ty₁ x) (w : GW) : gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w :=
  gdw_transferFA_lt gc₁ gc₂ sub _ w (Nat.lt_succ_self _) hx

end

/-! Nested types with more function fields. -/

section
variable {Fn Fn' : Term → Prop} {Nd L : List Term} {N : Nat}

theorem td_monoFA (h : ∀ {x}, Fn x → Fn' x) : ∀ {n : Nat} {x : Term}, TD Fn Nd L N n x → TD Fn' Nd L N n x
  | 0, _, ⟨hx, c⟩ => ⟨hx, c.imp id (Or.imp id fun ⟨M, e, sM⟩ => ⟨M, e, sM.mono_fun h⟩)⟩
  | _ + 1, _, Or.inl hx => Or.inl (td_monoFA h hx)
  | _ + 1, _, Or.inr ⟨M, e, sM⟩ => Or.inr ⟨M, e, (sM.mono_fun h).mono_el fun _ he => td_monoFA h he⟩

theorem td_monoNA {n n' : Nat} (le : n ≤ n') {x : Term} (h : TD Fn Nd L N n x) : TD Fn Nd L N n' x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le; exact td_le k h

theorem td_noneFA (n : Nat) : TD Fn Nd L N n (.map []) := by
  cases n with
  | zero => exact ⟨hashD_none, Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h,
      fun name w h => by simp [mapLookup] at h⟩⟩)⟩
  | succ n => exact Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩

theorem td_termFA (n : Nat) : TD Fn Nd L N n (.atom "term") := td_monoNA (Nat.zero_le n) ⟨hashD_atom, Or.inl rfl⟩

/-- The nested types of a depth are the top type, nodes, or maps over the fields of that depth. -/
theorem tdF_cases : ∀ {n : Nat} {x : Term}, TD Fn Nd L N n x → x = .atom "term" ∨ x ∈ Nd ∨
    ∃ M, x = .map M ∧ DescrC Fn (TField (TD Fn Nd L N n)) (LF (TD Fn Nd L N n)) (MField (TD Fn Nd L N n)) M
  | 0, _, ⟨_, c⟩ => c.imp id (Or.imp id fun ⟨M, e, sM⟩ => ⟨M, e, sM.mono_el fun _ h => e0_eld h⟩)
  | n + 1, _, Or.inl h => (tdF_cases h).imp id (Or.imp id fun ⟨M, e, sM⟩ =>
      ⟨M, e, sM.mono_el fun _ h => (Or.inl h : TD Fn Nd L N (n + 1) _)⟩)
  | n + 1, _, Or.inr ⟨M, e, sM⟩ => Or.inr (Or.inr ⟨M, e, sM.mono_el fun _ h => (Or.inl h : TD Fn Nd L N (n + 1) _)⟩)

end

/-- Arrows between the types with arrows of depth `dA`. -/
abbrev FA (Nd L : List Term) (N dA : Nat) : Term → Prop := FunA (TDA Nd L N dA)

section
variable {Nd L : List Term} {N dA : Nat}

/-- The types with arrows of depths up to `dA + 1` are nested types with arrows of depth `dA`. -/
theorem tda_tdFA : ∀ {n : Nat} {x : Term}, n ≤ dA + 1 → TDA Nd L N n x → TD (FA Nd L N dA) Nd L N n x
  | 0, _, _, h => td_monoFA (fun f => funTop_funA f) (show TDH Nd L N 0 _ from h).1
  | _ + 1, _, hn, Or.inl h => Or.inl (tda_tdFA (by omega) h)
  | _ + 1, _, hn, Or.inr ⟨⟨M, e, sM⟩, _⟩ => Or.inr ⟨M, e,
      (sM.mono_fun fun f => FunA.mono (fun _ h => tda_mono (by omega) h) f).mono_el fun _ h => tda_tdFA (by omega) h⟩

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp) (dA : Nat)
include g no

theorem tda_cn {x : Term} (h : TDA Nd L N dA x) : CN Nd L N dA x := (gclassA g no dA).choose_spec.2 h

/-- Nested types with arrows of depth `dA` run their checks as nested types of a larger depth. -/
theorem tdFA_cn : ∀ {n : Nat} {x : Term}, TD (FA Nd L N dA) Nd L N n x → CN Nd L N (dA + 1 + n) x
  | 0, _, h => by
    obtain ⟨-, c⟩ := (show ELd (FA Nd L N dA) Nd L N _ from h)
    show GT Nd (CN Nd L N dA) _
    rcases c with rfl | mn | ⟨M, rfl, sM⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl mn)
    · exact Or.inr (Or.inr ⟨M, rfl, descr_nestFields ((sM.mono_fun fun f =>
        FunA.mono (fun _ h => tda_cn g no dA h) f).mono_el fun _ h => e0_cn g dA h)⟩)
  | n + 1, _, Or.inl h => cn_succ g (tdFA_cn h)
  | n + 1, _, Or.inr ⟨M, e, sM⟩ => by
    subst e
    exact Or.inr (Or.inr ⟨M, rfl, descr_nestFields ((sM.mono_fun fun f =>
      FunA.mono (fun _ h => cn_le g (Nat.le_trans (Nat.le_add_right dA 1) (Nat.le_add_right (dA + 1) n))
        (tda_cn g no dA h)) f).mono_el fun _ h => tdFA_cn h)⟩)

/-- Nested types with arrows other than the top type unfold to maps over the fields of their depth. -/
theorem tdFA_unf : ∀ {n : Nat} {a : Term}, TD (FA Nd L N dA) Nd L N n a → a ≠ .atom "term" →
    UnfC (FA Nd L N dA) (TD (FA Nd L N dA) Nd L N n) a
  | 0, a, h, nt => by
    obtain ⟨ha, c⟩ := (show ELd (FA Nd L N dA) Nd L N a from h)
    rcases c with rfl | mn | ⟨M, rfl, sM⟩
    · exact absurd rfl nt
    · obtain ⟨T, term, sT⟩ := unfC_term (Fn := FunTop) (e0_term g) (e0_shape no) rfl
      obtain ⟨A, uA, sA⟩ := eld0_unfC g no ⟨ha, Or.inr (Or.inl mn)⟩ nt
      exact ⟨A, uA, (sA.mono_fun fun f => funTop_funA f).mono_el fun _ h => e0_eld h⟩
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM.mono_el fun _ h => e0_eld h⟩
  | n + 1, a, Or.inl h, nt => by
    obtain ⟨A, uA, sA⟩ := tdFA_unf h nt
    exact ⟨A, uA, sA.mono_el fun _ h => (Or.inl h : TD (FA Nd L N dA) Nd L N (n + 1) _)⟩
  | n + 1, a, Or.inr ⟨M, e, sM⟩, _ => by
    subst e
    exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM.mono_el fun _ h => (Or.inl h : TD (FA Nd L N dA) Nd L N (n + 1) _)⟩

omit g in
theorem tdFA_shape {n : Nat} {a : Term} (h : TD (FA Nd L N dA) Nd L N n a) :
    a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a := by
  rcases tdF_cases h with rfl | mn | ⟨M, rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (no.shape a mn))
  · exact Or.inr (Or.inl ⟨M, rfl⟩)

omit g in
theorem tdFA_ne_none {n : Nat} {a : Term} (h : TD (FA Nd L N dA) Nd L N n a) (nt : a ≠ .atom "term")
    (ne : a ≠ .map []) : Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := by
  rcases tdF_cases h with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn; exact triple_ne_none
  · exact map_ne_none fun e => ne (by rw [e])

/-- From depth `dA + 1` on, the nested types with arrows of depth `dA` make a semantic class. -/
theorem tdFA_gclass (C : Nat) (hC : dA ≤ C) : ∃ K, GClass (FA Nd L N dA) Nd (TD (FA Nd L N dA) Nd L N (C + 1)) exp K := by
  obtain ⟨K₂, cn⟩ := cn_classOk g (dA + 1 + (C + 1))
  have hK := g.hK
  have et : TD (FA Nd L N dA) Nd L N C (.atom "term") := td_termFA C
  have sh := fun {a} (h : TD (FA Nd L N dA) Nd L N C a) => tdFA_shape no dA h
  have fc : FunCOps 1 (FA Nd L N dA) True := (funA_class (E := TDA Nd L N dA)).ops
  have ftop : FA Nd L N dA funTopT := funA_top
  have up : ∀ {x}, TD (FA Nd L N dA) Nd L N C x → TD (FA Nd L N dA) Nd L N (C + 1) x := fun h => Or.inl h
  have sub : ∀ {x}, TD (FA Nd L N dA) Nd L N (C + 1) x → CN Nd L N (dA + 1 + (C + 1)) x := fun h => tdFA_cn g no dA h
  have unf : ∀ {a}, TD (FA Nd L N dA) Nd L N (C + 1) a → a ≠ .atom "term" →
      UnfC (FA Nd L N dA) (TD (FA Nd L N dA) Nd L N C) a := by
    intro a h nt
    rcases h with h | ⟨M, rfl, sM⟩
    · exact tdFA_unf g no dA h nt
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩
  have ne : ∀ {a}, TD (FA Nd L N dA) Nd L N (C + 1) a → a ≠ .atom "term" → a ≠ .map [] →
      Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := fun h nt ne => tdFA_ne_none no dA h nt ne
  have inter : ∀ {a b}, TD (FA Nd L N dA) Nd L N (C + 1) a → TD (FA Nd L N dA) Nd L N (C + 1) b → ∃ c,
      TD (FA Nd L N dA) Nd L N (C + 1) c ∧
      ∀ m, K₂ + 3 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
    intro a b ha hb
    obtain ⟨c, -, run⟩ := cn.ops.inter (sub ha) (sub hb)
    refine ⟨c, ?_, fun m hm => run m (by omega)⟩
    rcases closed_inter (K := K₂ + 3) et sh fc (by omega) (unf ha) (unf hb)
      (fun m hm => run m (by omega)) with rfl | rfl | mc
    · exact ha
    · exact hb
    · exact Or.inr mc
  refine ⟨K₂ + 3, {
    fn := ⟨fc, ftop, fun f => FunA.mono (fun _ h => td_monoNA (by omega) (tda_tdFA (n := dA) (by omega) h)) f⟩
    shape := no.shape
    distinct := no.distinct
    expd := fun n mn => ⟨td_monoNA (Nat.zero_le _) (td_monoFA (fun f => funTop_funA f) (no.expd n mn).1),
      (no.expd n mn).2⟩
    run := no.run
    cases := fun {x} h => tdF_cases h
    node := fun n mn => td_monoNA (Nat.zero_le _) (show TD (FA Nd L N dA) Nd L N 0 n from
      ⟨(g.nodes n mn).2.2.1, Or.inr (Or.inl mn)⟩)
    hK := by omega
    inter := inter
    union := fun {a b} ha hb => by
      obtain ⟨c, -, run⟩ := cn.fops.union (sub ha) (sub hb)
      refine ⟨c, ?_, fun m hm => run m (by omega)⟩
      rcases closed_union (K := K₂ + 3) et sh fc (by omega) (unf ha) (unf hb) (ne ha) (ne hb)
        (fun m hm => run m (by omega)) with rfl | rfl | rfl | mc
      · exact ha
      · exact hb
      · exact up et
      · exact Or.inr mc
    diff := fun {a b} ha hb => by
      obtain ⟨c, -, run⟩ := cn.dops.diff (sub ha) (sub hb)
      refine ⟨c, ?_, fun m hm => run m (by omega)⟩
      rcases closed_diff (K := K₂ + 3) et sh fc ftop (by omega) (unf ha) (unf hb)
        (fun m hm => run m (by omega)) with rfl | rfl | mc
      · exact ha
      · exact up et
      · exact Or.inr mc
    ops := ElemOk.restrict (cn.ops.mono (by omega)) sub (up et) (td_noneFA _) inter
    jops := ElemDisj.restrict (cn.jops.mono (by omega)) sub
    tail := fun {e} he => by
      obtain ⟨e', run, mc⟩ := closed_tail et sh ftop (unf he)
      exact ⟨e', fun m hm => run m (by omega), Or.inr mc⟩ }⟩

end

/-! Classes under another deep invariant. -/

section
variable {Nd L' : List Term} {N' K' : Nat} {exp : Term → Term} {Fn₁ : Term → Prop} {Ty₁ : Term → Prop} {K₁ : Nat}
  (g' : GroupOk Nd L' N' K') (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁)
include g' gc₁

theorem exp_hashFA {nd : Term} (mn : nd ∈ Nd) : HashD N' (· ∈ L') (exp nd) := by
  obtain ⟨-, -, -, r, run, hr, -⟩ := g'.nodes nd mn
  have := (run 3 (Nat.le_refl _)).symm.trans (gc₁.run nd mn 3 (Nat.le_refl _)); cases this; exact hr

theorem hu_andFA {x : Term} (h : Ty₁ x ∧ HashD N' (· ∈ L') x) : HU N' L' x := by
  refine ⟨h.2, fun nt => ?_⟩
  obtain ⟨A, uA, sA, -⟩ := eld_unf gc₁ h.1 nt
  refine ⟨A, uA, ?_, sA.static, fun ne => eld_ne_none gc₁ h.1 nt ne⟩
  rcases uA 3 (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x', y, z, e⟩, r, ra, rr⟩
  · exact absurd e nt
  · subst e; exact h.2
  · have mn : x ∈ Nd := by
      rcases gc₁.cases h.1 with h' | h' | ⟨M, h', -⟩
      · rw [e] at h'; cases h'
      · exact h'
      · rw [e] at h'; cases h'
    have er := ra.symm.trans (gc₁.run x mn 3 (Nat.le_refl _)); cases er
    rcases rr with ⟨-, ta⟩ | rr
    · exact g'.term A ta
    · rw [← rr]; exact exp_hashFA g' gc₁ mn

/-- The types of a semantic class under a deep invariant make a semantic class, whose function fields are arrows
between its types. -/
theorem gclass_andFA
    (fx : ∀ {f}, Fn₁ f → HashD N' (· ∈ L') f → FunA (fun e => Ty₁ e ∧ HashD N' (· ∈ L') e) f) :
    GClass (FunA (fun e => Ty₁ e ∧ HashD N' (· ∈ L') e)) Nd (fun x => Ty₁ x ∧ HashD N' (· ∈ L') x) exp K₁ := by
  have hK := gc₁.hK
  have inter : ∀ {a b}, (Ty₁ a ∧ HashD N' (· ∈ L') a) → (Ty₁ b ∧ HashD N' (· ∈ L') b) →
      ∃ c, (Ty₁ c ∧ HashD N' (· ∈ L') c) ∧ ∀ m, K₁ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := fun ha hb =>
    let ⟨c, hc, run⟩ := gc₁.inter ha.1 hb.1
    ⟨c, ⟨hc, hu_inter g'.hN g'.leaf hK (hu_andFA g' gc₁ ha) (hu_andFA g' gc₁ hb) run⟩, run⟩
  exact {
    fn := funA_class
    shape := gc₁.shape
    distinct := gc₁.distinct
    expd := fun nd mn => ⟨⟨(gc₁.expd nd mn).1, exp_hashFA g' gc₁ mn⟩, (gc₁.expd nd mn).2⟩
    run := gc₁.run
    cases := fun {x} h => by
      rcases gc₁.cases h.1 with h' | h' | ⟨M, rfl, sM⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨M, rfl, descrC_conv sM h.2 (fun f hf => fx f hf) fun he hh => ⟨he, hh⟩⟩)
    node := fun nd mn => ⟨gc₁.node nd mn, (g'.nodes nd mn).2.2.1⟩
    hK := hK
    inter := inter
    union := fun ha hb =>
      let ⟨c, hc, run⟩ := gc₁.union ha.1 hb.1
      ⟨c, ⟨hc, hu_union g'.hN g'.leaf hK (hu_andFA g' gc₁ ha) (hu_andFA g' gc₁ hb) run⟩, run⟩
    diff := fun ha hb =>
      let ⟨c, hc, run⟩ := gc₁.diff ha.1 hb.1
      ⟨c, ⟨hc, hu_diff g'.hN g'.leaf g'.term hK (hu_andFA g' gc₁ ha) (hu_andFA g' gc₁ hb) run⟩, run⟩
    ops := ElemOk.restrict gc₁.ops (fun h => h.1) ⟨gc₁.ops.term, .atom _⟩ ⟨gc₁.ops.none, hashD_none⟩ inter
    jops := ElemDisj.restrict gc₁.jops (fun h => h.1)
    tail := fun {e} he => by
      obtain ⟨e', run, he'⟩ := gc₁.tail he.1
      refine ⟨e', run, he', ?_⟩
      by_cases te : e = .atom "term"
      · subst te
        obtain ⟨T, rT, -⟩ := tail_term
        have := (run K₁ (Nat.le_refl _)).symm.trans (rT _); cases this
        exact g'.tail T rT
      · obtain ⟨A, uA, hA, -, -⟩ := (hu_andFA g' gc₁ he).2 te
        have := (run K₁ (Nat.le_refl _)).symm.trans (tail_unf_run (uA K₁ hK) te); cases this
        exact hashD_map.mpr ((hashD_map.mp hA).sub fun _ me => (List.mem_filter.mp me).1) }

/-- Types of a semantic class under a deep invariant hold the same values in any semantic class holding them under
it. -/
theorem gdw_convFA
    (fx : ∀ {f}, Fn₁ f → HashD N' (· ∈ L') f → FunA (fun e => Ty₁ e ∧ HashD N' (· ∈ L') e) f)
    {Fn₂ Ty₂ : Term → Prop} {K₂ : Nat} (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂)
    (conv : ∀ {x}, Ty₁ x → HashD N' (· ∈ L') x → Ty₂ x) {x : Term} (h₁ : Ty₁ x) (hx : HashD N' (· ∈ L') x)
    (w : GW) : gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w :=
  ((gdw_transferFA (gclass_andFA g' gc₁ fx) gc₁ (fun h => h.1) ⟨h₁, hx⟩ w).symm).trans
    (gdw_transferFA (gclass_andFA g' gc₁ fx) gc₂ (fun h => conv h.1 h.2) ⟨h₁, hx⟩ w)

end

/-! Types with arrows under another deep invariant. -/

section
variable {Nd L L' : List Term} {N N' : Nat}

/-- Types with arrows are types with arrows under any deep invariant they satisfy. -/
theorem tda_rehash : ∀ {n : Nat} {x : Term}, TDA Nd L N n x → HashD N' (· ∈ L') x → TDA Nd L' N' n x
  | 0, x, h, hx => by
    obtain ⟨⟨-, c⟩, -⟩ := (show TDH Nd L N 0 x from h)
    refine tda_zero ⟨hx, ?_⟩
    rcases c with rfl | mn | ⟨M, rfl, sM⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl mn)
    · exact Or.inr (Or.inr ⟨M, rfl, descrC_conv sM hx (fun f _ => f) fun he hh => ⟨hh, he.2⟩⟩)
  | n + 1, x, Or.inl h, hx => Or.inl (tda_rehash h hx)
  | n + 1, x, Or.inr ⟨⟨M, e, sM⟩, _⟩, hx => by
    subst e
    exact tda_map (descrC_conv sM hx (fun f hf => FunA.mono (fun _ h => tda_rehash h.1 h.2) (funA_hashD f hf))
      fun he hh => tda_rehash he hh) hx

/-- Nested types with arrows of depth `dA` are types with arrows under any deep invariant they satisfy. -/
theorem tdFA_rehash {dA : Nat} : ∀ {n : Nat} {x : Term}, TD (FA Nd L N dA) Nd L N n x → HashD N' (· ∈ L') x →
    TDA Nd L' N' (dA + 1 + n) x
  | 0, x, h, hx => by
    obtain ⟨-, c⟩ := (show ELd (FA Nd L N dA) Nd L N x from h)
    rcases c with rfl | mn | ⟨M, rfl, sM⟩
    · exact tda_term _
    · exact tda_mono (Nat.zero_le _) (tda_zero ⟨hx, Or.inr (Or.inl mn)⟩)
    · exact tda_map (descrC_conv sM hx (fun f hf => FunA.mono (fun _ h => tda_rehash h.1 h.2) (funA_hashD f hf))
        fun he hh => tda_mono (Nat.zero_le _) (tda_zero (e0_eld ⟨hh, he.2⟩))) hx
  | n + 1, x, Or.inl h, hx => tda_le 1 (tdFA_rehash h hx)
  | n + 1, x, Or.inr ⟨M, e, sM⟩, hx => by
    subst e
    exact tda_map (descrC_conv sM hx (fun f hf => FunA.mono (fun _ h => tda_mono
      (Nat.le_trans (Nat.le_add_right dA 1) (Nat.le_add_right (dA + 1) n)) (tda_rehash h.1 h.2)) (funA_hashD f hf))
      fun he hh => tdFA_rehash he hh) hx

end

/-! The checks of the nested types with arrows are exact at the empty seen set. -/

/-- Groups with deep invariants covering any given terms, under which the group terminates, its nodes expand, and the
arrows of its literals have domains under the invariant. -/
def ACov (Nd : List Term) (exp : Term → Term) : Prop :=
  ∀ extra : List Term, ∃ L N, GroupOk Nd L N 3 ∧ NodesOk FunTop Nd L N exp ∧ DomClosed N L ∧
    ∀ t ∈ extra, HashD N (· ∈ L) t

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

theorem staticFA {a : Term} (ha : Ty a) : Static a := by
  rcases gc.cases ha with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (gc.shape a mn))
  · exact Or.inr (Or.inl ⟨M, rfl, sM.static⟩)

variable (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T))
include tyT

theorem unf_inFA {a : Term} {A : List (Term × Term)} (ha : Ty a) (uA : ∀ m, 3 ≤ m → Unf (D m) a A) : Ty (.map A) := by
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

theorem elemFunFA : ElemFun Ty (K + 3) := by
  have hK := gc.hK
  refine elemFun_of (fun ha => (staticFA gc ha).g) gc.union gc.ops gc.jops fun {a} ha nt => ?_
  obtain ⟨A, uA, sA, -⟩ := eld_unf gc ha nt
  exact ⟨A, fun m hm => uA m (by omega), unf_inFA gc tyT ha uA, sA.static⟩

end

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (acov : ACov Nd exp) {dA C : Nat} {Ty : Term → Prop}
  {K : Nat} (gc : GClass (FA Nd L N dA) Nd Ty exp K) (hT : ∀ {x}, Ty x → TD (FA Nd L N dA) Nd L N C x)
  (hB : ∀ {x}, TD (FA Nd L N dA) Nd L N (dA + 1) x → Ty x)
include acov gc hT hB

/-- Under a deep invariant covering given types of the class, they are exact types with arrows holding the same
values. -/
theorem exactAt_FA (extra : List Term) (hx : ∀ t ∈ extra, Ty t) : ∃ (L' : List Term) (N' K' : Nat),
    (∀ t ∈ extra, TDA Nd L' N' (dA + 1 + C) t ∧
      ∀ w, gdw Ty Nd exp t w ↔ gdw (TDA Nd L' N' (dA + 1 + C)) Nd exp t w) ∧
    ExactA Nd L' N' (dA + 1 + C) exp (dA + 1 + C) K' [] := by
  obtain ⟨L', N', g', no', dc', hc⟩ := acov extra
  obtain ⟨K', ex⟩ := claim_all g' no' dc' (dA + 1 + C) (Nat.le_refl _)
  obtain ⟨KA, gcA, -⟩ := gclassA g' no' (dA + 1 + C)
  have fx : ∀ {f}, FA Nd L N dA f → HashD N' (· ∈ L') f → FunA (fun e => Ty e ∧ HashD N' (· ∈ L') e) f :=
    fun f hf => FunA.mono (fun e h => ⟨hB (td_monoNA (Nat.le_succ _) (tda_tdFA (Nat.le_succ _) h.1)), h.2⟩)
      (funA_hashD f hf)
  exact ⟨L', N', K', fun t mt => ⟨tdFA_rehash (hT (hx t mt)) (hc t mt),
    fun w => gdw_convFA g' gc fx gcA (fun h hh => tdFA_rehash (hT h) hh) (hx t mt) (hc t mt) w⟩,
    ex [] (invA_nil _)⟩

theorem empty_nilFA {a : Term} (ha : Ty a) {m : Nat} (hm : K ≤ m) {b : Bool}
    (run : Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom b)) :
    b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp a w := by
  obtain ⟨L', N', K', hx, ex⟩ := exactAt_FA acov gc hT hB [a] (by simpa using ha)
  obtain ⟨ta, tr⟩ := hx a (by simp)
  obtain ⟨b', run'⟩ := gc.ops.empty ha []
  have e := (run' m hm).symm.trans run
  have e' : b' = b := by cases b <;> cases b' <;> simp_all [boolAtom]
  subst e'
  rw [ex.1.empty ta rfl (Nat.le_max_right K K') (run' _ (Nat.le_max_left K K'))]
  exact forall_congr' fun w => not_congr (tr w).symm

theorem sub2FA {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w := by
  obtain ⟨L', N', K', hx, ex⟩ := exactAt_FA acov gc hT hB [a, b] (by simp [ha, hb])
  obtain ⟨ta, tra⟩ := hx a (by simp)
  obtain ⟨tb, trb⟩ := hx b (by simp)
  obtain ⟨s', run'⟩ := gc.ops.gsub ha hb []
  rw [sub2_eq] at run
  have e := (run' m hm).symm.trans run
  have e' : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
  subst e'
  rw [ex.2.2 ta tb (Nat.le_max_right K K') (run' _ (Nat.le_max_left K K'))]
  exact forall_congr' fun w => imp_congr (tra w).symm (trb w).symm

variable (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T))
include tyT

theorem disj2FA {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K + 15 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w → False := by
  have hK := gc.hK
  have tt := fun w => gden_term (E := Ty) (exp := exp) (term_notin gc) w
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
      exact empty_nilFA acov gc hT hB hc (by omega) r
    · rw [empty1_map] at r
      exact empty_nilFA acov gc hT hB hc (by omega) r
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
    rcases staticFA gc hc with rfl | ⟨Z, rfl, sZ⟩ | ⟨k, x, S, rfl⟩
    · cases e
    · cases e; exact sZ
    · cases e
  rw [disj2_unf _ (uA m (by omega)) (uB m (by omega)) ta tb (stat ha) (stat hb) sA.static sB.static,
    disj2_maps _ sA.static sB.static] at run
  have hA := unf_inFA gc tyT ha uA
  have hB' := unf_inFA gc tyT hb uB
  obtain ⟨L', N', K', hx, ex⟩ := exactAt_FA acov gc hT hB [.map A, .map B] (by simp [hA, hB'])
  obtain ⟨tA, trA⟩ := hx (.map A) (by simp)
  obtain ⟨tB, trB⟩ := hx (.map B) (by simp)
  obtain ⟨s', run'⟩ := gc.jops.disj hA hB' []
  have e := (run' m (by omega)).symm.trans run
  have e' : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
  subst e'
  rw [ex.2.1.disj tA tB rfl (Nat.le_max_right (K + 3) K') (run' _ (Nat.le_max_left (K + 3) K'))]
  constructor
  · intro h w da db
    exact h w ((trA w).mp ((eA w).mp da)) ((trB w).mp ((eB w).mp db))
  · intro h w da db
    exact h w ((eA w).mpr ((trA w).mpr da)) ((eB w).mpr ((trB w).mpr db))

/-- The facts the optimized operations need hold of the semantic classes of nested types with arrows, between depth
`dA + 1` and some depth. -/
theorem optBaseFA : OptBase Ty GW (gdw Ty Nd exp) (K + 15) where
  term := gc.ops.term
  den_term := fun w => gden_term (term_notin gc) w.1
  static := fun ha => staticFA gc ha
  inhabited := ⟨⟨GVal.atm .nil, wf_atm _⟩⟩
  resp := fun he he' c d => gdw_resp gc he he' c _ d
  union := fun ha hb => let ⟨c, hc, run, sem⟩ := eld_union gc ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  inter := fun ha hb => let ⟨c, hc, run, sem⟩ := eld_inter gc ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  diff := fun ha hb => let ⟨c, hc, run, sem⟩ := eld_diff gc ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  empty := fun {a} S ha => by
    obtain ⟨b, run⟩ := gc.ops.empty ha S
    exact ⟨b, fun m hm => run m (by omega), fun hS => by
      subst hS; exact empty_nilFA acov gc hT hB ha (Nat.le_refl _) (run _ (Nat.le_refl _))⟩
  sub := fun {a b} ha hb => by
    obtain ⟨s, run⟩ := (elemFunFA gc tyT).sub ha hb
    exact ⟨s, fun m hm => run m (by omega),
      fun h => (sub2FA acov gc hT hB ha hb (m := K + 15) (by omega) (run _ (by omega))).mp h⟩
  disj := fun {a b} ha hb => by
    obtain ⟨s, run⟩ := (elemFunFA gc tyT).disj ha hb
    exact ⟨s, fun m hm => run m (by omega),
      fun h => (disj2FA acov gc hT hB tyT ha hb (Nat.le_refl _) (run _ (by omega))).mp h⟩
  esub := fun S ha hb => let ⟨s, run⟩ := gc.ops.sub ha hb S; ⟨s, fun m hm => run m (by omega)⟩
  gsub := fun S ha hb => let ⟨s, run⟩ := gc.ops.gsub ha hb S; ⟨s, fun m hm => run m (by omega)⟩
  none := gc.ops.none
  pos := by omega

end

/-- Arrows between the types with arrows of a depth `dA` are a function class the optimized operations handle, from
depth `dA + 1` on. -/
theorem fnOk_FA {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
    (no : NodesOk FunTop Nd L N exp) (acov : ACov Nd exp) (dA : Nat) : FnOk (FA Nd L N dA) Nd L N exp (dA + 1) where
  ops := (funA_class (E := TDA Nd L N dA)).ops
  top := funA_top
  gc := fun C hC => by
    obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
    exact tdFA_gclass g no dA c (by omega)
  base := fun gc hT hB tyT => optBaseFA acov gc hT hB tyT

/-- The groups of contractive equations without function constructors have deep invariants covering any terms. -/
theorem acov_env {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) : ACov (groupNodes k S A n) nodeExp := fun extra => by
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  exact ⟨L₀ ++ domLits L₀, N, g, nodesOk_of env hn dis g, dc,
    fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt)⟩

/-! Semantic classes with exact checks at the empty seen set, for gradual types over them. -/

/-- A semantic class of a group whose checks with no seen set are exact, from call depth `K`. -/
structure SPkg (Fn : Term → Prop) (Nd : List Term) (Ty : Term → Prop) (exp : Term → Term) (K : Nat) : Prop where
  gc : GClass Fn Nd Ty exp K
  tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)
  empty : ∀ {a : Term} {m : Nat} {b : Bool}, Ty a → K ≤ m →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom b) →
    (b = Bool.true ↔ ∀ w, ¬gdw Ty Nd exp a w)
  esub : ∀ {a b : Term} {m : Nat} {s : Bool}, Ty a → Ty b → K ≤ m →
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w)
  sub3 : ∀ {a b : Term} {m : Nat} {s : Bool}, Ty a → Ty b → K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
    (s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w)

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (acov : ACov Nd exp) {dA C : Nat} {Ty : Term → Prop}
  {K : Nat} (gc : GClass (FA Nd L N dA) Nd Ty exp K) (hT : ∀ {x}, Ty x → TD (FA Nd L N dA) Nd L N C x)
  (hB : ∀ {x}, TD (FA Nd L N dA) Nd L N (dA + 1) x → Ty x)
include acov gc hT hB

theorem sub3FA {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w :=
  sub2FA acov gc hT hB ha hb hm (by rw [sub2_eq]; exact run)

theorem esubFA {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map []) = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w := by
  obtain ⟨L', N', K', hx, ex⟩ := exactAt_FA acov gc hT hB [a, b] (by simp [ha, hb])
  obtain ⟨ta, tra⟩ := hx a (by simp)
  obtain ⟨tb, trb⟩ := hx b (by simp)
  obtain ⟨s', run'⟩ := gc.ops.sub ha hb []
  have e := (run' m hm).symm.trans run
  have e' : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
  subst e'
  rw [ex.1.sub ta tb rfl (Nat.le_max_right K K') (run' _ (Nat.le_max_left K K'))]
  exact forall_congr' fun w => imp_congr (tra w).symm (trb w).symm

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp) (acov : ACov Nd exp)
include g no acov

/-- The nested types with arrows of depth `dA` of any depth from `dA + 1` on make a semantic class with exact
checks at the empty seen set. -/
theorem spkg_FA (dA C : Nat) : ∃ K, SPkg (FA Nd L N dA) Nd (TD (FA Nd L N dA) Nd L N (dA + 1 + C)) exp K := by
  obtain ⟨K, gc⟩ := tdFA_gclass g no dA (dA + C) (by omega)
  have e : dA + C + 1 = dA + 1 + C := by omega
  rw [e] at gc
  have hB : ∀ {x}, TD (FA Nd L N dA) Nd L N (dA + 1) x → TD (FA Nd L N dA) Nd L N (dA + 1 + C) x :=
    fun h => td_monoNA (by omega) h
  exact ⟨K, gc, fun T t => td_monoFA (fun f => funTop_funA f) (td_tyT g no _ T t),
    fun ha hm run => empty_nilFA acov gc id hB ha hm run,
    fun ha hb hm run => esubFA acov gc id hB ha hb hm run,
    fun ha hb hm run => sub3FA acov gc id hB ha hb hm run⟩

omit acov in
/-- The types with arrows of a depth are nested types with arrows of that depth, of any larger depth, holding the
same values. -/
theorem tda_liftFA {d C K : Nat} (gc : GClass (FA Nd L N d) Nd (TD (FA Nd L N d) Nd L N (d + 1 + C)) exp K)
    {x : Term} (hx : TDA Nd L N d x) :
    TD (FA Nd L N d) Nd L N (d + 1 + C) x ∧
      ∀ w, gdw (TDA Nd L N d) Nd exp x w ↔ gdw (TD (FA Nd L N d) Nd L N (d + 1 + C)) Nd exp x w := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d
  have sub : ∀ {y}, TDA Nd L N d y → TD (FA Nd L N d) Nd L N (d + 1 + C) y :=
    fun h => td_monoNA (by omega) (tda_tdFA (Nat.le_succ d) h)
  exact ⟨sub hx, fun w => gdw_transferFA gcA gc sub hx w⟩

end

end Elixir.STTDescrProofsTest.Nest
