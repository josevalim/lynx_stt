module

public import Erlang.program
public import RecOptMap

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The nested types over a group whose map literals only hold the top and empty types, at every depth, are closed
under the optimized operations: the results of the optimized unions, intersections and differences of such types are
such types again (one depth deeper). They are the first level of the map-literal stratification of the optimized
difference: the leveled operations of the literal elements of the maps of depth-0 types. -/

/-- The nested types over a group whose map literals hold only the top and empty types, by depth: the group's own types
without map literals at depth zero, and maps whose tuple and list literals hold types of the depth below and whose map
literals hold the top and empty types. -/
def TDN (Nd L : List Term) (N : Nat) : Nat → Term → Prop
  | 0 => OM Nd L N
  | n + 1 => fun x => TDN Nd L N n x ∨ MapC2 FunTop (TDN Nd L N n) TN x

/-- A class whose types are among the types of a semantic class, closed under the plain operations, is a semantic
class. -/
theorem gclass_restrict {Nd : List Term} {exp : Term → Term} {Ty P : Term → Prop} {K : Nat}
    (gc : GClass FunTop Nd Ty exp K) (sub : ∀ {x}, P x → Ty x) (pt : P (.atom "term")) (pn : P (.map []))
    (pnode : ∀ n ∈ Nd, P n) (pexp : ∀ n ∈ Nd, P (exp n))
    (cases : ∀ {x}, P x → x = .atom "term" ∨ x ∈ Nd ∨
      ∃ M, x = .map M ∧ DescrC FunTop (TField P) (LF P) (MField P) M)
    (inter : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      P c)
    (union : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) → P c)
    (diff : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) →
      P c)
    (tail : ∀ {e e'}, P e → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') → P e') :
    GClass FunTop Nd P exp K := by
  have inter' : ∀ {a b}, P a → P b → ∃ c, P c ∧ ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := fun ha hb =>
    let ⟨c, _, run⟩ := gc.inter (sub ha) (sub hb)
    ⟨c, inter ha hb run, run⟩
  exact {
    fn := funTop_class
    shape := gc.shape
    distinct := gc.distinct
    expd := fun nd mn => ⟨pexp nd mn, (gc.expd nd mn).2⟩
    run := gc.run
    cases := cases
    node := pnode
    hK := gc.hK
    inter := inter'
    union := fun ha hb => let ⟨c, _, run⟩ := gc.union (sub ha) (sub hb); ⟨c, union ha hb run, run⟩
    diff := fun ha hb => let ⟨c, _, run⟩ := gc.diff (sub ha) (sub hb); ⟨c, diff ha hb run, run⟩
    ops := ElemOk.restrict gc.ops sub pt pn inter'
    jops := ElemDisj.restrict gc.jops sub
    tail := fun he => let ⟨e', run, _⟩ := gc.tail (sub he); ⟨e', run, tail he run⟩ }

/-- The facts the optimized operations need hold of any semantic subclass of a class that has them (closed under
the plain operations from a lower call depth), for the same values. -/
theorem OptBase.restrictG {Nd : List Term} {exp : Term → Term} {Ty Tm : Term → Prop} {V : Type} {den : Term → V → Prop}
    {K Km : Nat} (ef : OptBase Ty V den K) (gcm : GClass FunTop Nd Tm exp Km) (sub : ∀ {a}, Tm a → Ty a)
    (le : Km ≤ K) : OptBase Tm V den K where
  term := gcm.ops.term
  den_term := ef.den_term
  static := fun h => ef.static (sub h)
  inhabited := ef.inhabited
  resp := fun he he' c d => ef.resp (sub he) (sub he') c d
  union := fun ha hb => by
    obtain ⟨c, hc, run⟩ := gcm.union ha hb
    obtain ⟨c', -, run', sem⟩ := ef.union (sub ha) (sub hb)
    have e := (run K le).symm.trans (run' K (Nat.le_refl _)); cases e
    exact ⟨c, hc, run', sem⟩
  inter := fun ha hb => by
    obtain ⟨c, hc, run⟩ := gcm.inter ha hb
    obtain ⟨c', -, run', sem⟩ := ef.inter (sub ha) (sub hb)
    have e := (run K le).symm.trans (run' K (Nat.le_refl _)); cases e
    exact ⟨c, hc, run', sem⟩
  diff := fun ha hb => by
    obtain ⟨c, hc, run⟩ := gcm.diff ha hb
    obtain ⟨c', -, run', sem⟩ := ef.diff (sub ha) (sub hb)
    have e := (run K le).symm.trans (run' K (Nat.le_refl _)); cases e
    exact ⟨c, hc, run', sem⟩
  empty := fun S h => ef.empty S (sub h)
  sub := fun ha hb => ef.sub (sub ha) (sub hb)
  disj := fun ha hb => ef.disj (sub ha) (sub hb)
  esub := fun S ha hb => ef.esub S (sub ha) (sub hb)
  gsub := fun S ha hb => ef.gsub S (sub ha) (sub hb)
  none := gcm.ops.none
  pos := ef.pos

section
variable {Nd L : List Term} {N : Nat}

theorem tn_e0 {a : Term} (h : TN a) : E0 Nd L N a := by
  rcases h with rfl | rfl
  · exact ⟨.atom _, Or.inl (Or.inl rfl)⟩
  · exact e0_none

theorem tdn_succ {n : Nat} {x : Term} (h : TDN Nd L N n x) : TDN Nd L N (n + 1) x := Or.inl h

theorem tdn_le {n : Nat} : ∀ k {x : Term}, TDN Nd L N n x → TDN Nd L N (n + k) x
  | 0, _, h => h
  | k + 1, _, h => tdn_succ (tdn_le k h)

theorem tdn_mono {n n' : Nat} (le : n ≤ n') {x : Term} (h : TDN Nd L N n x) : TDN Nd L N n' x := by
  have := tdn_le (n' - n) h
  rwa [Nat.add_sub_cancel' le] at this

theorem om_tdn {n : Nat} {x : Term} (h : OM Nd L N x) : TDN Nd L N n x := by
  simpa using tdn_le n (show TDN Nd L N 0 x from h)

theorem e0_tdn {n : Nat} {x : Term} (h : E0 Nd L N x) : TDN Nd L N n x := om_tdn (e0_om h)

theorem tn_tdn {n : Nat} {x : Term} (h : TN x) : TDN Nd L N n x := e0_tdn (tn_e0 h)

theorem descr2_mono {E E' Em Em' : Term → Prop} (sub : ∀ {a}, E a → E' a) (subm : ∀ {a}, Em a → Em' a)
    {M : List (Term × Term)} (sM : DescrC FunTop (TField E) (LF E) (MField Em) M) :
    DescrC FunTop (TField E') (LF E') (MField Em') M :=
  sM.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => sub h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sub h) h) (OField.mono fun _ h => MLit.mono (fun _ h => subm h) h)

theorem tdn_td : ∀ {n : Nat} {x : Term}, TDN Nd L N n x → TD FunTop Nd L N n x
  | 0, _, h => om_td h
  | _ + 1, _, h => by
    rcases h with h | ⟨M, rfl, sM⟩
    · exact Or.inl (tdn_td h)
    · exact Or.inr ⟨M, rfl, descr2_mono tdn_td (fun h => tdn_td (tn_tdn h)) sM⟩

/-- A type of some depth is the group's own type without map literals, or a map over fields of that depth. -/
theorem tdn_cases : ∀ {n : Nat} {x : Term}, TDN Nd L N (n + 1) x →
    OM Nd L N x ∨ MapC2 FunTop (TDN Nd L N n) TN x
  | 0, _, h => h
  | n + 1, _, h => by
    rcases h with h | ⟨M, rfl, sM⟩
    · rcases tdn_cases h with h | ⟨M, rfl, sM⟩
      · exact Or.inl h
      · exact Or.inr ⟨M, rfl, descr2_mono tdn_succ id sM⟩
    · exact Or.inr ⟨M, rfl, sM⟩

/-- Maps whose tuple and list literals hold types of some depth and whose map literals hold the top and empty types
are types one depth deeper. -/
theorem tdn_map {n : Nat} {M : List (Term × Term)} (sM : DescrC FunTop (TField (TDN Nd L N n)) (LF (TDN Nd L N n))
    (MField TN) M) : TDN Nd L N (n + 1) (.map M) := Or.inr ⟨M, rfl, sM⟩

theorem omap_tdn {n : Nat} {M : List (Term × Term)} (sM : OMap Nd L N M) :
    DescrC FunTop (TField (TDN Nd L N n)) (LF (TDN Nd L N n)) (MField TN) M :=
  descr2_mono (fun h => e0_tdn h) (fun h => h.elim) sM

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
include g no

omit g in
theorem tdn_shape {n : Nat} {a : Term} (h : TDN Nd L N n a) : a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a := by
  cases n with
  | zero =>
    rcases h.2 with rfl | mn | ⟨X, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (no.shape a mn))
    · exact Or.inr (Or.inl ⟨X, rfl⟩)
  | succ n =>
    rcases tdn_cases h with h | ⟨X, rfl, -⟩
    · rcases h.2 with rfl | mn | ⟨X, rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (no.shape a mn))
      · exact Or.inr (Or.inl ⟨X, rfl⟩)
    · exact Or.inr (Or.inl ⟨X, rfl⟩)

include mfx

/-- The group's own types without map literals unfold to maps of their fields. -/
theorem om_unfC2 {a : Term} (ha : OM Nd L N a) :
    UnfC2 FunTop (E0 Nd L N) (fun _ => False) a :=
  let ⟨A, uA, sA, _⟩ := om_unf g no mfx ha; ⟨A, uA, sA⟩

theorem tdn_unfC2 {n : Nat} {a : Term} (ha : TDN Nd L N (n + 1) a) (nt : a ≠ .atom "term") :
    UnfC2 FunTop (TDN Nd L N n) TN a := by
  rcases tdn_cases ha with h | ⟨M, rfl, sM⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx h
    exact ⟨A, uA, omap_tdn sA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩

omit g no mfx in
theorem om_term : OM Nd L N (.atom "term") := ⟨.atom _, Or.inl rfl⟩

omit g no mfx in
theorem tdn_term {n : Nat} : TDN Nd L N n (.atom "term") := om_tdn (om_term)

/-- The nested types whose map literals only hold the top and empty types make a semantic class at every depth. -/
theorem tdn_gclass : ∀ n, ∃ K, GClass FunTop Nd (TDN Nd L N n) exp K := by
  intro n
  obtain ⟨K, gc, -⟩ := gclass_depth g no n
  have hK := gc.hK
  have ft : FunTop funTopT := rfl
  have fc : FunCOps 1 FunTop True := (funTop_class (E := TDN Nd L N n)).ops
  have pexp : ∀ nd ∈ Nd, TDN Nd L N n (exp nd) := fun nd mn => by
    refine om_tdn ⟨exp_hashD g no mn, ?_⟩
    rcases mfx nd mn with h | ⟨X, h, sX⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨X, h, sX⟩)
  have pnode : ∀ nd ∈ Nd, TDN Nd L N n nd := fun nd mn => om_tdn ⟨(g.nodes nd mn).2.2.1, Or.inr (Or.inl mn)⟩
  have tdh : ∀ {x}, TDN Nd L N n x → TD FunTop Nd L N n x := fun h => tdn_td h
  -- unfoldings and shapes of the elements, by depth
  cases n with
  | zero =>
    have et : E0 Nd L N (.atom "term") := e0_term g
    have sh := fun {a} (h : E0 Nd L N a) => e0_shape no h
    have unf : ∀ {a}, OM Nd L N a → a ≠ .atom "term" → UnfC2 FunTop (E0 Nd L N) (fun _ => False) a :=
      fun h _ => om_unfC2 g no mfx h
    have toOM : ∀ {c}, TD FunTop Nd L N 0 c → MapC2 FunTop (E0 Nd L N) (fun _ => False) c → OM Nd L N c :=
      fun hc ⟨C, e, sC⟩ => ⟨hc.1, Or.inr (Or.inr ⟨C, e, sC⟩)⟩
    refine ⟨K, gclass_restrict gc tdh (om_term) (e0_om e0_none) pnode pexp (fun {x} h => ?_)
      (fun {a b c} ha hb run => ?_) (fun {a b c} ha hb run => ?_) (fun {a b c} ha hb run => ?_)
      (fun {e e'} he run => ?_)⟩
    · rcases h.2 with h' | mn | ⟨M, rfl, sM⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl mn)
      · exact Or.inr (Or.inr ⟨M, rfl, descr2_mono (fun h => e0_om h) (fun h => h.elim) sM⟩)
    · obtain ⟨c', hc, run'⟩ := gc.inter (tdh ha) (tdh hb)
      have e := (run K (Nat.le_refl _)).symm.trans (run' K (Nat.le_refl _)); cases e
      rcases closed_inter2 et sh fc (by omega) (unf ha) (unf hb) run with rfl | rfl | mc
      · exact ha
      · exact hb
      · exact toOM hc mc
    · obtain ⟨c', hc, run'⟩ := gc.union (tdh ha) (tdh hb)
      have e := (run K (Nat.le_refl _)).symm.trans (run' K (Nat.le_refl _)); cases e
      rcases closed_union2 et sh fc (by omega) (unf ha) (unf hb) (fun nt ne => eld_ne_none gc (tdh ha) nt ne)
        (fun nt ne => eld_ne_none gc (tdh hb) nt ne) run with rfl | rfl | rfl | mc
      · exact ha
      · exact hb
      · exact om_term
      · exact toOM hc mc
    · obtain ⟨c', hc, run'⟩ := gc.diff (tdh ha) (tdh hb)
      have e := (run K (Nat.le_refl _)).symm.trans (run' K (Nat.le_refl _)); cases e
      rcases closed_diff2 et sh fc ft (by omega) (unf ha) (unf hb) run with rfl | rfl | mc
      · exact ha
      · exact om_term
      · exact toOM hc mc
    · obtain ⟨e'', run', he''⟩ := gc.tail (tdh he)
      have e := (run K (Nat.le_refl _)).symm.trans (run' K (Nat.le_refl _)); cases e
      obtain ⟨e₂, run₂, mc⟩ := closed_tail2 et sh ft (unf he)
      have e := (run K (Nat.le_refl _)).symm.trans (run₂ K (by omega)); cases e
      exact toOM he'' mc
  | succ n =>
    have et : TDN Nd L N n (.atom "term") := tdn_term
    have sh := fun {a} (h : TDN Nd L N n a) => tdn_shape no h
    have unf : ∀ {a}, TDN Nd L N (n + 1) a → a ≠ .atom "term" → UnfC2 FunTop (TDN Nd L N n) TN a :=
      fun h nt => tdn_unfC2 g no mfx h nt
    refine ⟨K, gclass_restrict gc tdh (tdn_term) (e0_tdn e0_none) pnode pexp (fun {x} h => ?_)
      (fun {a b c} ha hb run => ?_) (fun {a b c} ha hb run => ?_) (fun {a b c} ha hb run => ?_)
      (fun {e e'} he run => ?_)⟩
    · rcases tdn_cases h with h' | ⟨M, rfl, sM⟩
      · rcases h'.2 with h'' | mn | ⟨M, rfl, sM⟩
        · exact Or.inl h''
        · exact Or.inr (Or.inl mn)
        · exact Or.inr (Or.inr ⟨M, rfl, descr2_mono (fun h => e0_tdn h) (fun h => h.elim) sM⟩)
      · exact Or.inr (Or.inr ⟨M, rfl, descr2_mono tdn_succ (fun h => tn_tdn h) sM⟩)
    · rcases closed_inter2 et sh fc (by omega) (unf ha) (unf hb) run with rfl | rfl | ⟨C, rfl, sC⟩
      · exact ha
      · exact hb
      · exact tdn_map sC
    · rcases closed_union2 et sh fc (by omega) (unf ha) (unf hb) (fun nt ne => eld_ne_none gc (tdh ha) nt ne)
        (fun nt ne => eld_ne_none gc (tdh hb) nt ne) run with rfl | rfl | rfl | ⟨C, rfl, sC⟩
      · exact ha
      · exact hb
      · exact tdn_term
      · exact tdn_map sC
    · rcases closed_diff2 et sh fc ft (by omega) (unf ha) (unf hb) run with rfl | rfl | ⟨C, rfl, sC⟩
      · exact ha
      · exact tdn_term
      · exact tdn_map sC
    · obtain ⟨e₂, run₂, ⟨C, rfl, sC⟩⟩ := closed_tail2 et sh ft (unf he)
      have e := (run K (Nat.le_refl _)).symm.trans (run₂ K (by omega)); cases e
      exact tdn_map sC

end

/-! Changing the semantic class of the values of optimized operations. -/

section
variable {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty₁ Ty₂ : Term → Prop} {K₁ K₂ : Nat}
  (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
include gc₁ gc₂ sub

theorem optAt_den {A E : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) (hE : ∀ {a}, E a → Ty₁ a) {Ke : Nat}
    {S : List (Term × Term)} (oa : OptAt A A E GW (gdw Ty₁ Nd exp) Ke S) : OptAt A A E GW (gdw Ty₂ Nd exp) Ke S := by
  have tr := fun {x} (hx : Ty₁ x) w => gdw_transferA gc₁ gc₂ sub hx w
  refine ⟨fun {a b} pa pb => ?_, fun {a b} pa pb => ?_, fun {a b} pa pb => ?_⟩
  · obtain ⟨c, hc, run, sem⟩ := oa.opt_unionU pa pb
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := oa.opt_interU pa pb
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := oa.opt_diffU pa pb
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩

theorem optAt_lift {A : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) {Ke : Nat} {S : List (Term × Term)}
    (oa : OptAt A A Ty₁ GW (gdw Ty₁ Nd exp) Ke S) : OptAt A A Ty₂ GW (gdw Ty₂ Nd exp) Ke S :=
  (optAt_den gc₁ gc₂ sub hA id oa).restrict id id sub (Nat.le_refl _)

end

/-! The optimized operations of the nested types whose map literals only hold the top and empty types. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no

theorem tdn_tyT (n : Nat) (T : List (Term × Term)) (t : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) :
    TDN Nd L N n (.map T) := by
  obtain ⟨T', t', sT⟩ := unfC2_term (Fn := FunTop) (Em := fun _ => False) (e0_term g) (fun h => e0_shape no h) rfl
  rw [t] at t'; cases t'
  exact om_tdn ⟨g.term T t, Or.inr (Or.inr ⟨T, rfl, sT⟩)⟩

omit g no in
theorem tdn_xc0 {a : Term} (h : TDN Nd L N 0 a) : XC2 FunTop Nd (E0 Nd L N) TN a := by
  rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl mn)
  · exact Or.inr (Or.inr ⟨M, rfl, descrX2_mono id (fun h => h.elim) sM⟩)

omit g no in
theorem tdn_xc {n : Nat} {a : Term} (h : TDN Nd L N (n + 1) a) : XC2 FunTop Nd (TDN Nd L N n) TN a := by
  rcases tdn_cases h with h | ⟨M, rfl, sM⟩
  · rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl mn)
    · exact Or.inr (Or.inr ⟨M, rfl, descrX2_mono (fun h => e0_tdn h) (fun h => h.elim) sM⟩)
  · exact Or.inr (Or.inr ⟨M, rfl, sM⟩)

omit g no in
theorem tdn_mapOut {C K : Nat} (gc : GClass FunTop Nd (TDN Nd L N C) exp K) {Y : List (Term × Term)}
    (h : TDN Nd L N (C + 1) (.map Y)) :
    DescrC FunTop (TField (TDN Nd L N C)) (LF (TDN Nd L N C)) (MField (TDN Nd L N C)) Y := by
  rcases h with h | ⟨Y', e, sY⟩
  · rcases gc.cases h with h' | mn | ⟨Y', e, sY⟩
    · cases h'
    · exact absurd mn (map_notin gc Y)
    · cases e; exact sY
  · cases e; exact descrX2_mono id (fun h => tn_tdn h) sY

include mfx cov

/-- Optimized operations of the group's own types without map literals give nested types whose map literals only
hold the top and empty types. -/
theorem opt_totalN : ∃ B Ke, ∀ S,
    OptAt (OM Nd L N) (OM Nd L N) (TDN Nd L N B) GW (gdw (TDN Nd L N B) Nd exp) Ke S :=
  opt_totalG g no mfx cov (tdn_gclass g no mfx) (tdn_tyT g no) (fun _ {_} h => om_tdn h) (fun _ {_} h => tdn_succ h)
    (fun _ {_} sU => tdn_map sU)

/-- Element fusions of the nested types whose map literals only hold the top and empty types, of a depth with those
of any deeper depth. -/
theorem tdn_fuseAt : ∀ d C, d ≤ C → ∃ Ke,
    FuseAt (TDN Nd L N d) (TDN Nd L N (C + 1)) GW (gdw (TDN Nd L N (C + 1)) Nd exp) Ke
  | 0, C, _ => by
    obtain ⟨K, gc⟩ := tdn_gclass g no mfx C
    obtain ⟨K', gc'⟩ := tdn_gclass g no mfx (C + 1)
    have ef := class_optBase gc (tdn_tyT g no C) cov
    exact ⟨K + K' + 15, (xc_fuseAt2 gc gc' (ef.mono (by omega)) (by omega) (fun h => tdn_succ h) (fun h => tn_tdn h)
      (fun sU => tdn_map sU) (fun h => tdn_mapOut gc h) (Ein := E0 Nd L N) (Em := TN) (fun h => e0_tdn h) id
      (e0_fuseAt gc (Ke := K + K' + 15) (by omega) fun h => e0_tdn h)).restrict (fun h => tdn_xc0 h) (Nat.le_refl _)⟩
  | d + 1, C, h => by
    obtain ⟨C', rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
    obtain ⟨Ke, fu⟩ := tdn_fuseAt d C' (by omega)
    obtain ⟨K, gc⟩ := tdn_gclass g no mfx (C' + 1)
    obtain ⟨K', gc'⟩ := tdn_gclass g no mfx (C' + 1 + 1)
    have ef := class_optBase gc (tdn_tyT g no (C' + 1)) cov
    exact ⟨max Ke (K + K' + 15), (xc_fuseAt2 gc gc' (ef.mono (by omega)) (by omega) (fun h => tdn_succ h)
      (fun h => tn_tdn h) (fun sU => tdn_map sU) (fun h => tdn_mapOut gc h) (Ein := TDN Nd L N d) (Em := TN)
      (fun h => tdn_mono (by omega) h) id (fu.restrict id (Nat.le_max_left _ _))).restrict
      (fun h => tdn_xc h) (Nat.le_refl _)⟩

end

/-! Optimized differences of the nested types whose map literals only hold the top and empty types, one depth
more. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
include g no mfx

variable {Ty : Term → Prop} {K Ke : Nat} (gc : GClass FunTop Nd Ty exp K)

include gc in
theorem tdn_unfT {n : Nat} {a : Term} (ha : TDN Nd L N (n + 1) a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC FunTop (TField (TDN Nd L N n)) (LF (TDN Nd L N n)) (MField TN) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA⟩ : ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC FunTop (TField (TDN Nd L N n)) (LF (TDN Nd L N n)) (MField TN) A := by
    rcases tdn_cases ha with h | ⟨M, rfl, sM⟩
    · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx h
      exact ⟨A, uA, omap_tdn sA⟩
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩
  obtain ⟨A', uA', -, eA⟩ := eld_unfTF gc tya
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, eA⟩

variable (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
include gc ef hKe

/-- Optimized differences of the nested types whose map literals only hold the top and empty types, one depth more,
given the optimized operations of the depth below at every seen set. -/
theorem tdn_opt_diff {n : Nat} (inty : ∀ {a}, TDN Nd L N n a → Ty a)
    (oa : ∀ S, OptAt (TDN Nd L N n) (TDN Nd L N n) Ty GW (gdw Ty Nd exp) Ke S) {a b : Term}
    (ha : TDN Nd L N (n + 1) a) (hb : TDN Nd L N (n + 1) b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 FunTop Ty TN c ∧ Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inl gc.ops.none, opt_diff_term_r _ _ _,
      fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w) h.2⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc2_ne_none no (tdn_xc hb) tb nb
    subst e
    exact ⟨a, Or.inl tya, opt_diff_none_r _ tb nb, fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := tdn_unfT g no mfx gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := tdn_unfT g no mfx gc hb tyb
  by_cases nB : B = []
  · subst nB
    have nb' : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static]
    by_cases ta : a = .atom "term"
    · subst ta
      refine ⟨_, Or.inl gc.ops.term, by simp, fun w => ⟨fun h => ⟨h, nb' w⟩, fun h => h.1⟩⟩
    · refine ⟨.map A, Or.inr ⟨A, rfl, descrX2_mono inty id sA⟩, by simp [ta],
        fun w => ⟨fun h => ⟨(eA w).mpr h, nb' w⟩, fun h => (eA w).mp h.1⟩⟩
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2 (Fc := FieldC FunTop (TField Ty) (LF Ty) (MField TN)) sA.keys
    (fun name x hx => xf2_up inty id (sA.fields name x hx)) n' (optDFn (.map S))
    (fun q x y => Elixir.Module.Types.Descr.«opt_difference/4» (D n') q x y (.map S)) sB.keys
    (fun q x y => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»])
    (fun name x y hx hy => ff_opt_diff gc ef hKe inty oa (sA.fields name x hx) (sB.fields name y hy) S (m := n')
      (by omega))
  refine ⟨.map O, Or.inr ⟨O, rfl, ⟨kO, fO⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA.static sB.static]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]

/-- Optimized differences of the nested types whose map literals only hold the top and empty types, one depth more,
the same at every call depth. -/
theorem tdn_opt_diffU {n : Nat} (inty : ∀ {a}, TDN Nd L N n a → Ty a)
    (oa : ∀ S, OptAt (TDN Nd L N n) (TDN Nd L N n) Ty GW (gdw Ty Nd exp) Ke S) {a b : Term}
    (ha : TDN Nd L N (n + 1) a) (hb : TDN Nd L N (n + 1) b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) :
    ∃ c, ResC2 FunTop Ty TN c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := tdn_opt_diff g no mfx gc ef hKe inty oa ha hb tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := tdn_unfT g no mfx gc ha tya
  obtain ⟨B, uB, sB, -⟩ := tdn_unfT g no mfx gc hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_difference/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_diff_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := ff_opt_diffU gc ef hKe inty oa (sA.fields name x hx) (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no mfx cov

/-- One depth more: optimized differences of the nested types whose map literals only hold the top and empty types,
whose literal elements' optimized operations run at every seen set, also run at every seen set. -/
theorem diff_levelN {n C K K' Ke : Nat} (gc : GClass FunTop Nd (TDN Nd L N C) exp K)
    (gc' : GClass FunTop Nd (TDN Nd L N (C + 1)) exp K') (le : n + 1 ≤ C)
    (oa : ∀ S, OptAt (TDN Nd L N n) (TDN Nd L N n) (TDN Nd L N C) GW (gdw (TDN Nd L N C) Nd exp) Ke S)
    (S : List (Term × Term)) :
    OptDAt (TDN Nd L N (n + 1)) (TDN Nd L N (n + 1)) (TDN Nd L N (C + 1)) GW
      (gdw (TDN Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_diffU := fun {a b} pa pb => by
    have ef := (class_optBase gc (tdn_tyT g no C) cov).mono (Nat.le_max_right Ke (K + 15))
    have oa' := fun S => (oa S).restrict id id id (Nat.le_max_left Ke (K + 15))
    have inty : ∀ {a}, TDN Nd L N n a → TDN Nd L N C a := fun h => tdn_mono (by omega) h
    have ty : ∀ {a}, TDN Nd L N (n + 1) a → TDN Nd L N C a := fun h => tdn_mono le h
    obtain ⟨c, hc, run, sem⟩ := tdn_opt_diffU g no mfx gc ef (by omega) inty oa' pa pb (ty pa) (ty pb) S
    have sub : ∀ {x}, TDN Nd L N C x → TDN Nd L N (C + 1) x := fun h => tdn_succ h
    have up := resc2_up gc gc' sub (fun h => tn_tdn h) (fun sU => tdn_map sU) hc
    refine ⟨c, up.1, run, fun w => ?_⟩
    rw [up.2, sem, gdw_transfer gc gc' sub (ty pa) w, gdw_transfer gc gc' sub (ty pb) w]

/-- The nested types over a group whose map literals only hold the top and empty types are closed under the optimized
operations: at every depth, from some call depth, at every seen set, their optimized unions, intersections and
differences run and give such types of some depth, holding the union, intersection or difference of their values. -/
theorem tdn_opt_total : ∀ d, ∃ B Ke, d ≤ B ∧ ∀ S,
    OptAt (TDN Nd L N d) (TDN Nd L N d) (TDN Nd L N B) GW (gdw (TDN Nd L N B) Nd exp) Ke S
  | 0 => by
    obtain ⟨B, Ke, h⟩ := opt_totalN g no mfx cov
    exact ⟨B, Ke, Nat.zero_le _, h⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, ih⟩ := tdn_opt_total d
    obtain ⟨Kf, fu⟩ := tdn_fuseAt g no mfx cov d B hB
    obtain ⟨K₁, gc₁⟩ := tdn_gclass g no mfx B
    obtain ⟨K, gc⟩ := tdn_gclass g no mfx (B + 1)
    obtain ⟨K', gc'⟩ := tdn_gclass g no mfx (B + 1 + 1)
    have ihL : ∀ S, OptAt (TDN Nd L N d) (TDN Nd L N d) (TDN Nd L N (B + 1)) GW
        (gdw (TDN Nd L N (B + 1)) Nd exp) Ke S :=
      fun S => optAt_lift gc₁ gc (fun h => tdn_succ h) (fun h => tdn_mono hB h) (ih S)
    have inty : ∀ {a}, TDN Nd L N d a → TDN Nd L N (B + 1) a := fun h => tdn_mono (by omega) h
    have hX : ∀ {a}, TDN Nd L N (d + 1) a → XC2 FunTop Nd (TDN Nd L N d) TN a ∧ TDN Nd L N (B + 1) a :=
      fun h => ⟨tdn_xc h, tdn_mono (by omega) h⟩
    have tn := fun (K : Nat) S => tn_optAt (V := GW) (den := gdw (TDN Nd L N (B + 1)) Nd exp)
      (fun w => gden_term (term_notin gc) w.1) (gdw_none gc) K S
    have ui := union_level2 g no mfx (Ein := TDN Nd L N d) (Em := TN) (Tm := TN) (Ke := max Ke Kf)
      (fun h => e0_tdn h) gc gc' (class_optBase gc (tdn_tyT g no (B + 1)) cov) (fun h => tdn_succ h) (fun sU => tdn_map sU)
      (fun ef => tn_base gc ef) inty id (fun h => tn_tdn h) hX (fu.restrict id (Nat.le_max_right _ _))
      (fun S => (tn _ S).toU)
    have ii := inter_level2 g no mfx (Ein := TDN Nd L N d) (Em := TN) (Tm := TN) (Ke := Ke)
      (fun h => e0_tdn h) gc gc' (class_optBase gc (tdn_tyT g no (B + 1)) cov) (fun h => tdn_succ h) (fun sU => tdn_map sU)
      (fun ef => tn_base gc ef) inty id (fun h => tn_tdn h) tn_term tn_none hX
      (fun S => (ihL S).toI) (fun S => (tn _ S).toI)
    have dd := diff_levelN g no mfx cov gc gc' (by omega) ihL
    refine ⟨B + 1 + 1, max (max Ke Kf) (K + 15) + 5, by omega, fun S => OptAt.mk3 ((ui S).restrict id id id
      (Nat.le_refl _)) ((ii S).restrict id id id ?_) ((dd S).restrict id id id ?_)⟩
    · have := Nat.le_max_left Ke Kf; omega
    · have := Nat.le_max_left Ke Kf; omega

end

/-! Optimized differences of the depth-0 types under the deep invariant, whose map literals hold basic types and nodes:
their map differences climb along the nested types whose map literals only hold the top and empty types. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ c₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
  (fo : FnOk Fn Nd L N exp c₀)
include g no mfx cov fo

/-- The leveled operations of the nested types whose map literals only hold the top and empty types: a family of
classes, from the basic types and nodes up, whose optimized operations climb one class, for any number of levels, with
their values in any class of types deep enough. -/
theorem tdn_levels (M : Nat) : ∃ C₀ Kl, ∃ F : Nat → Term → Prop, (∀ {i a}, F i a → F (i + 1) a) ∧
    (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧ (∀ {a}, E0 Nd L N a → F 0 a) ∧
    ∀ C, C₀ ≤ C → (∀ {i a}, F i a → TD Fn Nd L N C a) ∧
      ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N C) Nd exp) Kl M S := by
  have h := tdn_opt_total g no mfx cov
  let Bf : Nat → Nat := fun d => (h d).choose
  let Kf : Nat → Nat := fun d => (h d).choose_spec.choose
  have hle : ∀ d, d ≤ Bf d := fun d => (h d).choose_spec.choose_spec.1
  have hops : ∀ d S, OptAt (TDN Nd L N d) (TDN Nd L N d) (TDN Nd L N (Bf d)) GW (gdw (TDN Nd L N (Bf d)) Nd exp)
      (Kf d) S := fun d => (h d).choose_spec.choose_spec.2
  let lv : Nat → Nat := fun i => Nat.rec 0 (fun _ b => Bf b) i
  have lv_succ : ∀ i, lv (i + 1) = Bf (lv i) := fun _ => rfl
  have lv_step : ∀ i, lv i ≤ lv (i + 1) := fun i => by rw [lv_succ]; exact hle _
  have lv_mono : ∀ {i j}, i ≤ j → lv i ≤ lv j := fun {i j} le => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (ih (by omega)) (lv_step _)
  let km : Nat → Nat := fun i => Nat.rec 0 (fun j acc => max acc (Kf (lv j))) i
  have km_le : ∀ {i j}, i < j → Kf (lv i) ≤ km j := fun {i j} lt => by
    induction j with
    | zero => omega
    | succ j ih =>
      show Kf (lv i) ≤ max (km j) (Kf (lv j))
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact Nat.le_trans (ih lt) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  refine ⟨max (lv M) c₀, km M, fun i => TDN Nd L N (lv (min i M)), fun {i a} h => tdn_mono (lv_mono (by omega)) h,
    fun _ => tdn_term, fun _ => e0_tdn e0_none, fun h => e0_tdn h, fun C hC => ⟨fun h => ?_, fun S i hi => ?_⟩⟩
  · exact td_mono (Nat.le_trans (lv_mono (Nat.min_le_right _ _)) (by omega)) (td_monoF fo.ftop (tdn_td h))
  · have e₁ : min i M = i := Nat.min_eq_left (by omega)
    have e₂ : min (i + 1) M = i + 1 := Nat.min_eq_left (by omega)
    show OptDAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S ∧
      OptIAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S ∧
      OptUAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S
    rw [e₁, e₂, lv_succ]
    obtain ⟨K₁, gc₁⟩ := tdn_gclass g no mfx (Bf (lv i))
    obtain ⟨K₂, gc₂⟩ := fo.gc C (by omega)
    have sub : ∀ {x}, TDN Nd L N (Bf (lv i)) x → TD Fn Nd L N C x := fun h =>
      td_mono (Nat.le_trans (by rw [← lv_succ]; exact lv_mono (show i + 1 ≤ M by omega)) (by omega))
        (td_monoF fo.ftop (tdn_td h))
    have oa := (optAt_den gc₁ gc₂ sub (fun h => tdn_mono (hle _) h) id (hops (lv i) S)).restrict id id id
      (km_le hi)
    exact ⟨oa.toD, oa.toI, oa.toU⟩

omit g mfx cov fo in
/-- Depth-0 types under the deep invariant hold basic types and nodes, and their map fields have at most as many
literals as the literals of the group, and one more. -/
theorem tdh0_xcl {a : Term} (ha : TDHF Fn Nd L N 0 a) : XCL Fn Nd (E0 Nd L N) (L.length + 1) a := by
  refine ⟨td0_xc ha.1, fun M e z hz => ?_⟩
  subst e
  rcases td0_xc ha.1 with h | h | ⟨M', e, sM⟩
  · cases h
  · obtain ⟨k, x, S, e⟩ := no.shape _ h; cases e
  · simp only [Term.map.injEq] at e; subst e
    exact hashD_mfield_lits (fieldC_map (sM.fields _ z hz)) (hashD_mapLookup (hashD_map.mp ha.2) hz)

/-- Optimized differences of the depth-0 types under the deep invariant (whose map literals may hold basic types and
nodes) run at every seen set, from some call depth, and give types of some depth holding the difference of their
values. -/
theorem tdh0_opt_diff : ∃ B Ke, c₀ ≤ B ∧ ∀ S,
    OptDAt (TDHF Fn Nd L N 0) (TDHF Fn Nd L N 0) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S := by
  obtain ⟨C₁, Kl, F, monoF, fT, fN, inF, lev⟩ := tdn_levels g no mfx cov fo (mapClimb (L.length + 1) (L.length + 1))
  obtain ⟨B₀, Ke₀, hB₀, h₀⟩ := opt_totalF g no mfx fo cov
  let C := max C₁ B₀
  obtain ⟨incF, ops⟩ := lev C (Nat.le_max_left _ _)
  obtain ⟨K₀', gc₀⟩ := fo.gc B₀ hB₀
  obtain ⟨K, gc⟩ := fo.gc C (by omega)
  obtain ⟨K', gc'⟩ := fo.gc (C + 1) (by omega)
  have oa : ∀ S, OptAt (E0 Nd L N) (E0 Nd L N) (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp) Ke₀ S :=
    fun S => ((h₀ S).restrict (fun h => e0_om h) (fun h => e0_om h) id (Nat.le_refl _)).liftG gc₀ gc
      (fun h => td_mono (Nat.le_max_right _ _) h) (fun h => e0_td h) (fun h => e0_td h)
  let Ke := max (max Ke₀ Kl) (K + 15)
  refine ⟨C + 1, Ke + 5, by omega, fun S => ⟨fun {a b} pa pb => ?_⟩⟩
  have ef := (fo.ob g no (by omega) gc).mono (Nat.le_max_right (max Ke₀ Kl) (K + 15))
  have oa' := fun S => (oa S).restrict id id id
    (Nat.le_trans (Nat.le_max_left Ke₀ Kl) (Nat.le_max_left _ (K + 15)))
  have ops' := fun S => (ops S).fuel (Nat.le_trans (Nat.le_max_right Ke₀ Kl) (Nat.le_max_left _ (K + 15)))
  have ty : ∀ {a}, TDHF Fn Nd L N 0 a → TD Fn Nd L N C a := fun h => td_mono (Nat.zero_le _) h.1
  obtain ⟨c, hc, -, run, sem⟩ := xcl_opt_diffU g no mfx (Ein := E0 Nd L N) id gc ef (by omega) (fun h => e0_td h)
    incF monoF fT fN inF (Nat.le_refl _) oa' ops' (tdh0_xcl no pa) (tdh0_xcl no pb)
    (ty pa) (ty pb) S
  have sub : ∀ {x}, TD Fn Nd L N C x → TD Fn Nd L N (C + 1) x := fun h => Or.inl h
  refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
  rw [(resc_up gc gc' hc).2, sem, gdw_transferA gc gc' sub (ty pa) w, gdw_transferA gc gc' sub (ty pb) w]

/-- Optimized unions, intersections and differences of the depth-0 types under the deep invariant (the top type, the
nodes, and maps whose tuple, list and map literals hold basic types and nodes) run at every seen set, from some call
depth, and give types of some depth holding the union, intersection or difference of their values. -/
theorem tdh0_opt_total : ∃ B Ke, c₀ ≤ B ∧ ∀ S,
    OptAt (TDHF Fn Nd L N 0) (TDHF Fn Nd L N 0) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S := by
  obtain ⟨Bu, Ku, hBu, hu⟩ := td_opt_union g no fo mfx cov 0
  obtain ⟨Bi, Ki, hBi, hi⟩ := td_opt_inter g no mfx fo cov 0
  obtain ⟨Bd, Kd, hBd, hd⟩ := tdh0_opt_diff g no mfx cov fo
  let B := max (max Bu Bi) Bd
  obtain ⟨K, gc⟩ := fo.gc B (by omega)
  obtain ⟨Ku', gcu⟩ := fo.gc Bu (by omega)
  obtain ⟨Ki', gci⟩ := fo.gc Bi (by omega)
  obtain ⟨Kd', gcd⟩ := fo.gc Bd hBd
  have h0 : ∀ {a}, TDHF Fn Nd L N 0 a → TD Fn Nd L N 0 a := fun h => h.1
  refine ⟨B, max (max Ku Ki) Kd, by omega, fun S => OptAt.mk3 ?_ ?_ ?_⟩
  · exact ((hu S).liftG gcu gc (fun h => td_mono (by omega) h) (fun h => td_mono (Nat.zero_le _) h)).restrict h0 h0 id
      (by omega)
  · exact ((hi S).liftG gci gc (fun h => td_mono (by omega) h) (fun h => td_mono (Nat.zero_le _) h)).restrict h0 h0 id
      (by omega)
  · exact ((hd S).liftG gcd gc (fun h => td_mono (by omega) h) (fun h => td_mono (Nat.zero_le _) h.1)).restrict id id id
      (by omega)

end

/-! The optimized operations of the hashed nested types of every depth, given the leveled operations of the elements
of their map literals: what remains of the optimized differences is a family of classes for each depth, from the
hashed types of that depth up, whose optimized operations climb one class (as `tdn_levels` gives below depth 0). -/

/-- Leveled operations above the hashed nested types of depth `d`: for any number of levels, a family of classes from
the hashed types of depth `d` up, whose optimized operations climb one class, with their values in any class of types
deep enough. -/
def TDHLevels (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (exp : Term → Term) (d : Nat) : Prop :=
  ∀ M, ∃ C₀ Kl, ∃ F : Nat → Term → Prop, (∀ {i a}, F i a → F (i + 1) a) ∧
    (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧ (∀ {a}, TDHF Fn Nd L N d a → F 0 a) ∧
    ∀ C, C₀ ≤ C → (∀ {i a}, F i a → TD Fn Nd L N C a) ∧
      ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N C) Nd exp) Kl M S

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ c₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
  (fo : FnOk Fn Nd L N exp c₀)
include g no mfx cov fo

/-- Optimized unions, intersections and differences of the hashed nested types of every depth run at every seen set,
from some call depth, and give types of some depth holding the union, intersection or difference of their values,
given leveled operations above the hashed types of every depth. -/
theorem tdh_opt_total_of (lev : ∀ d, TDHLevels Fn Nd L N exp d) : ∀ d, ∃ B Ke, d ≤ B ∧ c₀ ≤ B ∧ ∀ S,
    OptAt (TDHF Fn Nd L N d) (TDHF Fn Nd L N d) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S
  | 0 => let ⟨B, Ke, hB, h⟩ := tdh0_opt_total g no mfx cov fo; ⟨B, Ke, Nat.zero_le _, hB, h⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, hcB, ih⟩ := tdh_opt_total_of lev d
    obtain ⟨C₀, Kl, F, monoF, fT, fN, inF, levF⟩ := lev d (mapClimb (L.length + 1) (L.length + 1))
    let C := max (max C₀ B) (d + 1)
    obtain ⟨incF, ops⟩ := levF C (by omega)
    obtain ⟨KB, gcB⟩ := fo.gc B hcB
    obtain ⟨K, gc⟩ := fo.gc C (by omega)
    obtain ⟨K', gc'⟩ := fo.gc (C + 1) (by omega)
    have oa : ∀ S, OptAt (TDHF Fn Nd L N d) (TDHF Fn Nd L N d) (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp)
        (max Ke Kl) S :=
      fun S => ((ih S).liftG gcB gc (fun h => td_mono (by omega) h) (fun h => td_mono hB h.1)
        (fun h => td_mono hB h.1)).restrict id id id (Nat.le_max_left _ _)
    have dd := diff_level_map g no mfx fo (by omega : c₀ ≤ C) gc gc' (by omega) incF monoF fT fN inF oa
      (fun S => (ops S).fuel (Nat.le_max_right Ke Kl))
    obtain ⟨Bu, Ku, hBu, hu⟩ := td_opt_union g no fo mfx cov (d + 1)
    obtain ⟨Bi, Ki, hBi, hi⟩ := td_opt_inter g no mfx fo cov (d + 1)
    let B' := max (max Bu Bi) (C + 1)
    obtain ⟨K₂, gc₂⟩ := fo.gc B' (by omega)
    obtain ⟨Ku', gcu⟩ := fo.gc Bu (by omega)
    obtain ⟨Ki', gci⟩ := fo.gc Bi (by omega)
    have h1 : ∀ {a}, TDHF Fn Nd L N (d + 1) a → TD Fn Nd L N (d + 1) a := fun h => h.1
    refine ⟨B', max (max Ku Ki) (max (max Ke Kl) (K + 15) + 5), by omega, by omega, fun S => OptAt.mk3 ?_ ?_ ?_⟩
    · exact ((hu S).liftG gcu gc₂ (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h)).restrict h1 h1 id
        (by omega)
    · exact ((hi S).liftG gci gc₂ (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h)).restrict h1 h1 id
        (by omega)
    · exact ((dd S).liftG gc' gc₂ (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h.1)).restrict id id id
        (by omega)

end

end Elixir.STTDescrProofsTest.Nest
