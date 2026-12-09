module

public import Erlang.program
public import RecGroupApply
public import RecGroupLattice
public import RecOpt

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Gradual function application on the types with arrows of a recursive group: gradual functions of depth `j + 1`
applied to gradual arguments of depth `j`, with the semantics of depth `j + 1`. -/

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

/-- Types with arrows of depth `j` hold the same values under the semantics of depths `j` and `j + 1`. -/
theorem ga_transfer {x : Term} (hx : TDA Nd L N j x) (w : GW) :
    GDen Nd L N j x w ↔ GDen Nd L N (j + 1) x w :=
  gdw_transferA ap.pk0.gc ap.pk.gc (fun h => ap.up h) hx w

end

theorem rmDyn_none (X : List (Term × Term)) : mapLookup (rmDyn X) (.atom "dynamic") = none := by
  rw [lookup_rmDyn]; simp

section
variable {Nd L : List Term} {N d K : Nat}

theorem GG.ubG {a : Term} (ga : GG Nd L N d a) : UB a := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, -, -, -, sh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, rfl, fun Dy e => by rw [sA] at e; cases e⟩
  · exact Or.inr ⟨X, rfl, fun Dy' e => by rw [hD] at e; cases e; exact sh⟩

theorem GG.loArg {a : Term} (ga : GG Nd L N d a) : GArg Nd L N d (lower a) := by
  refine ⟨ga.lo, ?_⟩
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rmDyn X, rfl, rmDyn_none X⟩

theorem tda_static_map (pk : GPkg Nd L N d K) {B : List (Term × Term)} (h : TDA Nd L N d (.map B)) :
    mapLookup B (.atom "dynamic") = none :=
  (g_descr pk h).static

theorem GG.upArg (pk : GPkg Nd L N d K) {a : Term} (ga : GG Nd L N d a) : GArg Nd L N d (upper a) := by
  refine ⟨ga.up, ?_⟩
  rcases ga with ⟨-, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, hDy, -, -, sh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, by simp [upper, sA], sA⟩
  · rw [upper_dyn hD]
    rcases sh with rfl | ⟨B, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨B, rfl, tda_static_map pk hDy⟩

end

/-! `fun_normalize/2` on the static function types of a group. -/

/-- Functions of arity `a` of a static type of the group one depth up. -/
def FunTG (Nd L : List Term) (N j : Nat) (T : Term) (a : Nat) (g : List (FunSem.Row GW)) : Prop :=
  T = .atom "term" ∨ ∃ X, T = .map X ∧ FunInG Nd L N j X a g

/-- Domains of arrows of the group: maps of depth `j + 1` with a tuple field only. -/
abbrev GDm (Nd L : List Term) (N j : Nat) (t : Term) : Prop := TDA Nd L N (j + 1) t ∧ TupOnly t

/-- What `fun_normalize/2` answers at the arity `a`: the lines and domain of the functions of that arity when it
holds some, and otherwise anything but `{:ok, _, _}`, which is `:badfun` exactly when the type holds no function. -/
def NormResG (Nd L : List Term) (N j : Nat) (T : Term) (a : Nat) (res : Except Exception Term) : Prop :=
  (∃ dom Q, NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) a (FunTG Nd L N j T a) Q ∧ Q ≠ [] ∧ GDm Nd L N j dom ∧
      (∀ x, GDen Nd L N (j + 1) dom (gwTup x) ↔ ∀ q ∈ Q, ∃ p ∈ semP (GDen Nd L N (j + 1)) q, FunSem.InDomR p.1 x) ∧
      res = .ok (.tuple #[.atom "ok", dom, Term.list (Q.reverse.map encP)])) ∨
    ((∀ g, (∀ r ∈ g, FunSem.ValidRow a r) → ¬FunTG Nd L N j T a g) ∧
      (∀ w, res = .ok w → w = .atom "badfun" ∨ ∃ x y, w = .tuple #[.atom "badarity", x, y]) ∧
      (res = .ok (.atom "badfun") ↔ ∀ (b : Nat) g, (∀ r ∈ g, FunSem.ValidRow b r) → ¬FunTG Nd L N j T b g))

theorem funInG_union {Nd L : List Term} {N j : Nat} {X R : List (Term × Term)}
    (hF : mapLookup X (.atom "fun") = some (.tuple #[.atom "union", .map R])) (a : Nat) (g : List (FunSem.Row GW)) :
    FunInG Nd L N j X a g ↔ evalR R (.integer a) (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g) = Bool.true := by
  simp [FunInG, hF, arityOf, evalR]

/-- The top function of an arity, as a map. -/
abbrev topMap (b : Nat) : Term := .map [(.atom "fun", .tuple #[.atom "union", .map [(.integer b, .atom "bdd_top")]])]

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

theorem funTG_gw {T : Term} (hT : T = .atom "term" ∨ ∃ X, T = .map X) (a : Nat) (g : List (FunSem.Row GW))
    (vg : ∀ r ∈ g, FunSem.ValidRow a r) :
    FunTG Nd L N j T a g ↔ GDen Nd L N (j + 1) T (gwFn' a g vg) := by
  rcases hT with rfl | ⟨X, rfl⟩
  · exact ⟨fun _ => (tyBase ap.pk.gc).den_term _, fun _ => Or.inl rfl⟩
  · rw [gden_fn ap]
    constructor
    · rintro (h | ⟨Y, e, h⟩)
      · cases h
      · simp only [Term.map.injEq] at e; subst e; exact h
    · exact fun h => Or.inr ⟨X, rfl, h⟩

/-- `fun_normalize/2` on maps whose function type is not a negation. -/
theorem normalize_noneg_g {X : List (Term × Term)} (hX : TDA Nd L N (j + 1) (.map X))
    (nneg : ∀ R, mapLookup X (.atom "fun") ≠ some (.tuple #[.atom "negation", R])) (a : Nat)
    (hT : DomH N L (List.replicate a (.map []))) :
    ∃ res, (∀ m, K + 14 ≤ m → Elixir.Module.Types.Descr.«fun_normalize/2» (D m) (.map X) (.integer a) = res) ∧
      NormResG Nd L N j (.map X) a res := by
  have sX := ga_fields ap hX
  have fe := ap.fe
  have fd := ap.fd
  have cg : DenCongr (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) := ap.cg
  have funT : ∀ b g, FunTG Nd L N j (.map X) b g ↔ FunInG Nd L N j X b g := fun b g =>
    ⟨fun h => h.elim (fun h => by cases h) fun ⟨Y, e, h⟩ => by simp only [Term.map.injEq] at e; subst e; exact h,
     fun h => Or.inr ⟨X, rfl, h⟩⟩
  cases hF : mapLookup X (.atom "fun") with
  | none =>
    refine ⟨.ok (.atom "badfun"), fun m _ => ?_, Or.inr ⟨fun g _ h => ?_, fun w e => Or.inl (Except.ok.inj e).symm,
      ⟨fun _ b g _ h => ?_, fun _ => rfl⟩⟩⟩
    · rw [Elixir.Module.Types.Descr.«fun_normalize/2».eq_def]; simp [getMapKeys_single, hF]
    · obtain ⟨F, hF', -⟩ := (funT a g).mp h; rw [hF] at hF'; cases hF'
    · obtain ⟨F, hF', -⟩ := (funT b g).mp h; rw [hF] at hF'; cases hF'
  | some F =>
    rcases sX.fields "fun" F hF with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
    obtain ⟨pos, R, rfl, -, bR, kR⟩ := fF
    cases pos
    case false => exact absurd hF (nneg _)
    simp only [ite_true] at hF
    have hR := ga_arityBdds ap hX hF bR kR
    obtain ⟨res, run, cs⟩ := normalize_union fe fd cg (fun a h => ap.up h) hF hR a hT
    refine ⟨.ok res, fun m hm => run m (by omega), ?_⟩
    rcases cs with ⟨b, dom, Q, hb, nQ, ne, hdom, sdom, rfl⟩ | ⟨dead, bf, sh⟩
    · refine Or.inl ⟨dom, Q, nQ.toP.congr (fun g _ => ?_), ne, hdom, sdom, rfl⟩
      rw [funT, funInG_union hF]; simp [evalR, hb]
    · refine Or.inr ⟨fun g vg h => ?_, fun w e => ?_, ?_⟩
      · rw [funT, funInG_union hF, dead g vg] at h; cases h
      · rcases sh with rfl | ⟨o, rfl⟩
        · exact Or.inl (Except.ok.inj e).symm
        · exact Or.inr ⟨_, _, (Except.ok.inj e).symm⟩
      · simp only [Except.ok.injEq]
        rw [bf]
        refine forall_congr' fun b => forall_congr' fun g => imp_congr_right fun vg => ?_
        rw [funT, funInG_union hF]
        cases evalR R (.integer b) (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g) <;> simp

/-- `fun_normalize/2` on the top type normalizes the top function of the arity. -/
theorem normalize_term_g (a : Nat) (hT : DomH N L (List.replicate a (.map []))) (hh : HashD N (· ∈ L) (topMap a)) :
    ∃ res, (∀ m, K + 14 ≤ m →
      Elixir.Module.Types.Descr.«fun_normalize/2» (D m) (.atom "term") (.integer a) = res) ∧
      NormResG Nd L N j (.atom "term") a res := by
  obtain ⟨res, run, cs⟩ := normalize_noneg_g ap (ga_top ap a hh) (top_noneg a) a hT
  refine ⟨res, fun m hm => ?_, ?_⟩
  · rw [Elixir.Module.Types.Descr.«fun_normalize/2».eq_def]
    simp [fun_arity_run, run m hm]
  have eqT : ∀ g, FunTG Nd L N j (topMap a) a g ↔ FunTG Nd L N j (.atom "term") a g := fun g =>
    ⟨fun _ => Or.inl rfl, fun _ => Or.inr ⟨_, rfl, (ga_funIn_top ap a a g).mpr rfl⟩⟩
  rcases cs with ⟨dom, Q, nQ, ne, hdom, sdom, rfl⟩ | ⟨dead, -, -⟩
  · exact Or.inl ⟨dom, Q, nQ.congr (fun g _ => eqT g), ne, hdom, sdom, rfl⟩
  · exact absurd ((eqT []).mpr (Or.inl rfl)) (dead [] (by simp))

/-- `fun_normalize/2` on static function types of the group. -/
theorem normalize_T_g {T : Term} (hT : GArg Nd L N (j + 1) T) (a : Nat)
    (hTd : DomH N L (List.replicate a (.map []))) (hh : HashD N (· ∈ L) (topMap a))
    {m : Nat} (hm : K + 30 ≤ m) :
    NormResG Nd L N j T a (Elixir.Module.Types.Descr.«fun_normalize/2» (D m) T (.integer a)) := by
  rcases hT with ⟨hX, rfl | ⟨X, rfl, -⟩⟩
  · obtain ⟨res, run, cs⟩ := normalize_term_g ap a hTd hh
    rw [run m (by omega)]; exact cs
  have sX := ga_fields ap hX
  rcases Classical.em (∃ R, mapLookup X (.atom "fun") = some (.tuple #[.atom "negation", R])) with neg | neg
  case inr =>
    obtain ⟨res, run, cs⟩ := normalize_noneg_g ap hX (fun R h => neg ⟨R, h⟩) a hTd
    rw [run m (by omega)]; exact cs
  obtain ⟨R, hF⟩ := neg
  -- The negation is normalized as its intersection with the top function of the arity.
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, rC, -, tC, sc⟩ := g_inter_maps ap.pk (ga_top ap a hh) hX (k := k) (by omega)
  have sC := ga_fields ap tC
  have inC : ∀ b g (vg : ∀ r ∈ g, FunSem.ValidRow b r), FunInG Nd L N j C b g ↔ b = a ∧ FunInG Nd L N j X b g := by
    intro b g vg
    rw [← gden_fn ap b g vg, sc, gden_fn ap b g vg, gden_fn ap b g vg, ga_funIn_top ap b a g]
  have cneg : ∀ R', mapLookup C (.atom "fun") ≠ some (.tuple #[.atom "negation", R']) := by
    intro R' h
    obtain ⟨M, rfl⟩ : ∃ M, R' = .map M := by
      rcases sC.fields "fun" _ h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
      obtain ⟨pos, M, e, -⟩ := fF
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      exact ⟨M, e.2⟩
    obtain ⟨b, hb⟩ := fresh_arities M
    have fC : FunInG Nd L N j C (max b (a + 1)) [] := by
      refine ⟨_, h, ?_⟩
      simp [arityOf, hb (max b (a + 1)) (by omega)]
    have := ((inC _ [] (by simp)).mp fC).1
    omega
  obtain ⟨res', run', cs'⟩ := normalize_noneg_g ap tC cneg a hTd
  have funX : ∀ g, (∀ r ∈ g, FunSem.ValidRow a r) →
      (FunTG Nd L N j (.map C) a g ↔ FunTG Nd L N j (.map X) a g) := by
    intro g vg
    constructor
    · rintro (h | ⟨Y, e, h⟩)
      · cases h
      · simp only [Term.map.injEq] at e; subst e; exact Or.inr ⟨X, rfl, ((inC a g vg).mp h).2⟩
    · rintro (h | ⟨Y, e, h⟩)
      · cases h
      · simp only [Term.map.injEq] at e; subst e; exact Or.inr ⟨C, rfl, (inC a g vg).mpr ⟨rfl, h⟩⟩
  -- The negation holds functions of arities it does not mention.
  have someFun : ∃ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) ∧
      FunTG Nd L N j (.map X) b g := by
    obtain ⟨M, rfl⟩ : ∃ M, R = .map M := by
      rcases sX.fields "fun" _ hF with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
      obtain ⟨pos, M, e, -⟩ := fF
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      exact ⟨M, e.2⟩
    obtain ⟨b, hb⟩ := fresh_arities M
    exact ⟨b, [], by simp, Or.inr ⟨X, rfl, _, hF, by simp [arityOf, hb b (Nat.le_refl _)]⟩⟩
  rw [Elixir.Module.Types.Descr.«fun_normalize/2».eq_def]
  simp only [getMapKeys_single, hF, Option.toList, fun_arity_run, Lynx.Except.ok_bind, rC,
    run' (k + 1) (by omega)]
  rcases cs' with ⟨dom, Q, nQ, ne, hdom, sdom, rfl⟩ | ⟨dead, n3, -⟩
  · exact Or.inl ⟨dom, Q, nQ.congr funX, ne, hdom, sdom, by simp⟩
  · -- What the intersection fails with is returned, or a `:badarity` for `:badfun`.
    have notOk : ∀ w, (do
        let r ← res'
        match r with
        | .atom "badfun" => do
          let x ← Elixir.Module.Types.Descr.«fun_negation_arities/1» (D (k + 1)) (.map X)
          Except.ok (Term.tuple #[.atom "badarity", .atom "negative", x])
        | o => Except.ok o) = .ok w → (∃ x y, w = .tuple #[.atom "badarity", x, y]) ∧ w ≠ .atom "badfun" := by
      intro w e
      cases hr : res' with
      | error err => simp [hr] at e
      | ok r =>
        simp only [hr, Lynx.Except.ok_bind] at e
        split at e
        · cases hz : Elixir.Module.Types.Descr.«fun_negation_arities/1» (D (k + 1)) (.map X) <;> simp [hz] at e
          subst e
          exact ⟨⟨_, _, rfl⟩, fun h => by cases h⟩
        · simp only [Except.ok.injEq] at e
          subst e
          rename_i nb
          rcases n3 r hr with h | h
          · exact absurd h nb
          · exact ⟨h, nb⟩
    refine Or.inr ⟨fun g vg h => dead g vg ((funX g vg).mpr h), fun w e => Or.inr (notOk _ e).1,
      ⟨fun e => absurd rfl (notOk _ e).2, fun h => ?_⟩⟩
    obtain ⟨b, g, vg, hg⟩ := someFun
    exact absurd hg (h b g vg)

end

/-! `fun_normalize_both/3` on gradual function types of a group. -/

/-- Argument lists every line of `Q` covers. -/
def CoversG (Nd L : List Term) (N j : Nat) (Q : List (List (Term × List Term × Term))) (x : List GW) : Prop :=
  ∀ q ∈ Q, ∃ p ∈ semP (GDen Nd L N (j + 1)) q, FunSem.InDomR p.1 x

/-- Domains of tuples: static types of the group one depth up holding tuples only, whose tuples are those of a
property. -/
def TupDomG (Nd L : List Term) (N j : Nat) (dom : Term) (P : List GW → Prop) : Prop :=
  GArg Nd L N (j + 1) dom ∧ (∀ w, GDen Nd L N (j + 1) dom w → ∃ vs, w = gwTup vs) ∧
    ∀ x, GDen Nd L N (j + 1) dom (gwTup x) ↔ P x

/-- What `fun_normalize_both/3` answers for a function whose static and dynamic parts are `Fs` and `Fd`, at the arity
`a`, as `NormBoth`. -/
def NormBothG (Nd L : List Term) (N j : Nat) (Fs Fd : Term) (a : Nat) (nb : Except Exception Term) : Prop :=
  (∃ dom Qs Qd, NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) a (FunTG Nd L N j Fs a) Qs ∧ Qs ≠ [] ∧
      NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) a (FunTG Nd L N j Fd a) Qd ∧ Qd ≠ [] ∧ GG Nd L N (j + 1) dom ∧
      TupDomG Nd L N j (upper dom) (fun w => CoversG Nd L N j Qs w ∨ CoversG Nd L N j Qd w) ∧
      (∀ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) → b ≠ a → ¬FunTG Nd L N j Fs b g) ∧
      nb = .ok (.tuple #[.atom "ok", dom, Term.list (Qs.reverse.map encP), Term.list (Qd.reverse.map encP)])) ∨
    (∃ dom Qd, (∀ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) → ¬FunTG Nd L N j Fs b g) ∧
      NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) a (FunTG Nd L N j Fd a) Qd ∧ Qd ≠ [] ∧ GG Nd L N (j + 1) dom ∧
      (∀ w, GDen Nd L N (j + 1) (upper dom) w) ∧
      nb = .ok (.tuple #[.atom "ok", dom, .nil, Term.list (Qd.reverse.map encP)])) ∨
    ((∀ x, nb ≠ .ok (.tuple #[.atom "ok", x])) ∧ (∀ x y z, nb ≠ .ok (.tuple #[.atom "ok", x, y, z])) ∧
      ((∃ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) ∧ b ≠ a ∧ FunTG Nd L N j Fs b g) ∨
        ∀ g : List (FunSem.Row GW), (∀ r ∈ g, FunSem.ValidRow a r) → ¬FunTG Nd L N j Fd a g))

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N d K)
include pk

/-- Static types of a group are gradual types with themselves as bounds. -/
theorem gg_static {a : Term} (ha : GArg Nd L N d a) : GG Nd L N d a ∧ lower a = a ∧ upper a = a := by
  rcases ha with ⟨ta, rfl | ⟨X, rfl, sX⟩⟩
  · exact ⟨gg_term, rfl, rfl⟩
  · exact ⟨Or.inl ⟨ta, Or.inr ⟨X, rfl, sX⟩⟩, by simp [lower, rmDyn_static sX], by simp [upper, sX]⟩

/-- The dynamic type of a static type: no lower bound, and the type as upper bound. -/
theorem dyn_gg {c : Term} (hc : GArg Nd L N d c) :
    GG Nd L N d (.map [(.atom "dynamic", c)]) ∧ lower (.map [(.atom "dynamic", c)]) = .map [] ∧
      upper (.map [(.atom "dynamic", c)]) = c := by
  have lo : lower (.map [(.atom "dynamic", c)]) = .map [] := by simp [lower, rmDyn]
  have up : upper (.map [(.atom "dynamic", c)]) = c := by simp [upper, mapLookup]
  refine ⟨Or.inr ⟨_, c, rfl, by simp [mapLookup], by simp [rmDyn]; exact pk.gc.ops.none, hc.1,
    fun w h => absurd h (gdw_none pk.gc w), ?_, ?_⟩, lo, up⟩
  · refine hashD_map.mpr fun e me => ?_
    simp only [List.mem_singleton] at me
    subst me
    exact ⟨hashD_atom, tda_hashD hc.1, fun i e => by cases e⟩
  · rcases hc.2 with rfl | ⟨Y, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Y, rfl⟩

end

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

theorem gdm_arg {t : Term} (h : GDm Nd L N j t) : GArg Nd L N (j + 1) t := by
  obtain ⟨X, rfl, sX⟩ := tupOnly_static h.2
  exact ⟨h.1, Or.inr ⟨X, rfl, sX⟩⟩

/-- The extended domain `fun_normalize_both/3` builds: the dynamic domain united with a dynamic static domain. -/
theorem dom_union_g {dd sd : Term} (hdd : GArg Nd L N (j + 1) dd) (hsd : GArg Nd L N (j + 1) sd) {m : Nat}
    (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_union/2» (D m) dd (.map [(.atom "dynamic", sd)]) = .ok c ∧
      GG Nd L N (j + 1) c ∧ (∀ w, GDen Nd L N (j + 1) (lower c) w ↔ GDen Nd L N (j + 1) dd w) ∧
      (∀ w, GDen Nd L N (j + 1) (upper c) w ↔ GDen Nd L N (j + 1) dd w ∨ GDen Nd L N (j + 1) sd w) := by
  obtain ⟨gdd, ldd, udd⟩ := gg_static ap.pk hdd
  obtain ⟨gs, ls, us⟩ := dyn_gg ap.pk hsd
  obtain ⟨c, run, gc, lc, uc⟩ := gg_union ap.pk gdd gs hm
  refine ⟨c, run, gc, fun w => ?_, fun w => ?_⟩
  · rw [lc, ldd, ls]; exact ⟨fun h => h.elim id fun h => absurd h (gdw_none ap.pk.gc w), Or.inl⟩
  · rw [uc, udd, us]

theorem tupDom_of_g {dd : Term} {P : List GW → Prop} (h : GDm Nd L N j dd)
    (sem : ∀ x, GDen Nd L N (j + 1) dd (gwTup x) ↔ P x) : TupDomG Nd L N j dd P :=
  ⟨gdm_arg ap h, fun _ hw => tupOnly_tuple ap.pk.gc h.2 hw, sem⟩

omit ap in
/-- Functions of a map of a union of arities, by the BDD of each arity. -/
theorem funTG_union {X R : List (Term × Term)} (hF : mapLookup X (.atom "fun") = some (.tuple #[.atom "union", .map R]))
    (a : Nat) (g : List (FunSem.Row GW)) :
    FunTG Nd L N j (.map X) a g ↔ evalR R (.integer a) (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g) = Bool.true := by
  rw [← funInG_union hF]
  exact ⟨fun h => h.elim (fun h => by cases h) fun ⟨Y, e, h⟩ => by simp only [Term.map.injEq] at e; subst e; exact h,
    fun h => Or.inr ⟨X, rfl, h⟩⟩

/-- `fun_normalize_both/3` once the static part normalizes to `:badfun`: the dynamic part alone. -/
theorem both_after_badfun_g {Fs Fd : Term} {a m : Nat} (hm : K + 25 ≤ m)
    (noS : ∀ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) → ¬FunTG Nd L N j Fs b g)
    (rD : NormResG Nd L N j Fd a (Elixir.Module.Types.Descr.«fun_normalize/2» (D m) Fd (.integer a))) :
    NormBothG Nd L N j Fs Fd a (do
      let r ← Elixir.Module.Types.Descr.«fun_normalize/2» (D m) Fd (.integer a)
      match r with
      | .tuple ⟨[.atom "ok", dd, da]⟩ => do
        let x ← Elixir.Module.Types.Descr.«dynamic/0»
        let y ← Elixir.Module.Types.Descr.«bare_union/2» (D m) dd x
        Except.ok (Term.tuple #[.atom "ok", y, .nil, da])
      | e => Except.ok e) := by
  rcases rD with ⟨dd, Qd, nQd, neQd, hdd, sdd, rd⟩ | ⟨deadD, shD, -⟩
  · rw [rd]
    obtain ⟨dom, ru, gd, -, ud⟩ := dom_union_g ap (gdm_arg ap hdd) ⟨tda_term (j + 1), Or.inl rfl⟩
      (m := m) (by omega)
    refine Or.inr (Or.inl ⟨dom, Qd, noS, nQd, neQd, gd,
      fun w => (ud w).mpr (Or.inr ((tyBase ap.pk.gc).den_term w)), ?_⟩)
    simp [Elixir.Module.Types.Descr.«dynamic/0», ru]
  · have pass : ∀ w, (do
        let r ← Elixir.Module.Types.Descr.«fun_normalize/2» (D m) Fd (.integer a)
        match r with
        | .tuple ⟨[.atom "ok", dd, da]⟩ => do
          let x ← Elixir.Module.Types.Descr.«dynamic/0»
          let y ← Elixir.Module.Types.Descr.«bare_union/2» (D m) dd x
          Except.ok (Term.tuple #[.atom "ok", y, .nil, da])
        | e => Except.ok e) = .ok w → w = .atom "badfun" ∨ ∃ x y, w = .tuple #[.atom "badarity", x, y] := by
      intro w e
      cases hr : Elixir.Module.Types.Descr.«fun_normalize/2» (D m) Fd (.integer a) with
      | error err => simp [hr] at e
      | ok r =>
        rcases shD r hr with rfl | ⟨x, y, rfl⟩ <;> simp [hr] at e <;> subst e
        · exact Or.inl rfl
        · exact Or.inr ⟨x, y, rfl⟩
    refine Or.inr (Or.inr ⟨fun x e => ?_, fun x y z e => ?_, Or.inr deadD⟩)
    · rcases pass _ e with h | ⟨_, _, h⟩ <;> simp at h
    · rcases pass _ e with h | ⟨_, _, h⟩ <;> simp at h

theorem normalize_both_gg {Xs : List (Term × Term)} (hXs : TDA Nd L N (j + 1) (.map Xs))
    {Fd : Term} (hFd : GArg Nd L N (j + 1) Fd)
    (inc : ∀ b g, (∀ r ∈ g, FunSem.ValidRow b r) → FunTG Nd L N j (.map Xs) b g → FunTG Nd L N j Fd b g)
    (a : Nat) (hTd : DomH N L (List.replicate a (.map []))) (hh : HashD N (· ∈ L) (topMap a))
    {m : Nat} (hm : K + 40 ≤ m) :
    NormBothG Nd L N j (.map Xs) Fd a
      (Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map Xs) Fd (.integer a)) := by
  have sX := ga_fields ap hXs
  have fdNil : Erlang.erlang.«==/2» Fd (.atom "nil") = .ok (.atom "false") := by
    rcases hFd.2 with rfl | ⟨Y, rfl, -⟩ <;> simp [Erlang.erlang.«==/2»]
  have rD := normalize_T_g ap hFd a hTd hh (m := m) (by omega)
  cases hlk : mapLookup Xs (.atom "fun") with
  | none =>
    have rS : Elixir.Module.Types.Descr.«fun_normalize/2» (D m) (.map Xs) (.integer a) = .ok (.atom "badfun") := by
      rw [Elixir.Module.Types.Descr.«fun_normalize/2».eq_def]; simp [getMapKeys_single, hlk]
    have noS : ∀ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) →
        ¬FunTG Nd L N j (.map Xs) b g := by
      intro b g _ h
      rcases h with h | ⟨Y, e, F', hF', -⟩
      · cases h
      · simp only [Term.map.injEq] at e; subst e; rw [hlk] at hF'; cases hF'
    rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
    simp [getMapKeys_single, hlk, rS, fdNil]
    exact both_after_badfun_g ap (by omega) noS rD
  | some F =>
    rcases sX.fields "fun" F hlk with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
    obtain ⟨pos, R, rfl, -, bR, kR⟩ := fF
    cases pos
    case false =>
      -- A negation holds functions of the arities it does not mention.
      simp only [Bool.false_eq_true, ite_false] at hlk
      obtain ⟨b, hb⟩ := fresh_arities R
      have other : FunTG Nd L N j (.map Xs) (max b (a + 1)) [] :=
        Or.inr ⟨Xs, rfl, _, hlk, by simp [arityOf, hb (max b (a + 1)) (by omega)]⟩
      have shape : ∀ w, Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map Xs) Fd (.integer a) = .ok w →
          ∃ x, w = .tuple #[.atom "badarity", .atom "negative", x] := by
        intro w e
        rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def] at e
        simp [getMapKeys_single, hlk] at e
        cases hz : Elixir.Module.Types.Descr.«fun_negation_arities/1» (D m) (.map Xs) <;> simp [hz] at e
        exact ⟨_, e.symm⟩
      refine Or.inr (Or.inr ⟨fun x e => ?_, fun x y z e => ?_, Or.inl ⟨_, [], by simp, by omega, other⟩⟩)
      · obtain ⟨_, h⟩ := shape _ e; simp at h
      · obtain ⟨_, h⟩ := shape _ e; simp at h
    simp only [ite_true] at hlk
    have hR := ga_arityBdds ap hXs hlk bR kR
    have fe := ap.fe
    have fd := ap.fd
    have cg : DenCongr (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) := ap.cg
    let rest := R.filter fun e => !decide (Term.compareExact (Term.fuel (.integer a) e.1) (.integer a) e.1 = .eq)
    obtain ⟨l, rl, sl⟩ := nonempty_arities_run fe fd cg (fun x h => ap.up h) (arityBdds_drop hR a)
    have restEq : ∀ (b : Nat) ρ, b ≠ a → evalR rest (.integer b) ρ = evalR R (.integer b) ρ := by
      intro b ρ hb
      simp only [evalR, rest, lookup_drop, Term.integer.injEq]
      rw [ite_eq_right (by omega)]
    have rS := normalize_T_g ap ⟨hXs, Or.inr ⟨Xs, rfl, sX.static⟩⟩ a hTd hh (m := m) (by omega)
    rcases rS with ⟨sd, Qs, nQs, neQs, hsd, ssd, run⟩ | ⟨deadS, shS, bfS⟩
    · -- The static part holds functions of the arity.
      obtain ⟨q₀, mq₀⟩ := List.exists_mem_of_ne_nil Qs neQs
      obtain ⟨N₀, g₀, vg₀, allP₀, noN₀, live0⟩ := nQs.witness mq₀
      have live₀ := live0 g₀ vg₀ allP₀ noN₀
      obtain ⟨b, hb⟩ : ∃ b, mapLookup R (.integer a) = some b := by
        have := (funTG_union hlk a g₀).mp live₀
        cases h : mapLookup R (.integer a) with
        | none => simp [evalR, h] at this
        | some b => exact ⟨b, rfl⟩
      have other : Elixir.Module.Types.Descr.«fun_other_non_empty_arities/2» (D m) (.map Xs) (.integer a) =
          .ok (Term.list l) := by
        unfold Elixir.Module.Types.Descr.«fun_other_non_empty_arities/2»
        simp [getMapKeys_single, hlk, Erlang.maps.«take/2», hb]
        exact rl m (by omega)
      cases l with
      | cons o os =>
        -- Some other arity holds functions.
        obtain ⟨b', g, vg, hb', hg⟩ : ∃ (b' : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b' r) ∧
            b' ≠ a ∧ evalR R (.integer b') (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g) = Bool.true := by
          refine Classical.byContradiction fun none => ?_
          have : o :: os = [] := sl.mpr fun b' g vg => by
            by_cases e : b' = a
            · subst e; simp [evalR, lookup_drop]
            · rw [restEq b' _ e]
              cases h : evalR R (.integer b') (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g)
              · rfl
              · exact absurd ⟨b', g, vg, e, h⟩ none
          cases this
        have nb : Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map Xs) Fd (.integer a) =
            .ok (.tuple #[.atom "badarity", .atom "positive", .cons (.integer a) (Term.list (o :: os))]) := by
          rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
          simp [getMapKeys_single, hlk, run, other, Term.list]
        rw [nb]
        exact Or.inr (Or.inr ⟨fun x e => by simp at e, fun x y z e => by simp at e,
          Or.inl ⟨b', g, vg, hb', (funTG_union hlk b' g).mpr hg⟩⟩)
      | nil =>
        have noOther : ∀ (b' : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b' r) → b' ≠ a →
            ¬FunTG Nd L N j (.map Xs) b' g := by
          intro b' g vg hb' h
          rw [funTG_union hlk, ← restEq b' _ hb', sl.mp rfl b' g vg] at h
          cases h
        rcases rD with ⟨dd, Qd, nQd, neQd, hdd, sdd, rd⟩ | ⟨deadD, -, -⟩
        · obtain ⟨dom, ru, gd, -, ud⟩ := dom_union_g ap (gdm_arg ap hdd) (gdm_arg ap hsd) (m := m) (by omega)
          obtain ⟨Z, rfl, sdS⟩ := tupOnly_static hsd.2
          have td := tupDom_of_g ap hdd sdd
          have ts := tupDom_of_g ap hsd ssd
          refine Or.inl ⟨dom, Qs, Qd, nQs, neQs, nQd, neQd, gd, ⟨gd.upArg ap.pk, fun w hw => ?_, fun w => ?_⟩,
            noOther, ?_⟩
          · rcases (ud w).mp hw with h | h
            · exact td.2.1 w h
            · exact ts.2.1 w h
          · rw [ud, td.2.2, ts.2.2]; exact or_comm
          · rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
            simp [getMapKeys_single, hlk, run, other, Term.list, fdNil, rd, sdS, ru]
        · exact absurd (inc a g₀ vg₀ live₀) (deadD g₀ vg₀)
    · -- The static part holds no function of the arity: some other arity, or none at all.
      have otherArity : ¬Elixir.Module.Types.Descr.«fun_normalize/2» (D m) (.map Xs) (.integer a) = .ok (.atom "badfun") →
          ∃ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) ∧ b ≠ a ∧
            FunTG Nd L N j (.map Xs) b g := by
        intro nbf
        rw [bfS] at nbf
        obtain ⟨b, hb⟩ := Classical.not_forall.mp nbf
        obtain ⟨g, hg⟩ := Classical.not_forall.mp hb
        obtain ⟨vg, h⟩ := Classical.not_imp.mp hg
        have h := Classical.not_not.mp h
        refine ⟨b, g, vg, fun e => ?_, h⟩
        subst e
        exact deadS g vg h
      cases hr : Elixir.Module.Types.Descr.«fun_normalize/2» (D m) (.map Xs) (.integer a) with
      | error err =>
        have nb : Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map Xs) Fd (.integer a) = .error err := by
          rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
          simp [getMapKeys_single, hlk, hr]
        rw [nb]
        refine Or.inr (Or.inr ⟨fun x e => ?_, fun x y z e => ?_, Or.inl (otherArity ?_)⟩)
        · cases e
        · cases e
        · rw [hr]; intro e; cases e
      | ok w =>
        rcases shS w hr with rfl | ⟨x, y, rfl⟩
        · rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
          simp [getMapKeys_single, hlk, hr, fdNil]
          exact both_after_badfun_g ap (by omega) (bfS.mp hr) rD
        · have nb : Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map Xs) Fd (.integer a) =
              .ok (.tuple #[.atom "badarity", x, y]) := by
            rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
            simp [getMapKeys_single, hlk, hr]
          rw [nb]
          refine Or.inr (Or.inr ⟨fun x e => ?_, fun x y z e => ?_, Or.inl (otherArity ?_)⟩)
          · simp at e
          · simp at e
          · rw [hr]; intro e; simp at e

/-- `fun_normalize_both/3` on a static function: its own lines, and its domain as a static one, the same lines for
both parts. -/
theorem normalize_both_sg {X : List (Term × Term)} (hX : TDA Nd L N (j + 1) (.map X))
    (a : Nat) (hTd : DomH N L (List.replicate a (.map []))) {m : Nat} (hm : K + 40 ≤ m) :
    NormBothG Nd L N j (.map X) (.map X) a
        (Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map X) (.atom "nil") (.integer a)) ∧
      ∀ (dom : Term) (Qs Qd : List (List (Term × List Term × Term))),
        Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map X) (.atom "nil") (.integer a) =
        .ok (.tuple #[.atom "ok", dom, Term.list (Qs.reverse.map encP), Term.list (Qd.reverse.map encP)]) → Qs = Qd := by
  have sX := ga_fields ap hX
  cases hlk : mapLookup X (.atom "fun") with
  | none =>
    have nb : Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map X) (.atom "nil") (.integer a) =
        .ok (.atom "badfun") := by
      have rS : Elixir.Module.Types.Descr.«fun_normalize/2» (D m) (.map X) (.integer a) = .ok (.atom "badfun") := by
        rw [Elixir.Module.Types.Descr.«fun_normalize/2».eq_def]; simp [getMapKeys_single, hlk]
      rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
      simp [getMapKeys_single, hlk, rS, Erlang.erlang.«==/2»]
    rw [nb]
    refine ⟨Or.inr (Or.inr ⟨fun x e => ?_, fun x y z e => ?_, Or.inr fun g _ h => ?_⟩), fun _ _ _ e => ?_⟩
    · simp at e
    · simp at e
    rotate_left
    · simp at e
    · rcases h with h | ⟨Y, e, F, hF, -⟩
      · cases h
      · simp only [Term.map.injEq] at e; subst e; rw [hlk] at hF; cases hF
  | some F =>
    rcases sX.fields "fun" F hlk with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
    obtain ⟨pos, R, rfl, -, bR, kR⟩ := fF
    cases pos
    case false =>
      simp only [Bool.false_eq_true, ite_false] at hlk
      obtain ⟨b, hb⟩ := fresh_arities R
      have other : FunTG Nd L N j (.map X) (max b (a + 1)) [] :=
        Or.inr ⟨X, rfl, _, hlk, by simp [arityOf, hb (max b (a + 1)) (by omega)]⟩
      have shape : ∀ w, Elixir.Module.Types.Descr.«fun_normalize_both/3» (D m) (.map X) (.atom "nil") (.integer a) =
          .ok w → ∃ x, w = .tuple #[.atom "badarity", .atom "negative", x] := by
        intro w e
        rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def] at e
        simp [getMapKeys_single, hlk] at e
        cases hz : Elixir.Module.Types.Descr.«fun_negation_arities/1» (D m) (.map X) <;> simp [hz] at e
        exact ⟨_, e.symm⟩
      refine ⟨Or.inr (Or.inr ⟨fun x e => ?_, fun x y z e => ?_, Or.inl ⟨_, [], by simp, by omega, other⟩⟩),
        fun _ _ _ e => ?_⟩
      · obtain ⟨_, h⟩ := shape _ e; simp at h
      · obtain ⟨_, h⟩ := shape _ e; simp at h
      · obtain ⟨_, h⟩ := shape _ e; simp at h
    simp only [ite_true] at hlk
    have hR := ga_arityBdds ap hX hlk bR kR
    have fe := ap.fe
    have fd := ap.fd
    have cg : DenCongr (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) := ap.cg
    obtain ⟨nb, rnb, cs⟩ := normalize_both_union fe fd cg (fun x h => ap.up h) hlk hR a hTd
    rw [rnb m (by omega)]
    rcases cs with ⟨b, dom, Q, hb, nQ, neQ, hdom, sdom, others, rfl⟩ | ⟨n2, n4, -, why⟩
    · have nP : NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) a (FunTG Nd L N j (.map X) a) Q :=
        nQ.toP.congr fun g _ => by rw [funTG_union hlk]; simp [evalR, hb]
      obtain ⟨gd, -, ud⟩ := gg_static ap.pk (gdm_arg ap hdom)
      have td := tupDom_of_g ap hdom sdom
      refine ⟨Or.inl ⟨dom, Q, Q, nP, neQ, nP, neQ, gd, ?_, fun b g vg hb' h => ?_, rfl⟩, fun _ Qs Qd e => ?_⟩
      rotate_left 2
      · simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
        exact (linesL_inj e.2.2.1).symm.trans (linesL_inj e.2.2.2.1)
      · rw [ud]
        exact ⟨td.1, td.2.1, fun w => (td.2.2 w).trans (or_self_iff).symm⟩
      · rw [funTG_union hlk, others b g vg hb'] at h; cases h
    · refine ⟨Or.inr (Or.inr ⟨fun x e => n2 x (Except.ok.inj e), fun x y z e => n4 x y z (Except.ok.inj e), ?_⟩),
        fun _ _ _ e => absurd (Except.ok.inj e) (n4 _ _ _)⟩
      rcases why with dead | ⟨b, g, vg, hb, h⟩
      · exact Or.inr fun g vg h => by rw [funTG_union hlk, dead g vg] at h; cases h
      · exact Or.inl ⟨b, g, vg, hb, (funTG_union hlk b g).mpr h⟩

end

/-! Gradual arguments of depth `j`. -/

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

theorem garg_ga {d : Nat} {a : Term} (h : GArg Nd L N d a) : GA a ∧ isDynB a = Bool.false := by
  rcases h.2 with rfl | ⟨X, rfl, sX⟩
  · exact ⟨Or.inl rfl, rfl⟩
  · exact ⟨Or.inr ⟨X, rfl⟩, by simp [isDynB, sX]⟩

/-- Lower bounds of gradual arguments are in their upper bounds, for the semantics of depth `j + 1`. -/
theorem gg_lu1 {a : Term} (ga : GG Nd L N j a) (w : GW) (h : GDen Nd L N (j + 1) (lower a) w) :
    GDen Nd L N (j + 1) (upper a) w :=
  (ga_transfer ap ga.up w).mp (ga.inv w ((ga_transfer ap ga.lo w).mpr h))

theorem any_empty_gg {args : List Term} (h : ∀ a ∈ args, GG Nd L N j a) {m : Nat} (hm : K ≤ m) :
    Erlang.lists.«any/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) (Term.list args) =
      .ok (boolAtom (args.any fun a => bp (∀ w, ¬GDen Nd L N (j + 1) (upper a) w))) :=
  any_list _ _ _ _ _ _ fun a ma => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:empty?/1».pure, gg_empty_upper ap.pk0 _ (h a ma),
      ga_empty1 ap (h a ma).up hm]

theorem map_upper_gg {args : List Term} (h : ∀ a ∈ args, GG Nd L N j a) (m : Nat) :
    Erlang.lists.«map/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "upper_bound" 1 #[]) (Term.list args) =
      .ok (Term.list (args.map upper)) :=
  map_list _ _ _ _ upper _ fun a ma => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:upper_bound/1».pure]
    exact upper_bound_run (h a ma).ubG

theorem map_lower_gg {args : List Term} (h : ∀ a ∈ args, GG Nd L N j a) (m : Nat) :
    Erlang.lists.«map/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "lower_bound" 1 #[]) (Term.list args) =
      .ok (Term.list (args.map lower)) :=
  map_list _ _ _ _ lower _ fun a ma => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:lower_bound/1».pure]
    exact lower_bound_run (h a ma).shape

omit ap in
theorem all_static_gg {args : List Term} (h : ∀ a ∈ args, GA a) (m : Nat) :
    Erlang.lists.«all/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-fun_apply_with_strategy/4-fun-0-" 1 #[])
      (Term.list args) = .ok (boolAtom (!args.any isDynB)) := by
  rw [all_list _ _ _ _ (fun a => !isDynB a) _ fun a ma => ?_]
  · congr 2
    induction args with
    | nil => rfl
    | cons x xs ih => simp only [List.all_cons, List.any_cons, Bool.not_or]; rw [ih (fun a ma => h a (List.mem_cons_of_mem _ ma))]
  rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_apply_with_strategy/4-fun-0-/1».pure]
  rcases h a ma with rfl | ⟨X, rfl⟩
  · rfl
  · cases e : mapLookup X (.atom "dynamic") <;>
      simp only [Elixir.Module.Types.Descr.«-fun_apply_with_strategy/4-fun-0-/1», unfold_map,
        Erlang.erlang.«is_map_key/2», equalExact_eq_decide, any_key] <;>
      simp [Erlang.erlang.«not/1», boolAtom, isDynB, e]

/-- Subtyping of tuple domains compares their tuples. -/
theorem tupDom_sub_g {A B : Term} {P Q : List GW → Prop} (hA : TupDomG Nd L N j A P) (dB : GArg Nd L N (j + 1) B)
    (sB : ∀ w, GDen Nd L N (j + 1) B (gwTup w) ↔ Q w) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) A B = .ok (boolAtom (bp (∀ w, P w → Q w))) := by
  rw [ga_sub ap hA.1.1 dB.1 hm]
  refine congrArg (fun x => Except.ok (boolAtom x)) (bp_congr ⟨fun h w hw => (sB w).mp (h _ ((hA.2.2 w).mpr hw)),
    fun h v hv => ?_⟩)
  obtain ⟨w, rfl⟩ := hA.2.1 v hv
  exact (sB w).mpr (h w ((hA.2.2 w).mp hv))

/-- The tuple of types of depth `j`, as a domain. -/
theorem tup_dom_g {Z : List Term} (hZ : ∀ z ∈ Z, TDA Nd L N j z) (hZA : DomH N L Z) :
    ∃ T, Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list Z) = .ok T ∧
      TupDomG Nd L N j T (fun w => FunSem.InDomR (Z.map (GDen Nd L N (j + 1))) w) ∧ GDm Nd L N j T := by
  obtain ⟨T, hT, run, sem⟩ := ap.fd.dom Z hZA fun z mz => hZ z mz
  exact ⟨T, run, tupDom_of_g ap hT sem, hT⟩

/-- The domain of gradual arguments, as a gradual type of the group one depth up: its upper bound holds the tuples of
their upper bounds, and its lower bound the tuples of their lower bounds. -/
theorem argsdom_sem_g {args : List Term} (hargs : ∀ a ∈ args, GG Nd L N j a)
    (hU : DomH N L (args.map upper)) (hL : DomH N L (args.map lower)) (hA : DomH N L args) :
    ∃ A, Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list args) = .ok A ∧ GG Nd L N (j + 1) A ∧
      TupDomG Nd L N j (upper A) (fun w => FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w) ∧
      TupDomG Nd L N j (lower A) (fun w => FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w) ∧
      ∃ X, A = .map X ∧ (mapLookup X (.atom "dynamic") = none → args.any isDynB = Bool.false) := by
  have gaArgs : ∀ e ∈ args, GA e := fun e me => (hargs e me).shape
  obtain ⟨kU, kL, leafU, leafL, run⟩ := args_domain_g args gaArgs
  have uE : ∀ z ∈ args.map upper, TDA Nd L N j z := by
    intro z mz; obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mz; exact (hargs a ma).up
  have lE : ∀ z ∈ args.map lower, TDA Nd L N j z := by
    intro z mz; obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mz; exact (hargs a ma).lo
  have uS : ∀ z ∈ args.map upper, GA z ∧ isDynB z = Bool.false := by
    intro z mz; obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mz; exact garg_ga ap ((hargs a ma).upArg ap.pk0)
  have lS : ∀ z ∈ args.map lower, GA z ∧ isDynB z = Bool.false := by
    intro z mz; obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mz; exact garg_ga ap (hargs a ma).loArg
  obtain ⟨TU, rTU, dTU, aTU⟩ := tup_dom_g ap uE hU
  obtain ⟨TL, rTL, dTL, aTL⟩ := tup_dom_g ap lE hL
  rw [args_domain_static (fun z mz => (uS z mz).1) (fun z mz => (uS z mz).2) leafU] at rTU
  rw [args_domain_static (fun z mz => (lS z mz).1) (fun z mz => (lS z mz).2) leafL] at rTL
  cases rTU; cases rTL
  -- Lower bounds are in upper bounds, argument by argument.
  have lowUp : ∀ w, FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w →
      FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w := by
    have each : ∀ a ∈ args, ∀ v, GDen Nd L N (j + 1) (lower a) v → GDen Nd L N (j + 1) (upper a) v :=
      fun a ma v h => gg_lu1 ap (hargs a ma) v h
    clear run leafU leafL dTU dTL aTU aTL uE lE uS lS gaArgs hU hL hA
    induction args with
    | nil => intro w h; exact h
    | cons a as ih =>
      intro w h
      cases w with
      | nil => exact h.elim
      | cons v ws =>
        exact ⟨each a List.mem_cons_self v h.1, ih (fun b mb => hargs b (List.mem_cons_of_mem _ mb))
          (fun b mb => each b (List.mem_cons_of_mem _ mb)) ws h.2⟩
  have hashA : ∀ T, Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list args) = .ok T → HashD N (· ∈ L) T :=
    hA
  rw [run] at hashA
  rw [run]
  cases hd : args.any isDynB
  · -- Static arguments: the domain is the tuple of them, its own bounds.
    have eq : args.map lower = args.map upper := by
      refine List.map_congr_left fun a ma => ?_
      have nd : isDynB a = Bool.false := by
        cases h : isDynB a
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨a, ma, h⟩) (by rw [hd]; simp)
      rcases gaArgs a ma with rfl | ⟨X, rfl⟩
      · rfl
      · simp only [isDynB, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at nd
        simp [lower, upper, nd, rmDyn_static nd]
    obtain ⟨g, lo, up⟩ := gg_static ap.pk dTU.1
    refine ⟨_, by simp, g, by rw [up]; exact dTU, ?_, _, rfl, fun _ => rfl⟩
    rw [lo, eq]; exact dTU
  · simp only [ite_true]
    simp only [hd, ite_true] at hashA
    cases hn : args.any fun e => isNoneB (lower e)
    · -- Gradual arguments with non-empty lower bounds: both tuples.
      simp only [hn, Bool.false_eq_true, ite_false] at hashA ⊢
      let X : List (Term × Term) := [(.atom "tuple", .tuple #[.integer kL, .atom "closed", Term.list (args.map lower)]),
        (.atom "dynamic", .map [(.atom "tuple", .tuple #[.integer kU, .atom "closed", Term.list (args.map upper)])])]
      have rm : rmDyn X = [(.atom "tuple", .tuple #[.integer kL, .atom "closed", Term.list (args.map lower)])] := by
        simp [X, rmDyn]
      have lo : lower (.map X) = .map [(.atom "tuple", .tuple #[.integer kL, .atom "closed", Term.list (args.map lower)])] := by
        simp only [lower, rm]
      have up : upper (.map X) = .map [(.atom "tuple", .tuple #[.integer kU, .atom "closed", Term.list (args.map upper)])] := by
        simp [upper, X, mapLookup]
      have gX : GG Nd L N (j + 1) (.map X) := by
        refine Or.inr ⟨X, _, rfl, by simp [X, mapLookup], by rw [rm]; exact dTL.1.1, dTU.1.1, fun w hw => ?_,
          hashA _ rfl, Or.inr ⟨_, rfl⟩⟩
        rw [rm] at hw
        obtain ⟨v, rfl⟩ := dTL.2.1 w hw
        exact (dTU.2.2 v).mpr (lowUp v ((dTL.2.2 v).mp hw))
      refine ⟨.map X, rfl, gX, by rw [up]; exact dTU, by rw [lo]; exact dTL, X, rfl, fun h => by simp [X, mapLookup] at h⟩
    · -- An empty lower bound: the dynamic part only.
      simp only [hn, ite_true] at hashA ⊢
      obtain ⟨gd, lo, up⟩ := dyn_gg ap.pk dTU.1
      refine ⟨_, rfl, gd, by rw [up]; exact dTU, ⟨by rw [lo]; exact ⟨ap.pk.gc.ops.none, Or.inr ⟨[], rfl, rfl⟩⟩,
        fun v hv => by rw [lo] at hv; exact absurd hv (gdw_none ap.pk.gc v), fun w => ?_⟩, _, rfl,
        fun h => by simp [mapLookup] at h⟩
      rw [lo]
      refine ⟨fun h => absurd h (gdw_none ap.pk.gc _), fun h => ?_⟩
      exfalso
      obtain ⟨a, ma, ha⟩ := List.any_eq_true.mp hn
      obtain ⟨v, hv⟩ := inDomR_mem _ w h (lower a) (List.mem_map.mpr ⟨a, ma, rfl⟩)
      have cmp : Term.compare (Term.fuel (lower a) (.map [])) (lower a) (.map []) = .eq := by
        simpa [isNoneB] using ha
      exact gdw_none ap.pk.gc v ((g_resp ap.pk (ap.up (hargs a ma).lo) ap.pk.gc.ops.none cmp v).mp hv)

end

/-! Results of applications: types with arrows of depth `j`, nodes included, as gradual types. -/

/-- A node is united with a gradual map as its unfolding. -/
theorem union_run_grad_node (d : Dispatcher) {e : Term} {A Y : List (Term × Term)} (tr : IsTriple e)
    (uA : Unf d e A) (nY : Y ≠ []) (g : (mapLookup Y (.atom "dynamic")).isSome) (sA : mapLookup A (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«bare_union/2» d e (.map Y) =
      Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map (alignT A)) (.map (alignT Y))
        (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) := by
  obtain ⟨x, y, z, rfl⟩ := tr
  have ne : Term.compare (Term.fuel (.tuple #[x, y, z]) (.map [])) (.tuple #[x, y, z]) (.map []) ≠ .eq := by
    rw [Term.compare_step]; simp [Compare.compareStep]
  have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
  cases hY : mapLookup Y (.atom "dynamic") with
  | none => rw [hY] at g; cases g
  | some Dy =>
    rcases uA with ⟨e, -⟩ | e | ⟨-, r, rr, ⟨rfl, ta⟩ | rfl⟩
    · cases e
    · cases e
    · unfold Elixir.Module.Types.Descr.«bare_union/2»
      simp [getMapKeys_single, Erlang.erlang.«==/2», hY, nY, ne, rr, unfold_term, ta, sA, Erlang.maps.«put/3», alignT,
        mapPut_of_lookup_none]
    · unfold Elixir.Module.Types.Descr.«bare_union/2»
      simp [getMapKeys_single, Erlang.erlang.«==/2», hY, nY, ne, rr, unfold_map, sA, Erlang.maps.«put/3», alignT,
        mapPut_of_lookup_none]

theorem bounds_node (d : Dispatcher) {e : Term} {A : List (Term × Term)} (tr : IsTriple e) (uA : Unf d e A)
    (sA : mapLookup A (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«upper_bound/1» d e = .ok (.map A) ∧
      Elixir.Module.Types.Descr.«lower_bound/1» d e = .ok (.map A) ∧
      Elixir.Module.Types.Descr.«dynamic/1» d e = .ok (.map [(.atom "dynamic", .map A)]) := by
  obtain ⟨x, y, z, rfl⟩ := tr
  have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
  have dX : Elixir.Module.Types.Descr.«dynamic/1» d (.map A) = .ok (.map [(.atom "dynamic", .map A)]) := by
    unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
  rcases uA with ⟨e, -⟩ | e | ⟨-, r, rr, ⟨rfl, ta⟩ | rfl⟩
  · cases e
  · cases e
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (unfold Elixir.Module.Types.Descr.«upper_bound/1»
       simp [getMapKeys_single, gt, rr, unfold_term, unfold_map, ta, sA])
    | (unfold Elixir.Module.Types.Descr.«upper_bound/1»
       simp [getMapKeys_single, gt, rr, unfold_map, sA])
    | (unfold Elixir.Module.Types.Descr.«lower_bound/1»
       simp [rr, unfold_term, unfold_map, ta, lower_bound_run (Or.inr ⟨A, rfl⟩), lower, rmDyn_static sA])
    | (unfold Elixir.Module.Types.Descr.«lower_bound/1»
       simp [rr, unfold_map, lower_bound_run (Or.inr ⟨A, rfl⟩), lower, rmDyn_static sA])
    | (unfold Elixir.Module.Types.Descr.«dynamic/1»
       simp [getMapKeys_single, gt, rr, unfold_term, unfold_map, ta, dX, sA])
    | (unfold Elixir.Module.Types.Descr.«dynamic/1»
       simp [getMapKeys_single, gt, rr, unfold_map, dX, sA])

theorem sub_node_g (d : Dispatcher) {e : Term} {A : List (Term × Term)} (tr : IsTriple e) (uA : Unf d e A)
    (b : Term) :
    Elixir.Module.Types.Descr.«subtype?/2» d e b = Elixir.Module.Types.Descr.«subtype?/2» d (.map A) b := by
  obtain ⟨x, y, z, rfl⟩ := tr
  rcases uA with ⟨e, -⟩ | e | ⟨-, r, rr, ⟨rfl, ta⟩ | rfl⟩
  · cases e
  · cases e
  · rw [Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def,
      Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def]
    simp [rr, unfold_term, ta, unfold_map]
  · rw [Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def,
      Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def]
    simp [rr, unfold_map]

theorem hashD_alignT {N : Nat} {Lf : Term → Prop} {X : List (Term × Term)} (h : HashD N Lf (.map X)) :
    HashD N Lf (.map (alignT X)) := by
  unfold alignT
  split
  · exact h
  · refine hashD_map.mpr fun e me => ?_
    rcases List.mem_append.mp me with me | me
    · exact hashD_map.mp h e me
    · simp only [List.mem_singleton] at me
      subst me
      exact ⟨hashD_atom, h, fun i e => by cases e⟩

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N d K)
include pk

/-- A node united with a gradual map, as its unfolding. -/
theorem gg_union_node {e : Term} {A Y : List (Term × Term)} (tr : IsTriple e) (uA : ∀ m, 3 ≤ m → Unf (D m) e A)
    (tA : TDA Nd L N d (.map A)) (gb : GG Nd L N d (.map Y)) (gY : (mapLookup Y (.atom "dynamic")).isSome)
    {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_union/2» (D m) e (.map Y) = .ok c ∧ GG Nd L N d c ∧
      (∀ w, GDen Nd L N d (lower c) w ↔ GDen Nd L N d (.map A) w ∨ GDen Nd L N d (lower (.map Y)) w) ∧
      (∀ w, GDen Nd L N d (upper c) w ↔ GDen Nd L N d (.map A) w ∨ GDen Nd L N d (upper (.map Y)) w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hK := pk.gc.hK
  have sA0 := (g_descr pk tA).static
  have ga : GG Nd L N d (.map A) := (gg_static pk ⟨tA, Or.inr ⟨A, rfl, sA0⟩⟩).1
  have nY : Y ≠ [] := by rintro rfl; simp [mapLookup] at gY
  have lX : TDA Nd L N d (.map (rmDyn A)) := ga.lo
  have lY : TDA Nd L N d (.map (rmDyn Y)) := gb.lo
  have uX := ga.up
  have uY := gb.up
  have sX := g_descr pk lX
  have sY := g_descr pk lY
  have calls : ∀ q x y, mapLookup (alignT A) q = some x → mapLookup (alignT Y) q = some y →
      ∃ u, Elixir.Module.Types.Descr.«bare_union/3» (D (k + 1)) q x y = .ok u := by
    intro q x y hx hy
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · obtain rfl := (compareExact_eq_atom q _).mp e
      rw [align_dyn] at hx hy; cases hx; cases hy
      obtain ⟨u, -, ru, -⟩ := g_dyn_union pk uX uY ga.up_shape gb.up_shape (k := k) (by omega)
      exact ⟨u, by rw [bare_union_dyn]; exact ru⟩
    · rw [align_lookup A e] at hx; rw [align_lookup Y e] at hy
      exact g_union_calls pk sX sY (by omega) q x y hx hy
  have keysY : ∀ q, (mapLookup (alignT Y) q).isSome → ∃ n, q = .atom n := by
    intro q h
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
    · rw [align_lookup Y e] at h; obtain ⟨n, -, e'⟩ := sY.keys q h; exact ⟨n, e'⟩
  obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "bare_union" #[]
    (Elixir.Module.Types.Descr.«bare_union/3» (D (k + 1)))
    (fun q v₁ v₂ => Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure (k + 1) q v₁ v₂)
    (alignT A) (alignT Y) keysY calls
  have run : Elixir.Module.Types.Descr.«bare_union/2» (D (k + 2)) e (.map Y) = .ok (.map U) :=
    (union_run_grad_node _ tr (uA _ (by omega)) nY gY sA0).trans rU
  have hU : HashD N (· ∈ L) (.map U) :=
    retD_iff.mp (RetD.mergeWith (cb_union pk.hN pk.leaf (k + 2)) (hashD_alignT ga.hash) (hashD_alignT gb.hash)) _ rU
  -- the static part looks up as the union of the static parts
  obtain ⟨Ul, -, lUl, hUl, sUl⟩ := g_union_maps pk lX lY (k := k + 1) (by omega)
  have lookL : ∀ q, mapLookup (rmDyn U) q = mapLookup Ul q := by
    have m₁ := mergeR_rmDyn lU
    rw [rmDyn_alignT, rmDyn_alignT] at m₁
    exact mergeR_lookup m₁ lUl (g_union_calls pk sX sY (by omega))
  have tL := tda_lookup_congr (map_notin pk.gc) hUl lookL (hashD_rmDyn hU)
  have eL : ∀ w, GDen Nd L N d (.map (rmDyn U)) w ↔ GDen Nd L N d (.map Ul) w := gdw_lookup_congr pk.gc lookL
  -- the dynamic part looks up as the union of the dynamic parts
  obtain ⟨Du, Cu, rDu, -, hCu, sCu, shp⟩ := g_dyn_union pk uX uY ga.up_shape gb.up_shape (k := k) (by omega)
  have dU : mapLookup U (.atom "dynamic") = some Du :=
    (lU _).2.2 _ _ _ (align_dyn A) (align_dyn Y) (by rw [bare_union_dyn]; exact rDu)
  have hDu := hashD_of_lookup hU dU
  have tDu : TDA Nd L N d Du ∧ (∀ w, GDen Nd L N d Du w ↔ GDen Nd L N d Cu w) ∧
      (Du = .atom "term" ∨ ∃ B, Du = .map B) := by
    rcases shp with ⟨rfl, rfl⟩ | ⟨V, C, rfl, rfl, e⟩
    · exact ⟨hCu, fun _ => Iff.rfl, Or.inl rfl⟩
    · exact ⟨tda_lookup_congr (map_notin pk.gc) hCu e hDu, gdw_lookup_congr pk.gc e, Or.inr ⟨V, rfl⟩⟩
  have eA : lower (.map A) = .map A ∧ upper (.map A) = .map A := (gg_static pk ⟨tA, Or.inr ⟨A, rfl, sA0⟩⟩).2
  have lo : ∀ w, GDen Nd L N d (lower (.map U)) w ↔
      GDen Nd L N d (.map A) w ∨ GDen Nd L N d (lower (.map Y)) w := fun w => by
    rw [← eA.1]; exact (eL w).trans (sUl w)
  have up : ∀ w, GDen Nd L N d (upper (.map U)) w ↔
      GDen Nd L N d (.map A) w ∨ GDen Nd L N d (upper (.map Y)) w := fun w => by
    rw [upper_dyn dU, ← eA.2]; exact (tDu.2.1 w).trans (sCu w)
  refine ⟨_, run, Or.inr ⟨U, Du, rfl, dU, tL, tDu.1, fun w h => ?_, hU, tDu.2.2⟩, lo, up⟩
  have := (up w).mpr (((lo w).mp h).imp id (gb.inv w))
  rwa [upper_dyn dU] at this

end

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

/-- Types with arrows of depth `j` hold the values of a static one of the same depth: themselves, or the unfolding of
a node. -/
theorem el_canon_g {e : Term} (he : TDA Nd L N j e) :
    ∃ c, GArg Nd L N j c ∧ (∀ w, GDen Nd L N (j + 1) e w ↔ GDen Nd L N (j + 1) c w) ∧
      (e = c ∨ IsTriple e ∧ ∃ A, c = .map A ∧ ∀ m, 3 ≤ m → Unf (D m) e A) := by
  rcases ap.pk0.gc.cases he with rfl | mn | ⟨M, rfl, sM⟩
  · exact ⟨_, ⟨he, Or.inl rfl⟩, fun _ => Iff.rfl, Or.inl rfl⟩
  · obtain ⟨k, x, S, rfl⟩ := ap.pk0.gc.shape _ mn
    obtain ⟨A, uA, sA, eA⟩ := eld_unf ap.pk0.gc he (by intro h; cases h)
    have tA := ap.unf0 he uA
    refine ⟨.map A, ⟨tA, Or.inr ⟨A, rfl, sA.static⟩⟩, fun w => ?_, Or.inr ⟨⟨_, _, _, rfl⟩, A, rfl, uA⟩⟩
    rw [← ga_transfer ap he, ← ga_transfer ap tA]
    exact eA w
  · exact ⟨_, ⟨he, Or.inr ⟨M, rfl, sM.static⟩⟩, fun _ => Iff.rfl, Or.inl rfl⟩

/-- A static result united with a dynamic one: the static one as lower bound, and both as upper bound. -/
theorem union_res_g {e c : Term} (he : TDA Nd L N j e) (hc : GArg Nd L N j c) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«bare_union/2» (D m) e (.map [(.atom "dynamic", c)]) = .ok r ∧
      GG Nd L N (j + 1) r ∧ (∀ w, GDen Nd L N (j + 1) (lower r) w ↔ GDen Nd L N (j + 1) e w) ∧
      (∀ w, GDen Nd L N (j + 1) (upper r) w ↔ GDen Nd L N (j + 1) e w ∨ GDen Nd L N (j + 1) c w) := by
  have hc' : GArg Nd L N (j + 1) c := ⟨ap.up hc.1, hc.2⟩
  obtain ⟨gd, ld, ud⟩ := dyn_gg ap.pk hc'
  have nn := fun w => gdw_none ap.pk.gc w
  obtain ⟨c', hc'', sem, h⟩ := el_canon_g ap he
  rcases h with rfl | ⟨tr, A, rfl, uA⟩
  · obtain ⟨gc', lc', uc'⟩ := gg_static ap.pk ⟨ap.up hc''.1, hc''.2⟩
    obtain ⟨r, run, gr, lr, ur⟩ := gg_union ap.pk gc' gd hm
    refine ⟨r, run, gr, fun w => ?_, fun w => ?_⟩
    · rw [lr, lc', ld]; exact ⟨fun h => h.elim id fun h => absurd h (nn w), Or.inl⟩
    · rw [ur, uc', ud]
  · obtain ⟨r, run, gr, lr, ur⟩ := gg_union_node ap.pk tr uA (ap.up hc''.1) gd (by simp [mapLookup]) hm
    refine ⟨r, run, gr, fun w => ?_, fun w => ?_⟩
    · rw [lr, ld, sem]; exact ⟨fun h => h.elim id fun h => absurd h (nn w), Or.inl⟩
    · rw [ur, ud, sem]

/-- The bounds, the dynamic type, and the inclusions of a type with arrows of depth `j`. -/
theorem el_ops_g {e : Term} (he : TDA Nd L N j e) (m : Nat) :
    ∃ c, GArg Nd L N j c ∧ (∀ w, GDen Nd L N (j + 1) e w ↔ GDen Nd L N (j + 1) c w) ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D (m + 3)) e = .ok c ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D (m + 3)) e = .ok c ∧
      Elixir.Module.Types.Descr.«dynamic/1» (D (m + 3)) e = .ok (.map [(.atom "dynamic", c)]) ∧
      (K ≤ m + 3 → ∀ b, GG Nd L N (j + 1) b → Elixir.Module.Types.Descr.«subtype?/2» (D (m + 3)) e b =
        .ok (boolAtom (bp (GSub Nd L N (j + 1) c (lower b) ∧ GSub Nd L N (j + 1) c (upper b))))) := by
  obtain ⟨c, hc, sem, h⟩ := el_canon_g ap he
  refine ⟨c, hc, sem, ?_⟩
  obtain ⟨g, lo, up⟩ := gg_static ap.pk ⟨ap.up hc.1, hc.2⟩
  have subC : K ≤ m + 3 → ∀ b, GG Nd L N (j + 1) b → Elixir.Module.Types.Descr.«subtype?/2» (D (m + 3)) c b =
      .ok (boolAtom (bp (GSub Nd L N (j + 1) c (lower b) ∧ GSub Nd L N (j + 1) c (upper b)))) := by
    intro hm b gb
    rw [gg_sub ap.pk g gb hm, lo, up]
  rcases h with rfl | ⟨tr, A, rfl, uA⟩
  · have ubE : UB e := by
      rcases hc.2 with rfl | ⟨X, rfl, sX⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨X, rfl, fun Dy e => by rw [sX] at e; cases e⟩
    refine ⟨by rw [upper_bound_run ubE, up], ?_, ?_, subC⟩
    · rw [lower_bound_run (hc.2.imp id fun ⟨X, e, _⟩ => ⟨X, e⟩), lo]
    · rcases hc.2 with rfl | ⟨X, rfl, sX⟩
      · unfold Elixir.Module.Types.Descr.«dynamic/1»; rfl
      · unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sX]
  · obtain ⟨ub, lb, dy⟩ := bounds_node (D (m + 3)) tr (uA _ (by omega)) (tda_static_map ap.pk0 hc.1)
    refine ⟨ub, lb, dy, fun hm b gb => ?_⟩
    rw [sub_node_g _ tr (uA _ (by omega))]
    exact subC hm b gb

end

/-! What `fun_apply_with_strategy/4` computes on gradual types of a group. -/

/-- The bounds of a result: static types of the group one depth up holding `Lo` and `Up`, the lower one only in
dynamic mode. -/
def ResSemG (Nd L : List Term) (N j m : Nat) (s r : Term) (Lo Up : GW → Prop) : Prop :=
  ∃ lr ur, Elixir.Module.Types.Descr.«lower_bound/1» (D m) r = .ok lr ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) r = .ok ur ∧ GArg Nd L N (j + 1) lr ∧ GArg Nd L N (j + 1) ur ∧
    (∀ v, GDen Nd L N (j + 1) ur v ↔ Up v) ∧ (s = .atom "false" → ∀ v, GDen Nd L N (j + 1) lr v ↔ Lo v) ∧
    (∀ b, GG Nd L N (j + 1) b → Elixir.Module.Types.Descr.«subtype?/2» (D m) r b =
      .ok (boolAtom (bp (GSub Nd L N (j + 1) lr (lower b) ∧ GSub Nd L N (j + 1) ur (upper b))))) ∧
    GSub Nd L N (j + 1) lr ur

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

theorem any_empty_sg {Z : List Term} (h : ∀ z ∈ Z, TDA Nd L N j z) {m : Nat} (hm : K ≤ m) :
    Erlang.lists.«any/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) (Term.list Z) =
      .ok (boolAtom (Z.any fun z => bp (∀ v, ¬GDen Nd L N (j + 1) z v))) :=
  any_list _ _ _ _ _ _ fun z mz => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:empty?/1».pure, ga_empty1 ap (h z mz) hm]

/-- `fun_apply_static/2` applies lines to argument types of depth `j`: the image of the live functions on them. -/
theorem apply_img_g {Z : List Term} (hZ : ∀ z ∈ Z, TDA Nd L N j z)
    (ne : ∀ z ∈ Z, ∃ v, GDen Nd L N (j + 1) z v) {Live : List (FunSem.Row GW) → Prop}
    {Q : List (List (Term × List Term × Term))}
    (nQ : NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) Z.length Live Q) {m : Nat} (hm : K + 7 ≤ m) :
    ∃ r, TDA Nd L N j r ∧
      Elixir.Module.Types.Descr.«fun_apply_static/2» (D m) (Term.list Z) (Term.list (Q.reverse.map encP)) = .ok r ∧
      ∀ v, GDen Nd L N (j + 1) r v ↔ ImgP Z.length Live (FunSem.InDomR (Z.map (GDen Nd L N (j + 1)))) v := by
  obtain ⟨r, hr, run, sem⟩ := apply_static_lines ap.fe Z.length Z hZ ne rfl
    Q.reverse (fun q mq => nQ.pos q (List.mem_reverse.mp mq))
  obtain ⟨w, hw⟩ := inDomR_exists (Z.map (GDen Nd L N (j + 1))) fun u mu => by
    obtain ⟨z, mz, rfl⟩ := List.mem_map.mp mu; exact ne z mz
  refine ⟨r, hr, run m (by omega), fun v => ?_⟩
  rw [sem, ← app_imageP nQ (fun x hx => by simpa using FunSem.inDomR_length hx) ⟨w, hw⟩ v]
  exact ⟨fun ⟨q, mq, h⟩ => ⟨q, List.mem_reverse.mp mq, h⟩, fun ⟨q, mq, h⟩ => ⟨q, List.mem_reverse.mpr mq, h⟩⟩

theorem dyn_bounds {c : Term} (hc : GArg Nd L N (j + 1) c) (m : Nat) :
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) (.map [(.atom "dynamic", c)]) = .ok c ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D m) (.map [(.atom "dynamic", c)]) = .ok (.map []) := by
  refine ⟨?_, ?_⟩
  · rw [upper_bound_run (Or.inr ⟨_, rfl, fun Dy e => ?_⟩)]
    · simp [upper, mapLookup]
    · simp [mapLookup] at e; subst e
      rcases hc.2 with h | ⟨Y, h, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, h⟩
  · rw [lower_bound_run (Or.inr ⟨_, rfl⟩)]; simp [lower, rmDyn]

theorem none_arg : GArg Nd L N (j + 1) (.map []) := ⟨ap.pk.gc.ops.none, Or.inr ⟨[], rfl, rfl⟩⟩

/-- The result `{dynamic: c}` of an application. -/
theorem dyn_res {c : Term} (hc : GArg Nd L N (j + 1) c) {m : Nat} (hm : K ≤ m) (s' : Term) {Lo Up : GW → Prop}
    (upSem : ∀ v, GDen Nd L N (j + 1) c v ↔ Up v) (hLo : s' = .atom "false" → ∀ v, ¬Lo v) :
    ResSemG Nd L N j m s' (.map [(.atom "dynamic", c)]) Lo Up := by
  obtain ⟨gd, ld, ud⟩ := dyn_gg ap.pk hc
  obtain ⟨ub, lb⟩ := dyn_bounds ap hc m
  refine ⟨_, _, lb, ub, none_arg ap, hc, upSem, fun h v => ⟨fun h' => absurd h' (gdw_none ap.pk.gc v),
    fun h' => absurd h' (hLo h v)⟩, fun b gb => ?_, fun v h => absurd h (gdw_none ap.pk.gc v)⟩
  rw [gg_sub ap.pk gd gb hm, ld, ud]

/-- `fun_apply_static/2` on argument types `Z`, united with a dynamic type: the image of the static lines, below the
dynamic type, unless some argument is empty. -/
theorem static_mixed_g {Fs : Term} {a : Nat} {q : List (Term × List Term × Term)}
    {Qs' : List (List (Term × List Term × Term))}
    (nQs : NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) a (FunTG Nd L N j Fs a) (q :: Qs'))
    {c : Term} (hc : GArg Nd L N j c) {Up : GW → Prop} (upSem : ∀ v, GDen Nd L N (j + 1) c v ↔ Up v)
    {Z : List Term} (hZ : ∀ z ∈ Z, TDA Nd L N j z) (lenZ : Z.length = a)
    (inUp : ∀ v, ImgP a (FunTG Nd L N j Fs a) (FunSem.InDomR (Z.map (GDen Nd L N (j + 1)))) v → Up v)
    {m : Nat} (hm : K + 30 ≤ m) :
    ∃ sr r, (Z.any (fun z => bp (∀ v, ¬GDen Nd L N (j + 1) z v)) = Bool.false →
        Elixir.Module.Types.Descr.«fun_apply_static/2» (D (m + 1)) (Term.list Z)
          (Term.list (List.map encP (q :: Qs')).reverse) = .ok sr) ∧
      (Z.any (fun z => bp (∀ v, ¬GDen Nd L N (j + 1) z v)) = Bool.true → sr = .map []) ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D (m + 1)) sr (.map [(.atom "dynamic", c)]) = .ok r ∧
      ∀ s', ResSemG Nd L N j (m + 1) s' r
        (ImgP a (FunTG Nd L N j Fs a) (FunSem.InDomR (Z.map (GDen Nd L N (j + 1))))) Up := by
  have hc' : GArg Nd L N (j + 1) c := ⟨ap.up hc.1, hc.2⟩
  cases hE : Z.any (fun z => bp (∀ v, ¬GDen Nd L N (j + 1) z v))
  · -- Every argument holds values: the static image, united with the dynamic one.
    have neZ : ∀ z ∈ Z, ∃ v, GDen Nd L N (j + 1) z v := fun z mz =>
      Classical.byContradiction fun none => by
        have := List.any_eq_false.mp hE z mz
        rw [bp_true.mpr fun v hv => none ⟨v, hv⟩] at this
        exact this rfl
    obtain ⟨sr, hsr, rsr, ssr⟩ := apply_img_g ap (Live := FunTG Nd L N j Fs a) hZ neZ
      (by rw [lenZ]; exact nQs) (m := m + 1) (by omega)
    rw [lenZ] at ssr
    obtain ⟨r, ru, gr, lr, ur⟩ := union_res_g ap hsr hc (m := m + 1) (by omega)
    refine ⟨sr, r, (fun _ => by simpa [List.map_reverse] using rsr), (fun h => by cases h), ru, fun s' => ?_⟩
    refine ⟨lower r, upper r, lower_bound_run gr.shape, upper_bound_run gr.ubG, gr.loArg, gr.upArg ap.pk,
      fun v => ?_, fun _ v => ?_, fun b gb => gg_sub ap.pk gr gb (by omega), gr.inv⟩
    · rw [ur]
      exact ⟨fun h => h.elim (fun h => inUp v ((ssr v).mp h)) (upSem v).mp,
        fun h => Or.inr ((upSem v).mpr h)⟩
    · rw [lr]; exact ssr v
  · -- Some argument is empty: no static image.
    obtain ⟨z, mz, hz⟩ := List.any_eq_true.mp hE
    have none : ∀ v, ¬ImgP a (FunTG Nd L N j Fs a) (FunSem.InDomR (Z.map (GDen Nd L N (j + 1)))) v := by
      rintro v ⟨g, -, -, x, hx, -⟩
      obtain ⟨u, hu⟩ := inDomR_mem Z x hx z mz
      exact bp_true.mp hz u hu
    refine ⟨.map [], .map [(.atom "dynamic", c)], (fun h => by cases h), (fun _ => rfl), ?_, fun s' => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bare_union/2».eq_def]; simp [Erlang.erlang.«==/2»]
    · exact dyn_res ap hc' (by omega) s' upSem fun _ v h => none v h

/-- `fun_apply_result/5`: its lower bound holds the image of the static part on the lower bounds of the arguments in
dynamic mode, and its upper bound the image of the dynamic part on their upper bounds. -/
theorem result_sem_g {Fs Fd : Term} {Qs Qd : List (List (Term × List Term × Term))}
    {args : List Term} (hargs : ∀ x ∈ args, GG Nd L N j x)
    (ne : ∀ x ∈ args, ∃ v, GDen Nd L N (j + 1) (upper x) v)
    (nQs : NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) args.length (FunTG Nd L N j Fs args.length) Qs)
    (nQd : NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) args.length (FunTG Nd L N j Fd args.length) Qd)
    (neQd : Qd ≠ [])
    (inc : ∀ g, (∀ r ∈ g, FunSem.ValidRow args.length r) → FunTG Nd L N j Fs args.length g →
      FunTG Nd L N j Fd args.length g)
    (allS : Bool) (hall : allS = Bool.true → Qs = Qd ∧
      (∀ g, FunTG Nd L N j Fs args.length g ↔ FunTG Nd L N j Fd args.length g) ∧ ∀ x ∈ args, isDynB x = Bool.false)
    {s : Term} (hs : s = .atom "true" ∨ s = .atom "false") {m : Nat} (hm : K + 30 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«fun_apply_result/5» (D (m + 1)) (Term.list args) (Term.list (Qs.reverse.map encP))
        (Term.list (Qd.reverse.map encP)) (boolAtom allS) s = .ok r ∧
      ResSemG Nd L N j (m + 1) s r
        (ImgP args.length (FunTG Nd L N j Fs args.length)
          (FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1)))))
        (ImgP args.length (FunTG Nd L N j Fd args.length)
          (FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))))) := by
  have uZ : ∀ z ∈ args.map upper, TDA Nd L N j z := by
    intro z mz; obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mz; exact (hargs x mx).up
  have lZ : ∀ z ∈ args.map lower, TDA Nd L N j z := by
    intro z mz; obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mz; exact (hargs x mx).lo
  have uNe : ∀ z ∈ args.map upper, ∃ v, GDen Nd L N (j + 1) z v := by
    intro z mz; obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mz; exact ne x mx
  have lenU : (args.map upper).length = args.length := List.length_map ..
  have lenL : (args.map lower).length = args.length := List.length_map ..
  -- Lower bounds are in upper bounds.
  have lowUp : ∀ w, FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w →
      FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w := by
    have each : ∀ a ∈ args, ∀ v, GDen Nd L N (j + 1) (lower a) v → GDen Nd L N (j + 1) (upper a) v :=
      fun a ma v h => gg_lu1 ap (hargs a ma) v h
    clear ne uZ lZ uNe lenU lenL nQs nQd inc hall
    induction args with
    | nil => intro w h; exact h
    | cons a as ih =>
      intro w h
      cases w with
      | nil => exact h.elim
      | cons v ws =>
        exact ⟨each a List.mem_cons_self v h.1, ih (fun b mb => hargs b (List.mem_cons_of_mem _ mb))
          (fun b mb => each b (List.mem_cons_of_mem _ mb)) ws h.2⟩
  -- The dynamic image.
  obtain ⟨dr, hdr, rdr, sdr⟩ := apply_img_g ap (Live := FunTG Nd L N j Fd args.length) uZ uNe
    (by rw [lenU]; exact nQd) (m := m + 1) (by omega)
  rw [lenU] at sdr
  have mapU := map_upper_gg ap hargs m
  have mapL := map_lower_gg ap hargs m
  rw [List.map_reverse] at rdr
  -- The dynamic image, as the static type its dynamic type wraps.
  obtain ⟨c, hc, sc, cases⟩ := el_canon_g ap hdr
  cases allS
  case true =>
    obtain ⟨rfl, eqF, st⟩ := hall rfl
    have same : ∀ x ∈ args, upper x = x ∧ lower x = x := by
      intro x mx
      rcases (hargs x mx).shape with rfl | ⟨X, rfl⟩
      · exact ⟨rfl, rfl⟩
      · have := st _ mx
        simp only [isDynB, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
        exact ⟨by simp [upper, this], by simp [lower, rmDyn_static this]⟩
    have eU : args.map upper = args := (List.map_congr_left fun x mx => (same x mx).1).trans (List.map_id args)
    have eL : args.map lower = args := (List.map_congr_left fun x mx => (same x mx).2).trans (List.map_id args)
    rw [eU] at rdr sdr
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨c', hc', sc', ub, lb, -, subE⟩ := el_ops_g ap hdr m'
    unfold Elixir.Module.Types.Descr.«fun_apply_result/5»
    simp [boolAtom, Erlang.erlang.«/=/2», Lynx.Except.andAlso, rdr]
    have cU : List.map (GDen Nd L N (j + 1) ∘ upper) args = List.map (GDen Nd L N (j + 1)) args := by
      rw [← List.map_map, eU]
    have cL : List.map (GDen Nd L N (j + 1) ∘ lower) args = List.map (GDen Nd L N (j + 1)) args := by
      rw [← List.map_map, eL]
    simp only [cU, cL]
    exact ⟨c', c', lb, ub, ⟨ap.up hc'.1, hc'.2⟩, ⟨ap.up hc'.1, hc'.2⟩, fun v => (sc' v).symm.trans (sdr v),
      fun _ v => (sc' v).symm.trans
      ((sdr v).trans ⟨fun h => imgP_mono (fun g _ hg => (eqF g).mpr hg) (fun x hx => hx) h,
        fun h => imgP_mono (fun g _ hg => (eqF g).mp hg) (fun x hx => hx) h⟩), subE (by omega), fun _ h => h⟩
  unfold Elixir.Module.Types.Descr.«fun_apply_result/5»
  simp only [boolAtom, Bool.false_eq_true, ite_false]
  simp [Erlang.erlang.«/=/2», Lynx.Except.andAlso, mapU, rdr]
  -- The inlined `dynamic/1` of the dynamic image.
  have hcases : (dr = .atom "term" ∧ c = dr) ∨ (∃ X, dr = .map X ∧ mapLookup X (.atom "dynamic") = none ∧ c = dr) ∨
      (∃ x y z A, dr = .tuple #[x, y, z] ∧ c = .map A ∧ mapLookup A (.atom "dynamic") = none ∧
        ((Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) (.tuple #[x, y, z]) = .ok (.atom "term") ∧
            Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map A)) ∨
          Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) (.tuple #[x, y, z]) = .ok (.map A))) := by
    rcases cases with hcEq | ⟨⟨x, y, z, hxyz⟩, A, hcA, uA⟩
    · rcases hc.2 with h | ⟨X, h, sX⟩
      · exact Or.inl ⟨hcEq.trans h, hcEq.symm⟩
      · exact Or.inr (Or.inl ⟨X, hcEq.trans h, sX, hcEq.symm⟩)
    · have sA : mapLookup A (.atom "dynamic") = none := by
        rcases hc.2 with h | ⟨X, h, sX⟩
        · rw [hcA] at h; cases h
        · rw [hcA] at h; cases h; exact sX
      refine Or.inr (Or.inr ⟨x, y, z, A, hxyz, hcA, sA, ?_⟩)
      subst hxyz
      rcases uA (m + 1) (by omega) with ⟨e, -⟩ | e | ⟨-, r, rr, ⟨rfl, ta⟩ | rfl⟩
      · cases e
      · cases e
      · exact Or.inl ⟨rr, ta⟩
      · exact Or.inr rr
  rcases hcases with ⟨hdt, hcd⟩ | ⟨X, hX, sX, hcd⟩ | ⟨x, y, z, A, hxyz, hcd, sA, ⟨rr, ta⟩ | rr⟩
  case' inl => subst hdt; simp [getMapKeys]; rw [← hcd]
  case' inr.inl => subst hX; simp [getMapKeys_single, sX]; rw [← hcd]
  case' inr.inr.inl =>
    subst hxyz
    have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
    have dX : Elixir.Module.Types.Descr.«dynamic/1» (D (m + 1)) (.map A) =
        .ok (.map [(.atom "dynamic", .map A)]) := by
      unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
    simp [gt, rr, unfold_term, ta, dX]
    rw [← hcd]
  case' inr.inr.inr =>
    subst hxyz
    have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
    have dX : Elixir.Module.Types.Descr.«dynamic/1» (D (m + 1)) (.map A) =
        .ok (.map [(.atom "dynamic", .map A)]) := by
      unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
    simp [gt, rr, unfold_map, dX]
    rw [← hcd]
  all_goals
    have hc' : GArg Nd L N (j + 1) c := ⟨ap.up hc.1, hc.2⟩
    have upSem : ∀ v, GDen Nd L N (j + 1) c v ↔ ImgP args.length (FunTG Nd L N j Fd args.length)
        (FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1)))) v := fun v => (sc v).symm.trans (sdr v)
    -- A static image is in the dynamic one.
    have inImg : ∀ {Z : List Term}, (∀ w, FunSem.InDomR (Z.map (GDen Nd L N (j + 1))) w →
        FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w) → ∀ v,
        ImgP args.length (FunTG Nd L N j Fs args.length) (FunSem.InDomR (Z.map (GDen Nd L N (j + 1)))) v →
        ImgP args.length (FunTG Nd L N j Fd args.length) (FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1)))) v :=
      fun hZ v h => imgP_mono inc hZ h
    cases Qs with
    | nil =>
      simp [Term.list, Erlang.erlang.«==/2»]
      refine dyn_res ap hc' (m := m + 1) (by omega) s (fun v => by simpa [List.map_map] using upSem v) fun _ v h => ?_
      obtain ⟨g, vg, lg, -⟩ := h
      obtain ⟨q, mq, -⟩ := nQs.cover g vg lg
      cases mq
    | cons q Qs' =>
      obtain ⟨h₀, tl, hcons⟩ : ∃ h₀ tl, Term.list ((List.map encP (q :: Qs')).reverse) = .cons h₀ tl := by
        cases e : (List.map encP (q :: Qs')).reverse with
        | nil => simp at e
        | cons h₀ tl => exact ⟨h₀, Term.list tl, by simp [Term.list]⟩
      rw [hcons]
      simp [Erlang.erlang.«==/2»]
      rw [← hcons]
      rcases hs with rfl | rfl
      · obtain ⟨sr, r, rsr, -, ru, sem⟩ := static_mixed_g ap nQs hc upSem uZ lenU
          (fun v h => inImg (fun w h => h) v h) (m := m) (by omega)
        have noE : (args.map upper).any (fun z => bp (∀ v, ¬GDen Nd L N (j + 1) z v)) = Bool.false :=
          List.any_eq_false.mpr fun z mz h => by
            obtain ⟨v, hv⟩ := uNe z mz; exact (bp_true.mp h) v hv
        have anyU := any_empty_sg ap (fun z mz => uZ z mz) (m := m) (by omega)
        rw [noE] at anyU
        have rsr' := rsr noE
        simp only [List.map_cons, List.reverse_cons] at rsr'
        simp [anyU, boolAtom, rsr', ru]
        obtain ⟨lr, ur, h₁, h₂, h₃, h₄, h₅, -, h₇, h₈⟩ := sem (.atom "true")
        exact ⟨lr, ur, h₁, h₂, h₃, h₄, fun v => by simpa [List.map_map] using h₅ v, fun h => by simp at h, h₇, h₈⟩
      · obtain ⟨sr, r, rsr, rsr', ru, sem⟩ := static_mixed_g ap nQs hc upSem lZ lenL
          (fun v h => inImg lowUp v h) (m := m) (by omega)
        have anyL := any_empty_sg ap (fun z mz => lZ z mz) (m := m) (by omega)
        simp [mapL]
        cases hE : (args.map lower).any (fun z => bp (∀ v, ¬GDen Nd L N (j + 1) z v))
        · rw [hE] at anyL
          have rsr₁ := rsr hE
          simp only [List.map_cons, List.reverse_cons] at rsr₁
          simp [anyL, boolAtom, rsr₁, ru]
          obtain ⟨lr, ur, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := sem (.atom "false")
          exact ⟨lr, ur, h₁, h₂, h₃, h₄, fun v => by simpa [List.map_map] using h₅ v,
            fun h v => by simpa [List.map_map] using h₆ rfl v, h₇, h₈⟩
        · rw [hE] at anyL
          obtain rfl := rsr' hE
          simp [anyL, boolAtom, ru]
          obtain ⟨lr, ur, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := sem (.atom "false")
          exact ⟨lr, ur, h₁, h₂, h₃, h₄, fun v => by simpa [List.map_map] using h₅ v,
            fun h v => by simpa [List.map_map] using h₆ rfl v, h₇, h₈⟩

end

/-! `fun_apply_with_strategy/4` and `fun_apply/3` on gradual types of a group. -/

/-- When the application of a function whose static and dynamic parts are `Fs` and `Fd` succeeds, as `AppOK`. -/
def AppOKG (Nd L : List Term) (N j : Nat) (Fs Fd : Term) (args : List Term) : Prop :=
  (∀ x ∈ args, ∃ v, GDen Nd L N (j + 1) (upper x) v) ∧
  (∀ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) → b ≠ args.length →
    ¬FunTG Nd L N j Fs b g) ∧
  (∃ g : List (FunSem.Row GW), (∀ r ∈ g, FunSem.ValidRow args.length r) ∧ FunTG Nd L N j Fd args.length g) ∧
  ((∀ w, FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w →
      Safe args.length (FunTG Nd L N j Fs args.length) w ∨ Safe args.length (FunTG Nd L N j Fd args.length) w) ∨
    ((∀ w, FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w →
        Safe args.length (FunTG Nd L N j Fs args.length) w ∨ Safe args.length (FunTG Nd L N j Fd args.length) w) ∧
      ∃ w, FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w ∧
        (Safe args.length (FunTG Nd L N j Fs args.length) w ∨ Safe args.length (FunTG Nd L N j Fd args.length) w)))

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

omit ap in
/-- The successes of `fun_normalize_both/3`, as one shape: no static lines when the static part holds no function. -/
theorem normBoth_common_g {Fs Fd : Term} {a : Nat} {nb : Except Exception Term}
    (h : NormBothG Nd L N j Fs Fd a nb) (ok : ∃ y z w, nb = .ok (.tuple #[.atom "ok", y, z, w])) :
    ∃ dom Qs Qd, NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) a (FunTG Nd L N j Fs a) Qs ∧
      NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) a (FunTG Nd L N j Fd a) Qd ∧ Qd ≠ [] ∧
      GG Nd L N (j + 1) dom ∧ (∀ w, GDen Nd L N (j + 1) (upper dom) (gwTup w) ↔ CoversG Nd L N j Qs w ∨
        CoversG Nd L N j Qd w) ∧
      (∀ (b : Nat) (g : List (FunSem.Row GW)), (∀ r ∈ g, FunSem.ValidRow b r) → b ≠ a →
        ¬FunTG Nd L N j Fs b g) ∧
      nb = .ok (.tuple #[.atom "ok", dom, Term.list (Qs.reverse.map encP), Term.list (Qd.reverse.map encP)]) := by
  rcases h with ⟨dom, Qs, Qd, nQs, -, nQd, neQd, gd, td, other, rfl⟩ | ⟨dom, Qd, none, nQd, neQd, gd, all, rfl⟩ |
    ⟨-, n4, -⟩
  · exact ⟨dom, Qs, Qd, nQs, nQd, neQd, gd, td.2.2, other, rfl⟩
  · refine ⟨dom, [], Qd, ⟨by simp, by simp, fun g vg hg => absurd hg (none a g vg), by simp⟩, nQd, neQd, gd,
      fun w => ⟨fun _ => Or.inl (by simp [CoversG]), fun _ => all _⟩, fun b g vg _ => none b g vg, rfl⟩
  · obtain ⟨y, z, w, e⟩ := ok
    exact absurd e (n4 y z w)

/-- Static subtyping of tuple domains compares their tuples. -/
theorem tupDom_ssub_g {A B : Term} {P Q : List GW → Prop} (hA : TupDomG Nd L N j A P) (dB : GArg Nd L N (j + 1) B)
    (sB : ∀ w, GDen Nd L N (j + 1) B (gwTup w) ↔ Q w) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype_static?/2» (D m) A B = .ok (boolAtom (bp (∀ w, P w → Q w))) := by
  unfold Elixir.Module.Types.Descr.«subtype_static?/2»
  rw [g_sstat ap.pk hA.1.1 dB.1 hm]
  refine congrArg (fun x => Except.ok (boolAtom x)) (bp_congr ⟨fun h w hw => (sB w).mp (h _ ((hA.2.2 w).mpr hw)),
    fun h v hv => ?_⟩)
  obtain ⟨w, rfl⟩ := hA.2.1 v hv
  exact (sB w).mpr (h w ((hA.2.2 w).mp hv))

set_option maxHeartbeats 1000000 in
theorem strategy_core_g {Xs : List (Term × Term)} {fd Fd : Term} (fdNil : Bool)
    (hfdNil : Erlang.erlang.«==/2» fd (.atom "nil") = .ok (boolAtom fdNil))
    {args : List Term} (hargs : ∀ x ∈ args, GG Nd L N j x)
    (hU : DomH N L (args.map upper)) (hL : DomH N L (args.map lower)) (hA : DomH N L args)
    (ne : ∀ x ∈ args, ∃ v, GDen Nd L N (j + 1) (upper x) v)
    {dom : Term} {Qs Qd : List (List (Term × List Term × Term))}
    (nQs : NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) args.length (FunTG Nd L N j (.map Xs) args.length) Qs)
    (nQd : NormP (TDA Nd L N j) (GDen Nd L N (j + 1)) args.length (FunTG Nd L N j Fd args.length) Qd)
    (neQd : Qd ≠ []) (gd : GG Nd L N (j + 1) dom)
    (domPts : ∀ w, GDen Nd L N (j + 1) (upper dom) (gwTup w) ↔ CoversG Nd L N j Qs w ∨ CoversG Nd L N j Qd w)
    (inc : ∀ g, (∀ r ∈ g, FunSem.ValidRow args.length r) → FunTG Nd L N j (.map Xs) args.length g →
      FunTG Nd L N j Fd args.length g)
    (same : fdNil && !args.any isDynB = Bool.true → Qs = Qd ∧
      ∀ g, FunTG Nd L N j (.map Xs) args.length g ↔ FunTG Nd L N j Fd args.length g)
    {s : Term} (hs : s = .atom "true" ∨ s = .atom "false") {m : Nat} (hm : K + 40 ≤ m)
    (hnb : Elixir.Module.Types.Descr.«fun_normalize_both/3» (D (m + 1)) (.map Xs) fd (.integer args.length) =
      .ok (.tuple #[.atom "ok", dom, Term.list (Qs.reverse.map encP), Term.list (Qd.reverse.map encP)])) :
    let P := fun w => Safe args.length (FunTG Nd L N j (.map Xs) args.length) w ∨
      Safe args.length (FunTG Nd L N j Fd args.length) w
    let ok := (∀ w, FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w → P w) ∨
      ((fdNil && !args.any isDynB) = Bool.false ∧
        (∀ w, FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w → P w) ∧
        ∃ w, FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w ∧ P w)
    (ok → ∃ r, Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» (D (m + 1)) (.map Xs) fd (Term.list args) s =
        .ok (.tuple #[.atom "ok", r]) ∧
      ResSemG Nd L N j (m + 1) s r
        (ImgP args.length (FunTG Nd L N j (.map Xs) args.length)
          (FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1)))))
        (ImgP args.length (FunTG Nd L N j Fd args.length)
          (FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1)))))) ∧
    (¬ok → ∀ r, Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» (D (m + 1)) (.map Xs) fd (Term.list args) s ≠
      .ok (.tuple #[.atom "ok", r])) := by
  intro P ok
  have anyU := any_empty_gg ap hargs (m := m) (by omega)
  have noE : args.any (fun a => bp (∀ v, ¬GDen Nd L N (j + 1) (upper a) v)) = Bool.false :=
    List.any_eq_false.mpr fun x mx h => by obtain ⟨v, hv⟩ := ne x mx; exact (bp_true.mp h) v hv
  rw [noE] at anyU
  obtain ⟨A, rA, gA, tUA, tLA, X, rfl, sX⟩ := argsdom_sem_g ap hargs hU hL hA
  have allE := all_static_gg (fun a ma => (hargs a ma).shape) m
  have h15 : ∀ x y bb : Bool, Lynx.Except.andAlso (Except.ok (boolAtom x)) (Except.ok (boolAtom y)) bb =
      .ok (boolAtom (x && y)) := by
    intro x y bb; cases x <;> cases y <;> rfl
  have subG := tupDom_sub_g ap tUA (gd.upArg ap.pk) domPts (m := m + 1) (by omega)
  have lowIn : ∀ w, FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w →
      FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w := fun w h =>
    (tUA.2.2 w).mp (gA.inv _ ((tLA.2.2 w).mpr h))
  -- Compatibility: the tuples of the lower bounds are in the domain, and some tuple of the upper bounds.
  obtain ⟨cb, compatE, cbSem⟩ : ∃ cb : Bool, Elixir.Module.Types.Descr.«compatible?/2» (D (m + 1)) (.map X) dom =
      .ok (boolAtom cb) ∧ (cb = Bool.true ↔
        (∀ w, FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w →
          CoversG Nd L N j Qs w ∨ CoversG Nd L N j Qd w) ∧
        ∃ w, FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w ∧
          (CoversG Nd L N j Qs w ∨ CoversG Nd L N j Qd w)) := by
    have eE := g_empty1 ap.pk tLA.1.1 (m := m + 1) (by omega)
    have eS := tupDom_ssub_g ap tLA (gd.upArg ap.pk) domPts (m := m + 1) (by omega)
    have eJ := g_disj2 ap.pk tUA.1.1 gd.up (m := m + 1) (by omega)
    have run := compat_run (D (m + 1)) (Or.inr ⟨X, rfl⟩) gd.ubG eE eS eJ
    refine ⟨_, run, ?_⟩
    by_cases E : ∀ w, ¬GDen Nd L N (j + 1) (lower (.map X)) w
    · rw [bp_true.mpr E]
      have noL : ∀ w, ¬FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w :=
        fun w h => E _ ((tLA.2.2 w).mpr h)
      constructor
      · intro h
        refine ⟨fun w hw => absurd hw (noL w), ?_⟩
        refine Classical.byContradiction fun none => ?_
        have : bp (∀ w, GDen Nd L N (j + 1) (upper (.map X)) w → GDen Nd L N (j + 1) (upper dom) w → False) =
            Bool.true :=
          bp_true.mpr fun v h₁ h₂ => by
            obtain ⟨w, rfl⟩ := tUA.2.1 v h₁
            exact none ⟨w, (tUA.2.2 w).mp h₁, (domPts w).mp h₂⟩
        rw [this] at h; cases h
      · rintro ⟨-, w, hU', hP⟩
        rw [bp_false.mpr fun J => J _ ((tUA.2.2 w).mpr hU') ((domPts w).mpr hP)]
        rfl
    · rw [bp_false.mpr E]
      obtain ⟨v, hv⟩ : ∃ v, GDen Nd L N (j + 1) (lower (.map X)) v :=
        Classical.byContradiction fun none => E fun v h => none ⟨v, h⟩
      obtain ⟨w, rfl⟩ := tLA.2.1 v hv
      have lw := (tLA.2.2 w).mp hv
      constructor
      · intro h
        have hS := bp_true.mp h
        exact ⟨hS, w, lowIn w lw, hS w lw⟩
      · rintro ⟨h, -⟩
        exact bp_true.mpr h
  unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4»
  simp [anyU, boolAtom_false, length_list, hnb, rA, hfdNil, allE, h15]
  have gT : getMapKeys [Term.atom "dynamic"] (Term.atom "term") = [] := by simp [getMapKeys]
  rcases gd.shape with hdt | ⟨Y, hY⟩
  all_goals first
    | (subst hdt
       cases hX : mapLookup X (.atom "dynamic") <;> simp [getMapKeys_single, hX, gT] <;>
         simp only [upper, hX, Option.getD_some, Option.getD_none] at subG <;> rw [subG])
    | (subst hY
       cases hX : mapLookup X (.atom "dynamic") <;> cases hY' : mapLookup Y (.atom "dynamic") <;>
         simp [getMapKeys_single, hX, hY'] <;>
         simp only [upper, hX, hY', Option.getD_some, Option.getD_none] at subG <;> rw [subG])
  all_goals
    -- The upper bounds of the arguments are in the domain, as no live function fails on them.
    have covers : ∀ w, FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w →
        (CoversG Nd L N j Qs w ∨ CoversG Nd L N j Qd w ↔ P w) := fun w hw => by
      have lw : List.length w = args.length := by simpa using FunSem.inDomR_length hw
      exact or_congr (dom_safeP nQs w lw) (dom_safeP nQd w lw)
    have coversL : ∀ w, FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w →
        (CoversG Nd L N j Qs w ∨ CoversG Nd L N j Qd w ↔ P w) := fun w hw => by
      have lw : List.length w = args.length := by simpa using FunSem.inDomR_length hw
      exact or_congr (dom_safeP nQs w lw) (dom_safeP nQd w lw)
    have hall : (fdNil && !args.any isDynB) = Bool.true → Qs = Qd ∧
        (∀ g, FunTG Nd L N j (.map Xs) args.length g ↔ FunTG Nd L N j Fd args.length g) ∧
        ∀ x ∈ args, isDynB x = Bool.false := fun h => by
      refine ⟨(same h).1, (same h).2, fun x mx => ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact List.any_eq_false.mp h.2 x mx |> Bool.eq_false_iff.mpr
    by_cases hsub : ∀ w, FunSem.InDomR (List.map (GDen Nd L N (j + 1)) (List.map upper args)) w →
        CoversG Nd L N j Qs w ∨ CoversG Nd L N j Qd w
    · rw [bp_true.mpr hsub]
      have okH : ok := Or.inl fun w hw => (covers w hw).mp (hsub w hw)
      obtain ⟨r, rr, sr⟩ := result_sem_g ap hargs ne nQs nQd neQd inc (fdNil && !args.any isDynB) hall hs
        (m := m) (by omega)
      refine ⟨fun _ => ⟨r, by simp only [List.map_reverse] at rr ⊢; rw [rr]; rfl, by simpa only [List.map_map] using sr⟩,
        fun h => absurd okH h⟩
    · rw [bp_false.mpr hsub]
      simp [compatE]
      -- Some upper bound escapes the domain, so the dynamic image is everything.
      have upAll : ∀ v, ImgP args.length (FunTG Nd L N j Fd args.length)
          (FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1)))) v := by
        obtain ⟨w, hw⟩ := Classical.not_forall.mp hsub
        obtain ⟨hU', hP⟩ := Classical.not_imp.mp hw
        have lw : w.length = args.length := by simpa using FunSem.inDomR_length hU'
        intro v
        exact imgP_mono (fun g _ h => h) (fun x hx => by rw [hx]; simpa using hU')
          (img_uncovered nQd lw (fun h => hP (Or.inr h)) v)
      have upT : ∀ v, GDen Nd L N (j + 1) (.atom "term") v ↔ ImgP args.length (FunTG Nd L N j Fd args.length)
          (FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1)))) v :=
        fun v => ⟨fun _ => upAll v, fun _ => (tyBase ap.pk.gc).den_term v⟩
      have dynR : ∀ s' (Lo : GW → Prop), (s' = .atom "false" → ∀ v, ¬Lo v) →
          ResSemG Nd L N j (m + 1) s' (.map [(.atom "dynamic", .atom "term")]) Lo
            (ImgP args.length (FunTG Nd L N j Fd args.length)
              (FunSem.InDomR (List.map (GDen Nd L N (j + 1) ∘ upper) args))) := by
        intro s' Lo hLo
        exact dyn_res ap ⟨tda_term (j + 1), Or.inl rfl⟩ (m := m + 1) (by omega) s'
          (fun v => by simpa only [List.map_map] using upT v) hLo
      cases hc : (fdNil && !args.any isDynB || !cb)
      · -- Compatible arguments of a gradual application.
        have hA' : (fdNil && !args.any isDynB) = Bool.false := (Bool.or_eq_false_iff.mp hc).1
        have hcb : cb = Bool.true := by simpa using (Bool.or_eq_false_iff.mp hc).2
        have okH : ok := by
          obtain ⟨hL', w, hU', hP⟩ := cbSem.mp hcb
          exact Or.inr ⟨hA', fun w hw => (coversL w hw).mp (hL' w hw), w, hU', (covers w hU').mp hP⟩
        refine ⟨fun _ => ?_, fun h => absurd okH h⟩
        rcases hs with rfl | rfl
        · simp [Erlang.erlang.«/=/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«dynamic/0»]
          exact dynR _ _ (fun h => by simp at h)
        · simp [Erlang.erlang.«/=/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«dynamic/0»,
            map_lower_gg ap hargs m]
          have lZ : ∀ z ∈ args.map lower, TDA Nd L N j z := by
            intro z mz; obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mz; exact (hargs x mx).lo
          have lenL : (args.map lower).length = args.length := List.length_map ..
          cases Qs with
          | nil =>
            simp [Term.list, Erlang.erlang.«==/2»]
            refine dynR _ _ fun _ v h => ?_
            obtain ⟨g, vg, lg, -⟩ := h
            obtain ⟨q, mq, -⟩ := nQs.cover g vg lg
            cases mq
          | cons q Qs' =>
            obtain ⟨h₀, tl, hcons⟩ : ∃ h₀ tl, Term.list ((List.map encP (q :: Qs')).reverse) = .cons h₀ tl := by
              cases e : (List.map encP (q :: Qs')).reverse with
              | nil => simp at e
              | cons h₀ tl => exact ⟨h₀, Term.list tl, by simp [Term.list]⟩
            rw [hcons]
            simp [Erlang.erlang.«==/2»]
            rw [← hcons]
            obtain ⟨sr, r, rsr, rsr', ru, sem⟩ := static_mixed_g ap nQs ⟨tda_term j, Or.inl rfl⟩ upT lZ lenL
              (fun v h => imgP_mono inc lowIn h) (m := m) (by omega)
            have anyL := any_empty_sg ap (fun z mz => lZ z mz) (m := m) (by omega)
            cases hE : (args.map lower).any (fun z => bp (∀ v, ¬GDen Nd L N (j + 1) z v))
            · rw [hE] at anyL
              have rsr₁ := rsr hE
              simp only [List.map_cons, List.reverse_cons] at rsr₁
              simp [anyL, boolAtom, rsr₁, ru]
              obtain ⟨lr, ur, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := sem (.atom "false")
              exact ⟨lr, ur, h₁, h₂, h₃, h₄, fun v => by simpa [List.map_map] using h₅ v,
                fun h v => by simpa [List.map_map] using h₆ rfl v, h₇, h₈⟩
            · rw [hE] at anyL
              simp [anyL, boolAtom]
              refine dynR _ _ fun _ v h => ?_
              obtain ⟨z, mz, hz⟩ := List.any_eq_true.mp hE
              obtain ⟨g, -, -, x, hx, -⟩ := h
              obtain ⟨u, hu⟩ := inDomR_mem _ x (by simpa only [List.map_map] using hx) z mz
              exact bp_true.mp hz u hu
      · simp [Erlang.erlang.«/=/2», Lynx.Except.andAlso]
        have nok : ¬ok := by
          rintro (h | ⟨hA', hL', w, hU', hP⟩)
          · exact hsub fun w hw => (covers w hw).mpr (h w hw)
          · have hcb := cbSem.mpr ⟨fun w hw => (coversL w hw).mpr (hL' w hw), w, hU', (covers w hU').mpr hP⟩
            rw [hA', hcb] at hc
            cases hc
        have bad : ∀ (x : Except Exception Term) r, (do let y ← x; Except.ok (Term.tuple #[.atom "badarg", y, .atom "false"])) ≠
            Except.ok (Term.tuple #[.atom "ok", r]) := by
          intro x r; cases x <;> simp [bind, Except.bind]
        exact ⟨fun h => absurd h nok, fun _ r => bad _ r⟩

end

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

/-- `fun_apply_with_strategy/4` succeeds exactly on the conditions of `AppOKG`, with the images of the lower bounds
of the arguments by the static part and of their upper bounds by the dynamic part as the bounds of its result. -/
theorem strategy_gsem_g {Xs : List (Term × Term)} (hXs : TDA Nd L N (j + 1) (.map Xs))
    {fd Fd : Term} (fdNil : Bool)
    (mode : (fdNil = Bool.true ∧ fd = .atom "nil" ∧ Fd = .map Xs) ∨
      (fdNil = Bool.false ∧ fd = Fd ∧ GArg Nd L N (j + 1) Fd ∧
        ∀ b g, (∀ r ∈ g, FunSem.ValidRow b r) → FunTG Nd L N j (.map Xs) b g → FunTG Nd L N j Fd b g))
    {args : List Term} (hargs : ∀ x ∈ args, GG Nd L N j x)
    (hU : DomH N L (args.map upper)) (hL : DomH N L (args.map lower)) (hA : DomH N L args)
    (hTd : DomH N L (List.replicate args.length (.map []))) (hh : HashD N (· ∈ L) (topMap args.length))
    {s : Term} (hs : s = .atom "true" ∨ s = .atom "false") {m : Nat} (hm : K + 40 ≤ m) :
    (AppOKG Nd L N j (.map Xs) Fd args → ∃ r, Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» (D (m + 1))
        (.map Xs) fd (Term.list args) s = .ok (.tuple #[.atom "ok", r]) ∧
      ResSemG Nd L N j (m + 1) s r
        (ImgP args.length (FunTG Nd L N j (.map Xs) args.length)
          (FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1)))))
        (ImgP args.length (FunTG Nd L N j Fd args.length)
          (FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1)))))) ∧
    (¬AppOKG Nd L N j (.map Xs) Fd args → ∀ r, Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» (D (m + 1))
      (.map Xs) fd (Term.list args) s ≠ .ok (.tuple #[.atom "ok", r])) := by
  have hfdNil : Erlang.erlang.«==/2» fd (.atom "nil") = .ok (boolAtom fdNil) := by
    rcases mode with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hFd, -⟩
    · rfl
    · rcases hFd.2 with rfl | ⟨Y, rfl, -⟩ <;> simp [Erlang.erlang.«==/2»]
  have anyU := any_empty_gg ap hargs (m := m) (by omega)
  by_cases nne : ¬∀ x ∈ args, ∃ v, GDen Nd L N (j + 1) (upper x) v
  · have ne := nne
    have e : args.any (fun a => bp (∀ v, ¬GDen Nd L N (j + 1) (upper a) v)) = Bool.true := by
      obtain ⟨x, hx⟩ := Classical.not_forall.mp ne
      obtain ⟨mx, hx⟩ := Classical.not_imp.mp hx
      exact List.any_eq_true.mpr ⟨x, mx, bp_true.mpr fun v h => hx ⟨v, h⟩⟩
    rw [e] at anyU
    refine ⟨fun h => absurd h.1 ne, fun r => ?_⟩
    unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4»
    simp [anyU, boolAtom_true]
  have ne := Classical.not_not.mp nne
  have noE : args.any (fun a => bp (∀ v, ¬GDen Nd L N (j + 1) (upper a) v)) = Bool.false :=
    List.any_eq_false.mpr fun x mx h => by obtain ⟨v, hv⟩ := ne x mx; exact (bp_true.mp h) v hv
  rw [noE] at anyU
  have NB : NormBothG Nd L N j (.map Xs) Fd args.length
        (Elixir.Module.Types.Descr.«fun_normalize_both/3» (D (m + 1)) (.map Xs) fd (.integer args.length)) ∧
      (fdNil = Bool.true → ∀ (dom : Term) (Qs Qd : List (List (Term × List Term × Term))),
        Elixir.Module.Types.Descr.«fun_normalize_both/3» (D (m + 1)) (.map Xs) fd (.integer args.length) =
          .ok (.tuple #[.atom "ok", dom, Term.list (Qs.reverse.map encP), Term.list (Qd.reverse.map encP)]) → Qs = Qd) := by
    rcases mode with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hFd, inc⟩
    · obtain ⟨h₁, h₂⟩ := normalize_both_sg ap hXs args.length hTd (m := m + 1) (by omega)
      exact ⟨h₁, fun _ => h₂⟩
    · exact ⟨normalize_both_gg ap hXs hFd inc _ hTd hh (by omega), fun h => by cases h⟩
  by_cases okNB : ∃ y z w, Elixir.Module.Types.Descr.«fun_normalize_both/3» (D (m + 1)) (.map Xs) fd
      (.integer args.length) = .ok (.tuple #[.atom "ok", y, z, w])
  · obtain ⟨dom, Qs, Qd, nQs, nQd, neQd, gd, domPts, other, hnb⟩ := normBoth_common_g NB.1 okNB
    have inc : ∀ g, (∀ r ∈ g, FunSem.ValidRow args.length r) → FunTG Nd L N j (.map Xs) args.length g →
        FunTG Nd L N j Fd args.length g := by
      rcases mode with ⟨-, -, rfl⟩ | ⟨-, -, -, inc⟩
      · exact fun _ _ h => h
      · exact inc _
    have fdT : (fdNil && !args.any isDynB) = Bool.true → fdNil = Bool.true ∧ ∀ x ∈ args, isDynB x = Bool.false := by
      intro h
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact ⟨h.1, fun x mx => Bool.eq_false_iff.mpr (List.any_eq_false.mp h.2 x mx)⟩
    have same : (fdNil && !args.any isDynB) = Bool.true → Qs = Qd ∧
        ∀ g, FunTG Nd L N j (.map Xs) args.length g ↔ FunTG Nd L N j Fd args.length g := by
      intro h
      have hn := (fdT h).1
      refine ⟨NB.2 hn _ _ _ hnb, ?_⟩
      rcases mode with ⟨-, -, rfl⟩ | ⟨e, -⟩
      · exact fun _ => Iff.rfl
      · rw [e] at hn; cases hn
    obtain ⟨hOK, hNot⟩ := strategy_core_g ap fdNil hfdNil hargs hU hL hA ne nQs nQd neQd gd domPts inc same hs hm hnb
    have live := norm_live nQd neQd
    have static_bounds_g : (∀ x ∈ args, isDynB x = Bool.false) → args.map upper = args ∧ args.map lower = args := by
      intro st
      have sm : ∀ x ∈ args, upper x = x ∧ lower x = x := by
        intro x mx
        rcases (hargs x mx).shape with rfl | ⟨X, rfl⟩
        · exact ⟨rfl, rfl⟩
        · have := st _ mx
          simp only [isDynB, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
          exact ⟨by simp [upper, this], by simp [lower, rmDyn_static this]⟩
      exact ⟨(List.map_congr_left fun x mx => (sm x mx).1).trans (List.map_id args),
        (List.map_congr_left fun x mx => (sm x mx).2).trans (List.map_id args)⟩
    have equiv : AppOKG Nd L N j (.map Xs) Fd args ↔
        ((∀ w, FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w →
            Safe args.length (FunTG Nd L N j (.map Xs) args.length) w ∨
              Safe args.length (FunTG Nd L N j Fd args.length) w) ∨
          ((fdNil && !args.any isDynB) = Bool.false ∧
            (∀ w, FunSem.InDomR ((args.map lower).map (GDen Nd L N (j + 1))) w →
              Safe args.length (FunTG Nd L N j (.map Xs) args.length) w ∨
                Safe args.length (FunTG Nd L N j Fd args.length) w) ∧
            ∃ w, FunSem.InDomR ((args.map upper).map (GDen Nd L N (j + 1))) w ∧
              (Safe args.length (FunTG Nd L N j (.map Xs) args.length) w ∨
                Safe args.length (FunTG Nd L N j Fd args.length) w))) := by
      constructor
      · rintro ⟨-, -, -, h | ⟨hL', hU'⟩⟩
        · exact Or.inl h
        · cases hA' : (fdNil && !args.any isDynB)
          · exact Or.inr ⟨rfl, hL', hU'⟩
          · obtain ⟨eU, eL⟩ := static_bounds_g (fdT hA').2
            refine Or.inl fun w hw => hL' w ?_
            rw [eL]; rw [eU] at hw; exact hw
      · rintro (h | ⟨-, hL', hU'⟩)
        · exact ⟨ne, other, live, Or.inl h⟩
        · exact ⟨ne, other, live, Or.inr ⟨hL', hU'⟩⟩
    exact ⟨fun h => hOK (equiv.mp h), fun h => hNot (mt equiv.mpr h)⟩
  · rcases NB.1 with ⟨_, _, _, _, _, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, e⟩ | ⟨n2, n4, why⟩
    · exact absurd ⟨_, _, _, e⟩ okNB
    · exact absurd ⟨_, _, _, e⟩ okNB
    refine ⟨fun h => ?_, fun _ r => ?_⟩
    · rcases why with ⟨b, g, vg, hb, hg⟩ | dead
      · exact (h.2.1 b g vg hb hg).elim
      · obtain ⟨g, vg, hg⟩ := h.2.2.1
        exact (dead g vg hg).elim
    · unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4»
      simp only [pure_bind]
      simp only [anyU]
      simp [boolAtom_false, length_list]
      generalize Elixir.Module.Types.Descr.«fun_normalize_both/3» (D (m + 1)) (.map Xs) fd (.integer args.length) = nb
        at n2 okNB ⊢
      cases nb with
      | error e => simp [bind, Except.bind]
      | ok v =>
        simp only [bind, Except.bind]
        split
        · exact (okNB ⟨_, _, _, rfl⟩).elim
        · intro e; exact n2 r e

/-- `dynamic_fun_top?/1` recognizes types holding every function. -/
theorem dyn_top_g {Dy : Term} (hD : GArg Nd L N (j + 1) Dy) :
    ∃ tb, Elixir.Module.Types.Descr.«dynamic_fun_top?/1» Dy = .ok (boolAtom tb) ∧
      (tb = Bool.true → ∀ a g, FunTG Nd L N j Dy a g) := by
  rcases hD with ⟨tD, rfl | ⟨Y, rfl, -⟩⟩
  · exact ⟨Bool.true, rfl, fun _ _ _ => Or.inl rfl⟩
  · have sY := ga_fields ap tD
    cases hY : mapLookup Y (.atom "fun") with
    | none =>
      refine ⟨Bool.false, ?_, fun h => by cases h⟩
      unfold Elixir.Module.Types.Descr.«dynamic_fun_top?/1»
      simp [getMapKeys_single, hY]
    | some F =>
      rcases sY.fields "fun" F hY with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
      obtain ⟨pos, R, rfl, -⟩ := fF
      cases pos
      · cases R with
        | nil =>
          refine ⟨Bool.true, ?_, fun _ a g => Or.inr ⟨Y, rfl, _, hY, by simp [arityOf, mapLookup]⟩⟩
          unfold Elixir.Module.Types.Descr.«dynamic_fun_top?/1»
          simp [getMapKeys_single, hY, Erlang.erlang.«==/2»]
        | cons r R =>
          refine ⟨Bool.false, ?_, fun h => by cases h⟩
          unfold Elixir.Module.Types.Descr.«dynamic_fun_top?/1»
          simp [getMapKeys_single, hY, Erlang.erlang.«==/2»]
      · refine ⟨Bool.false, ?_, fun h => by cases h⟩
        unfold Elixir.Module.Types.Descr.«dynamic_fun_top?/1»
        simp [getMapKeys_single, hY]

end

/-- When the application of a gradual function to gradual arguments succeeds: its lower bound holds functions only,
and `AppOKG` holds for its bounds. -/
def AppCG (Nd L : List Term) (N j : Nat) (f : Term) (l : List Term) : Prop :=
  (∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (lower f) w) ∧ AppOKG Nd L N j (lower f) (upper f) l

/-- The image of the lower bounds of the arguments by the lower bound of the function. -/
def LoIG (Nd L : List Term) (N j : Nat) (f : Term) (l : List Term) : GW → Prop :=
  ImgP l.length (FunTG Nd L N j (lower f) l.length) (FunSem.InDomR ((l.map lower).map (GDen Nd L N (j + 1))))

/-- The image of the upper bounds of the arguments by the upper bound of the function. -/
def UpIG (Nd L : List Term) (N j : Nat) (f : Term) (l : List Term) : GW → Prop :=
  ImgP l.length (FunTG Nd L N j (upper f) l.length) (FunSem.InDomR ((l.map upper).map (GDen Nd L N (j + 1))))

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

/-- `fun_apply/3` on gradual functions and arguments of a group: it succeeds on `AppCG` in both modes, with `LoIG`
and `UpIG` as the bounds of its result. -/
theorem apply_law_g {f : Term} (hf : GG Nd L N (j + 1) f) {args : List Term} (hargs : ∀ x ∈ args, GG Nd L N j x)
    (hU : DomH N L (args.map upper)) (hL : DomH N L (args.map lower)) (hA : DomH N L args)
    (hTd : DomH N L (List.replicate args.length (.map []))) (hh : HashD N (· ∈ L) (topMap args.length))
    {s : Term} (hs : s = .atom "true" ∨ s = .atom "false") {m : Nat} (hm : K + 41 ≤ m) :
    (AppCG Nd L N j f args → ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) f (Term.list args) s =
        .ok (.tuple #[.atom "ok", r]) ∧ ResSemG Nd L N j m s r (LoIG Nd L N j f args) (UpIG Nd L N j f args)) ∧
    (¬AppCG Nd L N j f args → ∀ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) f (Term.list args) s ≠
      .ok (.tuple #[.atom "ok", r])) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases hf.shape with rfl | ⟨X, rfl⟩
  · have bad : ¬∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (lower (.atom "term")) w := by
      intro h
      refine h (gwTup []) (by simp [gname, gptW_tup]) ((tyBase ap.pk.gc).den_term _)
    refine ⟨fun h => absurd h.1 bad, fun _ r => ?_⟩
    rw [Elixir.Module.Types.Descr.«fun_apply/3».eq_def]; simp
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    have eL : lower (.map X) = .map X := by simp [lower, rmDyn_static hD]
    have eU : upper (.map X) = .map X := by simp [upper, hD]
    have hX : TDA Nd L N (j + 1) (.map X) := eL ▸ hf.lo
    simp only [AppCG, LoIG, UpIG]
    rw [eL, eU]
    rw [apply_head hD _ (ga_fun_only ap hX (m := m + 1) (by omega))]
    obtain ⟨h₁, h₂⟩ := strategy_gsem_g ap hX Bool.true (Or.inl ⟨rfl, rfl, rfl⟩) hargs hU hL hA hTd hh hs
      (m := m) (by omega)
    by_cases fo : ∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map X) w
    · simp only [bp_true.mpr fo, ite_true]
      exact ⟨fun h => h₁ h.2, fun h => h₂ fun a => h ⟨fo, a⟩⟩
    · simp only [bp_false.mpr fo, Bool.false_eq_true, ite_false]
      exact ⟨fun h => absurd h.1 fo, fun _ r e => by cases e⟩
  | some Dy =>
    have eU : upper (.map X) = Dy := by simp [upper, hD]
    have hS : TDA Nd L N (j + 1) (lower (.map X)) := hf.lo
    have hDy : GArg Nd L N (j + 1) Dy := eU ▸ hf.upArg ap.pk
    have inc : ∀ b g, (∀ r ∈ g, FunSem.ValidRow b r) → FunTG Nd L N j (lower (.map X)) b g →
        FunTG Nd L N j Dy b g := by
      intro b g vg h
      rw [show lower (.map X) = .map (rmDyn X) from rfl, funTG_gw ap (Or.inr ⟨_, rfl⟩) b g vg] at h
      rw [funTG_gw ap (hDy.2.imp id fun ⟨Y, e, _⟩ => ⟨Y, e⟩) b g vg, ← eU]
      exact hf.inv _ (by simpa [lower] using h)
    have take : Erlang.maps.«take/2» (.atom "dynamic") (.map X) = .ok (.tuple #[Dy, lower (.map X)]) := by
      simp [Erlang.maps.«take/2», hD, lower, rmDyn]
    simp only [AppCG, LoIG, UpIG]
    rw [eU]
    rw [Elixir.Module.Types.Descr.«fun_apply/3».eq_def]
    simp only [take, Lynx.Except.ok_bind]
    have eL : lower (.map X) = .map (rmDyn X) := rfl
    rw [eL] at hS inc ⊢
    generalize rmDyn X = S at hS inc ⊢
    obtain ⟨tb, htb, top⟩ := dyn_top_g ap hDy
    simp only [htb]
    by_cases sc : S = [] ∧ tb = Bool.true
    · -- The dynamic part holds every function, and the static part none.
      obtain ⟨rfl, rfl⟩ := sc
      have anyU := any_empty_gg ap hargs (m := m) (by omega)
      have fa : ((∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map []) w) ∧
          AppOKG Nd L N j (.map []) Dy args) ↔ AppOKG Nd L N j (.map []) Dy args :=
        ⟨And.right, fun h => ⟨fun v _ => gdw_none ap.pk.gc v, h⟩⟩
      rw [fa]
      simp [Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«/=/2»]
      have noS : ∀ (b : Nat) g, ¬FunTG Nd L N j (.map []) b g := by
        rintro b g (h | ⟨Y, e, F, hF, -⟩)
        · cases h
        · simp only [Term.map.injEq] at e; subst e; simp [mapLookup] at hF
      by_cases ne : ∀ x ∈ args, ∃ v, GDen Nd L N (j + 1) (upper x) v
      · have noE : args.any (fun a => bp (∀ v, ¬GDen Nd L N (j + 1) (upper a) v)) = Bool.false :=
          List.any_eq_false.mpr fun x mx h => by obtain ⟨v, hv⟩ := ne x mx; exact (bp_true.mp h) v hv
        rw [noE] at anyU
        obtain ⟨w, hw⟩ := inDomR_exists ((args.map upper).map (GDen Nd L N (j + 1))) fun u mu => by
          obtain ⟨z, mz, rfl⟩ := List.mem_map.mp mu
          obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mz
          exact ne x mx
        have lw : w.length = args.length := by simpa using FunSem.inDomR_length hw
        have okH : AppOKG Nd L N j (.map []) Dy args :=
          ⟨ne, fun b g _ _ => noS b g, ⟨[], by simp, top rfl _ _⟩,
            Or.inl fun w _ => Or.inl fun g _ h => absurd h (noS _ g)⟩
        refine ⟨fun _ => ⟨.map [(.atom "dynamic", .atom "term")], ?_, ?_⟩, fun h => absurd okH h⟩
        · simp [anyU, boolAtom, Elixir.Module.Types.Descr.«dynamic/0»]
        · refine dyn_res ap ⟨tda_term (j + 1), Or.inl rfl⟩ (m := m + 1) (by omega) s
            (fun v => ⟨fun _ => by simpa only [List.map_map] using img_top (fun g _ => top rfl args.length g) hw lw v,
              fun _ => (tyBase ap.pk.gc).den_term v⟩) fun _ v h => ?_
          obtain ⟨g, -, hg, -⟩ := h
          exact absurd hg (noS _ g)
      · have e : args.any (fun a => bp (∀ v, ¬GDen Nd L N (j + 1) (upper a) v)) = Bool.true := by
          obtain ⟨x, hx⟩ := Classical.not_forall.mp ne
          obtain ⟨mx, hx⟩ := Classical.not_imp.mp hx
          exact List.any_eq_true.mpr ⟨x, mx, bp_true.mpr fun v h => hx ⟨v, h⟩⟩
        rw [e] at anyU
        refine ⟨fun h => absurd h.1 ne, fun _ r => ?_⟩
        simp [anyU, boolAtom]
    · have nsc : ∀ bb, Lynx.Except.andAlso (Erlang.erlang.«==/2» (.map S) (.map [])) (.ok (boolAtom tb)) bb =
          .ok (.atom "false") := by
        intro bb
        cases S with
        | nil => cases tb <;> simp_all [Erlang.erlang.«==/2», Lynx.Except.andAlso]
        | cons x S => simp [Erlang.erlang.«==/2», Lynx.Except.andAlso]
      simp only [nsc]
      obtain ⟨h₁, h₂⟩ := strategy_gsem_g ap hS Bool.false (Or.inr ⟨rfl, rfl, hDy, inc⟩) hargs hU hL hA hTd hh hs
        (m := m) (by omega)
      have foRun := ga_fun_only ap hS (m := m + 1) (by omega)
      by_cases fo : ∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map S) w
      · rw [bp_true.mpr fo] at foRun
        have fa : ((∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map S) w) ∧
            AppOKG Nd L N j (.map S) Dy args) ↔ AppOKG Nd L N j (.map S) Dy args := ⟨And.right, fun h => ⟨fo, h⟩⟩
        rw [fa]
        simp [Erlang.erlang.«/=/2», Lynx.Except.andAlso, foRun]
        exact ⟨fun h => by simpa only [List.map_map] using h₁ h, fun h => h₂ h⟩
      · rw [bp_false.mpr fo] at foRun
        refine ⟨fun h => absurd h.1 fo, fun _ r => ?_⟩
        simp [Erlang.erlang.«/=/2», Lynx.Except.andAlso, foRun]

end

/-! Gradual arguments and the predicates of the gradual application laws. -/

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

/-- Gradual types of depth `j` are gradual types of depth `j + 1`. -/
theorem gg_up {a : Term} (ga : GG Nd L N j a) : GG Nd L N (j + 1) a := by
  rcases ga with ⟨ha, sh⟩ | ⟨X, Dy, rfl, hD, hX, hDy, inv, hh, sh⟩
  · exact Or.inl ⟨ap.up ha, sh⟩
  · exact Or.inr ⟨X, Dy, rfl, hD, ap.up hX, ap.up hDy,
      fun w h => (ga_transfer ap hDy w).mp (inv w ((ga_transfer ap hX w).mpr h)), hh, sh⟩

omit ap in
/-- Pointwise inclusions of argument types, as the tuples they hold. -/
theorem inDomR_subG {l l' : List Term} {f f' : Term → Term}
    (h : Pairwise2 (fun a b => GSub Nd L N (j + 1) (f a) (f' b)) l l') {w : List GW} :
    FunSem.InDomR ((l.map f).map (GDen Nd L N (j + 1))) w → FunSem.InDomR ((l'.map f').map (GDen Nd L N (j + 1))) w := by
  apply inDomR_mono
  simp only [List.map_map]
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (fun v hv => hab v hv) ih

/-- Functions of a static type grow with it. -/
theorem funTG_mono {T T' : Term} (hT : T = .atom "term" ∨ ∃ X, T = .map X) (hT' : T' = .atom "term" ∨ ∃ X, T' = .map X)
    (sub : GSub Nd L N (j + 1) T T') {a : Nat} {g : List (FunSem.Row GW)} (vg : ∀ r ∈ g, FunSem.ValidRow a r)
    (h : FunTG Nd L N j T a g) : FunTG Nd L N j T' a g :=
  (funTG_gw ap hT' a g vg).mpr (sub _ ((funTG_gw ap hT a g vg).mp h))

theorem gg_lu {a : Term} (ga : GG Nd L N (j + 1) a) : GSub Nd L N (j + 1) (lower a) (upper a) := ga.inv

theorem uppers_in_okG {m : Nat} (hm : K ≤ m) :
    ∀ {l l' : List Term}, (∀ a ∈ l, GG Nd L N j a) → (∀ b ∈ l', GG Nd L N j b) →
      «uppers_in?/2» (D m) (Term.list l) (Term.list l') = .ok (.atom "true") →
      Pairwise2 (fun a b => GSub Nd L N (j + 1) (upper a) (upper b)) l l'
  | [], [], _, _, _ => .nil
  | a :: l, b :: l', gl, gl', h => by
    unfold «uppers_in?/2» at h
    have ga := gl a List.mem_cons_self
    have gb := gl' b List.mem_cons_self
    simp only [upper_bound_run ga.ub, upper_bound_run gb.ub, Lynx.Except.ok_bind,
      g_sub2 ap.pk (ap.up ga.up) (ap.up gb.up) hm] at h
    obtain ⟨h₁, h₂⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
    exact .cons (bp_true.mp (by simpa [boolAtom] using h₁)) (uppers_in_okG hm (fun x mx => gl x (List.mem_cons_of_mem _ mx))
      (fun x mx => gl' x (List.mem_cons_of_mem _ mx)) h₂)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by unfold «uppers_in?/2» at h; simp at h

theorem precise_okG {m : Nat} (hm : K ≤ m) {a b : Term} (ga : GG Nd L N (j + 1) a) (gb : GG Nd L N (j + 1) b)
    (h : «precise?/2» (D m) a b = .ok (.atom "true")) :
    GSub Nd L N (j + 1) (lower b) (lower a) ∧ GSub Nd L N (j + 1) (upper a) (upper b) :=
  gg_precise_ok ap.pk ga gb hm h

theorem all_precise_okG {m : Nat} (hm : K ≤ m) :
    ∀ {l l' : List Term}, (∀ a ∈ l, GG Nd L N j a) → (∀ b ∈ l', GG Nd L N j b) →
      «all_precise?/2» (D m) (Term.list l) (Term.list l') = .ok (.atom "true") →
      Pairwise2 (fun a b => GSub Nd L N (j + 1) (lower b) (lower a) ∧ GSub Nd L N (j + 1) (upper a) (upper b)) l l'
  | [], [], _, _, _ => .nil
  | a :: l, b :: l', gl, gl', h => by
    unfold «all_precise?/2» at h
    obtain ⟨h₁, h₂⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
    exact .cons (precise_okG ap hm (gg_up ap (gl a List.mem_cons_self)) (gg_up ap (gl' b List.mem_cons_self)) h₁)
      (all_precise_okG hm (fun x mx => gl x (List.mem_cons_of_mem _ mx)) (fun x mx => gl' x (List.mem_cons_of_mem _ mx)) h₂)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by unfold «all_precise?/2» at h; simp at h

theorem materializes_okG {m : Nat} (hm : K ≤ m) {g a : Term} (hg : TDA Nd L N (j + 1) g) (ga : GG Nd L N (j + 1) a)
    (h : «materializes?/2» (D m) g a = .ok (.atom "true")) :
    GSub Nd L N (j + 1) (lower a) g ∧ GSub Nd L N (j + 1) g (upper a) := by
  unfold «materializes?/2» at h
  simp only [lower_bound_run ga.shape, upper_bound_run ga.ub, Lynx.Except.ok_bind,
    g_sub2 ap.pk ga.lo hg hm, g_sub2 ap.pk hg ga.up hm] at h
  obtain ⟨h₁, h₂⟩ := and_true_atoms h
  exact ⟨bp_true.mp h₁, bp_true.mp h₂⟩

theorem all_materialize_okG {m : Nat} (hm : K ≤ m) :
    ∀ {l l' : List Term}, (∀ a ∈ l, TDA Nd L N j a) → (∀ b ∈ l', GG Nd L N j b) →
      «all_materialize?/2» (D m) (Term.list l) (Term.list l') = .ok (.atom "true") →
      Pairwise2 (fun g a => GSub Nd L N (j + 1) (lower a) g ∧ GSub Nd L N (j + 1) g (upper a)) l l'
  | [], [], _, _, _ => .nil
  | a :: l, b :: l', gl, gl', h => by
    unfold «all_materialize?/2» at h
    obtain ⟨h₁, h₂⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
    exact .cons (materializes_okG ap hm (ap.up (gl a List.mem_cons_self)) (gg_up ap (gl' b List.mem_cons_self)) h₁)
      (all_materialize_okG hm (fun x mx => gl x (List.mem_cons_of_mem _ mx))
        (fun x mx => gl' x (List.mem_cons_of_mem _ mx)) h₂)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by unfold «all_materialize?/2» at h; simp at h

/-- The tuples of the lower bounds of gradual arguments are tuples of their upper bounds. -/
theorem low_upG {l : List Term} (hl : ∀ a ∈ l, GG Nd L N j a) {w : List GW}
    (h : FunSem.InDomR ((l.map lower).map (GDen Nd L N (j + 1))) w) :
    FunSem.InDomR ((l.map upper).map (GDen Nd L N (j + 1))) w :=
  inDomR_subG (pairwise2_refl fun a ma => fun w h => gg_lu1 ap (hl a ma) w h) h

/-- Applications succeed on less precise functions and arguments. -/
theorem appC_monoG {f f₂ : Term} (hf : GG Nd L N (j + 1) f) (hf₂ : GG Nd L N (j + 1) f₂)
    (pf : GSub Nd L N (j + 1) (lower f₂) (lower f) ∧ GSub Nd L N (j + 1) (upper f) (upper f₂)) {l l₂ : List Term}
    (hl : ∀ a ∈ l, GG Nd L N j a) (_hl₂ : ∀ a ∈ l₂, GG Nd L N j a)
    (pa : Pairwise2 (fun a b => GSub Nd L N (j + 1) (lower b) (lower a) ∧ GSub Nd L N (j + 1) (upper a) (upper b)) l l₂)
    (C : AppCG Nd L N j f l) : AppCG Nd L N j f₂ l₂ := by
  obtain ⟨fo, ne, other, ⟨g₀, vg₀, live⟩, dom⟩ := C
  have len := pairwise2_length pa
  have shL : ∀ {a}, GG Nd L N (j + 1) a → lower a = .atom "term" ∨ ∃ X, lower a = .map X := fun ga => ga.lo_shape
  have shU : ∀ {a}, GG Nd L N (j + 1) a → upper a = .atom "term" ∨ ∃ X, upper a = .map X := fun ga => ga.up_shape
  have lowF : ∀ a g, (∀ r ∈ g, FunSem.ValidRow a r) → FunTG Nd L N j (lower f₂) a g →
      FunTG Nd L N j (lower f) a g :=
    fun a g vg h => funTG_mono ap (shL hf₂) (shL hf) pf.1 vg h
  have upF : ∀ a g, (∀ r ∈ g, FunSem.ValidRow a r) → FunTG Nd L N j (upper f) a g →
      FunTG Nd L N j (upper f₂) a g :=
    fun a g vg h => funTG_mono ap (shU hf) (shU hf₂) pf.2 vg h
  have luF : ∀ a g, (∀ r ∈ g, FunSem.ValidRow a r) → FunTG Nd L N j (lower f) a g →
      FunTG Nd L N j (upper f) a g :=
    fun a g vg h => funTG_mono ap (shL hf) (shU hf) (gg_lu ap hf) vg h
  -- Tuples safe for either bound of `f` are safe for the lower bound of `f₂`.
  have P : ∀ w, (Safe l.length (FunTG Nd L N j (lower f) l.length) w ∨
      Safe l.length (FunTG Nd L N j (upper f) l.length) w) →
      Safe l₂.length (FunTG Nd L N j (lower f₂) l₂.length) w ∨
        Safe l₂.length (FunTG Nd L N j (upper f₂) l₂.length) w := by
    intro w h
    rw [← len]
    refine Or.inl ?_
    rcases h with h | h
    · exact safe_anti (fun g vg hg => lowF _ g vg hg) h
    · exact safe_anti (fun g vg hg => luF _ g vg (lowF _ g vg hg)) h
  have upIn : ∀ w, FunSem.InDomR ((l.map upper).map (GDen Nd L N (j + 1))) w →
      FunSem.InDomR ((l₂.map upper).map (GDen Nd L N (j + 1))) w := fun w h =>
    inDomR_subG (pairwise2_imp (fun _ _ h => h.2) pa) h
  have lowIn : ∀ w, FunSem.InDomR ((l₂.map lower).map (GDen Nd L N (j + 1))) w →
      FunSem.InDomR ((l.map lower).map (GDen Nd L N (j + 1))) w := fun w h =>
    inDomR_subG (pairwise2_swap (pairwise2_imp (fun _ _ h => h.1) pa)) h
  -- Some tuple of the upper bounds of the arguments.
  obtain ⟨w₀, hw₀⟩ := inDomR_exists ((l.map upper).map (GDen Nd L N (j + 1))) fun u mu => by
    obtain ⟨z, mz, rfl⟩ := List.mem_map.mp mu
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mz
    exact ne x mx
  refine ⟨fun v hv h => fo v hv (pf.1 v h), fun b mb => ?_, fun b g vg hb h => other b g vg (by rw [len]; exact hb)
    (lowF b g vg h), ⟨g₀, by rw [← len]; exact vg₀, by rw [← len]; exact upF _ g₀ vg₀ live⟩, ?_⟩
  · obtain ⟨a, ma, -, h⟩ := pairwise2_right pa b mb
    obtain ⟨v, hv⟩ := ne a ma
    exact ⟨v, h v hv⟩
  · refine Or.inr ⟨fun w hw => P w ?_, ?_⟩
    · rcases dom with h | ⟨h, -⟩
      · exact h w (low_upG ap hl (lowIn w hw))
      · exact h w (lowIn w hw)
    · rcases dom with h | ⟨-, w, hw, hP⟩
      · exact ⟨w₀, upIn w₀ hw₀, P w₀ (h w₀ hw₀)⟩
      · exact ⟨w, upIn w hw, P w hP⟩

end

/-! The inputs of the gradual application laws with a recursive node. -/

/-- The elements of a proper list. -/
def termList : Term → List Term
  | .cons a b => a :: termList b
  | _ => []

theorem termList_list : ∀ l : List Term, termList (Term.list l) = l
  | [] => rfl
  | a :: l => by simp [termList, termList_list l]

/-- The terms the deep invariant covers for the arguments `t` of an application: the list, the domains of its
bounds, of itself and of as many empty types, and the top function of its arity. -/
noncomputable def argExtras (t : Term) : List Term :=
  [t, domTerm ((termList t).map upper), domTerm ((termList t).map lower), domTerm (termList t),
    domTerm (List.replicate (termList t).length (.map [])), topMap (termList t).length]

theorem gradual_args_list {m : Nat} : ∀ {args nested : Term},
    «gradual_arguments?/2» (D m) args nested = .ok (.atom "true") →
    ∃ l, args = Term.list l ∧ ∀ a ∈ l, «arrows_gradual?/2» (D m) a nested = .ok (.atom "true")
  | .cons a rest, nested, h => by
    unfold «gradual_arguments?/2» at h
    obtain ⟨h₁, h₂⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
    obtain ⟨l, rfl, hl⟩ := gradual_args_list h₂
    refine ⟨a :: l, rfl, fun x mx => ?_⟩
    rcases List.mem_cons.mp mx with rfl | mx
    · exact h₁
    · exact hl x mx
  | .nil, _, _ => ⟨[], rfl, by simp⟩
  | .atom _, _, h | .integer _, _, h | .float _, _, h | .tuple _, _, h | .map _, _, h | .pid _, _, h
  | .reference _, _, h | .function .., _, h | .bitstring .., _, h => by
    unfold «gradual_arguments?/2» at h; simp at h

/-- What the gradual application laws need of a list of arguments. -/
structure ArgsG (Nd L : List Term) (N j : Nat) (l : List Term) : Prop where
  gg : ∀ a ∈ l, GG Nd L N j a
  dU : DomH N L (l.map upper)
  dL : DomH N L (l.map lower)
  dA : DomH N L l
  dT : DomH N L (List.replicate l.length (.map []))
  top : HashD N (· ∈ L) (topMap l.length)

section
variable {node : Term} (cn : Canonical node) {Nd L : List Term} {N K : Nat} (mt : node ∈ Nd) {d : Nat}
  (ap : GAPkg Nd L N (d + 1) K)
include cn mt ap

theorem gargs_of {m : Nat} (hm : K ≤ m) {t : Term} (ct : Canonical t)
    (ht : «gradual_arguments?/2» (D m) t (.tuple #[.integer (d : Int), node]) = .ok (.atom "true"))
    (hx : ∀ e ∈ argExtras t, HashD N (· ∈ L) e) : ∃ l, t = Term.list l ∧ ArgsG Nd L N (d + 1) l := by
  obtain ⟨l, rfl, hl⟩ := gradual_args_list ht
  simp only [argExtras, termList_list] at hx
  refine ⟨l, rfl, ⟨fun a ma => gg_of_gradual cn mt d ap.pk0 hm (hl a ma) (canon_list ct a ma)
    (hashD_list_mem (hx _ (by simp)) a ma), domH_of (hx _ (by simp)), domH_of (hx _ (by simp)),
    domH_of (hx _ (by simp)), domH_of (hx _ (by simp)), hx _ (by simp)⟩⟩

theorem sargs_of {t : Term} (ct : Canonical t)
    (ht : «arguments?/2» t (.tuple #[.integer (d : Int), node]) = .ok (.atom "true"))
    (hx : ∀ e ∈ argExtras t, HashD N (· ∈ L) e) :
    ∃ l, t = Term.list l ∧ ArgsG Nd L N (d + 1) l ∧ ∀ a ∈ l, GArg Nd L N (d + 1) a := by
  obtain ⟨l, rfl, hl⟩ := arguments_ok ht
  simp only [argExtras, termList_list] at hx
  have st : ∀ a ∈ l, GArg Nd L N (d + 1) a := fun a ma => by
    obtain ⟨ta, sh⟩ := arrows_static_tda cn mt d (hl a ma) (canon_list ct a ma) (hashD_list_mem (hx _ (by simp)) a ma)
    exact ⟨ta, sh⟩
  refine ⟨l, rfl, ⟨fun a ma => (gg_static ap.pk0 (st a ma)).1, domH_of (hx _ (by simp)), domH_of (hx _ (by simp)),
    domH_of (hx _ (by simp)), domH_of (hx _ (by simp)), hx _ (by simp)⟩, st⟩

theorem gfun_of {m : Nat} (hm : K ≤ m) {f : Term} (cf : Canonical f)
    (hf : «arrows_gradual?/2» (D m) f (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hx : HashD N (· ∈ L) f) : GG Nd L N (d + 1 + 1) f :=
  gg_of_gradual cn mt (d + 1) ap.pk hm hf cf hx

end

theorem apply_ok_of {m : Nat} {f args s : Term}
    (h : (do
      let x ← Elixir.Module.Types.Descr.«fun_apply/3» (D m) f args s
      match x with
      | .tuple ⟨[.atom "ok", _]⟩ => pure (Lynx.Term.atom "true")
      | _ => pure (Lynx.Term.atom "false")) = .ok (.atom "true")) :
    ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) f args s = .ok (.tuple #[.atom "ok", r]) := by
  cases e : Elixir.Module.Types.Descr.«fun_apply/3» (D m) f args s with
  | error err => rw [e] at h; cases h
  | ok v =>
    rw [e, Lynx.Except.ok_bind] at h
    split at h
    · exact ⟨_, rfl⟩
    · simp at h

/-! The gradual application laws with a recursive node. -/

section
variable {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
include cn rn

/-- The upper bound of the result grows with the upper bounds of the arguments. -/
theorem group_apply_upper_law {fn args others : Term} (cf : Canonical fn) (ca : Canonical args)
    (co : Canonical others) (s : Term) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) fn (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
    «gradual_arguments?/2» (D m) args (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
    «gradual_arguments?/2» (D m) others (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
    (s = .atom "true" ∨ s = .atom "false") →
    «uppers_in?/2» (D m) args others = .ok (.atom "true") →
    ∀ r₁ r₂, Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn args s = .ok (.tuple #[.atom "ok", r₁]) →
      Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn others s = .ok (.tuple #[.atom "ok", r₂]) →
      ∃ u₁ u₂, Elixir.Module.Types.Descr.«upper_bound/1» (D m) r₁ = .ok u₁ ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) r₂ = .ok u₂ ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u₁ u₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pk⟩ := recursive_group_apkg cn rn (fn :: (argExtras args ++ argExtras others))
  obtain ⟨K, ap⟩ := pk (d + 1)
  refine ⟨K + 41, fun m hm hf ha ho hs hu r₁ r₂ run₁ run₂ => ?_⟩
  have gf := gfun_of cn mt ap (m := m) (by omega) cf hf (hx _ (by simp))
  obtain ⟨l, rfl, al⟩ := gargs_of cn mt ap (m := m) (by omega) ca ha (fun e me => hx e (by simp [me]))
  obtain ⟨l', rfl, al'⟩ := gargs_of cn mt ap (m := m) (by omega) co ho (fun e me => hx e (by simp [me]))
  have pw := uppers_in_okG ap (m := m) (by omega) al.gg al'.gg hu
  obtain ⟨T₁, F₁⟩ := apply_law_g ap gf al.gg al.dU al.dL al.dA al.dT al.top hs (m := m) (by omega)
  obtain ⟨T₂, F₂⟩ := apply_law_g ap gf al'.gg al'.dU al'.dL al'.dA al'.dT al'.top hs (m := m) (by omega)
  have C₁ : AppCG Nd L N (d + 1) fn l := Classical.byContradiction fun nC => F₁ nC r₁ run₁
  have C₂ : AppCG Nd L N (d + 1) fn l' := Classical.byContradiction fun nC => F₂ nC r₂ run₂
  obtain ⟨r₁', e₁, -, u₁, -, ub₁, -, gu₁, U₁, -⟩ := T₁ C₁
  obtain ⟨r₂', e₂, -, u₂, -, ub₂, -, gu₂, U₂, -⟩ := T₂ C₂
  rw [run₁] at e₁
  rw [run₂] at e₂
  obtain rfl : r₁ = r₁' := by simpa using e₁
  obtain rfl : r₂ = r₂' := by simpa using e₂
  have len := pairwise2_length pw
  have sub : GSub Nd L N (d + 1 + 1) u₁ u₂ := fun v h => by
    refine (U₂ v).mpr ?_
    have h := (U₁ v).mp h
    simp only [UpIG] at h ⊢
    rw [← len]
    exact imgP_mono (fun g _ h => h) (fun w hw => inDomR_subG pw hw) h
  exact ⟨u₁, u₂, ub₁, ub₂, by rw [g_sub2 ap.pk gu₁.1 gu₂.1 (by omega), bp_true.mpr sub]; rfl⟩

/-- Both modes of application succeed on the same condition, with the same upper bound. -/
theorem group_apply_modes_law {fn args : Term} (cf : Canonical fn) (ca : Canonical args) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) fn (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
    «gradual_arguments?/2» (D m) args (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
    (∃ r₁ r₂ u₁ u₂, Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn args (.atom "true") =
        .ok (.tuple #[.atom "ok", r₁]) ∧
      Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn args (.atom "false") = .ok (.tuple #[.atom "ok", r₂]) ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) r₁ = .ok u₁ ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) r₂ = .ok u₂ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) u₁ u₂ = .ok (.atom "true")) ∨
    ((∀ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn args (.atom "true") ≠ .ok (.tuple #[.atom "ok", r])) ∧
      ∀ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn args (.atom "false") ≠ .ok (.tuple #[.atom "ok", r])) := by
  obtain ⟨Nd, L, N, mt, hx, pk⟩ := recursive_group_apkg cn rn (fn :: argExtras args)
  obtain ⟨K, ap⟩ := pk (d + 1)
  refine ⟨K + 41, fun m hm hf ha => ?_⟩
  have gf := gfun_of cn mt ap (m := m) (by omega) cf hf (hx _ (by simp))
  obtain ⟨l, rfl, al⟩ := gargs_of cn mt ap (m := m) (by omega) ca ha (fun e me => hx e (by simp [me]))
  obtain ⟨T₁, F₁⟩ := apply_law_g ap gf al.gg al.dU al.dL al.dA al.dT al.top (s := .atom "true") (Or.inl rfl)
    (m := m) (by omega)
  obtain ⟨T₂, F₂⟩ := apply_law_g ap gf al.gg al.dU al.dL al.dA al.dT al.top (s := .atom "false") (Or.inr rfl)
    (m := m) (by omega)
  by_cases C : AppCG Nd L N (d + 1) fn l
  · obtain ⟨r₁, e₁, -, u₁, -, ub₁, -, gu₁, U₁, -⟩ := T₁ C
    obtain ⟨r₂, e₂, -, u₂, -, ub₂, -, gu₂, U₂, -⟩ := T₂ C
    obtain ⟨g₁, lo₁, up₁⟩ := gg_static ap.pk gu₁
    obtain ⟨g₂, lo₂, up₂⟩ := gg_static ap.pk gu₂
    have eq := gg_eq_true ap.pk g₁ g₂ (m := m) (by omega)
      (fun v => by rw [lo₁, lo₂]; exact (U₁ v).trans (U₂ v).symm)
      (fun v => by rw [up₁, up₂]; exact (U₁ v).trans (U₂ v).symm)
    exact Or.inl ⟨r₁, r₂, u₁, u₂, e₁, e₂, ub₁, ub₂, eq⟩
  · exact Or.inr ⟨F₁ C, F₂ C⟩

/-- Less precise functions and arguments succeed too, with less precise results. -/
theorem group_apply_precise_law {fn args fn₂ args₂ : Term} (cf : Canonical fn) (ca : Canonical args)
    (cf₂ : Canonical fn₂) (ca₂ : Canonical args₂) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) fn (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
    «gradual_arguments?/2» (D m) args (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
    «arrows_gradual?/2» (D m) fn₂ (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
    «gradual_arguments?/2» (D m) args₂ (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
    «precise?/2» (D m) fn fn₂ = .ok (.atom "true") →
    «all_precise?/2» (D m) args args₂ = .ok (.atom "true") →
    ∀ r₁, Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn args (.atom "false") = .ok (.tuple #[.atom "ok", r₁]) →
      ∃ r₂, Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn₂ args₂ (.atom "false") = .ok (.tuple #[.atom "ok", r₂]) ∧
        «precise?/2» (D m) r₁ r₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pk⟩ := recursive_group_apkg cn rn
    (fn :: fn₂ :: (argExtras args ++ argExtras args₂))
  obtain ⟨K, ap⟩ := pk (d + 1)
  refine ⟨K + 41, fun m hm hf ha hf₂ ha₂ hpf hpa r₁ run₁ => ?_⟩
  have gf := gfun_of cn mt ap (m := m) (by omega) cf hf (hx _ (by simp))
  have gf₂ := gfun_of cn mt ap (m := m) (by omega) cf₂ hf₂ (hx _ (by simp))
  obtain ⟨l, rfl, al⟩ := gargs_of cn mt ap (m := m) (by omega) ca ha (fun e me => hx e (by simp [me]))
  obtain ⟨l₂, rfl, al₂⟩ := gargs_of cn mt ap (m := m) (by omega) ca₂ ha₂ (fun e me => hx e (by simp [me]))
  have pf := precise_okG ap (m := m) (by omega) gf gf₂ hpf
  have pa := all_precise_okG ap (m := m) (by omega) al.gg al₂.gg hpa
  obtain ⟨T₁, F₁⟩ := apply_law_g ap gf al.gg al.dU al.dL al.dA al.dT al.top (s := .atom "false") (Or.inr rfl)
    (m := m) (by omega)
  obtain ⟨T₂, -⟩ := apply_law_g ap gf₂ al₂.gg al₂.dU al₂.dL al₂.dA al₂.dT al₂.top (s := .atom "false") (Or.inr rfl)
    (m := m) (by omega)
  have C₁ : AppCG Nd L N (d + 1) fn l := Classical.byContradiction fun nC => F₁ nC r₁ run₁
  have C₂ := appC_monoG ap gf gf₂ pf al.gg al₂.gg pa C₁
  obtain ⟨r₁', e₁, lr₁, ur₁, lb₁, ub₁, gl₁, gu₁, U₁, L₁, -⟩ := T₁ C₁
  obtain ⟨r₂, e₂, lr₂, ur₂, lb₂, ub₂, gl₂, gu₂, U₂, L₂, -⟩ := T₂ C₂
  rw [run₁] at e₁
  obtain rfl : r₁ = r₁' := by simpa using e₁
  have len := pairwise2_length pa
  have lo : GSub Nd L N (d + 1 + 1) lr₂ lr₁ := fun v h => by
    refine (L₁ rfl v).mpr ?_
    have h := (L₂ rfl v).mp h
    simp only [LoIG] at h ⊢
    rw [len]
    exact imgP_mono (fun g vg h => funTG_mono ap gf₂.lo_shape gf.lo_shape pf.1 vg h)
      (fun w hw => inDomR_subG (pairwise2_swap (pairwise2_imp (fun _ _ h => h.1) pa)) hw) h
  have up : GSub Nd L N (d + 1 + 1) ur₁ ur₂ := fun v h => by
    refine (U₂ v).mpr ?_
    have h := (U₁ v).mp h
    simp only [UpIG] at h ⊢
    rw [← len]
    exact imgP_mono (fun g vg h => funTG_mono ap gf.up_shape gf₂.up_shape pf.2 vg h)
      (fun w hw => inDomR_subG (pairwise2_imp (fun _ _ h => h.2) pa) hw) h
  refine ⟨r₂, e₂, ?_⟩
  unfold «precise?/2»
  simp only [lb₁, lb₂, ub₁, ub₂, Lynx.Except.ok_bind, g_sub2 ap.pk gl₂.1 gl₁.1 (m := m) (by omega),
    g_sub2 ap.pk gu₁.1 gu₂.1 (m := m) (by omega), bp_true.mpr lo, bp_true.mpr up]
  rfl

/-- The results of the applications of materializations are in the upper bound of the result. -/
theorem group_apply_sound_law {fn args g ss : Term} (cf : Canonical fn) (ca : Canonical args) (cg : Canonical g)
    (css : Canonical ss) (s : Term) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) fn (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
    «gradual_arguments?/2» (D m) args (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
    (s = .atom "true" ∨ s = .atom "false") →
    «arrows_static?/2» g (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
    «arguments?/2» ss (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
    «materializes?/2» (D m) g fn = .ok (.atom "true") →
    «all_materialize?/2» (D m) ss args = .ok (.atom "true") →
    ∀ r₁ r₂, Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn args s = .ok (.tuple #[.atom "ok", r₁]) →
      Elixir.Module.Types.Descr.«fun_apply/3» (D m) g ss s = .ok (.tuple #[.atom "ok", r₂]) →
      ∃ u₁, Elixir.Module.Types.Descr.«upper_bound/1» (D m) r₁ = .ok u₁ ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) r₂ u₁ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pk⟩ := recursive_group_apkg cn rn (fn :: g :: (argExtras args ++ argExtras ss))
  obtain ⟨K, ap⟩ := pk (d + 1)
  refine ⟨K + 41, fun m hm hf ha hs hg hss hmg hmss r₁ r₂ run₁ run₂ => ?_⟩
  have gf := gfun_of cn mt ap (m := m) (by omega) cf hf (hx _ (by simp))
  obtain ⟨tg, sg⟩ := arrows_static_tda cn mt (d + 1) hg cg (hx g (by simp))
  obtain ⟨ggG, lg, ug⟩ := gg_static ap.pk ⟨tg, sg⟩
  obtain ⟨l, rfl, al⟩ := gargs_of cn mt ap (m := m) (by omega) ca ha (fun e me => hx e (by simp [me]))
  obtain ⟨sl, rfl, asl, stl⟩ := sargs_of cn mt ap css hss (fun e me => hx e (by simp [me]))
  have mg := materializes_okG ap (m := m) (by omega) tg gf hmg
  have mss := all_materialize_okG ap (m := m) (by omega) (fun a ma => (stl a ma).1) al.gg hmss
  obtain ⟨T₁, F₁⟩ := apply_law_g ap gf al.gg al.dU al.dL al.dA al.dT al.top hs (m := m) (by omega)
  obtain ⟨T₂, F₂⟩ := apply_law_g ap ggG asl.gg asl.dU asl.dL asl.dA asl.dT asl.top hs (m := m) (by omega)
  have C₁ : AppCG Nd L N (d + 1) fn l := Classical.byContradiction fun nC => F₁ nC r₁ run₁
  have C₂ : AppCG Nd L N (d + 1) g sl := Classical.byContradiction fun nC => F₂ nC r₂ run₂
  obtain ⟨r₁', e₁, -, u₁, -, ub₁, -, gu₁, U₁, -⟩ := T₁ C₁
  obtain ⟨r₂', e₂, l₂, u₂, -, -, -, -, U₂, -, S₂, LU₂⟩ := T₂ C₂
  rw [run₁] at e₁
  rw [run₂] at e₂
  obtain rfl : r₁ = r₁' := by simpa using e₁
  obtain rfl : r₂ = r₂' := by simpa using e₂
  have len := pairwise2_length mss
  have up : GSub Nd L N (d + 1 + 1) u₂ u₁ := fun v h => by
    refine (U₁ v).mpr ?_
    have h := (U₂ v).mp h
    simp only [UpIG] at h ⊢
    rw [← len]
    refine imgP_mono (fun g' vg h => ?_) (fun w hw => inDomR_subG (pairwise2_imp_mem (fun a ma b h => ?_) mss) hw) h
    · rw [ug] at h
      exact funTG_mono ap (sg.imp id fun ⟨X, e, _⟩ => ⟨X, e⟩) gf.up_shape mg.2 vg h
    · rw [(gg_static ap.pk0 (stl a ma)).2.2]; exact h.2
  obtain ⟨gu, lu, uu⟩ := gg_static ap.pk gu₁
  refine ⟨u₁, ub₁, ?_⟩
  rw [S₂ u₁ gu, lu, uu, bp_true.mpr (⟨fun v h => up v (LU₂ v h), up⟩ :
    GSub Nd L N (d + 1 + 1) l₂ u₁ ∧ GSub Nd L N (d + 1 + 1) u₂ u₁)]
  rfl

end

end Elixir.STTDescrProofsTest.Nest
