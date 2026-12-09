module

public import Erlang.program
public import RecGroupOptLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws applying an optimized operation to the results of another, for any recursive node. The leveled operations
above the types with arrows of a group climb one class per operation, and their classes are closed under maps with
the same lookups, so the bounds of the gradual results of one level lie in the next one (`ggR_opt_*`), where the next
operation runs. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ c₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
  (fo : FnOk Fn Nd L N exp c₀)
include g no mfx cov fo

/-- Leveled operations above the hashed nested types of depth `d`, whose classes are closed under maps with the same
lookups. -/
theorem tdh_levels_cong (d M : Nat) : ∃ C₀ Kl, ∃ F : Nat → Term → Prop, (∀ {i a}, F i a → F (i + 1) a) ∧
    (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧ (∀ {a}, TDHF Fn Nd L N d a → F 0 a) ∧
    (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
    ∀ C, C₀ ≤ C → (∀ {i a}, F i a → TD Fn Nd L N C a) ∧
      ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N C) Nd exp) Kl M S := by
  obtain ⟨G, tw, hd, cg⟩ := tdh_towers g no mfx cov fo d
  obtain ⟨C₀, Kd, lev⟩ := tw.levels 0 M
  obtain ⟨cM, hcM⟩ := tw.dep (0 + M)
  refine ⟨max C₀ cM, Kd, fun i => G (0 + min i M), fun h => tw.le (by omega) h, fun _ => tw.term _,
    fun _ => tw.none _, fun {a} h => ?_, fun i {A B} h e => cg _ h e,
    fun C hC => ⟨fun h => td_mono (by omega) (hcM (tw.le (by omega) h)), fun S => lev C (by omega) S⟩⟩
  show G (0 + min 0 M) a
  rw [Nat.zero_min]
  exact hd h

end

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {v : Term} (hn : VarOf S v)
  (dis : ArgsDistinct A v)
include env hn dis

/-- Leveled optimized operations above the types with arrows of every depth (as `env_levelsFA`), whose classes are
closed under maps with the same lookups. -/
theorem env_levelsFAC {L : List Term} {N : Nat} (g : GroupOk (groupNodes k S A v) L N 3)
    (no : NodesOk FunTop (groupNodes k S A v) L N nodeExp) (d M : Nat) :
    ∃ C K Kl, ∃ F : Nat → Term → Prop,
      SPkg (FA (groupNodes k S A v) L N d) (groupNodes k S A v)
        (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) nodeExp K ∧
      (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
      (∀ {a}, TDA (groupNodes k S A v) L N d a → F 0 a) ∧
      (∀ {i a}, F i a → TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) a) ∧
      (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
      ∀ (S' : List (Term × Term)), LevelOpsC F GW
        (gdw (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) (groupNodes k S A v) nodeExp)
        Kl M S' := by
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA g no acov d
  obtain ⟨C₀, Kl, F, mono, fT, fN, inF, cg, lev⟩ :=
    tdh_levels_cong g no (group_mfx env hn g) (env_covers env hn) fo d M
  obtain ⟨K, pk⟩ := spkg_FA g no acov d C₀
  obtain ⟨sub, ops⟩ := lev (d + 1 + C₀) (by omega)
  exact ⟨C₀, K, Kl, F, pk, mono, fT, fN, fun h => inF ⟨tda_tdFA (Nat.le_succ d) h, tda_hashD h⟩, sub, cg, ops⟩

end

/-! Gradual types over a class: their upper bounds. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp

/-- The upper bound of a gradual type over a class is a static gradual type over the class. -/
theorem ggT_upperGN {a : Term} (ga : GGT Nd Ty a) :
    GGT Nd Ty (upper a) ∧ lower (upper a) = upper a ∧ upper (upper a) = upper a := by
  rcases GGT.up_stat sp ga with h | ⟨B, h, sB⟩
  · rw [h]; exact ⟨ggT_term sp, rfl, rfl⟩
  · have u := ga.up
    rw [h] at u ⊢
    exact ⟨Or.inl ⟨u, Or.inr ⟨B, rfl, sB⟩⟩, lower_static sB, upper_static sB⟩

omit sp in
/-- Gradual types over a class have dynamic parts that `upper_bound/1` returns. -/
theorem GGT.ubGN {a : Term} (ga : GGT Nd Ty a) : UB a := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, -, -, sh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, rfl, fun Dy h => by rw [sA] at h; cases h⟩
  · exact Or.inr ⟨X, rfl, fun Dy' h => by rw [hD] at h; cases h; exact sh⟩

end

/-- The laws with a recursive node and two optimized operations: for any inputs, the inputs that are gradual types of
the laws are gradual types of the node's group at one level deeper than the depth of the laws, the types with arrows
of that depth lie in the first of two levels of classes inside a semantic class with exact checks, closed under
lookups, and the optimized operations of each level give elements of the next one. -/
theorem group_opt_nest_setupGN {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) (ins : List Term) :
    ∃ (Nd L : List Term) (N K₀ K Kl : Nat) (Fn Ty : Term → Prop) (F : Nat → Term → Prop), GPkg Nd L N (n + 1) K₀ ∧
      (∀ a ∈ ins, Canonical a → ∀ m, K₀ ≤ m →
        «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") → GG Nd L N (n + 1) a) ∧
      SPkg Fn Nd Ty nodeExp K ∧ (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧
      (∀ i, F i (.map [])) ∧ (∀ {a}, TDA Nd L N (n + 1) a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
      (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
      (∀ i, i < 2 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) ∧
      ∀ {x}, TDA Nd L N (n + 1) x → Ty x ∧ ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  obtain ⟨K₀, pk⟩ := gpkg_of G (n + 1)
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no (n + 1) 2
  refine ⟨_, L, N, K₀, K, Kl, _, _, F, pk, fun a ma ca m hm h => gg_of_gradual cn root_mem n pk hm h ca (hx a ma),
    sp, mono, fT, fN, inF, sub, cg, fun i hi => ?_, fun hx => tda_liftFA G.g G.no sp.gc hx⟩
  obtain ⟨od, oi, ou⟩ := ops [] i hi
  exact OptAt.mk3 ou oi od

/-! The laws with two optimized operations, for any recursive node. -/

section
variable {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (n : Nat)
include cn rn

theorem group_opt_inter_neg_law (a : Term) (ca : Canonical a) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ x i, Elixir.Module.Types.Descr.«opt_negation/1» (D m) a = .ok x ∧
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) a x = .ok i ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D m) i = .ok (lower i) ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) (lower i) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Kl, Fn, Ty, F, pk, gg, sp, mono, fT, fN, inF, sub, cg, oa, lift⟩ :=
    group_opt_nest_setupGN cn rn n [a]
  refine ⟨K₀ + K + Kl + 2, fun m hm h => ?_⟩
  have ga := gg a (by simp) ca m (by omega) h
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨x, rx, gx, ⟨lx₁, ux₁⟩, lx, -⟩ := ggR_opt_neg sp mono sub (oa 0 (by omega)) (fT 1) (fN 1) ta
    (inF ga.lo) (inF ga.up) (fT 0) (m := m) (by omega)
  obtain ⟨i, ri, gi, -, li, -⟩ := ggR_opt_inter sp mono sub (oa 1 (by omega)) (cg 2) ta gx
    (mono (inF ga.lo)) (mono (inF ga.up)) lx₁ ux₁ (m := m) (by omega)
  refine ⟨x, i, rx, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using ri, lower_bound_run gi.shape, ?_⟩
  rw [g_empty1T sp gi.lo (by omega), bp_true.mpr fun w h => ((lx w).mp ((li w).mp h).2) (ta.inv w ((li w).mp h).1)]
  rfl

theorem group_opt_union_neg_law (a : Term) (ca : Canonical a) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ x u, Elixir.Module.Types.Descr.«opt_negation/1» (D m) a = .ok x ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) a x = .ok u ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) u = .ok (upper u) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (.atom "term") (upper u) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Kl, Fn, Ty, F, pk, gg, sp, mono, fT, fN, inF, sub, cg, oa, lift⟩ :=
    group_opt_nest_setupGN cn rn n [a]
  refine ⟨K₀ + K + Kl + 2, fun m hm h => ?_⟩
  have ga := gg a (by simp) ca m (by omega) h
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨x, rx, gx, ⟨lx₁, ux₁⟩, -, ux⟩ := ggR_opt_neg sp mono sub (oa 0 (by omega)) (fT 1) (fN 1) ta
    (inF ga.lo) (inF ga.up) (fT 0) (m := m) (by omega)
  obtain ⟨u, ru, gu, -, -, uu⟩ := ggR_opt_union sp mono sub (oa 1 (by omega)) (cg 2) (fT 2) ta gx
    (mono (inF ga.lo)) (mono (inF ga.up)) lx₁ ux₁ (m := m) (by omega)
  refine ⟨x, u, rx, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru, upper_bound_run gu.ubGN, ?_⟩
  obtain ⟨gU, lU, uU⟩ := ggT_upperGN sp gu
  have all : TSub Nd Ty (.atom "term") (upper u) := fun w _ => by
    refine (uu w).mpr ?_
    by_cases hw : TDen Nd Ty (upper a) w
    · exact Or.inl hw
    · exact Or.inr ((ux w).mpr fun hl => hw (ta.inv w hl))
  exact ggT_sub_true sp (ggT_term sp) gU (by omega) (by rw [lU]; exact all) (by rw [uU]; exact all)

theorem group_opt_de_morgan_union_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ u x nl nr y, Elixir.Module.Types.Descr.«opt_union/2» (D m) l r = .ok u ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) u = .ok x ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) l = .ok nl ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) r = .ok nr ∧
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) nl nr = .ok y ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) x y = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Kl, Fn, Ty, F, pk, gg, sp, mono, fT, fN, inF, sub, cg, oa, lift⟩ :=
    group_opt_nest_setupGN cn rn n [l, r]
  refine ⟨K₀ + K + Kl + 2, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨tb, -, -⟩ := gg_liftGO lift gb
  have o0 := oa 0 (by omega)
  have o1 := oa 1 (by omega)
  obtain ⟨u, ru, gu, ⟨lu₁, uu₁⟩, lu, uu⟩ := ggR_opt_union sp mono sub o0 (cg 1) (fT 1) ta tb
    (inF ga.lo) (inF ga.up) (inF gb.lo) (inF gb.up) (m := m) (by omega)
  obtain ⟨x, rx, gx, -, lx, ux⟩ := ggR_opt_neg sp mono sub o1 (fT 2) (fN 2) gu lu₁ uu₁ (fT 1) (m := m) (by omega)
  obtain ⟨nl, rl, gl, ⟨ll₁, ul₁⟩, ll, ul⟩ := ggR_opt_neg sp mono sub o0 (fT 1) (fN 1) ta
    (inF ga.lo) (inF ga.up) (fT 0) (m := m) (by omega)
  obtain ⟨nr, rr, gr, ⟨lr₁, ur₁⟩, lr, ur⟩ := ggR_opt_neg sp mono sub o0 (fT 1) (fN 1) tb
    (inF gb.lo) (inF gb.up) (fT 0) (m := m) (by omega)
  obtain ⟨y, ry, gy, -, ly, uy⟩ := ggR_opt_inter sp mono sub o1 (cg 2) gl gr ll₁ ul₁ lr₁ ur₁ (m := m) (by omega)
  refine ⟨u, x, nl, nr, y, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru, rx, rl, rr,
    by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using ry,
    ggT_eq_true sp gx gy (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [lx, uu, ly, ll, lr]; exact not_or
  · rw [ux, lu, uy, ul, ur]; exact not_or

theorem group_opt_de_morgan_inter_law (l r : Term) (cl : Canonical l) (cr : Canonical r) : ∃ B, ∀ m, B ≤ m →
    «arrows_gradual?/2» (D m) l (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m) r (.tuple #[.integer n, node]) = .ok (.atom "true") →
    ∃ i x nl nr y, Elixir.Module.Types.Descr.«opt_intersection/2» (D m) l r = .ok i ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) i = .ok x ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) l = .ok nl ∧
      Elixir.Module.Types.Descr.«opt_negation/1» (D m) r = .ok nr ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) nl nr = .ok y ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) x y = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K₀, K, Kl, Fn, Ty, F, pk, gg, sp, mono, fT, fN, inF, sub, cg, oa, lift⟩ :=
    group_opt_nest_setupGN cn rn n [l, r]
  refine ⟨K₀ + K + Kl + 2, fun m hm h => ?_⟩
  have ga := gg l (by simp) cl m (by omega) h.1
  have gb := gg r (by simp) cr m (by omega) h.2
  obtain ⟨ta, -, -⟩ := gg_liftGO lift ga
  obtain ⟨tb, -, -⟩ := gg_liftGO lift gb
  have o0 := oa 0 (by omega)
  have o1 := oa 1 (by omega)
  obtain ⟨i, ri, gi, ⟨li₁, ui₁⟩, li, ui⟩ := ggR_opt_inter sp mono sub o0 (cg 1) ta tb
    (inF ga.lo) (inF ga.up) (inF gb.lo) (inF gb.up) (m := m) (by omega)
  obtain ⟨x, rx, gx, -, lx, ux⟩ := ggR_opt_neg sp mono sub o1 (fT 2) (fN 2) gi li₁ ui₁ (fT 1) (m := m) (by omega)
  obtain ⟨nl, rl, gl, ⟨ll₁, ul₁⟩, ll, ul⟩ := ggR_opt_neg sp mono sub o0 (fT 1) (fN 1) ta
    (inF ga.lo) (inF ga.up) (fT 0) (m := m) (by omega)
  obtain ⟨nr, rr, gr, ⟨lr₁, ur₁⟩, lr, ur⟩ := ggR_opt_neg sp mono sub o0 (fT 1) (fN 1) tb
    (inF gb.lo) (inF gb.up) (fT 0) (m := m) (by omega)
  obtain ⟨y, ry, gy, -, ly, uy⟩ := ggR_opt_union sp mono sub o1 (cg 2) (fT 2) gl gr ll₁ ul₁ lr₁ ur₁
    (m := m) (by omega)
  refine ⟨i, x, nl, nr, y, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using ri, rx, rl, rr,
    by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ry,
    ggT_eq_true sp gx gy (by omega) (fun w => ?_) (fun w => ?_)⟩
  · rw [lx, ui, ly, ll, lr]; exact Classical.not_and_iff_not_or_not
  · rw [ux, li, uy, ul, ur]; exact Classical.not_and_iff_not_or_not

end

end Elixir.STTDescrProofsTest.Nest
