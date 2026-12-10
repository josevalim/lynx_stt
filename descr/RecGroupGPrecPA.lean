module

public import Erlang.program
public import RecGroupGAtomPB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The setup of `map_put_precise` for every recursive group: putting static values at one split of keys into several
static map types or top types (the jobs), with results fixed at every call depth from a bound on, which a second deep
invariant covers; the results of jobs whose map types and values are included in those of others are included in theirs
(`g_jobs_setupPA`). -/

/-- Inclusion of types in every invariant of a group holding both. -/
def SubAllPA (a b : Term) : Prop :=
  ∀ (Nd L : List Term) (N d K : Nat), GPkg Nd L N d K → TDA Nd L N d a → TDA Nd L N d b → GSub Nd L N d a b

theorem suball_reflPA (a : Term) : SubAllPA a a := fun _ _ _ _ _ _ _ _ _ h => h

theorem suball_nonePA (a : Term) : SubAllPA (.map []) a := fun _ _ _ _ _ pk _ _ w h => absurd h (gdw_none pk.gc w)

theorem suball_transPA {a b c : Term} (hab : SubAllPA a b) (hbc : SubAllPA b c)
    (tb : ∀ (Nd L : List Term) (N d K : Nat), GPkg Nd L N d K → TDA Nd L N d a → TDA Nd L N d c → TDA Nd L N d b) :
    SubAllPA a c := fun Nd L N d K pk ta tc w h =>
  hbc Nd L N d K pk (tb Nd L N d K pk ta tc) tc w (hab Nd L N d K pk ta (tb Nd L N d K pk ta tc) w h)

/-- Inclusions checked by `subtype?/2` from a bound on. -/
theorem suball_of_subPA {a b : Term}
    (h : ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true")) :
    SubAllPA a b := by
  intro Nd L N d K pk ta tb
  obtain ⟨B, h⟩ := h
  have e := h (B + K) (by omega)
  rw [g_sub2 pk ta tb (by omega)] at e
  exact bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj e))

/-- Inclusions checked by an empty difference from a bound on. -/
theorem suball_of_diffPA {a b : Term}
    (h : ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true")) : SubAllPA a b := by
  intro Nd L N d K pk ta tb
  obtain ⟨BI, hI⟩ := h
  obtain ⟨c, tc, run⟩ := pk.gc.diff ta tb
  have h := hI (BI + K) (by omega)
  rw [run (BI + K) (by omega)] at h
  simp only [Except.bind] at h
  rw [g_empty1 pk tc (show K ≤ BI + K by omega)] at h
  have none : ∀ w, ¬GDen Nd L N d c w := bp_true.mp (boolAtom_inj (by simpa using h))
  have sem := pk.ex.1.diff ta tb (show K ≤ BI + K by omega) (run (BI + K) (by omega))
  exact fun w hw => Classical.byContradiction fun hn => none w ((sem w).mpr ⟨hw, hn⟩)

/-- The values of the result of a job. -/
def JobYPA (Nd L : List Term) (N J : Nat) (r : Term) (w : GW) : Prop :=
  ∃ Y f, r = .tuple #[.map [], .map Y, .nil, f] ∧ GDen Nd L N (J + 1) (.map Y) w

/-- What the second deep invariant gives of the update of a static map type or the top type at a split, as the
static and gradual updates read it. -/
def JobGPA (Nd L : List Term) (N J : Nat) (Z r : Term) : Prop :=
  (r = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Z b) ∨ ∃ Yd fd, r = .tuple #[.map [], .map Yd, .nil, fd] ∧
    TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
    ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True) ∧
  ∃ Sd fs, StatGP r Sd fs ∧ TDA Nd L N (J + 1) Sd ∧ (∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none) ∧
    ((fs = .atom "false" ∨ fs = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) Sd w) ∧
    ((∀ b, ¬MFieldOfKG Z b) → fs = .atom "false")

section
variable {Nd : List Term} {Fn Ty Tp : Term → Prop} {K Kp : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  (sp' : SPkg Fn Nd Tp nodeExp Kp) (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
include sp sp' up tr

/-- The top type holds, over `Ty`, maps of the map field of a map type holding it. -/
theorem mfield_sub_termPA {X' : List (Term × Term)} {b' : Term} (hb' : mapLookup X' (.atom "map") = some b')
    (fb' : MField Ty b') (sub : TSub Nd Tp (.atom "term") (.map X')) (w : MW GW) :
    denMF Ty (TDen Nd Ty) b' w = Bool.true := by
  obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
    (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) w [b']
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x rfl; assumption)
  have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
  have := sub (gwMp fs) (show TDen Nd Tp (.atom "term") (gwMp fs) from (tyBase sp'.gc).den_term _)
  rw [TDen, gdw_map_iff sp'.gc, hn, hb', hfs b' (by simp)] at this
  exact this

/-- Map types of a subtype hold, over `Ty`, maps of the map field of the supertype, for the top type too. -/
theorem mfield_subPA {Z₁ Z₂ b₁ b₂ : Term} (h₁ : MFieldOfKG Z₁ b₁) (h₂ : MFieldOfKG Z₂ b₂) (fb₁ : MField Ty b₁)
    (fb₂ : MField Ty b₂) (sub : TSub Nd Tp Z₁ Z₂) (w : MW GW) (hw : denMF Ty (TDen Nd Ty) b₁ w = Bool.true) :
    denMF Ty (TDen Nd Ty) b₂ w = Bool.true := by
  rcases h₂ with ⟨rfl, rfl⟩ | ⟨B₂, rfl, hb₂⟩
  · exact denMF_top _ w
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨B₁, rfl, hb₁⟩
  · exact mfield_sub_termPA sp sp' up tr hb₂ fb₂ sub w
  · exact mfield_sub_of sp sp' up tr hb₁ hb₂ fb₁ fb₂ sub w hw

/-- A map type whose map field holds a map has a map field when included in another. -/
theorem mfield_existsPA {Z₁ Z₂ b₁ : Term} (h₁ : MFieldOfKG Z₁ b₁) (fb₁ : MField Ty b₁) (sub : TSub Nd Tp Z₁ Z₂)
    (sh₂ : Z₂ = .atom "term" ∨ ∃ B, Z₂ = .map B) {w : MW GW} (hw : denMF Ty (TDen Nd Ty) b₁ w = Bool.true) :
    ∃ b₂, MFieldOfKG Z₂ b₂ := by
  rcases sh₂ with rfl | ⟨B₂, rfl⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
  cases hb₂ : mapLookup B₂ (.atom "map") with
  | some b₂ => exact ⟨b₂, Or.inr ⟨B₂, rfl, hb₂⟩⟩
  | none =>
    exfalso
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
      (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) w [b₁]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x rfl; assumption)
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    have inZ : TDen Nd Tp Z₁ (gwMp fs) := by
      rcases h₁ with ⟨rfl, -⟩ | ⟨B₁, rfl, hb₁⟩
      · exact (show TDen Nd Tp (.atom "term") (gwMp fs) from (tyBase sp'.gc).den_term _)
      · rw [TDen, gdw_map_iff sp'.gc, hn, hb₁, hfs b₁ (by simp)]
        exact hw
    have := sub _ inZ
    rw [TDen, gdw_map_iff sp'.gc, hn, hb₂, dn_none] at this
    cases this

end

theorem mem_jobs₁PA {jobs : List (Term × Term)} {jb : Term × Term} (mj : jb ∈ jobs) (f : Term × Term → Term)
    (extra : List Term) :
    jb.1 ∈ jobs.map Prod.fst ++ jobs.map Prod.snd ++ jobs.map f ++ extra :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mj)))

theorem mem_jobs₂PA {jobs : List (Term × Term)} {jb : Term × Term} (mj : jb ∈ jobs) (f : Term × Term → Term)
    (extra : List Term) :
    jb.2 ∈ jobs.map Prod.fst ++ jobs.map Prod.snd ++ jobs.map f ++ extra :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mj)))

theorem mem_jobs₃PA {jobs : List (Term × Term)} {jb : Term × Term} (mj : jb ∈ jobs) (f : Term × Term → Term)
    (extra : List Term) :
    f jb ∈ jobs.map Prod.fst ++ jobs.map Prod.snd ++ jobs.map f ++ extra :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mj))

/-- Putting static values at one split of keys into static map types or top types of a group (the jobs): the updates
run the same way at every call depth from a bound on, a second deep invariant covers them, and the results of jobs whose
map types and values are included in those of others are included in theirs. -/
theorem g_jobs_setupPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) (jobs : List (Term × Term))
    (hj : ∀ jb ∈ jobs, Canonical jb.1 ∧ (jb.1 = .map [] ∨
      «arrows_static?/2» jb.1 (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
      Canonical jb.2 ∧ «arrows_static?/2» jb.2 (.tuple #[.integer n, node]) = .ok (.atom "true"))
    {s neg : Term} {r : Nat} {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g : GDnf s neg r P) (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v₁ v₂ w, (∀ u, M₁ u → M₂ u) →
      (∀ x, den v₁ x → den v₂ x) → P den M₁ v₁ w → P den M₂ v₂ w) (extra : List Term) :
    ∃ (B₀ : Nat) (res : Term × Term → Term),
      (∀ jb ∈ jobs, ∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) jb.1 s
        (forceOp jb.2) (.atom "false") (boolAtom st) = .ok (res jb)) ∧
      ∃ (Nd L : List Term) (N J : Nat), n + 1 ≤ J ∧ node ∈ Nd ∧ (∀ a ∈ extra, HashD N (· ∈ L) a) ∧
        (∀ d, ∃ K, GPkgL Nd L N d K) ∧ LevGP Nd L N ∧
        (∀ jb ∈ jobs, TDA Nd L N (J + 1) jb.1 ∧ JobGPA Nd L N J jb.1 (res jb)) ∧
        (∀ jb₁ ∈ jobs, ∀ jb₂ ∈ jobs, SubAllPA jb₁.1 jb₂.1 → (∃ b, MFieldOfKG jb₁.1 b) → res jb₁ ≠ .atom "badmap" →
          (∃ b, MFieldOfKG jb₂.1 b) ∧ res jb₂ ≠ .atom "badmap") ∧
        (∀ jb₁ ∈ jobs, ∀ jb₂ ∈ jobs, SubAllPA jb₁.1 jb₂.1 → ((∀ b, ¬MFieldOfKG jb₁.1 b) ∨ SubAllPA jb₁.2 jb₂.2) →
          ∀ Y₁ f₁, res jb₁ = .tuple #[.map [], .map Y₁, .nil, f₁] →
            ∀ w, GDen Nd L N (J + 1) (.map Y₁) w → JobYPA Nd L N J (res jb₂) w) := by
  -- The parts, possibly empty.
  have tSany : ∀ {Nd L : List Term} {N : Nat} {Z : Term}, node ∈ Nd → HashD N (· ∈ L) Z → Canonical Z →
      (Z = .map [] ∨ «arrows_static?/2» Z (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      TDA Nd L N (n + 1 + 1) Z ∧ (Z = .atom "term" ∨ ∃ A, Z = .map A ∧ mapLookup A (.atom "dynamic") = none) := by
    intro Nd L N Z mt hh cZ hZ
    rcases hZ with rfl | hZ
    · exact ⟨tda_map descrC_nil hashD_none, Or.inr ⟨[], rfl, rfl⟩⟩
    · exact arrows_static_tda cn mt (n + 1) hZ cZ hh
  have bnd : ∀ (l : List (Term × Term)), ∃ M, ∀ jb ∈ l, ∀ b, MFieldOfKG jb.1 b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r ≤ M := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons jb l ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨M', hM'⟩ := dput_boundGP jb.1 r
      refine ⟨M + M', fun jb' mj b hb => ?_⟩
      rcases List.mem_cons.mp mj with rfl | mj
      · have := hM' b hb; omega
      · have := hM jb' mj b hb; omega
  obtain ⟨M, hM⟩ := bnd jobs
  -- A first deep invariant fixing the updates.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_put_setup cn rn (jobs.map Prod.fst ++ jobs.map Prod.snd)
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, fT₀, fN₀, inF₀, sub₀, ops₀, lift₀,
    obT₀⟩ := lev₀ (n + 1 + 1) M
  have ex₀ : ∀ jb : Term × Term, ∃ r' : Term, jb ∈ jobs → ∀ m, K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 ≤ m →
      ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) jb.1 s (forceOp jb.2) (.atom "false")
        (boolAtom st) = .ok r' := by
    intro jb
    by_cases mj : jb ∈ jobs
    · obtain ⟨cZ, hZ, cv, hv⟩ := hj jb mj
      have t := tSany mt₀ (hx₀ _ (List.mem_append_left _ (List.mem_map_of_mem mj))) cZ hZ
      obtain ⟨tV, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (List.mem_append_right _ (List.mem_map_of_mem mj)))
      obtain ⟨r', run, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ t.1 t.2
        tV sV g na (hM jb mj)
      exact ⟨r', fun _ => run⟩
    · exact ⟨.nil, fun h => absurd h mj⟩
  obtain ⟨res, hres⟩ := Classical.axiomOfChoice ex₀
  -- A second deep invariant covering the updates.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setupXGP cn rn
    (jobs.map Prod.fst ++ jobs.map Prod.snd ++ jobs.map (fun jb => r2GP (res jb)) ++ extra)
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT, Bz, top⟩ :=
    lev (n + 1 + 1) M
  have big : K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 ≤
      K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11) := by omega
  have big' : K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11 ≤
      K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11) := by omega
  have info : ∀ jb ∈ jobs, TDA Nd L N (n + 1 + 1) jb.1 ∧ TDA Nd L N (n + 1) jb.2 ∧
      ((res jb = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG jb.1 b) ∨
        ∃ b, MFieldOfKG jb.1 b ∧ MField (TDA Nd L N (n + 1)) b ∧ UpdGK Nd Ty b P jb.2 (res jb)) := by
    intro jb mj
    obtain ⟨cZ, hZ, cv, hv⟩ := hj jb mj
    have t := tSany mt (hx _ (mem_jobs₁PA mj _ extra)) cZ hZ
    obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (mem_jobs₂PA mj _ extra))
    obtain ⟨r', run', inf⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN t.1 t.2 tV sV g na
      (hM jb mj)
    have e : res jb = r' := Except.ok.inj ((hres jb mj _ big Bool.true).symm.trans (run' _ big' Bool.true))
    rw [e]
    exact ⟨t.1, tV, inf⟩
  -- The depth of the group covering the updates.
  obtain ⟨hTp, Fj, T, KT, spT, subTp, subA, trTp, trA⟩ := top (Bz + n + 1 + 1) (by omega)
  have br : ∀ {x}, Tp x → TDA Nd L N (Bz + n + 1 + 1) x → ∀ w, GDen Nd L N (Bz + n + 1 + 1) x w ↔ TDen Nd Tp x w :=
    fun tp ta w => (trA ta w).trans (trTp tp w).symm
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fT' : ∀ {b}, MField (TDA Nd L N (n + 1)) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N (n + 1))) (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty)
      (fun _ h => subB h) h) fb
  have tNone : TDA Nd L N (Bz + n + 1 + 1) (.map []) := tda_map descrC_nil hashD_none
  have nNone : ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map []) w := fun w => gdw_none (pkL (Bz + n + 1)).choose_spec.pk.gc w
  -- Inclusions of the invariant as inclusions over `Tp`.
  have tsub : ∀ {a b : Term}, TDA Nd L N (n + 1 + 1) a → TDA Nd L N (n + 1 + 1) b → SubAllPA a b → TSub Nd Tp a b :=
    fun ta tb h w hw => (tr (sub (inF tb)) w).mp ((lift tb w).mp (h _ _ _ _ _ pl.pk ta tb w ((lift ta w).mpr
      ((tr (sub (inF ta)) w).mpr hw))))
  have tsubV : ∀ {a b : Term}, TDA Nd L N (n + 1) a → TDA Nd L N (n + 1) b → SubAllPA a b →
      ∀ x, TDen Nd Ty a x → TDen Nd Ty b x := fun ta tb h x hx => by
    have ta' := tda_mono (Nat.le_succ _) ta
    have tb' := tda_mono (Nat.le_succ _) tb
    exact (lift tb' x).mp (h _ _ _ _ _ pl.pk ta' tb' x ((lift ta' x).mpr hx))
  -- The jobs, as the static and gradual updates read them.
  have job : ∀ jb ∈ jobs, JobGPA Nd L N (Bz + n + 1) jb.1 (res jb) := by
    intro jb mj
    obtain ⟨-, -, inf⟩ := info jb mj
    have mem := hx _ (mem_jobs₃PA mj (fun jb => r2GP (res jb)) extra)
    refine ⟨?_, ?_⟩
    · rcases inf with ⟨e, nb⟩ | ⟨b, mb, fb, ⟨e, -⟩ | ⟨Y, f, e, ne, hf, pY⟩⟩
      · exact Or.inr (Or.inl nb)
      · exact Or.inl e
      obtain ⟨Yd, rfl, sYd⟩ := dput_shapeGP pY
      have tpY : Tp (.map Yd) := dput_tp sp up mapC pY
      rw [e] at mem
      have tY : TDA Nd L N (Bz + n + 1 + 1) (.map Yd) := hTp tpY mem
      refine Or.inr (Or.inr ⟨Yd, f, e, tY, sYd, fun fe w hw => ?_, trivial⟩)
      obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
    · rcases inf with ⟨e, nb⟩ | ⟨b, mb, fb, ⟨e, emp⟩ | ⟨Y, f, e, ne, hf, pY⟩⟩
      · exact ⟨.map [], .atom "false", Or.inr e, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w, fun _ => rfl⟩
      · exact ⟨.map [], .atom "false", Or.inl ⟨e, rfl, rfl⟩, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w,
          fun h => absurd mb (h b)⟩
      · have tpY : Tp Y := dput_tp sp up mapC pY
        rw [e] at mem
        have tY : TDA Nd L N (Bz + n + 1 + 1) Y := hTp tpY mem
        refine ⟨Y, f, Or.inr e, tY, dput_shapeGP pY, fun fe w hw => ?_, fun h => absurd mb (h b)⟩
        obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
        rcases hf with rfl | h
        · rcases fe with e | e <;> simp at e
        · exact h w' hp
  refine ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11, res, fun jb mj => hres jb mj, Nd, L, N, Bz + n + 1, by omega,
    mt, fun a ma => hx a (List.mem_append_right _ ma), pkL, lev,
    fun jb mj => ⟨tda_mono (by omega) (info jb mj).1, job jb mj⟩, ?_, ?_⟩
  · -- A job holding maps does not give `:badmap`, nor does a job of a map type holding it.
    intro jb₁ mj₁ jb₂ mj₂ s12 ⟨b₁, mb₁⟩ ok₁
    obtain ⟨t₁, -, inf₁⟩ := info jb₁ mj₁
    obtain ⟨t₂, -, inf₂⟩ := info jb₂ mj₂
    obtain ⟨w₀, hw₀, fb₁⟩ : ∃ w, denMF Ty (TDen Nd Ty) b₁ w = Bool.true ∧ MField (TDA Nd L N (n + 1)) b₁ := by
      rcases inf₁ with ⟨-, nb⟩ | ⟨b, mb, fb, ⟨e, -⟩ | ⟨Y, f, -, ⟨w, hw⟩, -⟩⟩
      · exact absurd mb₁ (nb b₁)
      · exact absurd e ok₁
      · obtain rfl := mfieldOf_uniqGK mb mb₁; exact ⟨w, hw, fb⟩
    have sb := tsub t₁ t₂ s12
    have sh₂ : jb₂.1 = .atom "term" ∨ ∃ B, jb₂.1 = .map B := by
      rcases (hj jb₂ mj₂).2.1 with e | h
      · exact Or.inr ⟨[], e⟩
      · rcases (arrows_static_tda cn mt (n + 1) h (hj jb₂ mj₂).1 (hx _ (mem_jobs₁PA mj₂ _ extra))).2 with
          e | ⟨A, e, -⟩
        · exact Or.inl e
        · exact Or.inr ⟨A, e⟩
    obtain ⟨b₂, mb₂⟩ := mfield_existsPA sp sp' up tr mb₁ (fT' fb₁) sb sh₂ hw₀
    refine ⟨⟨b₂, mb₂⟩, fun bad => ?_⟩
    rcases inf₂ with ⟨-, nb⟩ | ⟨b, mb, fb, ⟨-, emp⟩ | ⟨Y, f, e, -⟩⟩
    · exact nb b₂ mb₂
    · obtain rfl := mfieldOf_uniqGK mb mb₂
      have := mfield_subPA sp sp' up tr mb₁ mb (fT' fb₁) (fT' fb) sb w₀ hw₀
      rw [emp w₀] at this; cases this
    · rw [e] at bad; cases bad
  · -- The results of included jobs are included.
    intro jb₁ mj₁ jb₂ mj₂ s12 sv Y₁ f₁ e₁ w hw
    obtain ⟨t₁, tv₁, inf₁⟩ := info jb₁ mj₁
    obtain ⟨t₂, tv₂, inf₂⟩ := info jb₂ mj₂
    have mem₁ := hx _ (mem_jobs₃PA mj₁ (fun jb => r2GP (res jb)) extra)
    have mem₂ := hx _ (mem_jobs₃PA mj₂ (fun jb => r2GP (res jb)) extra)
    rcases inf₁ with ⟨e, -⟩ | ⟨b₁, mb₁, fb₁, ⟨e, -⟩ | ⟨Z₁, g₁, e, ne₁, -, p₁⟩⟩
    · rw [e₁] at e
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      obtain ⟨rfl, -⟩ := e
      exact absurd hw (nNone w)
    · rw [e₁] at e; cases e
    rw [e₁] at e
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, true_and] at e
    obtain ⟨rfl, rfl, -⟩ := e
    have tp₁ : Tp (.map Y₁) := dput_tp sp up mapC p₁
    rw [e₁] at mem₁
    have tY₁ : TDA Nd L N (Bz + n + 1 + 1) (.map Y₁) := hTp tp₁ mem₁
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr p₁ w ((br tp₁ tY₁ w).mp hw)
    have sb := tsub t₁ t₂ s12
    have sv' : SubAllPA jb₁.2 jb₂.2 := sv.resolve_left fun nb => nb b₁ mb₁
    obtain ⟨w₀, hw₀⟩ := ne₁
    rcases inf₂ with ⟨e, nb⟩ | ⟨b₂, mb₂, fb₂, ⟨e, emp⟩ | ⟨Z₂, g₂, e, -, -, p₂⟩⟩
    · -- The second job has no map field, so the first holds no map.
      exfalso
      have sh₂ : jb₂.1 = .atom "term" ∨ ∃ B, jb₂.1 = .map B := by
        rcases (hj jb₂ mj₂).2.1 with e | h
        · exact Or.inr ⟨[], e⟩
        · rcases (arrows_static_tda cn mt (n + 1) h (hj jb₂ mj₂).1 (hx _ (mem_jobs₁PA mj₂ _ extra))).2 with
            e | ⟨A, e, -⟩
          · exact Or.inl e
          · exact Or.inr ⟨A, e⟩
      obtain ⟨b₂, mb₂⟩ := mfield_existsPA sp sp' up tr mb₁ (fT' fb₁) sb sh₂ hw₀
      exact nb b₂ mb₂
    · -- The second job's map field holds no map, so neither does the first's.
      exfalso
      have := mfield_subPA sp sp' up tr mb₁ mb₂ (fT' fb₁) (fT' fb₂) sb w₀ hw₀
      rw [emp w₀] at this; cases this
    obtain ⟨Y₂, rfl, -⟩ := dput_shapeGP p₂
    have tp₂ : Tp (.map Y₂) := dput_tp sp up mapC p₂
    rw [e] at mem₂
    have tY₂ : TDA Nd L N (Bz + n + 1 + 1) (.map Y₂) := hTp tp₂ mem₂
    exact ⟨Y₂, g₂, e, (br tp₂ tY₂ w).mpr (dput_mem sp' p₂ hn hw' (hPm _ _ _ _ _ _
      (fun u hu => mfield_subPA sp sp' up tr mb₁ mb₂ (fT' fb₁) (fT' fb₂) sb u hu) (tsubV tv₁ tv₂ sv') hp))⟩

end Elixir.STTDescrProofsTest.Nest
