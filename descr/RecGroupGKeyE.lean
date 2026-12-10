module

public import Erlang.program
public import RecGroupGKeyD

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The setup of the gradual put laws at two splits of keys: putting a static value at two splits (each updating
with a predicate, `GDnf`) into both parts of a gradual map type runs `map_update_static/5` with results fixed at every
call depth from a bound on, which a second deep invariant covers (`GPutSemGP` for each split), and when the first
predicate implies the second, the puts at the first split hold values of the puts at the second
(`g_gput_setup2GK`). -/

theorem mfieldOf_uniqGK {Z b b' : Term} (h : MFieldOfKG Z b) (h' : MFieldOfKG Z b') : b = b' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨B, rfl, hb⟩ <;> rcases h' with ⟨e, rfl⟩ | ⟨B', e, hb'⟩
  · rfl
  · cases e
  · cases e
  · cases e; rw [hb] at hb'; exact Option.some.inj hb'


/-- Updates of the same map type at two splits give `:badmap` alike: exactly when its map field holds no map. -/
theorem upd_bad_iffGK {Nd : List Term} {Ty E : Term → Prop} {Z v r₁ r₂ : Term}
    {P₁ P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (i₁ : (r₁ = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
      ∃ b, MFieldOfKG Z b ∧ MField E b ∧ UpdGK Nd Ty b P₁ v r₁)
    (i₂ : (r₂ = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
      ∃ b, MFieldOfKG Z b ∧ MField E b ∧ UpdGK Nd Ty b P₂ v r₂) :
    r₁ = .atom "badmap" ↔ r₂ = .atom "badmap" := by
  have c : ∀ {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop} {r : Term},
      ((r = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
        ∃ b, MFieldOfKG Z b ∧ MField E b ∧ UpdGK Nd Ty b P v r) →
      (r = .atom "badmap" ↔ ∃ b, MFieldOfKG Z b ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) := by
    intro P r i
    rcases i with ⟨rfl, nb⟩ | ⟨b, mb, -, ⟨rfl, emp⟩ | ⟨Y, f, rfl, ⟨w, hw⟩, -⟩⟩
    · exact iff_of_false (by simp) fun ⟨b, mb, _⟩ => nb b mb
    · exact iff_of_true rfl ⟨b, mb, emp⟩
    · refine iff_of_false (by simp) fun ⟨b', mb', emp⟩ => ?_
      obtain rfl := mfieldOf_uniqGK mb mb'
      rw [emp w] at hw; cases hw
  rw [c i₁, c i₂]

/-- The updates at two splits, and their inclusion when the first predicate implies the second. -/
structure GPut2GK (Nd L : List Term) (N J : Nat) (X : List (Term × Term)) (Dy value : Term)
    (rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂ : Term) : Prop where
  one : GPutSemGP Nd L N J X Dy value rS₁ Sd₁ fs₁ rd₁
  two : GPutSemGP Nd L N J X Dy value rS₂ Sd₂ fs₂ rd₂
  inS : ∀ w, GDen Nd L N (J + 1) Sd₁ w → GDen Nd L N (J + 1) Sd₂ w
  inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] → rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
    ∀ w, GDen Nd L N (J + 1) (.map Yd₁) w → GDen Nd L N (J + 1) (.map Yd₂) w
  badS : rS₁ = .atom "badmap" ↔ rS₂ = .atom "badmap"
  badD : rd₁ = .atom "badmap" ↔ rd₂ = .atom "badmap"

/-- Putting a static value at two splits of keys into a gradual map type of a group: both parts update at both
splits, the same way at every call depth from a bound on, and a second deep invariant covers the updates. -/
theorem g_gput_setup2GK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {X : List (Term × Term)} {Dy value : Term} (cS : Canonical (.map (rmDyn X))) (cDy : Canonical Dy)
    (cv : Canonical value)
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hDy : «arrows_static?/2» Dy (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hI : rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true"))
    {s₁ neg₁ : Term} {r₁ : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₁ : GDnf s₁ neg₁ r₁ P₁) (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {s₂ neg₂ : Term} {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf s₂ neg₂ r₂ P₂) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) (extra : List Term) :
    ∃ (B₀ : Nat) (rS₁ rd₁ rS₂ rd₂ : Term),
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₁
        (forceOp value) (.atom "false") (boolAtom st) = .ok rS₁) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₁
        (forceOp value) (.atom "false") (boolAtom st) = .ok rd₁) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₂
        (forceOp value) (.atom "false") (boolAtom st) = .ok rS₂) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₂
        (forceOp value) (.atom "false") (boolAtom st) = .ok rd₂) ∧
      ∃ (Nd L : List Term) (N J : Nat) (Sd₁ fs₁ Sd₂ fs₂ : Term), n + 1 ≤ J ∧ node ∈ Nd ∧
        (∀ a ∈ extra, HashD N (· ∈ L) a) ∧ GPut2GK Nd L N J X Dy value rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂ := by
  -- A first deep invariant fixing the updates.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_put_setup cn rn [.map (rmDyn X), Dy, value]
  -- The static part, possibly empty.
  have tSany : ∀ {Nd L : List Term} {N : Nat}, node ∈ Nd → HashD N (· ∈ L) (.map (rmDyn X)) →
      TDA Nd L N (n + 1 + 1) (.map (rmDyn X)) ∧ (Term.map (rmDyn X) = .atom "term" ∨
        ∃ A, Term.map (rmDyn X) = .map A ∧ mapLookup A (.atom "dynamic") = none) := fun mt hh => by
    rcases hS with e | hS
    · rw [e]; exact ⟨tda_map descrC_nil hashD_none, Or.inr ⟨[], rfl, rfl⟩⟩
    · exact arrows_static_tda cn mt (n + 1) hS cS hh
  have tS₀ := tSany mt₀ (hx₀ _ (by simp))
  have tD₀ := arrows_static_tda cn mt₀ (n + 1) hDy cDy (hx₀ _ (by simp))
  obtain ⟨tV₀, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨MS₁, hMS₁⟩ := dput_boundGP (.map (rmDyn X)) r₁
  obtain ⟨MD₁, hMD₁⟩ := dput_boundGP Dy r₁
  obtain ⟨MS₂, hMS₂⟩ := dput_boundGP (.map (rmDyn X)) r₂
  obtain ⟨MD₂, hMD₂⟩ := dput_boundGP Dy r₂
  have bS₁ : ∀ b, MFieldOfKG (.map (rmDyn X)) b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₁ ≤
      MS₁ + MD₁ + MS₂ + MD₂ := fun b hb => by have := hMS₁ b hb; omega
  have bD₁ : ∀ b, MFieldOfKG Dy b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₁ ≤
      MS₁ + MD₁ + MS₂ + MD₂ := fun b hb => by have := hMD₁ b hb; omega
  have bS₂ : ∀ b, MFieldOfKG (.map (rmDyn X)) b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₂ ≤
      MS₁ + MD₁ + MS₂ + MD₂ := fun b hb => by have := hMS₂ b hb; omega
  have bD₂ : ∀ b, MFieldOfKG Dy b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₂ ≤
      MS₁ + MD₁ + MS₂ + MD₂ := fun b hb => by have := hMD₂ b hb; omega
  obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, fT₀, fN₀, inF₀, sub₀, ops₀, lift₀,
    obT₀⟩ := lev₀ (n + 1 + 1) (MS₁ + MD₁ + MS₂ + MD₂)
  obtain ⟨rS₁, runS₁₀, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tS₀.1
    tS₀.2 tV₀ sV g₁ na₁ bS₁
  obtain ⟨rd₁, runD₁₀, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tD₀.1
    tD₀.2 tV₀ sV g₁ na₁ bD₁
  obtain ⟨rS₂, runS₂₀, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tS₀.1
    tS₀.2 tV₀ sV g₂ na₂ bS₂
  obtain ⟨rd₂, runD₂₀, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tD₀.1
    tD₀.2 tV₀ sV g₂ na₂ bD₂
  -- A second deep invariant covering the updates.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setupXGP cn rn
    ([.map (rmDyn X), Dy, value, r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] ++ extra)
  have tS := (tSany mt (hx _ (by simp))).1
  have tD := (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  have incl : GSub Nd L N (n + 1 + 1) (.map (rmDyn X)) Dy := by
    rcases hI with e | ⟨BI, hI⟩
    · intro w hw
      rw [e] at hw
      exact absurd hw (gdw_none pl.pk.gc w)
    obtain ⟨c, tc, run⟩ := pl.pk.gc.diff tS tD
    have h := hI (BI + K₁) (by omega)
    rw [run (BI + K₁) (by omega)] at h
    simp only [Except.bind] at h
    rw [g_empty1 pl.pk tc (show K₁ ≤ BI + K₁ by omega)] at h
    have none : ∀ w, ¬GDen Nd L N (n + 1 + 1) c w := bp_true.mp (boolAtom_inj (by simpa using h))
    have sem := pl.pk.ex.1.diff tS tD (show K₁ ≤ BI + K₁ by omega) (run (BI + K₁) (by omega))
    exact fun w hw => Classical.byContradiction fun hn => none w ((sem w).mpr ⟨hw, hn⟩)
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT, Bz, top⟩ :=
    lev (n + 1 + 1) (MS₁ + MD₁ + MS₂ + MD₂)
  have sS := (tSany mt (hx _ (by simp))).2
  have sD := (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).2
  obtain ⟨rS₁', runS₁, infoS₁⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS sS tV sV g₁
    na₁ bS₁
  obtain ⟨rd₁', runD₁, infoD₁⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD sD tV sV g₁
    na₁ bD₁
  obtain ⟨rS₂', runS₂, infoS₂⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS sS tV sV g₂
    na₂ bS₂
  obtain ⟨rd₂', runD₂, infoD₂⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD sD tV sV g₂
    na₂ bD₂
  have big : K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 ≤
      K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11) := by omega
  have big' : K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11 ≤
      K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11) := by omega
  have eS₁ : rS₁ = rS₁' := Except.ok.inj ((runS₁₀ _ big Bool.true).symm.trans (runS₁ _ big' Bool.true))
  have eD₁ : rd₁ = rd₁' := Except.ok.inj ((runD₁₀ _ big Bool.true).symm.trans (runD₁ _ big' Bool.true))
  have eS₂ : rS₂ = rS₂' := Except.ok.inj ((runS₂₀ _ big Bool.true).symm.trans (runS₂ _ big' Bool.true))
  have eD₂ : rd₂ = rd₂' := Except.ok.inj ((runD₂₀ _ big Bool.true).symm.trans (runD₂ _ big' Bool.true))
  subst eS₁ eD₁ eS₂ eD₂
  -- The depth of the group covering the updates.
  obtain ⟨hTp, Fj, T, KT, spT, subTp, subA, trTp, trA⟩ := top (Bz + n + 1 + 1) (by omega)
  obtain ⟨KJ', plJ'⟩ := pkL (Bz + n + 1 + 1)
  have br : ∀ {x}, Tp x → TDA Nd L N (Bz + n + 1 + 1) x → ∀ w, GDen Nd L N (Bz + n + 1 + 1) x w ↔ TDen Nd Tp x w :=
    fun tp ta w => (trA ta w).trans (trTp tp w).symm
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fT' : ∀ {b}, MField (TDA Nd L N (n + 1)) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N (n + 1))) (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty)
      (fun _ h => subB h) h) fb
  have tNone : TDA Nd L N (Bz + n + 1 + 1) (.map []) := tda_map descrC_nil hashD_none
  have nNone : ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map []) w := fun w => gdw_none plJ'.gc w
  have shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none := sD
  -- The maps of the static part are maps of the dynamic part.
  have maps : ∀ bS bD, MFieldOfKG (.map (rmDyn X)) bS → MFieldOfKG Dy bD → MField (TDA Nd L N (n + 1)) bS →
      MField (TDA Nd L N (n + 1)) bD →
      ∀ u, denMF Ty (TDen Nd Ty) bS u = Bool.true → denMF Ty (TDen Nd Ty) bD u = Bool.true := by
    intro bS bD mbS mbD fbS fbD u hu
    rcases mbD with ⟨rfl, rfl⟩ | ⟨B, rfl, hbD⟩
    · exact denMF_top _ u
    · rcases mbS with ⟨e, -⟩ | ⟨S', e, hbS⟩
      · cases e
      · cases e
        have subM : TSub Nd Tp (.map (rmDyn X)) (.map B) := fun w hw =>
          (tr (sub (inF tD)) w).mp ((lift tD w).mp (incl w ((lift tS w).mpr
            ((tr (sub (inF tS)) w).mpr hw))))
        exact mfield_sub_of sp sp' up tr hbS hbD (fT' fbS) (fT' fbD) subM u hu
  have memL : ∀ {a : Term}, a ∈ [r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] →
      a ∈ ([.map (rmDyn X), Dy, value, r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] ++ extra) := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp
  -- The static update at a split.
  have statU : ∀ {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop} (rS : Term),
      ((rS = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) ∨
        ∃ b, MFieldOfKG (.map (rmDyn X)) b ∧ MField (TDA Nd L N (n + 1)) b ∧ UpdGK Nd Ty b P value rS) →
      r2GP rS ∈ ([.map (rmDyn X), Dy, value, r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] ++ extra) →
      ∃ Sd fs, StatGP rS Sd fs ∧ TDA Nd L N (Bz + n + 1 + 1) Sd ∧
        (∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none) ∧
        ((fs = .atom "false" ∨ fs = .atom "nil") → ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) Sd w) ∧
        ((Sd = .map [] ∧ ∀ b, MFieldOfKG (.map (rmDyn X)) b → ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
          ∃ b, MFieldOfKG (.map (rmDyn X)) b ∧ MField (TDA Nd L N (n + 1)) b ∧
          Tp Sd ∧ DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P value) Sd ∧ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) ∧
        ((∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) → fs = .atom "false") := by
    intro P rS infoS mem
    rcases infoS with ⟨rfl, nb⟩ | ⟨b, mb, fb, ⟨rfl, emp⟩ | ⟨Y, f, rfl, ne, hf, pY⟩⟩
    · exact ⟨.map [], .atom "false", Or.inr rfl, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w,
        Or.inl ⟨rfl, fun b h => absurd h (nb b)⟩, fun _ => rfl⟩
    · exact ⟨.map [], .atom "false", Or.inl ⟨rfl, rfl, rfl⟩, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w,
        Or.inl ⟨rfl, fun b' h => by rw [← mfieldOf_uniqGK mb h]; exact emp⟩, fun _ => rfl⟩
    · have tpY : Tp Y := dput_tp sp up mapC pY
      have tY : TDA Nd L N (Bz + n + 1 + 1) Y := hTp tpY (hx _ mem)
      refine ⟨Y, f, Or.inr rfl, tY, dput_shapeGP pY, fun fe w hw => ?_, Or.inr ⟨b, mb, fb, tpY, pY, ne⟩,
        fun h => absurd mb (h b)⟩
      obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
  -- The dynamic update at a split.
  have dynU : ∀ {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop},
      (∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
        P den M₁ v w → P den M₂ v w) → ∀ (rd Sd : Term),
      ((rd = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Dy b) ∨
        ∃ b, MFieldOfKG Dy b ∧ MField (TDA Nd L N (n + 1)) b ∧ UpdGK Nd Ty b P value rd) →
      r2GP rd ∈ ([.map (rmDyn X), Dy, value, r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] ++ extra) →
      ((Sd = .map [] ∧ ∀ b, MFieldOfKG (.map (rmDyn X)) b → ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
          ∃ b, MFieldOfKG (.map (rmDyn X)) b ∧ MField (TDA Nd L N (n + 1)) b ∧
          Tp Sd ∧ DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P value) Sd ∧ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) →
      TDA Nd L N (Bz + n + 1 + 1) Sd →
      (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
        TDA Nd L N (Bz + n + 1 + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
        ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map Yd) w) ∧
        ∀ w, GDen Nd L N (Bz + n + 1 + 1) Sd w → GDen Nd L N (Bz + n + 1 + 1) (.map Yd) w) ∧
      ∀ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] → (Yd = [] ∧ ∀ b, ¬MFieldOfKG Dy b) ∨ ∃ b, MFieldOfKG Dy b ∧
        TDA Nd L N (Bz + n + 1 + 1) (.map Yd) ∧ Tp (.map Yd) ∧ DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P value) (.map Yd) := by
    intro P hPm rd Sd infoD mem puS tSd
    rcases infoD with ⟨rfl, nb⟩ | ⟨bD, mbD, fbD, ⟨rfl, -⟩ | ⟨Y, f, rfl, ne, hf, pY⟩⟩
    · refine ⟨Or.inr (Or.inl nb), fun Yd fd e => ?_⟩
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      exact Or.inl ⟨e.1.symm, nb⟩
    · exact ⟨Or.inl rfl, fun Yd fd e => by cases e⟩
    obtain ⟨Yd, rfl, sYd⟩ := dput_shapeGP pY
    have tpY : Tp (.map Yd) := dput_tp sp up mapC pY
    have tY : TDA Nd L N (Bz + n + 1 + 1) (.map Yd) := hTp tpY (hx _ mem)
    refine ⟨Or.inr (Or.inr ⟨Yd, f, rfl, tY, sYd, fun fe w hw => ?_, fun w hw => ?_⟩), fun Yd' fd' e => ?_⟩
    · obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
    · rcases puS with ⟨rfl, -⟩ | ⟨bS, mbS, fbS, tpS, pS, -⟩
      · exact absurd hw (nNone w)
      obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pS w ((br tpS tSd w).mp hw)
      exact (br tpY tY w).mpr (dput_mem sp' pY hn hw' (hPm _ _ _ _ _ (maps bS bD mbS mbD fbS fbD) hp))
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      obtain ⟨rfl, -⟩ := e
      exact Or.inr ⟨bD, mbD, tY, tpY, pY⟩
  obtain ⟨Sd₁, fs₁, eSt₁, tSd₁, sSd₁, eSd₁, puS₁, nS₁⟩ := statU rS₁ infoS₁ (memL (by simp))
  obtain ⟨Sd₂, fs₂, eSt₂, tSd₂, sSd₂, eSd₂, puS₂, nS₂⟩ := statU rS₂ infoS₂ (memL (by simp))
  obtain ⟨dd₁, pd₁⟩ := dynU hPm₁ rd₁ Sd₁ infoD₁ (memL (by simp)) puS₁ tSd₁
  obtain ⟨dd₂, pd₂⟩ := dynU hPm₂ rd₂ Sd₂ infoD₂ (memL (by simp)) puS₂ tSd₂
  -- Puts at the first split are puts at the second.
  have trans : ∀ {Y₁ Y₂ : Term} {b : Term}, Tp Y₁ → TDA Nd L N (Bz + n + 1 + 1) Y₁ → Tp Y₂ →
      TDA Nd L N (Bz + n + 1 + 1) Y₂ → DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P₁ value) Y₁ →
      DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P₂ value) Y₂ →
      ∀ w, GDen Nd L N (Bz + n + 1 + 1) Y₁ w → GDen Nd L N (Bz + n + 1 + 1) Y₂ w := by
    intro Y₁ Y₂ b tp₁ t₁ tp₂ t₂ p₁ p₂ w hw
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr p₁ w ((br tp₁ t₁ w).mp hw)
    exact (br tp₂ t₂ w).mpr (dput_mem sp' p₂ hn hw' (hmono _ _ _ _ hp))
  have inS : ∀ w, GDen Nd L N (Bz + n + 1 + 1) Sd₁ w → GDen Nd L N (Bz + n + 1 + 1) Sd₂ w := by
    intro w hw
    rcases puS₁ with ⟨rfl, -⟩ | ⟨b, mb, fb, tp₁, p₁, w₀, hw₀⟩
    · exact absurd hw (nNone w)
    rcases puS₂ with ⟨rfl, emp⟩ | ⟨b', mb', fb', tp₂, p₂, -⟩
    · have := emp b mb w₀; rw [hw₀] at this; cases this
    obtain rfl := mfieldOf_uniqGK mb mb'
    exact trans tp₁ tSd₁ tp₂ tSd₂ p₁ p₂ w hw
  have inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] →
      rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
      ∀ w, GDen Nd L N (Bz + n + 1 + 1) (.map Yd₁) w → GDen Nd L N (Bz + n + 1 + 1) (.map Yd₂) w := by
    intro Yd₁ fd₁ Yd₂ fd₂ e₁ e₂ w hw
    rcases pd₁ Yd₁ fd₁ e₁ with ⟨rfl, -⟩ | ⟨b, mb, t₁, tp₁, p₁⟩
    · exact absurd hw (nNone w)
    rcases pd₂ Yd₂ fd₂ e₂ with ⟨-, nb⟩ | ⟨b', mb', t₂, tp₂, p₂⟩
    · exact absurd mb (nb b)
    obtain rfl := mfieldOf_uniqGK mb mb'
    exact trans tp₁ t₁ tp₂ t₂ p₁ p₂ w hw
  refine ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11, rS₁, rd₁, rS₂, rd₂, runS₁₀, runD₁₀, runS₂₀, runD₂₀,
    Nd, L, N, Bz + n + 1, Sd₁, fs₁, Sd₂, fs₂, by omega, mt, fun a ma => hx a (List.mem_append_right _ ma),
    ⟨⟨pkL, lev, tda_mono (by omega) tS, tda_mono (by omega) tD, shD, tda_mono (by omega) tV, eSt₁, tSd₁, sSd₁, eSd₁,
      nS₁, dd₁⟩, ⟨pkL, lev, tda_mono (by omega) tS, tda_mono (by omega) tD, shD, tda_mono (by omega) tV, eSt₂, tSd₂,
      sSd₂, eSd₂, nS₂, dd₂⟩, inS, inD, upd_bad_iffGK infoS₁ infoS₂, upd_bad_iffGK infoD₁ infoD₂⟩⟩

end Elixir.STTDescrProofsTest.Nest
