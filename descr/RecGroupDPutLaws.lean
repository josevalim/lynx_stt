module

public import Erlang.program
public import RecGroupDPutE
public import RecGroupMapPut

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws of `map_put/3` at any static key type, for any recursive node: putting values of a subtype at keys of
a subtype into maps of a subtype gives a subtype (`g_dput_domain_subtype`), and putting at an atom of the key type
gives a subtype of putting at the key type (`g_dput_within`). The key types split into the keys their values select
(`g_key_splitD`), and the puts are those of `g_dputS`, which are monotone (`put_mono`). -/

/-- The levels of the puts into a map type, for a split with `r` atoms, are bounded by the size of its map field. -/
theorem dput_bound (X : List (Term × Term)) (r : Nat) :
    ∃ M, ∀ b, mapLookup X (.atom "map") = some b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b h => by cases h⟩
  | some b => exact ⟨_, fun b' h => by obtain rfl := Option.some.inj h; exact Nat.le_refl _⟩

/-- Putting values of a subtype at keys of a subtype into maps of a subtype gives a subtype, for static types with
arrows of a group. -/
theorem g_dput_domain_subtype {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right sk lk small large : Term} (cl : Canonical left) (cr : Canonical right)
    (csk : Canonical sk) (clk : Canonical lk) (cs : Canonical small) (cg : Canonical large)
    (hl : «arrows_static?/2» left (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hsk : «arrows_static?/2» sk (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hlk : «arrows_static?/2» lk (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hs : «arrows_static?/2» small (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hg : «arrows_static?/2» large (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) sk lk = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) small large = .ok (.atom "true") →
      ∃ resL resR, Elixir.Module.Types.Descr.«map_put/3» (D m) left sk small = .ok resL ∧
        Elixir.Module.Types.Descr.«map_put/3» (D m) right lk large = .ok resR ∧
        (resL = .atom "badmap" ∨ resR = .atom "badmap" ∨ ∃ YL YR, resL = .tuple #[.atom "ok", YL] ∧
          resR = .tuple #[.atom "ok", YR] ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) YL YR = .ok (.atom "true")) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [left, right, sk, lk, small, large]
  obtain ⟨tL, stL⟩ := arrows_static_tda cn mt (n + 1) hl cl (hx _ (by simp))
  obtain ⟨tR, stR⟩ := arrows_static_tda cn mt (n + 1) hr cr (hx _ (by simp))
  obtain ⟨tSK, stSK⟩ := arrows_static_tda cn mt n hsk csk (hx _ (by simp))
  obtain ⟨tLK, stLK⟩ := arrows_static_tda cn mt n hlk clk (hx _ (by simp))
  obtain ⟨tS, svS⟩ := arrows_static_tda cn mt n hs cs (hx _ (by simp))
  obtain ⟨tG, svG⟩ := arrows_static_tda cn mt n hg cg (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs₁, neg₁, ds₁, rk₁, ok₁, nr₁, na₁, sk₁⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tSK) stSK
    (fun Y e => by subst e; exact static_atom_set hsk)
  obtain ⟨rs₂, neg₂, ds₂, rk₂, ok₂, nr₂, na₂, sk₂⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tLK) stLK
    (fun Y e => by subst e; exact static_atom_set hlk)
  obtain ⟨ML, hML⟩ := dput_bound (gMapsOf left) rs₁.length
  obtain ⟨MR, hMR⟩ := dput_bound (gMapsOf right) rs₂.length
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (ML + MR)
  have tyS : Ty small := sub (inF (tda_mono (Nat.le_succ _) tS))
  have tyG : Ty large := sub (inF (tda_mono (Nat.le_succ _) tG))
  have tySK : Ty sk := sub (inF (tda_mono (Nat.le_succ _) tSK))
  have tyLK : Ty lk := sub (inF (tda_mono (Nat.le_succ _) tLK))
  -- The puts run on both maps.
  have runs : ∀ {mp key v : Term} {Mx : Nat} {rs : List Term} {neg : Term} {ds : List Term},
      TDA Nd L N (n + 1 + 1) mp →
      (mp = .atom "term" ∨ ∃ X, mp = .map X ∧ mapLookup X (.atom "dynamic") = none) → TDA Nd L N (n + 1) v →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) →
      (∀ m, K₀ ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) key =
        .ok (splitT rs neg ds)) → SplitOk rs neg ds → (∀ N', neg = .map N' → rs = []) →
      (∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) →
      (∀ b, mapLookup (gMapsOf mp) (.atom "map") = some b →
        dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rs.length ≤ Mx) → Mx ≤ ML + MR →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1 ≤ m →
      ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) mp key v = .ok res ∧
        (res = .atom "badmap" ∨ ∃ X Y b, mp = .map X ∧ res = .tuple #[.atom "ok", Y] ∧
          mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N (n + 1)) b ∧
          DPut Ty (TDen Nd Ty) (PutSem (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rs neg ds v) Y) := by
    intro mp key v Mx rs neg ds tm st tv sv rk ok nr na hM le m hm
    rcases st with rfl | ⟨X, rfl, sD⟩
    · exact ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨res, run, ⟨rfl, -⟩ | ⟨Y, b, rfl, -, hb, fb, pY⟩⟩ := g_dputS pl sp sp' up tr mapC mono inF sub
      (M := ML + MR) (fun S i hi => ops S i hi) lift obT fT fN tm sD tv sv ok nr na
      (fun b hb => by have := hM b (by simpa [gMapsOf] using hb); omega) (B := m' + 1) (by omega)
      (fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact rk k (by omega))
    · exact ⟨_, run _ (Nat.le_refl _), Or.inl rfl⟩
    · exact ⟨_, run _ (Nat.le_refl _), Or.inr ⟨X, Y, b, rfl, rfl, hb, fb, pY⟩⟩
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm hLR hKK hSG => ?_⟩
  obtain ⟨resL, runL, rfl | ⟨XL, YL, bL, rfl, rfl, hbL, fbL, pL⟩⟩ :=
    runs tL stL tS svS rk₁ ok₁ nr₁ na₁ hML (by omega) m hm
  · obtain ⟨resR, runR, -⟩ := runs tR stR tG svG rk₂ ok₂ nr₂ na₂ hMR (by omega) m hm
    exact ⟨_, _, runL, runR, Or.inl rfl⟩
  obtain ⟨resR, runR, rfl | ⟨XR, YR, bR, rfl, rfl, hbR, fbR, pR⟩⟩ :=
    runs tR stR tG svG rk₂ ok₂ nr₂ na₂ hMR (by omega) m hm
  · exact ⟨_, _, runL, runR, Or.inr (Or.inl rfl)⟩
  refine ⟨_, _, runL, runR, Or.inr (Or.inr ⟨YL, YR, rfl, rfl, ?_⟩)⟩
  have tyL : Ty (.map XL) := sub (inF tL)
  have tyR : Ty (.map XR) := sub (inF tR)
  rw [sub2_eq, g_sub3T sp' (up tyL) (up tyR) (by omega)] at hLR
  have subM := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hLR))
  rw [sub2_eq, g_sub3T sp tyS tyG (by omega)] at hSG
  have subV := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hSG))
  rw [sub2_eq, g_sub3T sp tySK tyLK (by omega)] at hKK
  have subK := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hKK))
  have keys : ∀ κ, SplitKey rs₁ neg₁ ds₁ κ → SplitKey rs₂ neg₂ ds₂ κ := fun κ h =>
    (sk₂ κ).mpr (gkeyD_mono (fun w hw => (lift (tda_mono (Nat.le_succ _) tLK) w).mpr
      (subK w ((lift (tda_mono (Nat.le_succ _) tSK) w).mp hw))) ((sk₁ κ).mp h))
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fbLT : MField Ty bL := OField.mono (ok := MLit (TDA Nd L N (n + 1)))
    (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty) (fun _ h => subB h) h) fbL
  have fbRT : MField Ty bR := OField.mono (ok := MLit (TDA Nd L N (n + 1)))
    (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty) (fun _ h => subB h) h) fbR
  have incl : TSub Nd Tp YL YR := fun w hw => by
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pL w hw
    exact dput_mem sp' pR hn hw' (put_mono (fun u hu => mfield_sub_of sp sp' up tr hbL hbR fbLT fbRT subM u hu)
      subV ok₁ ok₂ nr₂ keys hp)
  rw [sub2_eq, g_sub3T sp' (dput_tp sp up mapC pL) (dput_tp sp up mapC pR) (by omega), bp_true.mpr incl]
  rfl

/-- Putting at an atom of a key type gives a subtype of putting at the key type, for static types with arrows of a
group. -/
theorem g_dput_within {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (s : String) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) (atomT s) key = .ok (.atom "true") →
      ∃ res₁ res₂, Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom s) value = .ok res₁ ∧
        Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res₂ ∧
        (res₁ = .atom "badmap" ∨ res₂ = .atom "badmap" ∨ ∃ Y₁ Y₂, res₁ = .tuple #[.atom "ok", Y₁] ∧
          res₂ = .tuple #[.atom "ok", Y₂] ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) Y₁ Y₂ = .ok (.atom "true")) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨M₁, hM₁⟩ := put_bound (gMapsOf map)
  obtain ⟨M₂, hM₂⟩ := dput_bound (gMapsOf map) rs.length
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  have tyK : Ty key := sub (inF (tda_mono (Nat.le_succ _) tK))
  -- The atom type, a type of the group holding the atom.
  have hA : HashD N (· ∈ L) (atomT s) := by
    unfold atomT
    refine .map _ (fun e me => ?_) (fun e me => ?_) (fun e me i hi => ?_)
    · simp at me; subst me; exact .atom _
    · simp at me; subst me
      refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
      simp at mx
      rcases mx with rfl | rfl
      · exact .atom _
      · exact .map _ (fun e me => by simp at me; subst me; exact .atom _)
          (fun e me => by simp at me; subst me; exact .nil) (fun e me i hi => by simp at me; subst me; cases hi)
    · simp at me; subst me; cases hi
  have tA : TDA Nd L N (n + 1 + 1) (atomT s) :=
    single_tdaT (j := n + 1) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, _, rfl, by simp [Lynx.Sets.elements?]⟩, .atom s,
      by simp [amemV, mapLookup]⟩)) (by unfold atomT at hA; cases hA with | map _ h₁ h₂ _ => exact h₂ (.atom "atom", .tuple #[.atom "union", .map [(.atom s, .nil)]]) (by simp))
  have tyA : Ty (atomT s) := sub (inF tA)
  have inA : TDen Nd Ty (atomT s) ⟨.atm (.atom s), wf_atm _⟩ :=
    (lift tA _).mp ((gden_atmKG pl.pk (.atom s)).mpr (by simp [amemV, mapLookup]))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm hsub => ?_⟩
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨.atom "badmap", .atom "badmap", by simp [Elixir.Module.Types.Descr.«map_put_key/3»],
      by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨res₁, run₁, ⟨rfl, -⟩ | ⟨Y₁, b, rfl, -, hb, fb, p₁⟩⟩ := exU_at (g_put_map pl sp sp' up tr mapC mono inF sub
    (M := M₁ + M₂) (fun S i hi => ops S i hi) lift obT tM sD s tyV svV
    (fun b hb => by have := hM₁ b (by simpa [gMapsOf] using hb); omega)) (m := m' + 1) (by omega)
  · obtain ⟨res₂, run₂, -⟩ := g_dputS pl sp sp' up tr mapC mono inF sub
      (M := M₁ + M₂) (fun S i hi => ops S i hi) lift obT fT fN tM sD tV svV ok nr na
      (fun b hb => by have := hM₂ b (by simpa [gMapsOf] using hb); omega) (B := m' + 1) (by omega)
      (fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact rk k (by omega))
    have run₂ := run₂ _ (Nat.le_refl _)
    exact ⟨_, _, run₁, run₂, Or.inl rfl⟩
  obtain ⟨res₂, run₂, ⟨rfl, -⟩ | ⟨Y₂, b', rfl, -, hb', -, p₂⟩⟩ := g_dputS pl sp sp' up tr mapC mono inF sub
    (M := M₁ + M₂) (fun S i hi => ops S i hi) lift obT fT fN tM sD tV svV ok nr na
    (fun b hb => by have := hM₂ b (by simpa [gMapsOf] using hb); omega) (B := m' + 1) (by omega)
    (fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; exact rk k (by omega))
  · exact ⟨_, _, run₁, run₂ _ (Nat.le_refl _), Or.inr (Or.inl rfl)⟩
  have run₂ := run₂ _ (Nat.le_refl _)
  rw [hb] at hb'
  cases hb'
  refine ⟨_, _, run₁, run₂, Or.inr (Or.inr ⟨Y₁, Y₂, rfl, rfl, ?_⟩)⟩
  rw [sub2_eq, g_sub3T sp tyA tyK (by omega)] at hsub
  have subA := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  have keyA : SplitKey rs neg ds (.atom s) :=
    (sk _).mpr ((lift (tda_mono (Nat.le_succ _) tK) _).mpr (subA _ inA))
  have ok₁ : SplitOk [.atom s] (.atom "nil") [] := ⟨by simp, Or.inl rfl, by simp, by simp⟩
  have keys : ∀ κ, SplitKey [.atom s] (.atom "nil") [] κ → SplitKey rs neg ds κ := by
    intro κ h
    cases κ with
    | atom s' =>
      rcases h with h | ⟨N', e, -⟩
      · simp at h; subst h; exact keyA
      · cases e
    | dom k i => simp [SplitKey] at h
  have incl : TSub Nd Tp Y₁ Y₂ := fun w hw => by
    obtain ⟨w', hw', pa, o, ho⟩ := putField_den sp sp' up tr p₁ w hw
    have hn : (gptW Tp Nd nodeExp w).1.1 = "map" := by
      obtain ⟨r, -, e, -⟩ := p₁
      rcases e with rfl | ⟨rfl, -⟩
      · exact ((single_gdw sp'.gc w).mp hw).1
      · rw [TDen, gdw_map_iff sp'.gc] at hw
        simp [mapLookup, dn_none] at hw
    exact dput_mem sp' p₂ hn hw' (put_mono (fun u h => h) (fun x h => h) ok₁ ok nr keys
      (Or.inl ⟨rfl, Or.inl ⟨s, by simp, pa, o, ho⟩⟩))
  rw [sub2_eq, g_sub3T sp' (putField_tp sp up mapC p₁) (dput_tp sp up mapC p₂) (by omega), bp_true.mpr incl]
  rfl

end Elixir.STTDescrProofsTest.Nest
