module

public import Erlang.program
public import RecGroupGKeyF

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_upper` for every recursive group (`g_put_gradual_upperGK`): the upper bound of putting at a
gradual key type is a subtype of the put at the upper bounds. The key type and its upper bound split into static
splits whose puts the runs give (`gkey_pairGK`), the first selecting the keys of the second, so the puts at the
first are puts at the second. -/

/-- The puts at a list of splits are monotone in the maps. -/
theorem putAny_monoGK {Ss : List (List Term × Term × List Term)}
    (oks : ∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = [])
    {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) (v : Term) (w : MW V) (h : ∀ u, M₁ u → M₂ u)
    (p : PutAny Ss den M₁ v w) : PutAny Ss den M₂ v w := by
  obtain ⟨sp, msp, hp⟩ := p
  exact ⟨sp, msp, put_mono h (fun _ h => h) (oks sp msp).1 (oks sp msp).1 (oks sp msp).2 (fun _ h => h) hp⟩

/-- The splits of a gradual key type of the laws and of its upper bound, fixed from a bound on: the puts at the
first are puts at the second. -/
theorem gkey_pairGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ (Bk : Nat) (s neg : Term) (Ss : List (List Term × Term × List Term)) (r : Nat) (rs' : List Term) (neg' : Term)
      (ds' : List Term), (∀ m, Bk ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (upper key) = .ok (splitT rs' neg' ds')) ∧
      GDnf s neg r (PutAny Ss) ∧ (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      GDnf (splitT rs' neg' ds') neg' rs'.length (PutAny [(rs', neg', ds')]) ∧
      (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
        PutAny Ss den M₁ v w → PutAny Ss den M₂ v w) ∧
      (∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
        PutAny [(rs', neg', ds')] den M₁ v w → PutAny [(rs', neg', ds')] den M₂ v w) ∧
      (∀ {V : Type} (den : Term → V → Prop) M v w, PutAny Ss den M v w → PutAny [(rs', neg', ds')] den M v w) := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [key]
  obtain ⟨Kk, plK⟩ := pkL d
  have hk₀ := hK (BK + Kk) (by omega)
  have gK := gg_of_gradual cn mt d plK.pk (m := BK + Kk) (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨s, neg, Ss, r, rs', neg', ds', run, g, na, oks, ok', nr', na', sk⟩ :=
    key_splitGK plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  have oks' : ∀ sp ∈ [(rs', neg', ds')], SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = [] := by
    intro sp msp; simp only [List.mem_singleton] at msp; subst msp; exact ⟨ok', nr'⟩
  refine ⟨Kk + 1, s, neg, Ss, r, rs', neg', ds', fun m hm => ?_, g, na,
    gdnf_iff (gdnf_split ok' nr') fun den M v w => (putAny_single (sp := (rs', neg', ds')) den M v w).symm, na',
    fun den M₁ M₂ v w h p => putAny_monoGK oks den M₁ M₂ v w h p,
    fun den M₁ M₂ v w h p => putAny_monoGK oks' den M₁ M₂ v w h p, fun den M v w p => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact run m' (by omega)
  · obtain ⟨sp, msp, hp⟩ := p
    exact ⟨_, List.mem_singleton_self _, put_mono (fun u h => h) (fun x h => h) (oks sp msp).1 ok' nr'
      (fun κ h => (sk κ).mp ⟨sp, msp, h⟩) hp⟩

end Elixir.STTDescrProofsTest.Nest
