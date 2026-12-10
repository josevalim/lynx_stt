module

public import Erlang.program
public import RecGroupGUpdUKC

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The split of a key type of the laws as a split of the shapes `GForm` reads like a static one, selecting the keys
of the split of its upper bound, the same at every call depth from a bound on (`gkey_gformUK`). -/

/-- A static split as a split of the shapes. -/
theorem gform_staticUK {rs : List Term} {neg : Term} {ds : List Term} (ok : SplitOk rs neg ds)
    (nr : ∀ N, neg = .map N → rs = []) (na : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) :
    GForm (splitT rs neg ds) (SplitKey rs neg ds) := by
  rcases ok.hneg with rfl | ⟨N, rfl⟩
  · exact Or.inl ⟨rs, [], ds, [], by simp [splitT, Term.list], by simpa using ok, fun κ => by simp⟩
  · obtain rfl := nr N rfl
    exact Or.inr (Or.inl ⟨N, ds, [], by simp [splitT, Term.list], by simpa using ok, na N rfl, fun κ => by simp⟩)

/-- A split of five lists of a gradual key type as a split of the shapes. -/
theorem gform_fiveUK {Rs Os : List Term} {neg : Term} {Ds Ds' : List Term} {KP : MKey → Prop}
    (ex : neg = .atom "nil" ∨ ∃ Nn, neg = .map Nn ∧ Os = [] ∧ ASet Nn ∧
      ∀ r ∈ Rs, ∃ a, r = .atom a ∧ mapLookup Nn (.atom a) ≠ none)
    (ok : SplitOk (Rs ++ Os) neg (Ds ++ Ds')) (sk : ∀ κ, SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ ↔ KP κ) :
    GForm (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) KP := by
  rcases ex with rfl | ⟨Nn, rfl, rfl, aN, hRs⟩
  · exact Or.inl ⟨Rs, Os, Ds, Ds', rfl, ok, sk⟩
  · obtain ⟨A, rfl⟩ : ∃ A : List String, Rs = A.map Term.atom := by
      clear ok sk
      induction Rs with
      | nil => exact ⟨[], rfl⟩
      | cons x Rs ih =>
        obtain ⟨a, rfl, -⟩ := hRs x List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun r mr => hRs r (List.mem_cons_of_mem _ mr)
        exact ⟨a :: B, rfl⟩
    have hA : ∀ a ∈ A, mapLookup Nn (.atom a) ≠ none := fun a ma => by
      obtain ⟨b, e, h⟩ := hRs _ (List.mem_map_of_mem ma)
      cases e; exact h
    refine Or.inr (Or.inr ⟨A, Nn, Ds, Ds', by simp [Term.list], ⟨by simp, ok.hneg, ok.hds, ok.hatom⟩, aset_hNa aN, hA,
      fun κ => Iff.trans ?_ (sk κ)⟩)
    cases κ with
    | atom s => simp [SplitKey]
    | dom k i => simp [SplitKey]

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- `map_split_keys_and_domains/1` on a gradual key type of a group whose atom sets hold atoms, the same at every
call depth: a split of the shapes selecting the keys of the split of its upper bound. -/
theorem key_gformUK {key : Term} (gk : GG Nd L N (d + 1) key)
    (hA : ∀ Z, (key = .map Z ∨ ∃ X, key = .map X ∧ mapLookup X (.atom "dynamic") = some (.map Z)) →
      ∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) → (tag = "union" ∨ tag = "negation") →
        ASet S) :
    ∃ (s : Term) (rs' : List Term) (neg' : Term) (ds' : List Term), (∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) key = .ok s ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper key) =
          .ok (splitT rs' neg' ds')) ∧
      GForm s (SplitKey rs' neg' ds') ∧ SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
      (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) := by
  have stat : ∀ {a : Term} {rs : List Term} {neg : Term} {ds : List Term}, upper a = a →
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok (splitT rs neg ds)) →
      SplitOk rs neg ds → (∀ N, neg = .map N → rs = []) → (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) →
      ∃ (s : Term) (rs' : List Term) (neg' : Term) (ds' : List Term), (∀ m, K ≤ m →
          Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok s ∧
          Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper a) =
            .ok (splitT rs' neg' ds')) ∧
        GForm s (SplitKey rs' neg' ds') ∧ SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
        (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) := by
    intro a rs neg ds ua run ok nr na
    exact ⟨_, rs, neg, ds, fun m hm => ⟨run m hm, by rw [ua]; exact run m hm⟩, gform_staticUK ok nr na, ok, nr, na⟩
  have naOf : ∀ {Z : List (Term × Term)}, (∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) → ∀ {neg : Term},
      (∀ N, neg = .map N → mapLookup Z (.atom "atom") = some (.tuple #[.atom "negation", .map N])) →
      ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s := fun hZ neg nn N e =>
    aset_hNa (hZ "negation" N (nn N e) (Or.inr rfl))
  have naT : ∀ {T : List (Term × Term)} {neg : Term}, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) →
      (∀ N, neg = .map N → mapLookup T (.atom "atom") = some (.tuple #[.atom "negation", .map N])) →
      ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s := by
    intro T neg term nn N e
    have := nn N e
    obtain ⟨T', term', -, tA', -, -⟩ := unfolded_term_fields
    rw [term] at term'; cases term'
    rw [tA'] at this
    simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq] at this
    obtain ⟨-, rfl, -⟩ := this
    intro e me; simp at me
  rcases gk with ⟨tk, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, tS, tD, incl, -, shD⟩
  · obtain ⟨T, rs, neg, ds, term, run, ok, nr, nn, -⟩ := split_termKG pk
    exact stat rfl run ok nr (naT term nn)
  · obtain ⟨rs, neg, ds, run, ok, nr, nn, -⟩ := split_mapKG pk tk sA
      (fun S h q hq => aset_atom (hA A (Or.inl rfl) "union" S h (Or.inl rfl)) hq)
    exact stat (upper_static sA) run ok nr (naOf (hA A (Or.inl rfl)) nn)
  · obtain ⟨Yd, Rs, Os, neg, Ds, Ds', unf, tYd, sYd, run, ex, ok, sk⟩ := gsplitXGK pk hD tS tD shD incl
      (fun tag S h ht => hA X (Or.inl rfl) tag S h ht)
      (fun Y e tag S h ht => hA Y (Or.inr ⟨X, rfl, by rw [hD, e]⟩) tag S h ht)
    rw [upper_dyn hD]
    rcases unf with ⟨rfl, ut⟩ | rfl
    · obtain ⟨T, rs, neg', ds, ut', run', ok', nr', nn', sk'⟩ := split_termKG pk
      rw [ut] at ut'
      cases ut'
      exact ⟨_, rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩,
        gform_fiveUK ex ok fun κ => (sk κ).trans (sk' κ).symm, ok', nr', naT ut nn'⟩
    · obtain ⟨rs, neg', ds, run', ok', nr', nn', sk'⟩ := split_mapKG pk tYd sYd
        (fun S h q hq => aset_atom (hA Yd (Or.inr ⟨X, rfl, hD⟩) "union" S h (Or.inl rfl)) hq)
      exact ⟨_, rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩,
        gform_fiveUK ex ok fun κ => (sk κ).trans (sk' κ).symm, ok', nr', naOf (hA Yd (Or.inr ⟨X, rfl, hD⟩)) nn'⟩

end

/-- The split of a key type of the laws as a split of the shapes, and the split of its upper bound, fixed from a
bound on. -/
theorem gkey_gformUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ (Bk : Nat) (s : Term) (rs' : List Term) (neg' : Term) (ds' : List Term), (∀ m, Bk ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (upper key) = .ok (splitT rs' neg' ds')) ∧
      GForm s (SplitKey rs' neg' ds') ∧ SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
      (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [key]
  obtain ⟨Kk, plK⟩ := pkL d
  have hk₀ := hK (BK + Kk) (by omega)
  have gK := gg_of_gradual cn mt d plK.pk (m := BK + Kk) (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨s, rs', neg', ds', run, g, ok', nr', na'⟩ := key_gformUK plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  refine ⟨Kk + 1, s, rs', neg', ds', fun m hm => ?_, g, ok', nr', na'⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact run m' (by omega)

end Elixir.STTDescrProofsTest.Nest
