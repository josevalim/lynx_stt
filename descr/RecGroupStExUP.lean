module

public import Erlang.program
public import MapUpdateKr

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The static flag of `map_update_named_keys/8` does not decide whether it returns (`named_keys_exUP`): a run with any
flag gives a run with the flag `false` from an accumulator holding the same value and maps and a boolean found flag,
with the same value and maps and a boolean found flag. Lifted to `map_update_static_dnf/6` (`dnf_st_exUP`) and
`map_update_static/5` (`static_st_exUP`): the existence of the dynamic part's `:keep`/`:reject` runs (static flag
`false`) at a static split, which the group ports only give for flag `true`; the run at flag `false` has the same
old values and maps. -/

/-- Accumulators of `map_update_named_keys/8` with the same value and maps, the second with a boolean found flag. -/
def RelFUP (a b : Term) : Prop :=
  ∃ v bd e₁ f₁ e₂, ∃ f₂ : Bool, a = .tuple #[v, bd, e₁, f₁] ∧ b = .tuple #[v, bd, e₂, boolAtom f₂]

theorem named_step_exUP (d : Dispatcher) (dnf op req s₁ bld ov fo key : Term) {a b r₁ : Term}
    (hab : RelFUP a b) (hreq : req = .atom "true" ∨ req = .atom "false")
    (hfo : fo = .atom "true" ∨ fo = .atom "false")
    (h₁ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req s₁ bld ov fo key a = .ok r₁) :
    ∃ r₂, Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req (.atom "false") bld ov fo key b =
      .ok r₂ ∧ RelFUP r₁ r₂ := by
  obtain ⟨v, bd, e₁, f₁, e₂, f₂, rfl, rfl⟩ := hab
  obtain ⟨bds, old, B, hk, hB, -⟩ := named_step_maps d dnf op req s₁ bld ov fo key h₁
  simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», hk, hB, Lynx.Except.ok_bind] at h₁ ⊢
  split at h₁
  · simp only [pure, Except.pure, Except.ok.injEq] at h₁ ⊢
    subst h₁
    exact ⟨_, rfl, _, _, _, _, _, Bool.true, rfl, rfl⟩
  · rcases hfo with rfl | rfl <;> rcases hreq with rfl | rfl <;>
      simp [bind, Except.bind, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Except.guard,
        Lynx.Except.tryWith, Lynx.Term.isMember, Erlang.erlang.«not/1»] at h₁ ⊢ <;>
      repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; (try simp only [*]); intro h₁))
    all_goals
      first
      | (simp only [Except.ok.injEq] at h₁; subst h₁; exact ⟨_, rfl, _, _, _, _, _, f₂, rfl, rfl⟩)
      | (simp only [Except.ok.injEq] at h₁; subst h₁; exact ⟨_, rfl, _, _, _, _, _, Bool.true, rfl, rfl⟩)
      | (cases f₂ <;> simp only [Except.ok.injEq] at h₁ <;> subst h₁ <;>
          exact ⟨_, rfl, _, _, _, _, _, Bool.true, rfl, rfl⟩)
      | done
  · cases h₁

theorem foldl1_exUP (P : Term → Term → Prop) (d : Dispatcher) (f₁ f₂ : Term)
    (hs : ∀ x a b a', P a b → d.pure f₁ #[x, a] = .ok a' → ∃ b', d.pure f₂ #[x, b] = .ok b' ∧ P a' b') :
    ∀ (l a b : Term) {r₁ : Term}, P a b → Erlang.lists.«foldl_1/3» d f₁ a l = .ok r₁ →
      ∃ r₂, Erlang.lists.«foldl_1/3» d f₂ b l = .ok r₂ ∧ P r₁ r₂
  | .cons x l, a, b, r₁, hab, h₁ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁ ⊢
    simp only at h₁ ⊢
    cases e₁ : d.pure f₁ #[x, a] with
    | error e => rw [e₁] at h₁; cases h₁
    | ok a' =>
      obtain ⟨b', e₂, hab'⟩ := hs x a b a' hab e₁
      rw [e₁] at h₁; rw [e₂]
      simpa using foldl1_exUP P d f₁ f₂ hs l a' b' hab' (by simpa using h₁)
  | .nil, a, b, r₁, hab, h₁ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁ ⊢
    simp only [pure, Except.pure, Except.ok.injEq] at h₁ ⊢
    subst h₁; exact ⟨_, rfl, hab⟩
  | .atom _, _, _, _, _, h₁ | .integer _, _, _, _, _, h₁ | .float _, _, _, _, _, h₁
  | .tuple _, _, _, _, _, h₁ | .map _, _, _, _, _, h₁ | .bitstring _ _ _, _, _, _, _, h₁
  | .function _ _ _ _ _, _, _, _, _, h₁ | .pid _, _, _, _, _, h₁ | .reference _, _, _, _, _, h₁ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁; simp at h₁

theorem foldl_exUP (P : Term → Term → Prop) (d : Dispatcher) {mo nm : String} {c₁ c₂ : Array Term}
    (hs : ∀ x a b a', P a b → d.pure (.function false mo nm 2 c₁) #[x, a] = .ok a' →
      ∃ b', d.pure (.function false mo nm 2 c₂) #[x, b] = .ok b' ∧ P a' b')
    (l a b : Term) {r₁ : Term} (hab : P a b)
    (h₁ : Erlang.lists.«foldl/3» d (.function false mo nm 2 c₁) a l = .ok r₁) :
    ∃ r₂, Erlang.lists.«foldl/3» d (.function false mo nm 2 c₂) b l = .ok r₂ ∧ P r₁ r₂ := by
  have conv : ∀ c acc r, Erlang.lists.«foldl/3» d (.function false mo nm 2 c) acc l = .ok r →
      Erlang.lists.«foldl_1/3» d (.function false mo nm 2 c) acc l = .ok r := by
    intro c acc r h
    simp only [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»] at h
    rw [Erlang.lists.«foldl_1/3».eq_def]
    cases l <;> simp_all
  have conv' : ∀ c acc r, Erlang.lists.«foldl_1/3» d (.function false mo nm 2 c) acc l = .ok r →
      Erlang.lists.«foldl/3» d (.function false mo nm 2 c) acc l = .ok r := by
    intro c acc r h
    simp only [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
    rw [Erlang.lists.«foldl_1/3».eq_def] at h
    cases l <;> simp_all
  obtain ⟨r₂, h₂, hr⟩ := foldl1_exUP P d _ _ hs l a b hab (conv _ _ _ h₁)
  exact ⟨r₂, conv' _ _ _ h₂, hr⟩

theorem named_keys_exUP (m : Nat) (dnf keys op req rt bo s₁ : Term) {a b r₁ : Term} (hab : RelFUP a b)
    (hreq : req = .atom "true" ∨ req = .atom "false")
    (h₁ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) a dnf keys op req s₁ rt bo = .ok r₁) :
    ∃ r₂, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) b dnf keys op req (.atom "false") rt bo =
      .ok r₂ ∧ RelFUP r₁ r₂ := by
  simp only [Elixir.Module.Types.Descr.«map_update_named_keys/8»] at h₁ ⊢
  cases he : Erlang.erlang.«element/2» (.integer 2) op with
  | error e => simp [he] at h₁
  | ok x =>
  obtain ⟨fo, hfo, hfb⟩ : ∃ fo, Erlang.erlang.«==/2» x (.atom "force") = .ok fo ∧
      (fo = .atom "true" ∨ fo = .atom "false") := by
    simp only [Erlang.erlang.«==/2»]
    split <;> simp
  simp only [he, hfo, Lynx.Except.ok_bind] at h₁ ⊢
  rcases hfb with rfl | rfl <;>
    simp only [Erlang.erlang.«not/1», Lynx.Except.orElse, bind, Except.bind, pure, Except.pure] at h₁ ⊢ <;>
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; (try simp only [*]); intro h₁))
  all_goals
    refine foldl_exUP RelFUP _ (fun x a b a' hab e₁ => ?_) keys a b hab h₁
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure] at e₁ ⊢
    exact named_step_exUP _ _ _ _ _ _ _ _ _ hab hreq (by simp) e₁

theorem relFUP_reflTUP (v bd e : Term) :
    RelFUP (.tuple #[v, bd, e, .atom "true"]) (.tuple #[v, bd, e, .atom "true"]) :=
  ⟨_, _, _, _, _, Bool.true, rfl, rfl⟩

theorem relFUP_reflFUP (v bd e : Term) :
    RelFUP (.tuple #[v, bd, e, .atom "false"]) (.tuple #[v, bd, e, .atom "false"]) :=
  ⟨_, _, _, _, _, Bool.false, rfl, rfl⟩

theorem nk_exUP {m : Nat}
    {NK : Term → Term → Term → Term → Term → Term → Term → Term → Except Exception Term}
    (hNK : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 2)) = NK)
    {dnf keys op req rt bo : Term} {a b r₁ : Term} (hab : RelFUP a b)
    (hreq : req = .atom "true" ∨ req = .atom "false")
    (h₁ : NK a dnf keys op req (.atom "true") rt bo = .ok r₁) :
    ∃ r₂, NK b dnf keys op req (.atom "false") rt bo = .ok r₂ ∧ RelFUP r₁ r₂ := by
  subst hNK
  exact named_keys_exUP (m + 1) dnf keys op req rt bo _ hab hreq h₁

set_option maxHeartbeats 1000000 in
theorem dnf_st_exUP (m : Nat) (bdd dnf Rk Ok neg Rd Od c : Term) {md : String} (hmd : Mode md) {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rk, Ok, neg, Rd, Od]) (.tuple #[c, .atom md]) (.atom "true") (.atom "true") = .ok r₁) :
    ∃ r₂, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rk, Ok, neg, Rd, Od]) (.tuple #[c, .atom md]) (.atom "true") (.atom "false") = .ok r₂ ∧
      RelFUP r₁ r₂ := by
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ ⊢
  generalize hNK : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 2)) = NK at h₁ ⊢
  rcases hmd with rfl | rfl | rfl <;>
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Term.isMember,
    Lynx.Except.andAlso] at h₁ ⊢ <;>
  simp only [bind, Except.bind] at h₁ ⊢
  all_goals
    iterate 4 (split at h₁ <;> try (cases h₁; done))
    rename_i xo opt2 hopt
    obtain ⟨G, hG⟩ : ∃ G, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf Rd (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, opt2, Rk]) =
        .ok G := by
      cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf Rd (.map [])
          (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, opt2, Rk]) with
      | error e => simp [h] at h₁
      | ok G => exact ⟨G, rfl⟩
    obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
    simp only [hG] at h₁ ⊢
    obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf Od a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, opt2, Rk]) =
        .ok G' := by
      cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf Od a₁
          (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, opt2, Rk]) with
      | error e => simp [h] at h₁
      | ok G => exact ⟨G, rfl⟩
    obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
    simp only [hG'] at h₁ ⊢
    obtain ⟨E₁, hE⟩ : ∃ E₁, Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E₁ := by
      cases h : Erlang.lists.«map/2» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
      | error e => simp [h] at h₁
      | ok E => exact ⟨E, rfl⟩
    simp only [hE] at h₁ ⊢
    try
      obtain ⟨Dm, hDm⟩ : ∃ Dm, Erlang.erlang.«++/2» Rd Od = .ok Dm := by
        cases h : Erlang.erlang.«++/2» Rd Od with
        | error e => simp [h] at h₁
        | ok Dm => exact ⟨Dm, rfl⟩
      simp only [hDm] at h₁ ⊢
    try
      obtain ⟨VV, hVV⟩ : ∃ VV, Erlang.erlang.«++/2» (Term.list V₁) (Term.list V₁') = .ok VV :=
        ⟨_, append_list V₁ V₁'⟩
      simp only [hVV] at h₁ ⊢
    obtain ⟨F, hF, bF⟩ := orElse_boolT hg₁ hg₁'
    simp only [hF] at h₁ ⊢
    rcases bF with rfl | rfl <;>
      simp [Lynx.Except.orElse] at h₁ ⊢
    all_goals
      split at h₁ <;> try (cases h₁; done)
      rename_i _ v4 hv4
      split at hv4 <;> simp at hv4 <;> subst hv4
    all_goals
      split at h₁ <;> try (cases h₁; done)
      rename_i _ v3 hv3
      split at hv3 <;> simp at hv3 <;> subst hv3
  all_goals
    repeat' (split <;> (simp only [*, ↓reduceIte] at h₁) <;> (try (cases h₁; done)))
  all_goals
    split at h₁ <;> try (cases h₁; done)
    rename_i _ n₁ N₁
    obtain ⟨n₂, M₂, R₂⟩ := nk_exUP hNK (by first | exact relFUP_reflTUP _ _ _ |
      exact relFUP_reflFUP _ _ _) (Or.inl rfl) N₁
    rw [M₂]
    simp only
    split at h₁ <;> try (cases h₁; done)
    rename_i _ n₁' N₁'
    obtain ⟨n₃, M₃, R₃⟩ := nk_exUP hNK R₂ (Or.inr rfl) N₁'
    rw [M₃]
    simp only
    obtain ⟨v, bd, e₁, f₁, e₂, f₂, rfl, rfl⟩ := R₃
    simp only at h₁ ⊢
    split at h₁ <;> try (cases h₁; done)
    rename_i _ U hU
    try simp only [hU]
    split at h₁ <;> simp only [Except.ok.injEq] at h₁ <;> subst h₁ <;>
      first
      | exact ⟨_, rfl, _, _, _, _, _, f₂, rfl, rfl⟩
      | (split <;> first | contradiction | exact ⟨_, rfl, _, _, _, _, _, f₂, rfl, rfl⟩)

theorem static_st_ex_neUP (m : Nat) (Z Rk Ok neg Rd Od c : Term) (hd : Z ≠ .atom "term") {md : String} (hmd : Mode md)
    {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) Z (.tuple #[Rk, Ok, neg, Rd, Od])
      (.tuple #[c, .atom md]) (.atom "true") (.atom "true") = .ok r₁) :
    ∃ r₂, Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) Z (.tuple #[Rk, Ok, neg, Rd, Od])
      (.tuple #[c, .atom md]) (.atom "true") (.atom "false") = .ok r₂ ∧ (r₁ = r₂ ∨ RelFUP r₁ r₂) := by
  rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ ⊢
  generalize hDNF : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) = DNF at h₁ ⊢
  simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.tryWith] at h₁ ⊢
  repeat' (split <;> (simp only [*, ↓reduceIte] at h₁) <;> (try (cases h₁; done)))
  all_goals first
    | exact ⟨_, h₁, Or.inl rfl⟩
    | (obtain ⟨r₂, h₂, R⟩ := dnf_st_exUP m _ _ _ _ _ _ _ _ hmd (by rw [hDNF]; exact h₁)
       exact ⟨r₂, by rw [← hDNF]; exact h₂, Or.inr R⟩)
    | contradiction
    | exact absurd rfl hd

theorem static_st_exUP (m : Nat) (Z Rk Ok neg Rd Od c : Term) {md : String} (hmd : Mode md) {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) Z (.tuple #[Rk, Ok, neg, Rd, Od])
      (.tuple #[c, .atom md]) (.atom "true") (.atom "true") = .ok r₁) :
    ∃ r₂, Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) Z (.tuple #[Rk, Ok, neg, Rd, Od])
      (.tuple #[c, .atom md]) (.atom "true") (.atom "false") = .ok r₂ ∧ (r₁ = r₂ ∨ RelFUP r₁ r₂) := by
  by_cases h : Z = .atom "term"
  · subst h
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ ⊢
    simp only at h₁ ⊢
    exact static_st_ex_neUP m _ _ _ _ _ _ _ (by simp) hmd h₁
  · exact static_st_ex_neUP m Z _ _ _ _ _ _ h hmd h₁

end Elixir.STTDescrProofsTest.Nest
