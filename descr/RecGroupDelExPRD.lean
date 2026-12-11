module

public import Erlang.program
public import RecGroupGOldUOH

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static_dnf/6` at the split of a gradual key type runs when it runs at the static split requiring all
its atoms and kinds (`dnf_gs_exPR`): both read the same values in the same order, and update with the same maps; only
their flags, errors and the order of the kinds found differ. -/

/-- Accumulators of `map_update_get_domains/5` with the same value, the first holding lists of atoms. -/
def GdRelPR (x y : Term) : Prop :=
  ∃ (f f' : Term) (V Mi V' Mi' : List Term) (a : Term), x = .tuple #[f, Term.list V, Term.list Mi, a] ∧
    y = .tuple #[f', Term.list V', Term.list Mi', a] ∧ ∀ z ∈ V ++ Mi, ∃ s, z = .atom s

theorem gd_step_exPR (d : Dispatcher) (dnf rt cb₁ cb₂ key : Term) (hcb : d.pure cb₁ #[] = d.pure cb₂ #[])
    (hk : ∃ s, key = .atom s) {x y y' : Term} (hxy : GdRelPR x y)
    (h₂ : Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₂ key y = .ok y') :
    ∃ x', Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₁ key x = .ok x' ∧
      GdRelPR x' y' := by
  obtain ⟨f, f', V, Mi, V', Mi', a, rfl, rfl, hat⟩ := hxy
  obtain ⟨s, rfl⟩ := hk
  have hat' : ∀ z ∈ (Term.atom "atom" :: V) ++ Mi, ∃ s, z = .atom s := fun z m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, rfl⟩
    · exact hat z m
  have hatK : ∀ z ∈ (Term.atom s :: V) ++ Mi, ∃ s, z = .atom s := fun z m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, rfl⟩
    · exact hat z m
  have hatA : ∀ z ∈ V ++ (Term.atom "atom" :: Mi), ∃ s, z = .atom s := fun z m => by
    rcases List.mem_append.mp m with m | m
    · exact hat z (List.mem_append_left _ m)
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, rfl⟩
      · exact hat z (List.mem_append_right _ m)
  have hatK' : ∀ z ∈ V ++ (Term.atom s :: Mi), ∃ s, z = .atom s := fun z m => by
    rcases List.mem_append.mp m with m | m
    · exact hat z (List.mem_append_left _ m)
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, rfl⟩
      · exact hat z (List.mem_append_right _ m)
  simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5»] at h₂ ⊢
  simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, pure, Except.pure,
    Lynx.Except.tryWith] at h₂ ⊢
  rw [hcb]
  repeat' (split at h₂ <;> (try (cases h₂; done)) <;> (try simp only [*]))
  all_goals
    simp only [Except.ok.injEq] at h₂; subst h₂
    first
      | exact ⟨_, rfl, _, _, Term.atom "atom" :: V, Mi, Term.atom "atom" :: V', Mi', _, rfl, rfl, hat'⟩
      | exact ⟨_, rfl, _, _, V, Term.atom "atom" :: Mi, V', Term.atom "atom" :: Mi', _, rfl, rfl, hatA⟩
      | exact ⟨_, rfl, _, _, Term.atom s :: V, Mi, Term.atom s :: V', Mi', _, rfl, rfl, hatK⟩
      | exact ⟨_, rfl, _, _, V, Term.atom s :: Mi, V', Term.atom s :: Mi', _, rfl, rfl, hatK'⟩

/-- A fold runs on the left when it runs on the right, for accumulators related by `P` and keys in `Q`. -/
theorem foldl1_exPR (P : Term → Term → Prop) (Q : Term → Prop) (d : Dispatcher) (f₁ f₂ : Term)
    (hs : ∀ x a b b', Q x → P a b → d.pure f₂ #[x, b] = .ok b' → ∃ a', d.pure f₁ #[x, a] = .ok a' ∧ P a' b') :
    ∀ (l : List Term) (a b : Term) {r₂ : Term}, (∀ x ∈ l, Q x) → P a b →
      Erlang.lists.«foldl_1/3» d f₂ b (Term.list l) = .ok r₂ →
      ∃ r₁, Erlang.lists.«foldl_1/3» d f₁ a (Term.list l) = .ok r₁ ∧ P r₁ r₂
  | [], a, b, r₂, _, hab, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₂ ⊢
    simp only [Term.list, pure, Except.pure, Except.ok.injEq] at h₂ ⊢
    subst h₂; exact ⟨a, rfl, hab⟩
  | x :: l, a, b, r₂, hq, hab, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₂ ⊢
    simp only [Term.list] at h₂ ⊢
    cases e₂ : d.pure f₂ #[x, b] with
    | error e => rw [e₂] at h₂; cases h₂
    | ok b' =>
      rw [e₂] at h₂
      obtain ⟨a', e₁, hab'⟩ := hs x a b b' (hq x List.mem_cons_self) hab e₂
      rw [e₁]
      exact foldl1_exPR P Q d f₁ f₂ hs l a' b' (fun y m => hq y (List.mem_cons_of_mem _ m)) hab' (by simpa using h₂)

/-- Accumulators of `map_update_named_keys/8` with the same value and maps, the first with a boolean flag. -/
def NkRelPR (x y : Term) : Prop :=
  ∃ (v bd e e' f' : Term) (f : Bool), x = .tuple #[v, bd, e, boolAtom f] ∧ y = .tuple #[v, bd, e', f']

set_option maxHeartbeats 4000000 in
theorem nk_step_exPR (d : Dispatcher) (dnf op req₁ req₂ st bld ov fo key : Term)
    (hreq : req₁ = .atom "true" ∨ req₁ = .atom "false") (hst : st = .atom "true" ∨ st = .atom "false")
    (hfo : fo = .atom "true" ∨ fo = .atom "false")
    (hk : ∀ r, Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov = .ok r →
      ∃ (ba : List Term) (t : Term) (o : Bool), r = .tuple #[Term.list ba, .tuple #[t, boolAtom o]])
    {x y y' : Term} (hxy : NkRelPR x y)
    (h₂ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req₂ st bld ov fo key y = .ok y') :
    ∃ x', Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req₁ st bld ov fo key x = .ok x' ∧
      NkRelPR x' y' := by
  obtain ⟨v, bd, e, e', f', f, rfl, rfl⟩ := hxy
  obtain ⟨ba, t, o, hk⟩ : ∃ (ba : List Term) (t : Term) (o : Bool),
      Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov =
        .ok (.tuple #[Term.list ba, .tuple #[t, boolAtom o]]) := by
    simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»] at h₂
    cases hr : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov with
    | error e => simp [hr] at h₂
    | ok r => obtain ⟨ba, t, o, rfl⟩ := hk r hr; exact ⟨ba, t, o, rfl⟩
  simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», hk] at h₂ ⊢
  cases hb : Erlang.erlang.«++/2» (Term.list ba) bd <;> simp only [hb, bind, Except.bind] at h₂ ⊢
  · cases h₂
  rcases hfo with rfl | rfl <;> rcases hst with rfl | rfl <;> rcases hreq with rfl | rfl <;> cases o <;> cases f <;>
  cases he : Elixir.Module.Types.Descr.«empty?/1» d t <;>
  cases hu : Elixir.Module.Types.Descr.«opt_union/2» d t v <;>
  simp [he, hu, boolAtom, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Term.isMember, Erlang.erlang.«not/1»,
    Lynx.Except.guard, Lynx.Except.tryWith] at h₂ ⊢
  all_goals
    try simp only [bind, Except.bind] at h₂
    repeat' (split at h₂ <;> (try (cases h₂; done)))
  all_goals
    simp only [Except.ok.injEq] at h₂; subst h₂
    first
      | exact ⟨_, _, _, _, _, Bool.true, rfl, rfl⟩ | exact ⟨_, _, _, _, _, Bool.false, rfl, rfl⟩
      | exact ⟨_, rfl, _, _, _, _, _, Bool.true, rfl, rfl⟩ | exact ⟨_, rfl, _, _, _, _, _, Bool.false, rfl, rfl⟩

theorem gd_exPR (m : Nat) (dnf rt cb₁ cb₂ : Term) (hcb : (D m).pure cb₁ #[] = (D m).pure cb₂ #[])
    (keys : List Term) (hk : ∀ k ∈ keys, ∃ s, k = .atom s) {x y r₂ : Term} (hxy : GdRelPR x y)
    (h₂ : Erlang.lists.«foldl_1/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr"
      "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₂]) y (Term.list keys) = .ok r₂) :
    ∃ r₁, Erlang.lists.«foldl_1/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr"
      "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₁]) x (Term.list keys) = .ok r₁ ∧ GdRelPR r₁ r₂ :=
  foldl1_exPR GdRelPR (fun k => ∃ s, k = .atom s) _ _ _ (fun k a b b' hq hab e => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure] at e ⊢
    exact gd_step_exPR _ _ _ _ _ _ hcb hq hab e) keys x y hk hxy h₂

theorem nk_exPR (m' m : Nat) (hm : m' = m + 1) (dnf op req₁ req₂ st bo : Term)
    (hreq : req₁ = .atom "true" ∨ req₁ = .atom "false") (hst : st = .atom "true" ∨ st = .atom "false")
    (keys : List String)
    (hk : ∀ a ∈ keys, ∀ r, Elixir.Module.Types.Descr.«map_update_named_key/5» (D m) dnf (.atom a) op bo (.atom "true") =
      .ok r → ∃ (ba : List Term) (t : Term) (o : Bool), r = .tuple #[Term.list ba, .tuple #[t, boolAtom o]])
    {x y r₂ : Term} (hxy : NkRelPR x y)
    (h₂ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D m') y dnf (Term.list (keys.map Term.atom)) op
      req₂ st (.atom "true") bo = .ok r₂) :
    ∃ r₁, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D m') x dnf (Term.list (keys.map Term.atom)) op
      req₁ st (.atom "true") bo = .ok r₁ ∧ NkRelPR r₁ r₂ := by
  subst hm
  simp only [Elixir.Module.Types.Descr.«map_update_named_keys/8»] at h₂ ⊢
  cases h₁ : Erlang.erlang.«element/2» (.integer 2) op with
  | error e => simp [h₁] at h₂
  | ok o =>
    obtain ⟨fo, h₃, hfo⟩ : ∃ fo, Erlang.erlang.«==/2» o (.atom "force") = .ok fo ∧
        (fo = .atom "true" ∨ fo = .atom "false") := by
      by_cases h : compareExact (Term.fuel o (.atom "force")) o (.atom "force") = .eq <;>
        simp [Erlang.erlang.«==/2», h]
      all_goals exact Classical.em _
    simp only [h₁, h₃, Lynx.Except.ok_bind, orElse_true_l, pure, Except.pure, foldl_fun] at h₂ ⊢
    refine foldl1_exPR NkRelPR (fun k => ∃ a ∈ keys, k = .atom a) _ _ _ (fun k a b b' hq hab e => ?_)
      (keys.map Term.atom) x y (fun k mk => by
        obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mk; exact ⟨a, ma, rfl⟩) hxy h₂
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure] at e ⊢
    obtain ⟨a', ma, rfl⟩ := hq
    exact nk_step_exPR _ _ _ _ _ _ _ _ _ _ hreq hst hfo (hk a' ma) hab e

theorem map_suffixPR (d : Dispatcher) (mo nm : String) (caps : Array Term) :
    ∀ (A B : List Term) {r : Term}, Erlang.lists.«map/2» d (.function false mo nm 1 caps) (Term.list (A ++ B)) = .ok r →
      ∃ r', Erlang.lists.«map/2» d (.function false mo nm 1 caps) (Term.list B) = .ok r' := by
  have e : ∀ l : List Term, Erlang.lists.«map/2» d (.function false mo nm 1 caps) (Term.list l) =
      Erlang.lists.«map_1/2» d (.function false mo nm 1 caps) (Term.list l) := fun l => by
    cases l with
    | nil => simp [Erlang.lists.«map/2», Erlang.erlang.«is_function/2», Term.list, Erlang.lists.«map_1/2»]
    | cons x xs =>
      rw [Erlang.lists.«map_1/2».eq_def]
      simp [Erlang.lists.«map/2», Erlang.erlang.«is_function/2», Term.list]
  intro A B r h
  rw [e] at h ⊢
  induction A generalizing r with
  | nil => exact ⟨r, h⟩
  | cons x xs ih =>
    rw [List.cons_append, Erlang.lists.«map_1/2».eq_def] at h
    simp only [Term.list] at h
    cases h₁ : d.pure (.function false mo nm 1 caps) #[x] with
    | error e => rw [h₁] at h; cases h
    | ok y =>
      rw [h₁] at h
      cases h₂ : Erlang.lists.«map_1/2» d (.function false mo nm 1 caps) (Term.list (xs ++ B)) with
      | error e => simp [h₂] at h
      | ok z => exact ih h₂

theorem usort_swapPR (A B : List Term) (hA : ∀ x ∈ A ++ B, ∃ s, x = .atom s) :
    Erlang.lists.«usort/1» (Term.list (A ++ B)) = Erlang.lists.«usort/1» (Term.list (B ++ A)) := by
  obtain ⟨R₁, r₁, s₁, m₁⟩ := usort_atoms (A ++ B) hA
  obtain ⟨R₂, r₂, s₂, m₂⟩ := usort_atoms (B ++ A) (fun x m => hA x (by
    simp only [List.mem_append] at m ⊢; exact m.symm))
  rw [r₁, r₂, sak_uniqPK s₁ s₂ (fun x => by rw [m₁, m₂]; simp only [List.mem_append]; exact Or.comm)]

theorem eqnilPR (l : List Term) : Term.equal ((Term.list l).fuel .nil) (Term.list l) .nil = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons x xs => simp [Term.list, Term.equal]

set_option maxHeartbeats 8000000 in
theorem dnf_neg_exPR (m : Nat) (bdd dnf : Term) (rk : List String) (N : List (Term × Term)) (Dr Do : List Term)
    (hD : ∀ d ∈ Dr ++ Do, ∃ s, d = .atom s) (c : Term) (md : String) (hmd : Mode md) (st : Bool)
    (hk : ∀ (bo : Term) (a : String) (r : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (m + 1)) dnf
      (.atom a) (.tuple #[c, .atom md]) bo (.atom "true") = .ok r →
        ∃ (ba : List Term) (t : Term) (o : Bool), r = .tuple #[Term.list ba, .tuple #[t, boolAtom o]])
    (ks : List String)
    (hks : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 2)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom))) {r₂ : Term}
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Term.list (rk.map Term.atom), .nil, .map N, Term.list (Dr ++ Do), .nil]) (.tuple #[c, .atom md])
      (.atom "true") (boolAtom st) = .ok r₂) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Term.list (rk.map Term.atom), .nil, .map N, Term.list Dr, Term.list Do]) (.tuple #[c, .atom md])
      (.atom "true") (boolAtom st) = .ok (.tuple #[T, Y, er, f]) := by
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  obtain ⟨k0, e0, -, -, -⟩ := minus_atoms_lenUO ks []
  obtain ⟨k1, e1, -, -, -⟩ := minus_atoms_lenUO k0 rk
  simp only [List.map_nil, Term.list] at e0
  have e2 := app_nil_r (k1.map Term.atom)
  let cb := Term.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
    #[dnf, Term.list (k1.map Term.atom), Term.list (rk.map Term.atom)]
  have gdF : ∀ l a, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list l) a (.atom "true") cb =
      Erlang.lists.«foldl_1/3» (D (m + 2)) (.function false "Elixir.Module.Types.Descr"
        "-map_update_get_domains/5-fun-0-" 2 #[dnf, .atom "true", cb]) (.tuple #[.atom "false", .nil, .nil, a])
        (Term.list l) := fun l a => by
    simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind, foldl_fun]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₂ ⊢
  simp only [hks, e0, e1, e2, Lynx.Except.ok_bind] at h₂ ⊢
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") cb = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") cb with
    | error e => rcases hmd with rfl | rfl | rfl <;> simp [cb, h, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Erlang.erlang.«not/1», Lynx.Term.isMember] at h₂
    | ok H => exact ⟨H, rfl⟩
  have hH' := hH
  rw [gdF, foldl1_list_append] at hH'
  obtain ⟨X, hX, hXH⟩ := bind_ok hH'
  have hDr : ∀ k ∈ Dr, ∃ s, k = .atom s := fun k mk => hD k (List.mem_append_left _ mk)
  have hDo : ∀ k ∈ Do, ∃ s, k = .atom s := fun k mk => hD k (List.mem_append_right _ mk)
  obtain ⟨G, hG, rG⟩ := gd_exPR (m + 1) dnf (.atom "true") cb cb rfl Dr hDr
    ⟨_, _, [], [], [], [], _, rfl, rfl, by simp⟩ hX
  obtain ⟨g, g', V₁, M₁, VX, MX, a₁, rfl, rfl, at₁⟩ := rG
  obtain ⟨G', hG', rG'⟩ := gd_exPR (m + 1) dnf (.atom "true") cb cb rfl Do hDo
    (x := .tuple #[.atom "false", .nil, .nil, a₁]) ⟨_, _, [], [], VX, MX, _, rfl, rfl, by simp⟩ hXH
  obtain ⟨g₂, gH, V₂, M₂, VH, MH, a₂, rfl, rfl, at₂⟩ := rG'
  rw [← gdF] at hG hG'
  have sh := gd_append_rel (m + 1) dnf (.map []) (.atom "true") cb cb rfl Dr Do hH hG hG'
  obtain ⟨g₃, V₃, M₃, a₃, b₃, e₃, hx₃, -⟩ := sh
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₃
  obtain ⟨rfl, eV, eM, rfl⟩ := e₃
  obtain rfl := list_inj eV
  obtain rfl := list_inj eM
  obtain ⟨g0, v0, mi0, w0, e0', gb₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e0'
  obtain ⟨rfl, -⟩ := e0'
  have hx₄ : VH = V₂ ++ V₁ ∧ MH = M₂ ++ M₁ ∧
      ((g₂ = .atom "true" ∧ gH = .atom "true") ∨ (g₂ = .atom "false" ∧ gH = g)) := by
    rcases hx₃ with ⟨rfl, e₄⟩ | ⟨rfl, e₄⟩ <;>
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₄ <;>
      obtain ⟨rfl, e₅, e₆, -⟩ := e₄ <;> exact ⟨list_inj e₅, list_inj e₆, by simp⟩
  clear hx₃
  obtain ⟨rfl, rfl, hgg⟩ := hx₄
  obtain ⟨E₂, hE₂⟩ : ∃ E, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (M₂ ++ M₁)) =
        .ok E := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (M₂ ++ M₁)) with
    | error e => rcases hmd with rfl | rfl | rfl <;> simp [cb, h, hH, gnil, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Erlang.erlang.«not/1», Lynx.Term.isMember] at h₂
    | ok E => exact ⟨E, rfl⟩
  obtain ⟨E₁, hE₁⟩ := map_suffixPR _ _ _ _ M₂ M₁ hE₂
  obtain ⟨gH0, vH0, mH0, wH0, eH0, gbH, -⟩ := gd_bool (m + 1) _ _ _ _ _ hH
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at eH0
  obtain ⟨rfl, -⟩ := eH0
  have hfound : Lynx.Except.orElse (.ok g) (.ok g₂) true = Lynx.Except.orElse (.ok gH) (.ok (.atom "false")) true := by
    rcases hgg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rcases gb₁ with h3 | h3 <;> rw [h3] <;> rfl
  have atV : ∀ x ∈ V₁ ++ V₂, ∃ s, x = .atom s := fun x mx => by
    rcases List.mem_append.mp mx with mx | mx
    · exact at₁ x (List.mem_append_left _ mx)
    · exact at₂ x (List.mem_append_left _ mx)
  have hU := usort_swapPR V₁ V₂ atV
  have hE : (V₁ ++ V₂).isEmpty = (V₂ ++ V₁).isEmpty := by
    cases V₁ <;> cases V₂ <;> simp
  rcases hmd with rfl | rfl | rfl
  all_goals
    simp [cb, hH, hG, hG', gnil, hE₁, hE₂, append_list, app_nil_r, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
      Lynx.Except.andAlso, Erlang.erlang.«not/1», Lynx.Term.isMember] at h₂ ⊢
  all_goals
    rw [hfound]
    simp only [eqnilPR, hU, hE] at h₂ ⊢
    rcases gbH with rfl | rfl
  all_goals
    generalize (Dr ++ Do).isEmpty = b₁ at h₂ ⊢
    generalize (V₂ ++ V₁).isEmpty = b₂ at h₂ ⊢
    cases b₁ <;> cases b₂
  all_goals
    simp [Lynx.Except.andAlso, Lynx.Except.orElse] at h₂ ⊢
    simp only [bind, Except.bind] at h₂ ⊢
    repeat' (split at h₂ <;> (try (cases h₂; done)) <;> (try simp only [*]))
  all_goals
    first
      | (obtain ⟨n₁, hn₁, rel₁⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "true") (.atom "true") (boolAtom st)
            (.atom "true") (Or.inl rfl) (by cases st <;> simp [boolAtom]) rk (fun a _ => hk _ a)
            (x := .tuple #[a₂, _, E₁, .atom "true"]) ⟨_, _, _, _, _, Bool.true, rfl, rfl⟩ (by assumption)
         rw [hn₁]
         obtain ⟨n₂, hn₂, rel₂⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "false") (.atom "false") (boolAtom st) _
           (Or.inr rfl) (by cases st <;> simp [boolAtom]) k1 (fun a _ => hk _ a) rel₁ (by assumption)
         obtain ⟨x1, x2, e, e', f', fl, rfl, he⟩ := rel₂
         simp only [hn₂]
         simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
         obtain ⟨rfl, rfl, rfl, rfl⟩ := he
         simp only [*]
         first | exact ⟨_, _, _, _, rfl⟩ | simp)
      | (obtain ⟨n₁, hn₁, rel₁⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "true") (.atom "true") (boolAtom st)
            (.atom "true") (Or.inl rfl) (by cases st <;> simp [boolAtom]) rk (fun a _ => hk _ a)
            (x := .tuple #[a₂, _, E₁, .atom "false"]) ⟨_, _, _, _, _, Bool.false, rfl, rfl⟩ (by assumption)
         rw [hn₁]
         obtain ⟨n₂, hn₂, rel₂⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "false") (.atom "false") (boolAtom st) _
           (Or.inr rfl) (by cases st <;> simp [boolAtom]) k1 (fun a _ => hk _ a) rel₁ (by assumption)
         obtain ⟨x1, x2, e, e', f', fl, rfl, he⟩ := rel₂
         simp only [hn₂]
         simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
         obtain ⟨rfl, rfl, rfl, rfl⟩ := he
         simp only [*]
         first | exact ⟨_, _, _, _, rfl⟩ | simp)

theorem nk_splitPR (m : Nat) (acc dnf op req st rt bo : Term) (A B : List Term) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 2)) acc dnf (Term.list (A ++ B)) op req st rt bo =
      .ok r) :
    ∃ p, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 2)) acc dnf (Term.list A) op req st rt bo = .ok p ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 2)) p dnf (Term.list B) op req st rt bo = .ok r :=
  bind_ok ((named_keys_append (m + 1) acc dnf op req st rt bo A B).symm.trans h)

theorem nk_nilPR (m : Nat) (acc dnf c md req st rt bo : Term) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 2)) acc dnf .nil (.tuple #[c, md]) req st rt bo =
      .ok r) : r = acc := by
  simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.lists.«foldl/3»,
    Erlang.erlang.«is_function/2»] at h
  obtain ⟨a, -, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  exact (Except.ok.inj h).symm

set_option maxHeartbeats 8000000 in
theorem dnf_nil_exPR (m : Nat) (bdd dnf : Term) (rs os : List String) (Dr Do : List Term)
    (hD : ∀ d ∈ Dr ++ Do, ∃ s, d = .atom s) (c : Term) (md : String) (hmd : Mode md) (st : Bool)
    (hk : ∀ (bo : Term) (a : String) (r : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (m + 1)) dnf
      (.atom a) (.tuple #[c, .atom md]) bo (.atom "true") = .ok r →
        ∃ (ba : List Term) (t : Term) (o : Bool), r = .tuple #[Term.list ba, .tuple #[t, boolAtom o]])
    {r₂ : Term}
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Term.list (rs.map Term.atom ++ os.map Term.atom), .nil, .atom "nil", Term.list (Dr ++ Do), .nil])
      (.tuple #[c, .atom md])
      (.atom "true") (boolAtom st) = .ok r₂) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Term.list (rs.map Term.atom), Term.list (os.map Term.atom), .atom "nil", Term.list Dr, Term.list Do])
      (.tuple #[c, .atom md])
      (.atom "true") (boolAtom st) = .ok (.tuple #[T, Y, er, f]) := by
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  let cb := Term.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
    #[dnf, Term.list (os.map Term.atom), Term.list (rs.map Term.atom)]
  let cb₂ := Term.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
    #[dnf, .nil, Term.list (rs.map Term.atom ++ os.map Term.atom)]
  have hcb : (D (m + 1)).pure cb #[] = (D (m + 1)).pure cb₂ #[] := by
    simp only [cb, cb₂]
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list, app_nil_r]
  have gdF : ∀ cb l a, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list l) a (.atom "true") cb =
      Erlang.lists.«foldl_1/3» (D (m + 2)) (.function false "Elixir.Module.Types.Descr"
        "-map_update_get_domains/5-fun-0-" 2 #[dnf, .atom "true", cb]) (.tuple #[.atom "false", .nil, .nil, a])
        (Term.list l) := fun cb l a => by
    simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind, foldl_fun]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₂ ⊢
  simp only [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», minus_nil, minus_nil0, app_nil_l, app_nil0,
    app_nil_r, append_list, Lynx.Except.ok_bind] at h₂ ⊢
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") cb₂ = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") cb₂ with
    | error e => rcases hmd with rfl | rfl | rfl <;> simp [cb₂, h, minus_nil, minus_nil0, app_nil_l, app_nil0, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Erlang.erlang.«not/1», Lynx.Term.isMember] at h₂
    | ok H => exact ⟨H, rfl⟩
  have hH' := hH
  rw [gdF, foldl1_list_append] at hH'
  obtain ⟨X, hX, hXH⟩ := bind_ok hH'
  have hDr : ∀ k ∈ Dr, ∃ s, k = .atom s := fun k mk => hD k (List.mem_append_left _ mk)
  have hDo : ∀ k ∈ Do, ∃ s, k = .atom s := fun k mk => hD k (List.mem_append_right _ mk)
  obtain ⟨G, hG, rG⟩ := gd_exPR (m + 1) dnf (.atom "true") cb cb₂ hcb Dr hDr
    ⟨_, _, [], [], [], [], _, rfl, rfl, by simp⟩ hX
  obtain ⟨g, g', V₁, M₁, VX, MX, a₁, rfl, rfl, at₁⟩ := rG
  obtain ⟨G', hG', rG'⟩ := gd_exPR (m + 1) dnf (.atom "true") cb cb₂ hcb Do hDo
    (x := .tuple #[.atom "false", .nil, .nil, a₁]) ⟨_, _, [], [], VX, MX, _, rfl, rfl, by simp⟩ hXH
  obtain ⟨g₂, gH, V₂, M₂, VH, MH, a₂, rfl, rfl, at₂⟩ := rG'
  rw [← gdF] at hG hG'
  have sh := gd_append_rel (m + 1) dnf (.map []) (.atom "true") cb cb₂ hcb Dr Do hH hG hG'
  obtain ⟨g₃, V₃, M₃, a₃, b₃, e₃, hx₃, -⟩ := sh
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₃
  obtain ⟨rfl, eV, eM, rfl⟩ := e₃
  obtain rfl := list_inj eV
  obtain rfl := list_inj eM
  obtain ⟨g0, v0, mi0, w0, e0', gb₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e0'
  obtain ⟨rfl, -⟩ := e0'
  have hx₄ : VH = V₂ ++ V₁ ∧ MH = M₂ ++ M₁ ∧
      ((g₂ = .atom "true" ∧ gH = .atom "true") ∨ (g₂ = .atom "false" ∧ gH = g)) := by
    rcases hx₃ with ⟨rfl, e₄⟩ | ⟨rfl, e₄⟩ <;>
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₄ <;>
      obtain ⟨rfl, e₅, e₆, -⟩ := e₄ <;> exact ⟨list_inj e₅, list_inj e₆, by simp⟩
  clear hx₃
  obtain ⟨rfl, rfl, hgg⟩ := hx₄
  obtain ⟨E₂, hE₂⟩ : ∃ E, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (M₂ ++ M₁)) =
        .ok E := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (M₂ ++ M₁)) with
    | error e => rcases hmd with rfl | rfl | rfl <;> simp [cb₂, h, hH, gnil, minus_nil, minus_nil0, app_nil_l, app_nil0, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Erlang.erlang.«not/1», Lynx.Term.isMember] at h₂
    | ok E => exact ⟨E, rfl⟩
  obtain ⟨E₁, hE₁⟩ := map_suffixPR _ _ _ _ M₂ M₁ hE₂
  obtain ⟨gH0, vH0, mH0, wH0, eH0, gbH, -⟩ := gd_bool (m + 1) _ _ _ _ _ hH
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at eH0
  obtain ⟨rfl, -⟩ := eH0
  have hfound : Lynx.Except.orElse (.ok g) (.ok g₂) true = Lynx.Except.orElse (.ok gH) (.ok (.atom "false")) true := by
    rcases hgg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rcases gb₁ with h3 | h3 <;> rw [h3] <;> rfl
  have atV : ∀ x ∈ V₁ ++ V₂, ∃ s, x = .atom s := fun x mx => by
    rcases List.mem_append.mp mx with mx | mx
    · exact at₁ x (List.mem_append_left _ mx)
    · exact at₂ x (List.mem_append_left _ mx)
  have hU := usort_swapPR V₁ V₂ atV
  have hE : (V₁ ++ V₂).isEmpty = (V₂ ++ V₁).isEmpty := by
    cases V₁ <;> cases V₂ <;> simp
  rcases hmd with rfl | rfl | rfl
  all_goals
    simp [cb, cb₂, hH, hG, hG', gnil, minus_nil, minus_nil0, app_nil_l, app_nil0, hE₁, hE₂, append_list, app_nil_r, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
      Lynx.Except.andAlso, Erlang.erlang.«not/1», Lynx.Term.isMember] at h₂ ⊢
  all_goals
    rw [hfound]
    simp only [eqnilPR, hU, hE] at h₂ ⊢
    rcases gbH with rfl | rfl
  all_goals
    generalize (Dr ++ Do).isEmpty = b₁ at h₂ ⊢
    generalize (V₂ ++ V₁).isEmpty = b₂ at h₂ ⊢
    cases b₁ <;> cases b₂
  all_goals
    simp [Lynx.Except.andAlso, Lynx.Except.orElse] at h₂ ⊢
    simp only [bind, Except.bind] at h₂ ⊢
    repeat' (split at h₂ <;> (try (cases h₂; done)) <;> (try simp only [*]))
  all_goals
    first
      | (obtain ⟨p, hp₁, hp₂⟩ := nk_splitPR m _ dnf _ _ _ _ _ _ _ (by assumption)
         obtain ⟨n₁, hn₁, rel₁⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "true") (.atom "true") (boolAtom st)
            (.atom "true") (Or.inl rfl) (by cases st <;> simp [boolAtom]) rs (fun a _ => hk _ a)
            (x := .tuple #[a₂, _, E₁, .atom "true"]) ⟨_, _, _, _, _, Bool.true, rfl, rfl⟩ hp₁
         rw [hn₁]
         obtain ⟨n₂, hn₂, rel₂⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "false") (.atom "true") (boolAtom st) _
           (Or.inr rfl) (by cases st <;> simp [boolAtom]) os (fun a _ => hk _ a) rel₁ hp₂
         try (have hv := nk_nilPR m _ dnf _ _ _ _ _ _ (by assumption); subst hv)
         obtain ⟨x1, x2, e, e', f', fl, rfl, he⟩ := rel₂
         simp only [hn₂]
         simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
         obtain ⟨rfl, rfl, rfl, rfl⟩ := he
         simp only [*]
         first | exact ⟨_, _, _, _, rfl⟩ | simp)
      | (obtain ⟨p, hp₁, hp₂⟩ := nk_splitPR m _ dnf _ _ _ _ _ _ _ (by assumption)
         obtain ⟨n₁, hn₁, rel₁⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "true") (.atom "true") (boolAtom st)
            (.atom "true") (Or.inl rfl) (by cases st <;> simp [boolAtom]) rs (fun a _ => hk _ a)
            (x := .tuple #[a₂, _, E₁, .atom "false"]) ⟨_, _, _, _, _, Bool.false, rfl, rfl⟩ hp₁
         rw [hn₁]
         obtain ⟨n₂, hn₂, rel₂⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "false") (.atom "true") (boolAtom st) _
           (Or.inr rfl) (by cases st <;> simp [boolAtom]) os (fun a _ => hk _ a) rel₁ hp₂
         try (have hv := nk_nilPR m _ dnf _ _ _ _ _ _ (by assumption); subst hv)
         obtain ⟨x1, x2, e, e', f', fl, rfl, he⟩ := rel₂
         simp only [hn₂]
         simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
         obtain ⟨rfl, rfl, rfl, rfl⟩ := he
         simp only [*]
         first | exact ⟨_, _, _, _, rfl⟩ | simp)

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at the split of a gradual key type runs on every static map type of a group (`g_static_gs_exPR`): the
run at the static split requiring its atoms and kinds runs over the levels, and the one at the split follows it. -/

/-- `map_update_named_key/5` runs only with a boolean build flag. -/
theorem nk_bo_boolPR {d : Dispatcher} {dnf key op bo ov r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bo ov = .ok r) : ∃ b : Bool, bo = boolAtom b := by
  unfold Elixir.Module.Types.Descr.«map_update_named_key/5» at h
  split at h
  · exact ⟨Bool.false, rfl⟩
  · exact ⟨Bool.true, rfl⟩
  · exact ⟨Bool.true, rfl⟩
  · cases h

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `map_update_static/5` deleting at the split of a gradual key type runs on a map whose map field is a field of the
group. -/
theorem g_static_gs_exPR {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Os : List String} {ng : Term} {Ds Do : List String}
    (gs : GSplit rk Os ng Ds Do) {md : String} (hmd : Mode md) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res := by
  obtain ⟨ob, -, -, -, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.opsU.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.dopsU.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M' → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i (by omega)).restrict id id id (by omega)
  have opsU : ∀ S i, i < M' → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (opsA S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have hDs : ∀ s ∈ Ds ++ Do, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := gs.ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  have hD : ∀ d ∈ Ds.map Term.atom ++ Do.map Term.atom, ∃ s, d = .atom s := fun d md' => by
    rcases List.mem_append.mp md' with md' | md' <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp md' <;> exact ⟨s, rfl⟩
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb gs.ok
  have kkR : ∀ kk : Nat, (ng = .atom "nil" → kk = 0) → (∀ N', ng = .map N' → ∀ R : List Term,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (k + 4 + 6)) (.map N') b = .ok (Term.list R) →
        kk = R.length) → kk = R₀.length := by
    intro kk h0 hR
    rcases gs.ok.hneg with e | ⟨N', e⟩
    · subst e; rw [h0 rfl]
      have := rR₀ 0
      simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
      cases R₀ with
      | nil => rfl
      | cons _ _ => simp [Term.list] at this
    · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
  -- The named keys read the old fields of the lines with boolean flags.
  have hk : ∀ lines : List Term, (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) →
      2 * fcost lines ≤ M' → ∀ (bo : Term) (a : String) (r : Term),
      Elixir.Module.Types.Descr.«map_update_named_key/5» (D (k + 8 + 1)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) bo (.atom "true") =
        .ok r → ∃ (ba : List Term) (t : Term) (o : Bool), r = .tuple #[Term.list ba, .tuple #[t, boolAtom o]] := by
    intro lines hl hc bo a r h
    obtain ⟨bd, rfl⟩ := nk_bo_boolPR h
    obtain ⟨ba, Fo, rb, hF, -⟩ := dg_hk_del ob' mz obT' mono inB subB sub opsU cv resp (n := k + 4 + 2) (by omega)
      hmd lines hl hc bd a
    rw [show k + 8 + 1 = k + 4 + 2 + 3 by omega, rb] at h
    obtain ⟨t, o, rfl, -⟩ := hF
    cases h
    exact ⟨ba, t, o, rfl⟩
  obtain ⟨res', rs', -⟩ := upd_staticGBW ob' esem jops jsem
      (Q := fun _ _ => True) (s := gsT rk Os ng Ds Do) (op := cOp (.map []) Bool.true md) (f₁ := .atom "true")
      (f₂ := boolAtom st) gs.na (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        have hc2 : 2 * fcost lines ≤ M' := by
          have := hMk R₀ rR₀; unfold updBoundBW at this; omega
        rcases gs.ok.hneg with rfl | ⟨N', rfl⟩
        · have hna : "atom" ∉ Ds ++ Do := fun mm => by
            obtain ⟨N', e⟩ := gs.ok.hatom.mp (List.mem_map_of_mem mm); cases e
          obtain ⟨T, Y, er, f, run, -⟩ := upd_dnf_nil_delBW ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd st b lines hl hne (rk ++ Os) (Ds ++ Do) hDs hna (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR 0 (fun _ => rfl) (fun N' e => by cases e)]; unfold updBoundBW; omega)
          simp only [splitT, List.map_append] at run
          obtain ⟨T', Y', er', f', run'⟩ := dnf_nil_exPR (k + 8) b (Term.list lines) rk Os _ _ hD _ md hmd st
            (hk lines hl hc2) run
          exact ⟨T', Y', er', f', run', trivial⟩
        · obtain rfl := gs.os N' rfl
          have hat : "atom" ∈ Ds ++ Do := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (gs.ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨-, ks', hR', hks', lnKS⟩ := hneg N' rfl
          obtain ⟨T, Y, er, f, run, -⟩ := upd_dnf_negreq_delBW ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd st b fb lines hl hne sbd N' (gs.na N' rfl) ks' hR' hks' lnKS rk (gs.rk N' rfl)
            (Ds ++ Do) hDs hat (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR ks'.length (fun e => by cases e) (fun N'' e R hR'' => by
                cases e
                have := list_inj (Except.ok.inj (hR''.symm.trans hR'))
                rw [this]; simp)]; simp only [List.append_nil]; unfold updBoundBW; omega)
          simp only [splitT, List.map_append] at run
          obtain ⟨T', Y', er', f', run'⟩ := dnf_neg_exPR (k + 8) b (Term.list lines) rk N' _ _ hD _ md hmd st
            (hk lines hl hc2) ks' hR' run
          exact ⟨T', Y', er', f', run', trivial⟩)
  exact ⟨res', rs'⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The maps of deleting at the split of a gradual key type, exactly (`g_static_drsPR`): those `DRS` gives of the static
split of the shapes related to it, over the maps of the field. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `map_update_static/5` deleting at a split related to a static split of the shapes, on a map whose map field is a
field of the group: when the field holds maps, the maps of the result are exactly those `DRS` gives. -/
theorem g_static_drsPR {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {rs A' : List String}
    (hp : (neg = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, neg = .map N ∧ rs = [] ∧ A' = A)) {md : String}
    (hmd : Mode md)
    {M' : Nat} (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (cOp (.map []) Bool.true md) (.atom "true") st₁ =
        .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ → RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) s (cOp (.map []) Bool.true md) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    (∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) → MapsYL (F M') Ty (TDen Nd Ty) Y
      (DRS (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rs neg Ds A' md) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.opsU.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.dopsU.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M' → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i (by omega)).restrict id id id (by omega)
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  have nn : ∀ x, ¬TDen Nd Ty (.map []) x := fun x => gdw_none sp.gc x
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  obtain ⟨rs₀, ok₀⟩ : ∃ rs₀ : List Term, SplitOk rs₀ neg (Ds.map Term.atom) := by
    rcases hsf with ⟨-, ok⟩ | ⟨N', -, ok, -, -⟩
    · exact ⟨_, ok⟩
    · exact ⟨_, ok⟩
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb ok₀
  have hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s := by
    intro N' e
    rcases hsf with ⟨e', -⟩ | ⟨N'', e', -, na, -⟩
    · rw [e] at e'; cases e'
    · rw [e] at e'; cases e'; exact na
  have kkR : ∀ kk : Nat, (neg = .atom "nil" → kk = 0) → (∀ N', neg = .map N' → ∀ R : List Term,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (k + 4 + 6)) (.map N') b = .ok (Term.list R) →
        kk = R.length) → kk = R₀.length := by
    intro kk h0 hR
    rcases ok₀.hneg with e | ⟨N', e⟩
    · subst e; rw [h0 rfl]
      have := rR₀ 0
      simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
      cases R₀ with
      | nil => rfl
      | cons _ _ => simp [Term.list] at this
    · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
  have cvF : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
      (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
  obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem
      (Q := fun Mx Y => MapsYL (F M') Ty (TDen Nd Ty) Y (DRS (TDen Nd Ty) Mx rs neg Ds A' md))
      (s := splitT (A.map Term.atom) neg (Ds.map Term.atom)) (op := cOp (.map []) Bool.true md) (f₁ := .atom "true")
      (f₂ := boolAtom Bool.true) hNa (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        rcases hsf with ⟨rfl, ok⟩ | ⟨N', rfl, ok, na, hA⟩
        · have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
            obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
          have hna : "atom" ∉ Ds := fun mm => by
            obtain ⟨N', e⟩ := ok.hatom.mp (List.mem_map_of_mem mm); cases e
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_nil_delBW ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd Bool.true b lines hl hne A Ds hDs hna (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR 0 (fun _ => rfl) (fun N' e => by cases e)]; unfold updBoundBW; omega)
          obtain ⟨rfl, rfl⟩ : rs = A ∧ A' = [] := by
            rcases hp with ⟨-, h⟩ | ⟨N', e, -⟩
            · exact h
            · cases e
          refine ⟨T, Y, er, f, run, MapsYL.congr hY fun w => ⟨fun h => ⟨Dm, mDm, Or.inl h⟩, ?_⟩⟩
          rintro ⟨Dm', mDm', h | ⟨a, ma, -⟩⟩
          · exact del_mono nn (fun u h => h) hmd ok ok (fun N' e => by cases e) (fun κ h => h) mDm' mDm h
          · simp at ma
        · obtain ⟨-, ks, hR, hks, lnKS⟩ := hneg N' rfl
          have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
            obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
          have hat : "atom" ∈ Ds := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_negreq_delBW ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd Bool.true b fb lines hl hne sbd N' na ks hR hks lnKS A hA Ds hDs hat (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR ks.length (fun e => by cases e) (fun N'' e R hR' => by
                cases e
                have := list_inj (Except.ok.inj (hR'.symm.trans hR))
                rw [this]; simp)]; unfold updBoundBW; omega)
          obtain ⟨rfl, rfl⟩ : rs = [] ∧ A' = A := by
            rcases hp with ⟨e, -⟩ | ⟨N'', e, h⟩
            · cases e
            · exact h
          refine ⟨T, Y, er, f, run, MapsYL.congr hY fun w => ⟨fun h => ⟨Dm, mDm, h⟩, ?_⟩⟩
          rintro ⟨Dm', mDm', h | h⟩
          · exact Or.inl (del_mono (rs₁ := []) (rs₂ := []) nn (fun u h => h) hmd ok ok (fun _ _ => rfl) (fun κ h => h) mDm' mDm h)
          · exact Or.inr h)
  rw [cvF] at hres
  intro ex
  simp only [boolAtom, ↓reduceIte] at rs'
  rcases static_split_rel (k + 8) (.map X) s (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) st
      (.atom "true") (fun bdd dnf r₁ r₂ h₁ h₂ => HR (k + 8) bdd dnf st (.atom "true") h₁ h₂) h rs' with
    rfl | ⟨_, bd, _, _, _, _, _, e₁, rfl⟩
  · rcases hres with ⟨e, -⟩ | ⟨T', Y', er', f', e, -, hQ⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact hQ
  · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e₁
    obtain ⟨-, rfl, -⟩ := e₁
    rcases hres with ⟨e, -⟩ | ⟨T', Y', er', f', e, -, hQ⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact hQ

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at the split of a gradual key type on a part of a map type of a group: the run exists
(`g_type_gs_exPR`), and its maps are exactly those `DRS` gives (`g_type_drsPR`). -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `g_static_drsPR` on the top type or a static map type of the group. -/
theorem g_type_drsPR {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {rs A' : List String}
    (hp : (neg = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, neg = .map N ∧ rs = [] ∧ A' = A)) {md : String}
    (hmd : Mode md) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (cOp (.map []) Bool.true md)
        (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s (cOp (.map []) Bool.true md) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    (∃ u, MOfUK Nd Ty Z u) → MapsYL (F M') Ty (TDen Nd Ty) Y (DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs neg Ds A' md) := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at h
    have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    rw [mOf_fieldUK (Or.inl ⟨rfl, rfl⟩)]
    exact g_static_drsPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) hsf hp hmd
      hM' (fun R hR => hMk _ R hb hR) HR hm st h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      rw [mOf_fieldUK (Or.inr ⟨B, rfl, hb⟩)]
      exact g_static_drsPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        hsf hp hmd hM' (fun R hR => hMk _ R hb hR) HR hm st h
    | none =>
      intro ⟨u, b, hZb, _⟩
      rcases hZb with ⟨e, -⟩ | ⟨B', e, hb'⟩
      · cases e
      · cases e; rw [hb] at hb'; cases hb'

/-- `g_static_gs_exPR` on the top type or a static map type of the group. -/
theorem g_type_gs_exPR {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String}
    (gs : GSplit rk Os ng Ds Do) {md : String} (hmd : Mode md) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    obtain ⟨res, h⟩ := g_static_gs_exPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) gs hmd
      hM' (fun R hR => hMk _ R hb hR) hm st
    refine ⟨res, ?_⟩
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk]
    exact h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      exact g_static_gs_exPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        gs hmd hM' (fun R hR => hMk _ R hb hR) hm st
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
      simp [getMapKeys_single, hb]

end

end Elixir.STTDescrProofsTest.Nest
