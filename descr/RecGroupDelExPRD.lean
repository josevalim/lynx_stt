module

public import Erlang.program
public import RecDepth
public import MapPutGradualKeys
public import MapUpdateKeep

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
  repeat' (split at h₂ <;> (try (cases h₂; done)))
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
    simp only [pure, Except.pure, Except.ok.injEq] at h₂ ⊢
    subst h₂; exact ⟨a, rfl, hab⟩
  | x :: l, a, b, r₂, hq, hab, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₂ ⊢
    simp only [] at h₂ ⊢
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
  simp [he, hu, boolAtom, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Term.isMember, Erlang.erlang.«not/1»] at h₂ ⊢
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
        simp [Erlang.erlang.«==/2»]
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
    | nil => simp [Erlang.lists.«map/2», Erlang.erlang.«is_function/2», Erlang.lists.«map_1/2»]
    | cons x xs =>
      rw [Erlang.lists.«map_1/2».eq_def]
      simp [Erlang.lists.«map/2», Erlang.erlang.«is_function/2»]
  intro A B r h
  rw [e] at h ⊢
  induction A generalizing r with
  | nil => exact ⟨r, h⟩
  | cons x xs ih =>
    rw [List.cons_append, Erlang.lists.«map_1/2».eq_def] at h
    simp only [] at h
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
  rw [r₁, r₂, sak_uniq s₁ s₂ (fun x => by rw [m₁, m₂]; simp only [List.mem_append]; exact Or.comm)]

theorem eqnilPR (l : List Term) : Term.equal ((Term.list l).fuel .nil) (Term.list l) .nil = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons x xs => simp [Term.list]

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
    simp [cb, hH, hG, hG', gnil, hE₁, hE₂, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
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
    simp [Lynx.Except.orElse] at h₂ ⊢
    simp only [bind, Except.bind] at h₂ ⊢
    repeat' (split at h₂ <;> (try (cases h₂; done)))
  all_goals
    first
      | (obtain ⟨n₁, hn₁, rel₁⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "true") (.atom "true") (boolAtom st)
            (.atom "true") (Or.inl rfl) (by cases st <;> simp [boolAtom]) rk (fun a _ => hk _ a)
            (x := .tuple #[a₂, _, E₁, .atom "true"]) ⟨_, _, _, _, _, Bool.true, rfl, rfl⟩ (by with_reducible assumption)
         rw [hn₁]
         obtain ⟨n₂, hn₂, rel₂⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "false") (.atom "false") (boolAtom st) _
           (Or.inr rfl) (by cases st <;> simp [boolAtom]) k1 (fun a _ => hk _ a) rel₁ (by with_reducible assumption)
         obtain ⟨x1, x2, e, e', f', fl, rfl, he⟩ := rel₂
         simp only [hn₂]
         simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
         obtain ⟨rfl, rfl, rfl, rfl⟩ := he
         simp only [*]
         first | exact ⟨_, _, _, _, rfl⟩ | simp)
      | (obtain ⟨n₁, hn₁, rel₁⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "true") (.atom "true") (boolAtom st)
            (.atom "true") (Or.inl rfl) (by cases st <;> simp [boolAtom]) rk (fun a _ => hk _ a)
            (x := .tuple #[a₂, _, E₁, .atom "false"]) ⟨_, _, _, _, _, Bool.false, rfl, rfl⟩ (by with_reducible assumption)
         rw [hn₁]
         obtain ⟨n₂, hn₂, rel₂⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "false") (.atom "false") (boolAtom st) _
           (Or.inr rfl) (by cases st <;> simp [boolAtom]) k1 (fun a _ => hk _ a) rel₁ (by with_reducible assumption)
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
    simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3»]
  have gdF : ∀ cb l a, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list l) a (.atom "true") cb =
      Erlang.lists.«foldl_1/3» (D (m + 2)) (.function false "Elixir.Module.Types.Descr"
        "-map_update_get_domains/5-fun-0-" 2 #[dnf, .atom "true", cb]) (.tuple #[.atom "false", .nil, .nil, a])
        (Term.list l) := fun cb l a => by
    simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind, foldl_fun]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₂ ⊢
  simp only [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»,
    app_nil_r, append_list, Lynx.Except.ok_bind] at h₂ ⊢
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") cb₂ = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") cb₂ with
    | error e => rcases hmd with rfl | rfl | rfl <;> simp [cb₂, h, minus_nil, minus_nil0, app_nil0, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Erlang.erlang.«not/1», Lynx.Term.isMember] at h₂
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
    | error e => rcases hmd with rfl | rfl | rfl <;> simp [cb₂, h, hH, gnil, minus_nil, minus_nil0, app_nil0, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Erlang.erlang.«not/1», Lynx.Term.isMember] at h₂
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
    simp [cb, cb₂, hH, hG, hG', gnil, minus_nil, minus_nil0, app_nil_l, app_nil0, hE₁, hE₂, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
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
    simp [Lynx.Except.orElse] at h₂ ⊢
    simp only [bind, Except.bind] at h₂ ⊢
    repeat' (split at h₂ <;> (try (cases h₂; done)))
  all_goals
    first
      | (obtain ⟨p, hp₁, hp₂⟩ := nk_splitPR m _ dnf _ _ _ _ _ _ _ (by with_reducible assumption)
         obtain ⟨n₁, hn₁, rel₁⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "true") (.atom "true") (boolAtom st)
            (.atom "true") (Or.inl rfl) (by cases st <;> simp [boolAtom]) rs (fun a _ => hk _ a)
            (x := .tuple #[a₂, _, E₁, .atom "true"]) ⟨_, _, _, _, _, Bool.true, rfl, rfl⟩ hp₁
         rw [hn₁]
         obtain ⟨n₂, hn₂, rel₂⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "false") (.atom "true") (boolAtom st) _
           (Or.inr rfl) (by cases st <;> simp [boolAtom]) os (fun a _ => hk _ a) rel₁ hp₂
         try (have hv := nk_nilPR m _ dnf _ _ _ _ _ _ (by with_reducible assumption); subst hv)
         obtain ⟨x1, x2, e, e', f', fl, rfl, he⟩ := rel₂
         simp only [hn₂]
         simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
         obtain ⟨rfl, rfl, rfl, rfl⟩ := he
         simp only [*]
         first | exact ⟨_, _, _, _, rfl⟩ | simp)
      | (obtain ⟨p, hp₁, hp₂⟩ := nk_splitPR m _ dnf _ _ _ _ _ _ _ (by with_reducible assumption)
         obtain ⟨n₁, hn₁, rel₁⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "true") (.atom "true") (boolAtom st)
            (.atom "true") (Or.inl rfl) (by cases st <;> simp [boolAtom]) rs (fun a _ => hk _ a)
            (x := .tuple #[a₂, _, E₁, .atom "false"]) ⟨_, _, _, _, _, Bool.false, rfl, rfl⟩ hp₁
         rw [hn₁]
         obtain ⟨n₂, hn₂, rel₂⟩ := nk_exPR (m + 2) (m + 1) rfl dnf _ (.atom "false") (.atom "true") (boolAtom st) _
           (Or.inr rfl) (by cases st <;> simp [boolAtom]) os (fun a _ => hk _ a) rel₁ hp₂
         try (have hv := nk_nilPR m _ dnf _ _ _ _ _ _ (by with_reducible assumption); subst hv)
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

end Elixir.STTDescrProofsTest.Nest
