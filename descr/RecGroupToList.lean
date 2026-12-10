module

public import Erlang.program
public import RecGroupMapGetLaws
public import RecGroupKeyGrad
public import RecGroupDeleteLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_to_list/2` on the static types of a group, for any recursive node.

The values at the keys come from the leveled classes of the fold of `map_dnf_fetch_static/2` (as `map_fetch_key/2`),
inside the semantic class `Ty`; the pairs `tuple/1` builds from them are maps over `Ty`, in the class `Tp` one up; the
accumulated pairs climb a second chain of leveled classes (`tl_chain`), one level per optimized union, whose top class
`TyH` has exact checks, and the lists of the result are maps over `TyH`, in the class `TpH` one up. -/

section
variable {A E : Term → Prop} {V : Type} {den den' : Term → V → Prop} {K : Nat} {S : List (Term × Term)}

/-- Optimized unions keep their result class under a change of semantics agreeing on the classes involved. -/
theorem OptUAt.congrDenTL (ou : OptUAt A A E V den K S) (h : ∀ {x}, (A x ∨ E x) → ∀ v, den x v ↔ den' x v) :
    OptUAt A A E V den' K S where
  opt_unionU := fun {a b} pa pb => by
    obtain ⟨c, hc, run, sem⟩ := ou.opt_unionU pa pb
    refine ⟨c, hc, run, fun v => ?_⟩
    rw [← h (Or.inr hc), sem, h (Or.inl pa), h (Or.inl pb)]

end

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {v : Term} (hn : VarOf S v)
  (dis : ArgsDistinct A v)
include env hn dis

/-- A chain of leveled classes of nested types over a group whose optimized unions climb one level, from a given depth
on, with a top class at any level. -/
theorem tl_chain {L : List Term} {N : Nat} (g : GroupOk (groupNodes k S A v) L N 3)
    (no : NodesOk FunTop (groupNodes k S A v) L N nodeExp) (d c₁ J : Nat) (hc₁ : d + 1 ≤ c₁) :
    ∃ (Kh KH KpH cJ : Nat) (H : Nat → Term → Prop),
      SPkg (FA (groupNodes k S A v) L N d) (groupNodes k S A v)
        (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N cJ) nodeExp KH ∧
      SPkg (FA (groupNodes k S A v) L N d) (groupNodes k S A v)
        (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (cJ + 1)) nodeExp KpH ∧
      c₁ ≤ cJ ∧
      (∀ {j a}, H j a → H (j + 1) a) ∧
      (∀ {a}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N c₁ a → H 0 a) ∧
      (∀ {j a}, H j a → TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N cJ a) ∧
      ∀ j, j < J → OptUAt (H j) (H j) (H (j + 1)) GW
        (gdw (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N cJ) (groupNodes k S A v) nodeExp) Kh [] := by
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA g no acov d
  have tdo := td_opt_union g no fo (group_mfx env hn g) (env_covers env hn)
  let Bf : Nat → Nat := fun dd => (tdo dd).choose
  let Kf : Nat → Nat := fun dd => (tdo dd).choose_spec.choose
  have hBf : ∀ dd, dd + (d + 1) ≤ Bf dd := fun dd => (tdo dd).choose_spec.choose_spec.1
  have hops : ∀ dd S', OptUAt (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N dd)
      (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N dd)
      (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (Bf dd)) GW
      (gdw (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (Bf dd)) (groupNodes k S A v) nodeExp)
      (Kf dd) S' := fun dd => (tdo dd).choose_spec.choose_spec.2
  let c : Nat → Nat := fun i => Nat.rec c₁ (fun _ b => Bf b) i
  have c_succ : ∀ i, c (i + 1) = Bf (c i) := fun _ => rfl
  have c_le : ∀ i j, i ≤ j → c i ≤ c j := by
    intro i j le
    induction le with
    | refl => exact Nat.le_refl _
    | @step m _ ih => rw [c_succ]; have := hBf (c m); omega
  have c_ge : ∀ i, c₁ ≤ c i := fun i => c_le 0 i (Nat.zero_le _)
  let H : Nat → Term → Prop := fun j => TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (c (min j J))
  obtain ⟨KH, spH⟩ := spkg_FA g no acov d (c J - (d + 1))
  obtain ⟨KpH, spH'⟩ := spkg_FA g no acov d (c J - (d + 1) + 1)
  have e₁ : d + 1 + (c J - (d + 1)) = c J := by have := c_ge J; omega
  have e₂ : d + 1 + (c J - (d + 1) + 1) = c J + 1 := by have := c_ge J; omega
  rw [e₁] at spH
  rw [e₂] at spH'
  have gcJ := spH.gc
  have each : ∀ j, ∃ Kj, j < J → OptUAt (H j) (H j) (H (j + 1)) GW
      (gdw (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (c J)) (groupNodes k S A v) nodeExp) Kj [] := by
    intro j
    by_cases hj : j < J
    · obtain ⟨K₁, gc₁⟩ := fo.gc (c (j + 1)) (by have := c_ge (j + 1); omega)
      have ou := hops (c j) []
      rw [← c_succ] at ou
      have sub : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (c (j + 1)) x →
          TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (c J) x :=
        fun h => td_mono (c_le (j + 1) J (by omega)) h
      have e₃ : min j J = j := by omega
      have e₄ : min (j + 1) J = j + 1 := by omega
      refine ⟨Kf (c j), fun _ => ?_⟩
      show OptUAt (TD _ _ _ _ (c (min j J))) (TD _ _ _ _ (c (min j J))) (TD _ _ _ _ (c (min (j + 1) J))) GW _ _ []
      rw [e₃, e₄]
      refine ou.congrDenTL fun {x} hx w => ?_
      have hx' : TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (c (j + 1)) x := by
        rcases hx with hx | hx
        · exact td_mono (c_le _ _ (Nat.le_succ j)) hx
        · exact hx
      exact gdw_transferA gc₁ gcJ sub hx' w
    · exact ⟨0, fun h => absurd h hj⟩
  obtain ⟨Kh, hKh⟩ := bound_upto (fun j Kj => j < J → OptUAt (H j) (H j) (H (j + 1)) GW
      (gdw (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (c J)) (groupNodes k S A v) nodeExp) Kj [])
    (fun le h hj => (h hj).restrict id id id le) each J
  refine ⟨Kh, KH, KpH, c J, H, spH, spH', c_ge J, fun {j a} h => td_mono (c_le _ _ (by omega)) h,
    fun {a} h => ?_, fun {j a} h => td_mono (c_le _ _ (by omega)) h, fun j hj => hKh j (by omega) hj⟩
  show TD _ _ _ _ (c (min 0 J)) a
  rw [Nat.zero_min]
  exact h

end

/-! Semantics of the key types of kinds and atoms over a class. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty nodeExp K)
include gc

theorem atomT_tdenG (s : String) (k : GW) : TDen Nd Ty (atomT s) k ↔ k.1 = .atm (.atom s) := by
  rw [TDen, atomT, single_gdw gc]
  obtain ⟨v, hv⟩ := k
  cases v <;> simp [gptW, gpoint, dn_atom, amemV, mapLookup]

theorem dkdT_atomG (k : GW) (h : gvNameKG k.1 = "atom") : TDen Nd Ty (dkdT "atom") k := by
  simp only [dkdT, Elixir.Module.Types.Descr.«domain_key_to_descr/1», Elixir.Module.Types.Descr.«atom/0», pure, Except.pure]
  rw [TDen, gdw_map_iff gc]
  obtain ⟨v, hv⟩ := k
  cases v <;> simp_all [gvNameKG, gptW, gpoint, dkdT, Elixir.Module.Types.Descr.«domain_key_to_descr/1»,
    Elixir.Module.Types.Descr.«atom/0», mapLookup, dn_atom, amemV]

/-- The type of the keys of a kind, by kind. -/
def dkdTabTL : Fin 11 → Term
  | 0 => .map [(.atom "bitmap", .integer 1)]
  | 1 => .map [(.atom "bitmap", .integer 2)]
  | 2 => .map [(.atom "bitmap", .integer 16)]
  | 3 => .map [(.atom "fun", .tuple #[.atom "negation", .map []])]
  | 4 => .map [(.atom "bitmap", .integer 8)]
  | 5 => .map [(.atom "list", .tuple #[.integer 46675407, .atom "term", .atom "term"]), (.atom "bitmap", .integer 4)]
  | 6 => .map [(.atom "map", .tuple #[.integer 61102469, .atom "open", .nil])]
  | 7 => .map [(.atom "bitmap", .integer 32)]
  | 8 => .map [(.atom "bitmap", .integer 64)]
  | 9 => .map [(.atom "bitmap", .integer 128)]
  | 10 => .map [(.atom "tuple", .tuple #[.integer 61102469, .atom "open", .nil])]

omit gc in
theorem dkdT_tabTL : ∀ kk : Fin 11, dkdT (domKind kk) = dkdTabTL kk
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl

theorem dkdT_kindG (kk : Fin 11) (k : GW) (h : gvKindKG k.1 = domKind kk) : TDen Nd Ty (dkdT (domKind kk)) k := by
  rw [dkdT_tabTL]
  obtain ⟨v, hv⟩ := k
  match kk with
  | 0 =>
    have e : domKind 0 = "binary" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      obtain rfl : i = 0 := bitKind_inj hi (by omega) (h.trans rfl)
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf]; try decide
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 1 =>
    have e : domKind 1 = "bitstring_no_binary" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      obtain rfl : i = 1 := bitKind_inj hi (by omega) (h.trans rfl)
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf]; try decide
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 2 =>
    have e : domKind 2 = "float" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      obtain rfl : i = 4 := bitKind_inj hi (by omega) (h.trans rfl)
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf]; try decide
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 3 =>
    have e : domKind 3 = "fun" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      exact absurd (h ▸ bitKind_mem i) (by simp)
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 4 =>
    have e : domKind 4 = "integer" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      obtain rfl : i = 3 := bitKind_inj hi (by omega) (h.trans rfl)
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf]; try decide
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 5 =>
    have e : domKind 5 = "list" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      obtain rfl : i = 2 := bitKind_inj hi (by omega) (h.trans rfl)
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf]; try decide
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 6 =>
    have e : domKind 6 = "map" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      exact absurd (h ▸ bitKind_mem i) (by simp)
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 7 =>
    have e : domKind 7 = "pid" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      obtain rfl : i = 5 := bitKind_inj hi (by omega) (h.trans rfl)
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf]; try decide
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 8 =>
    have e : domKind 8 = "port" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      obtain rfl : i = 6 := bitKind_inj hi (by omega) (h.trans rfl)
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf]; try decide
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 9 =>
    have e : domKind 9 = "reference" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      obtain rfl : i = 7 := bitKind_inj hi (by omega) (h.trans rfl)
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf]; try decide
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]
  | 10 =>
    have e : domKind 10 = "tuple" := rfl
    rw [e] at h
    simp only [dkdTabTL]
    rw [TDen, gdw_map_iff gc]
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp only [gvKindKG] at h
      exact absurd (h ▸ bitKind_mem i) (by simp)
    | _ => (try simp [gvKindKG] at h) <;> simp [gptW, gpoint, mapLookup, dn_funTop, dn_map, dn_tuple, denO_top, dn_list, denL, isListTop, dn_fun, arityOf]

end

/-! The pairs of `map_to_list_static/3` over a class. -/

theorem foldl1_errB {m : Nat} (f : Term) (R : List Term → Term → Prop) (Q : Term → Prop) (e : Exception)
    (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a →
      (∃ a', R (pre ++ [x]) a' ∧ (D m).pure f #[x, a] = .ok a') ∨ (Q x ∧ (D m).pure f #[x, a] = .error e)) :
    ∀ (rest pre : List Term) acc, pre ++ rest = l → R pre acc →
      (∃ r, R (pre ++ rest) r ∧ Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r) ∨
        (∃ x ∈ rest, Q x ∧ Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .error e) := by
  intro rest
  induction rest with
  | nil => intro pre acc _ h; exact Or.inl ⟨acc, by simpa using h, by simp [Erlang.lists.«foldl_1/3»]⟩
  | cons x xs ih =>
    intro pre acc ex h
    rcases step pre x acc ⟨xs, ex⟩ h with ⟨a', h', run⟩ | ⟨q, run⟩
    · rcases ih (pre ++ [x]) a' (by simpa using ex) h' with ⟨r, hr, rest⟩ | ⟨y, my, q, rest⟩
      · refine Or.inl ⟨r, by simpa using hr, ?_⟩
        rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only at rest ⊢
        simp only [run, Lynx.Except.ok_bind]
        exact rest
      · refine Or.inr ⟨y, List.mem_cons_of_mem _ my, q, ?_⟩
        rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only at rest ⊢
        simp only [run, Lynx.Except.ok_bind]
        exact rest
    · refine Or.inr ⟨x, List.mem_cons_self, q, ?_⟩
      rw [Erlang.lists.«foldl_1/3».eq_def]
      simp only [run]
      rfl

/-- Folds whose steps, knowing the elements still to fold, either keep a relation or fail with an exception. -/
theorem foldl_errB {m : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (Q : Term → Prop)
    (e : Exception) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a →
      (∃ a', R (pre ++ [x]) a' ∧ (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') ∨
      (Q x ∧ (D m).pure (.function false mo nm 2 caps) #[x, a] = .error e)) (acc : Term) (h : R [] acc) :
    (∃ r, R l r ∧ Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r) ∨
      (∃ x ∈ l, Q x ∧ Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .error e) := by
  have run := foldl1_errB (.function false mo nm 2 caps) R Q e l step l [] acc (by simp) h
  have eq : Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) =
      Erlang.lists.«foldl_1/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) := by
    cases l with
    | nil => simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Erlang.lists.«foldl_1/3»]
    | cons x xs =>
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Term.list]
      rw [Erlang.lists.«foldl_1/3».eq_def]
  rw [eq]
  simpa using run

/-- Pairs of a value of each of two types. -/
def PairTL (Nd : List Term) (Ty : Term → Prop) (a b : Term) (w : GW) : Prop :=
  ∃ k x, w = gwTup [k, x] ∧ TDen Nd Ty a k ∧ TDen Nd Ty b x

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp TyH : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (trH : ∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd TyH x w)
include sp sp' mapC up tr trH

/-- Pairs of key and value types, as the pair function of `map_to_list/1` builds them, over a class. -/
theorem mtl_pairG {a b : Term} (ha : Ty a) (hb : Ty b) (m : Nat) :
    ∃ P, (D m).pure mtlF #[a, b] = .ok P ∧ Tp P ∧ ∀ w, TDen Nd TyH P w ↔ PairTL Nd Ty a b w := by
  obtain ⟨k, run, key⟩ := tuple_run [a, b] (by simp [staticFA sp.gc ha, staticFA sp.gc hb])
  have hl : ∀ e ∈ [a, b], Ty e := by simp [ha, hb]
  have tP : Tp (.map [(.atom "tuple", .tuple #[.integer k, .atom "closed", Term.list [a, b]])]) :=
    mapC ⟨_, rfl, descrC_leaf (Or.inr rfl) hl key⟩
  refine ⟨_, ?_, tP, fun w => ?_⟩
  · rw [mtlF, Erlang.program.«Elixir.Module.Types.Descr:-map_to_list/1-fun-0-/2».pure]
    simpa [Elixir.Module.Types.Descr.«-map_to_list/1-fun-0-/2»] using run
  rw [← trH tP]
  have hl' : ∀ e ∈ [a, b], Tp e := fun e me => up (hl e me)
  constructor
  · intro hw
    obtain ⟨u, rfl⟩ := tden_single_tuple sp' hw
    rw [tden_lit sp'.gc (Or.inr rfl) hl' u] at hw
    rcases u with _ | ⟨k', _ | ⟨x', _ | ⟨y, r⟩⟩⟩ <;> simp [InT] at hw
    exact ⟨k', x', rfl, (tr ha k').mpr hw.1, (tr hb x').mpr hw.2⟩
  · rintro ⟨k', x', rfl, h₁, h₂⟩
    rw [tden_lit sp'.gc (Or.inr rfl) hl' _]
    simp only [InT]
    exact ⟨(tr ha k').mp h₁, (tr hb x').mp h₂, trivial⟩

end

/-- Pairs of the domains of a tag with values, over a class. -/
def DomPairTL (Nd : List Term) (Ty : Term → Prop) (dl : List (Term × Term)) (w : GW) : Prop :=
  ∃ d v, (Term.atom d, v) ∈ dl ∧ d ∈ domainKinds ∧ (∃ x, TDen Nd Ty v x) ∧ PairTL Nd Ty (dkdT d) v w

/-- Pairs that a line of a map type contributes through its domains, over a class. -/
def LinePairsTL (Nd : List Term) (Ty : Term → Prop) (L : Term) (w : GW) : Prop :=
  ∃ (dl l : List (Term × Term)) (negs : List Term), L = .tuple #[fieldsTerm dl, fieldsTerm l, Term.list negs] ∧
    DomPairTL Nd Ty dl w

/-- The number of domains of a line. -/
def lineDomLenTL : Term → Nat
  | .tuple ⟨[f, _, _]⟩ => (domFields f).length
  | _ => 0

/-- The number of domains of lines. -/
def domCostTL (lines : List Term) : Nat := (lines.map lineDomLenTL).sum

theorem domCostTL_append (A C : List Term) : domCostTL (A ++ C) = domCostTL A + domCostTL C := by
  simp [domCostTL]

section
variable {Fn : Term → Prop} {Nd : List Term} {B Ty Tp TyH : Term → Prop} {K Kp Ke Kh J : Nat}
  {H : Nat → Term → Prop}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (trH : ∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd TyH x w)
  (tyB : ∀ {a}, B a → Ty a)
  (empB : ∀ {a}, B a → ∃ b : Bool, (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ v, ¬TDen Nd Ty a v))
  (kT : ∀ d ∈ domainKinds, Ty (dkdT d))
  (hmono : ∀ {j a}, H j a → H (j + 1) a) (inH : ∀ {a}, Tp a → H 0 a)
  (opsH : ∀ j, j < J → OptUAt (H j) (H j) (H (j + 1)) GW (gdw TyH Nd nodeExp) Kh [])
include sp sp' mapC up tr trH tyB empB kT hmono inH opsH

/-- `orddict:fold/3` of `map_to_list_static/3` over domains unites the pairs of their kinds and non-empty types, one
level per domain. -/
theorem dom_pairsG {M : Nat} (hM : Ke + Kh ≤ M) : ∀ (dl : List (Term × Term)),
    DomsV B dl → ∀ acc j, H j acc → j + dl.length ≤ J →
    ∃ acc', Erlang.orddict.«fold/3» (D (M + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-0-" 3 #[mtlF]) acc (fieldsTerm dl) = .ok acc' ∧
      H (j + dl.length) acc' ∧ ∀ w, TDen Nd TyH acc' w ↔ TDen Nd TyH acc w ∨ DomPairTL Nd Ty dl w
  | [], _, acc, j, ha, _ => ⟨acc, by rw [Erlang.orddict.«fold/3».eq_def]; simp [fieldsTerm, Term.list,
      Erlang.erlang.«is_function/2»], ha, fun w => by simp [DomPairTL]⟩
  | (k, v) :: rest, dv, acc, j, ha, hj => by
    obtain ⟨⟨d, rfl, md⟩, hv⟩ := dv.1 _ List.mem_cons_self
    have dv' : DomsV B rest := ⟨fun e me => dv.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp dv.2).2⟩
    have rT := (dkdT_run (t := .nil) (n := 0) md).1
    obtain ⟨eb, reb, seb⟩ := empB hv
    have step : ∃ a', Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-0-/4» (D M) mtlF (.atom d) v acc = .ok a' ∧
        H (j + 1) a' ∧ ∀ w, TDen Nd TyH a' w ↔ TDen Nd TyH acc w ∨
          ((∃ x, TDen Nd Ty v x) ∧ PairTL Nd Ty (dkdT d) v w) := by
      cases eb
      · obtain ⟨P, rP, tP, sP⟩ := mtl_pairG sp sp' mapC up tr trH (kT d md) (tyB hv) M
        obtain ⟨c, hc, rc, sc⟩ := (opsH j (by simp at hj; omega)).opt_union ha (lvl_le hmono (Nat.zero_le j) (inH tP))
          (m := M) (by omega)
        refine ⟨c, ?_, hc, fun w => ?_⟩
        · simp [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-0-/4», reb M (by omega),
            Lynx.Term.isMember, boolAtom, rT, rP, Elixir.Module.Types.Descr.«opt_union/2», rc]
        · rw [show TDen Nd TyH c w ↔ _ from sc w, show gdw TyH Nd nodeExp P w ↔ _ from sP w]
          have ne : ∃ x, TDen Nd Ty v x := Classical.byContradiction fun h =>
            absurd (seb.mpr fun x hx => h ⟨x, hx⟩) (by simp)
          simp [ne]
      · refine ⟨acc, ?_, hmono ha, fun w => ?_⟩
        · simp [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-0-/4», reb M (by omega),
            Lynx.Term.isMember, boolAtom]
        · have ne : ¬∃ x, TDen Nd Ty v x := fun ⟨x, hx⟩ => seb.mp rfl x hx
          simp [ne]
    obtain ⟨a', ra, da, sa⟩ := step
    obtain ⟨acc', run, dacc, sacc⟩ := dom_pairsG hM rest dv' a' (j + 1) da (by simp at hj; omega)
    refine ⟨acc', ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using dacc, fun w => ?_⟩
    · rw [Erlang.orddict.«fold/3».eq_def]
      simp [fieldsTerm_cons, Erlang.program.«Elixir.Module.Types.Descr:-map_to_list_static/3-fun-0-/3».pure, ra, run]
    · rw [sacc, sa]
      simp only [DomPairTL, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ((h | ⟨ne, h⟩) | ⟨d', v', m', hd', ne', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d, v, Or.inl ⟨rfl, rfl⟩, md, ne, h⟩
        · exact Or.inr ⟨d', v', Or.inr m', hd', ne', h⟩
      · rintro (h | ⟨d', v', ⟨e₁, rfl⟩ | m', hd', ne', h⟩)
        · exact Or.inl (Or.inl h)
        · cases e₁; exact Or.inl (Or.inr ⟨ne', h⟩)
        · exact Or.inr ⟨d', v', m', hd', ne', h⟩


theorem line_pairs_stepG {M : Nat} (hM : Ke + Kh ≤ M) {L : Term} (hL : MLine B L)
    {acc : Term} {j : Nat} (ha : H j acc) (hj : j + lineDomLenTL L ≤ J) :
    (OpenLine L ∧ (D (M + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-1-" 2 #[mtlF])
        #[L, acc] = .error (.throw (.atom "open"))) ∨
      (¬OpenLine L ∧ ∃ a', (D (M + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-1-" 2 #[mtlF])
        #[L, acc] = .ok a' ∧ H (j + lineDomLenTL L) a' ∧ ∀ w, TDen Nd TyH a' w ↔ TDen Nd TyH acc w ∨ LinePairsTL Nd Ty L w) := by
  obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hL
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_to_list_static/3-fun-1-/2».pure]
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · exact Or.inl ⟨⟨_, _, rfl⟩, by simp [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-1-/3»]⟩
  · refine Or.inr ⟨fun ⟨_, _, e⟩ => by simp at e, acc, ?_, lvl_le hmono (Nat.le_add_right _ _) ha, fun w => ?_⟩
    · simp [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-1-/3», Erlang.erlang.«is_list/1»]
    · simp only [LinePairsTL, iff_self_or]
      rintro ⟨dl, l', negs', e, -⟩
      obtain ⟨e₁, -, -⟩ := tuple3_inj e
      exact absurd e₁ (fieldsTerm_ne_atom dl "closed").symm
  · have len : lineDomLenTL (.tuple #[fieldsTerm dl, fieldsTerm l, Term.list negs]) = dl.length := by
      simp [lineDomLenTL, domFields_fieldsTerm]
    rw [len] at hj ⊢
    obtain ⟨a', run, da, sa⟩ := dom_pairsG sp sp' mapC up tr trH tyB empB kT hmono inH opsH (M := M) (by omega) dl dv
      acc j ha hj
    refine Or.inr ⟨fun ⟨_, _, e⟩ => (fieldsTerm_ne_atom dl "open") (tuple3_inj e).1, a', ?_, da, fun w => ?_⟩
    · have ne := fieldsTerm_ne_atom dl
      have il := is_list_fieldsTerm dl
      generalize hT : fieldsTerm dl = T at ne il run
      rw [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-1-/3».eq_def]
      simp only
      split
      · exact absurd rfl (ne _)
      · simp [il, run]
    · rw [sa]
      refine or_congr Iff.rfl ⟨fun h => ⟨dl, l, negs, rfl, h⟩, fun ⟨dl', l', negs', e, h⟩ => ?_⟩
      obtain ⟨e₁, -, -⟩ := tuple3_inj e
      rwa [fieldsTerm_inj e₁]

/-- The fold of `map_to_list_static/3` over lines, over a class: the pairs of their domains, or `:open` thrown for an
open line. -/
theorem lines_pairsG {KH : Nat} (spH : SPkg Fn Nd TyH nodeExp KH) (hN : H 0 (.map [])) {M : Nat} (hM : Ke + Kh ≤ M) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) {j₀ : Nat} (hj : j₀ + domCostTL lines ≤ J) :
    (∃ L ∈ lines, OpenLine L ∧ Erlang.lists.«foldl/3» (D (M + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-1-" 2 #[mtlF]) (.map []) (Term.list lines) =
          .error (.throw (.atom "open"))) ∨
      (∃ acc, Erlang.lists.«foldl/3» (D (M + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-1-" 2 #[mtlF]) (.map []) (Term.list lines) =
          .ok acc ∧ (∀ L ∈ lines, ¬OpenLine L) ∧ H (j₀ + domCostTL lines) acc ∧
        ∀ w, TDen Nd TyH acc w ↔ ∃ L ∈ lines, LinePairsTL Nd Ty L w) := by
  rcases foldl_errB (m := M + 2) "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-1-" #[mtlF]
    (fun pre acc => (∀ L ∈ pre, ¬OpenLine L) ∧ H (j₀ + domCostTL pre) acc ∧
      ∀ w, TDen Nd TyH acc w ↔ ∃ L ∈ pre, LinePairsTL Nd Ty L w) OpenLine (.throw (.atom "open")) lines
    (fun pre L a ⟨rst, ex⟩ ⟨ho, ha, sa⟩ => by
      have mL : L ∈ lines := by rw [← ex]; simp
      have cost : domCostTL pre + lineDomLenTL L + domCostTL rst = domCostTL lines := by
        rw [← ex, domCostTL_append]; simp [domCostTL]; omega
      rcases line_pairs_stepG sp sp' mapC up tr trH tyB empB kT hmono inH opsH hM (hl L mL) ha (by omega) with
        ⟨o, run⟩ | ⟨no, a', run, da, sa'⟩
      · exact Or.inr ⟨o, run⟩
      · refine Or.inl ⟨a', ⟨fun L' mL' => ?_, ?_, fun w => ?_⟩, run⟩
        · rcases List.mem_append.mp mL' with h | h
          · exact ho L' h
          · simp at h; subst h; exact no
        · rw [domCostTL_append, show domCostTL [L] = lineDomLenTL L by simp [domCostTL], ← Nat.add_assoc]; exact da
        · rw [sa', sa]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (⟨L', m', h⟩ | h)
            · exact ⟨L', Or.inl m', h⟩
            · exact ⟨L, Or.inr rfl, h⟩
          · rintro ⟨L', m' | rfl, h⟩
            · exact Or.inl ⟨L', m', h⟩
            · exact Or.inr h)
    (.map []) ⟨by simp, lvl_le hmono (Nat.zero_le _) hN, fun w => by simp [TDen, gdw_none spH.gc]⟩ with
    ⟨r, ⟨ho, dr, sr⟩, run⟩ | ⟨L, mL, o, run⟩
  · exact Or.inr ⟨r, run, ho, dr, sr⟩
  · exact Or.inl ⟨L, mL, o, run⟩

end


/-- The atom keys of the fields of the literals of a map BDD. -/
def bddKeysTL : Term → List String
  | .tuple ⟨[.integer _, lit, c, u, d]⟩ => bddKeysTL lit ++ bddKeysTL c ++ bddKeysTL u ++ bddKeysTL d
  | .tuple ⟨[.integer _, _, f]⟩ => keyStrs (domFields f)
  | _ => []

/-- Pairs of an atom key and the values at that key of the maps of lines, over a class. -/
def AtomPairTL (Nd : List Term) (Ty : Term → Prop) (lines : List Term) (s : String) (w : GW) : Prop :=
  ∃ k x, w = gwTup [k, x] ∧ TDen Nd Ty (atomT s) k ∧ ∃ L ∈ lines, LongM (TDen Nd Ty) L s (some x)

/-- Seen keys, distinct, among some strings. -/
def SeenInTL (ks : List String) (S : List (Term × Term)) : Prop :=
  SeenOk S ∧ S.Nodup ∧ ∀ s, (Term.atom s, Term.nil) ∈ S → s ∈ ks

theorem seenInTL_len {ks : List String} {S : List (Term × Term)} (h : SeenInTL ks S) : S.length ≤ ks.length := by
  obtain ⟨hS, nd, hk⟩ := h
  let f : Term × Term → String := fun e => match e.1 with | .atom s => s | _ => ""
  have inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := by
    intro x mx y my e
    obtain ⟨s, rfl⟩ := hS x mx
    obtain ⟨s', rfl⟩ := hS y my
    simp only [f] at e
    rw [e]
  have nd' : (S.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun {x y} mx my ne e => ne (inj x mx y my e)) nd)
  have sub : S.map f ⊆ ks := by
    intro c mc
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mc
    obtain ⟨s, rfl⟩ := hS e me
    exact hk s me
  simpa using List.Nodup.length_le_of_subset nd' sub

/-- Accumulated pairs: those of an initial type, and of the atom keys seen, over a class. -/
def AccOkTL (Nd : List Term) (Ty TyH : Term → Prop) (lines : List Term) (acc₀ : Term) (S : List (Term × Term))
    (acc : Term) : Prop :=
  ∀ w, TDen Nd TyH acc w ↔ TDen Nd TyH acc₀ w ∨ ∃ s, (Term.atom s, Term.nil) ∈ S ∧ AtomPairTL Nd Ty lines s w

section
variable {Fn : Term → Prop} {Nd : List Term} {B Ty Tp TyH : Term → Prop} {K Kp Ke Kh J Kf M : Nat}
  {H F : Nat → Term → Prop}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (trH : ∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd TyH x w)
  (ob : OptBase B GW (TDen Nd Ty) Kf) (mz : MapEx B GW (TDen Nd Ty) (Kf + 4))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) Kf [])
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → TDen Nd Ty e' v → TDen Nd Ty e v)
  (fT : ∀ {i a}, F i a → Ty a)
  (empF : ∀ {i a}, F i a → ∃ b : Bool, (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ v, ¬TDen Nd Ty a v))
  (aT : ∀ s, Ty (atomT s))
  (hmono : ∀ {j a}, H j a → H (j + 1) a) (inH : ∀ {a}, Tp a → H 0 a)
  (opsH : ∀ j, j < J → OptUAt (H j) (H j) (H (j + 1)) GW (gdw TyH Nd nodeExp) Kh [])
include sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH

/-- One field of `map_to_list_static/3`, over a class: a new atom key adds the pairs of its values in the maps of the
lines, one level up. -/
theorem fetch_stepG {Mc : Nat} (hM : Kf + 4 + Ke + Kh ≤ Mc) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine (TDen Nd Ty) L w) (hc : fcost lines ≤ M) {acc₀ : Term}
    {ks : List String} {j₀ : Nat} (hj : j₀ + ks.length ≤ J)
    {S : List (Term × Term)} (hS : SeenInTL ks S) {acc : Term} (ha : AccOkTL Nd Ty TyH lines acc₀ S acc)
    (hlev : H (j₀ + S.length) acc) (s : String) (hs : s ∈ ks) {f : Term} (hf : FieldValue B f) :
    ∃ S' acc', Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-2-/5» (D (Mc + 3)) (Term.list lines) mtlF (.atom s) f
        (.tuple #[.map S, acc]) = .ok (.tuple #[.map S', acc']) ∧ SeenInTL ks S' ∧ (Term.atom s, Term.nil) ∈ S' ∧
      (∀ e ∈ S, e ∈ S') ∧ AccOkTL Nd Ty TyH lines acc₀ S' acc' ∧ H (j₀ + S'.length) acc' := by
  obtain ⟨ty, o, rfl, -⟩ := hf
  by_cases seen : (mapLookup S (.atom s)).isSome = Bool.true
  · refine ⟨S, acc, ?_, hS, (seen_lookup hS.1 s).mp seen, fun e me => me, ha, hlev⟩
    simp [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-2-/5», Erlang.erlang.«is_map_key/2», any_key, seen,
      Lynx.Term.isMember, Term.true]
  obtain ⟨Fv, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB ops resp (n := Mc) (by omega) s lines hl hc
  obtain ⟨vt, hvt, ⟨o', rfl⟩, svt⟩ := fieldValue_den (den := TDen Nd Ty) hF
  have vals : ∀ x, TDen Nd Ty vt x ↔ ∃ L ∈ lines, LongM (TDen Nd Ty) L s (some x) :=
    fun x => (svt x).trans (sF _)
  have sn : mapLookup S (.atom s) = none := by simpa using seen
  have nS : (Term.atom s, Term.nil) ∉ S := fun h => seen ((seen_lookup hS.1 s).mpr h)
  have hS' : SeenInTL ks (S ++ [(.atom s, .nil)]) :=
    ⟨fun e me => (mem_put_seen.mp me).elim (fun h => ⟨s, h⟩) (hS.1 e),
      List.nodup_append.mpr ⟨hS.2.1, by simp, fun a ma b mb => by
        simp at mb; subst mb; intro e; subst e; exact nS ma⟩,
      fun s' ms' => (mem_put_seen.mp ms').elim (fun h => by simp at h; subst h; exact hs) (hS.2.2 s')⟩
  have len := seenInTL_len hS'
  simp only [List.length_append, List.length_singleton] at len
  obtain ⟨eb, reb, seb⟩ := empF hvt
  cases eb
  · obtain ⟨P, rP, tP, sP⟩ := mtl_pairG sp sp' mapC up tr trH (aT s) (fT hvt) (Mc + 3)
    obtain ⟨c, hc', rc, sc⟩ := (opsH (j₀ + S.length) (by omega)).opt_union hlev
      (lvl_le hmono (Nat.zero_le _) (inH tP)) (m := Mc + 3) (by omega)
    refine ⟨S ++ [(.atom s, .nil)], c, ?_, hS', by simp, fun e me => List.mem_append_left _ me, fun w => ?_,
      by simpa [Nat.add_assoc] using hc'⟩
    · simp [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-2-/5», Erlang.erlang.«is_map_key/2», any_key, seen,
        Lynx.Term.isMember, Term.false, rF, Erlang.maps.«put/3», reb (Mc + 3) (by omega), boolAtom,
        mapPut_of_lookup_none sn, Elixir.Module.Types.Descr.«opt_union/2»]
      rw [atom_one]
      simp [rP, rc]
    · have pe : PairTL Nd Ty (atomT s) vt w ↔ AtomPairTL Nd Ty lines s w := by
        simp only [PairTL, AtomPairTL, vals]
      rw [show TDen Nd TyH c w ↔ _ from sc w, show gdw TyH Nd nodeExp P w ↔ _ from sP w, pe]
      rw [show gdw TyH Nd nodeExp acc w ↔ _ from ha w]
      simp only [mem_put_seen, Prod.mk.injEq, Term.atom.injEq, and_true]
      constructor
      · rintro ((h | ⟨s', m', h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨s', Or.inr m', h⟩
        · exact Or.inr ⟨s, Or.inl rfl, h⟩
      · rintro (h | ⟨s', e | m', h⟩)
        · exact Or.inl (Or.inl h)
        · subst e; exact Or.inr h
        · exact Or.inl (Or.inr ⟨s', m', h⟩)
  · refine ⟨S ++ [(.atom s, .nil)], acc, ?_, hS', by simp, fun e me => List.mem_append_left _ me, fun w => ?_,
      by simpa [Nat.add_assoc] using hmono hlev⟩
    · simp [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-2-/5», Erlang.erlang.«is_map_key/2», any_key, seen,
        Lynx.Term.isMember, Term.false, rF, Erlang.maps.«put/3», reb (Mc + 3) (by omega), boolAtom,
        mapPut_of_lookup_none sn]
    · rw [ha w]
      have none : ¬AtomPairTL Nd Ty lines s w := fun ⟨_, x, _, _, h⟩ => seb.mp rfl x ((vals x).mpr h)
      simp only [mem_put_seen, Prod.mk.injEq, Term.atom.injEq, and_true]
      constructor
      · rintro (h | ⟨s', m', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨s', Or.inr m', h⟩
      · rintro (h | ⟨s', e | m', h⟩)
        · exact Or.inl h
        · subst e; exact absurd h none
        · exact Or.inr ⟨s', m', h⟩


/-- `orddict:fold/3` of `map_to_list_static/3` over the fields of a literal, over a class. -/
theorem fetch_foldG {Mc : Nat} (hM : Kf + 4 + Ke + Kh ≤ Mc) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine (TDen Nd Ty) L w) (hc : fcost lines ≤ M) (acc₀ : Term)
    {ks : List String} {j₀ : Nat} (hj : j₀ + ks.length ≤ J) :
    ∀ (l : List (Term × Term)), FieldsV B l → (∀ s ∈ keyStrs l, s ∈ ks) → ∀ (S : List (Term × Term)) (acc : Term),
      SeenInTL ks S → AccOkTL Nd Ty TyH lines acc₀ S acc → H (j₀ + S.length) acc →
      ∃ S' acc', Erlang.orddict.«fold/3» (D (Mc + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-2-" 3 #[Term.list lines, mtlF])
        (.tuple #[.map S, acc]) (fieldsTerm l) = .ok (.tuple #[.map S', acc']) ∧ SeenInTL ks S' ∧
        (∀ s ∈ keyStrs l, (Term.atom s, Term.nil) ∈ S') ∧ (∀ e ∈ S, e ∈ S') ∧ AccOkTL Nd Ty TyH lines acc₀ S' acc' ∧
        H (j₀ + S'.length) acc'
  | [], _, _, S, acc, hS, ha, hlev => ⟨S, acc, by rw [Erlang.orddict.«fold/3».eq_def]; simp [fieldsTerm, Term.list,
      Erlang.erlang.«is_function/2»], hS, by simp [keyStrs], fun e me => me, ha, hlev⟩
  | (k, f) :: rest, sl, hk, S, acc, hS, ha, hlev => by
    obtain ⟨⟨s, rfl⟩, hf⟩ := sl.1 _ List.mem_cons_self
    have hks : s ∈ ks := hk s (by simp [keyStrs])
    obtain ⟨S₁, a₁, r₁, hS₁, m₁, sub₁, ha₁, hl₁⟩ :=
      fetch_stepG sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH hM lines hl hc hj hS ha
        hlev s hks hf
    obtain ⟨S₂, a₂, r₂, hS₂, m₂, sub₂, ha₂, hl₂⟩ := fetch_foldG hM lines hl hc acc₀ hj rest (fieldsV_tail sl)
      (fun s' ms' => hk s' (by simp only [keyStrs, List.filterMap_cons, List.mem_cons] at ms' ⊢; exact Or.inr ms'))
      S₁ a₁ hS₁ ha₁ hl₁
    refine ⟨S₂, a₂, ?_, hS₂, fun s' ms' => ?_, fun e me => sub₂ e (sub₁ e me), ha₂, hl₂⟩
    · rw [Erlang.orddict.«fold/3».eq_def]
      simp [fieldsTerm_cons, Erlang.program.«Elixir.Module.Types.Descr:-map_to_list_static/3-fun-2-/3».pure, r₁, r₂]
    · simp only [keyStrs, List.filterMap_cons, List.mem_cons] at ms'
      rcases ms' with rfl | ms'
      · exact sub₂ _ m₁
      · exact m₂ s' ms'

theorem fetch_leafG {Mc : Nat} (hM : Kf + 4 + Ke + Kh ≤ Mc) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine (TDen Nd Ty) L w) (hc : fcost lines ≤ M) (acc₀ : Term)
    {ks : List String} {j₀ : Nat} (hj : j₀ + ks.length ≤ J)
    {lit : Term} (hlit : MapLitV B lit) (hk : ∀ s ∈ bddKeysTL lit, s ∈ ks) (S : List (Term × Term)) (acc : Term)
    (hS : SeenInTL ks S) (ha : AccOkTL Nd Ty TyH lines acc₀ S acc) (hlev : H (j₀ + S.length) acc) :
    ∃ S' acc', Lynx.Dispatcher.pure (D (Mc + 5))
        (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-3-" 2 #[Term.list lines, mtlF])
        #[lit, .tuple #[.map S, acc]] = .ok (.tuple #[.map S', acc']) ∧ SeenInTL ks S' ∧ SeenNamed S' lit ∧
      (∀ e ∈ S, e ∈ S') ∧ AccOkTL Nd Ty TyH lines acc₀ S' acc' ∧ H (j₀ + S'.length) acc' := by
  obtain ⟨k, tag, l, rfl, -, sl⟩ := hlit
  have hk' : ∀ s ∈ keyStrs l, s ∈ ks := fun s ms => hk s (by simpa [bddKeysTL, domFields_fieldsTerm] using ms)
  obtain ⟨S', a', run, hS', named, sub, ha', hl'⟩ :=
    fetch_foldG sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH hM lines hl hc acc₀ hj l sl hk'
      S acc hS ha hlev
  refine ⟨S', a', ?_, hS', fun k' tag' l' e s ms => ?_, sub, ha', hl'⟩
  · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_to_list_static/3-fun-3-/2».pure]
    simpa [Elixir.Module.Types.Descr.«-map_to_list_static/3-fun-3-/4»] using run
  · obtain ⟨-, -, e₃⟩ := tuple3_inj e
    rw [← fieldsTerm_inj e₃] at ms
    exact named s ms

/-- `bdd_reduce/3` of `map_to_list_static/3` over a map BDD sees all its field keys, over a class. -/
theorem fetch_reduceG {Mc : Nat} (hM : Kf + 4 + Ke + Kh ≤ Mc) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine (TDen Nd Ty) L w) (hc : fcost lines ≤ M) (acc₀ : Term)
    {ks : List String} {j₀ : Nat} (hj : j₀ + ks.length ≤ J) {b : Term} (wb : Bdd (MLit B) b)
    (hk : ∀ s ∈ bddKeysTL b, s ∈ ks) :
    ∀ (S : List (Term × Term)) (acc : Term), SeenInTL ks S → AccOkTL Nd Ty TyH lines acc₀ S acc → H (j₀ + S.length) acc →
      ∃ S' acc', Elixir.Module.Types.Descr.«bdd_reduce/3» (D (Mc + 5)) b (.tuple #[.map S, acc])
          (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-3-" 2 #[Term.list lines, mtlF]) =
          .ok (.tuple #[.map S', acc']) ∧ SeenInTL ks S' ∧ (∀ e ∈ S, e ∈ S') ∧ AccOkTL Nd Ty TyH lines acc₀ S' acc' ∧
        H (j₀ + S'.length) acc' ∧ Bdd (fun u => MLit B u ∧ SeenNamed S' u) b := by
  refine Bdd.induction (P := fun ok b => (∀ u, ok u → MLit B u) → (∀ s ∈ bddKeysTL b, s ∈ ks) →
      ∀ (S : List (Term × Term)) (acc : Term), SeenInTL ks S → AccOkTL Nd Ty TyH lines acc₀ S acc →
      H (j₀ + S.length) acc →
      ∃ S' acc', Elixir.Module.Types.Descr.«bdd_reduce/3» (D (Mc + 5)) b (.tuple #[.map S, acc])
          (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-3-" 2 #[Term.list lines, mtlF]) =
          .ok (.tuple #[.map S', acc']) ∧ SeenInTL ks S' ∧ (∀ e ∈ S, e ∈ S') ∧ AccOkTL Nd Ty TyH lines acc₀ S' acc' ∧
        H (j₀ + S'.length) acc' ∧ Bdd (fun u => ok u ∧ SeenNamed S' u) b)
    ?_ ?_ ?_ ?_ (MLit B) b wb (fun _ h => h) hk
  · intro ok _ _ S acc hS ha hlev
    exact ⟨S, acc, by rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def]; simp, hS, fun e me => me, ha, hlev,
      by simp [Bdd]⟩
  · intro ok _ _ S acc hS ha hlev
    exact ⟨S, acc, by rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def]; simp, hS, fun e me => me, ha, hlev,
      by simp [Bdd]⟩
  · intro ok k x y okl lit hk S acc hS ha hlev
    obtain ⟨S', a', run, hS', named, sub, ha', hl'⟩ :=
      fetch_leafG sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH hM lines hl hc acc₀ hj
        (lit _ okl).1 hk S acc hS ha hlev
    exact ⟨S', a', by rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def]; simpa using run, hS', sub, ha', hl',
      Bdd.leaf_iff.mpr ⟨okl, named⟩⟩
  · intro ok h lit c u d isLeaf okl _ _ _ ic iu id lits hk S acc hS ha hlev
    have lits' : ∀ u, Above ok lit u → MLit B u := fun u hu => lits u hu.1
    have hkN : bddKeysTL (.tuple #[.integer h, lit, c, u, d]) =
        bddKeysTL lit ++ bddKeysTL c ++ bddKeysTL u ++ bddKeysTL d := by simp [bddKeysTL]
    rw [hkN] at hk
    simp only [List.mem_append] at hk
    obtain ⟨S₀, a₀, r₀, h₀, n₀, s₀, ha₀, hl₀⟩ :=
      fetch_leafG sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH hM lines hl hc acc₀ hj
        (lits _ okl).1 (fun s ms => hk s (Or.inl (Or.inl (Or.inl ms)))) S acc hS ha hlev
    obtain ⟨S₁, a₁, r₁, h₁, s₁, ha₁, hl₁, k₁⟩ := ic lits' (fun s ms => hk s (Or.inl (Or.inl (Or.inr ms)))) S₀ a₀ h₀ ha₀ hl₀
    obtain ⟨S₂, a₂, r₂, h₂, s₂, ha₂, hl₂, k₂⟩ := iu lits' (fun s ms => hk s (Or.inl (Or.inr ms))) S₁ a₁ h₁ ha₁ hl₁
    obtain ⟨S₃, a₃, r₃, h₃, s₃, ha₃, hl₃, k₃⟩ := id lits' (fun s ms => hk s (Or.inr ms)) S₂ a₂ h₂ ha₂ hl₂
    have t₀ : ∀ e ∈ S₀, e ∈ S₃ := fun e me => s₃ e (s₂ e (s₁ e me))
    refine ⟨S₃, a₃, ?_, h₃, fun e me => t₀ e (s₀ e me), ha₃, hl₃, ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def]
      simp [r₀, r₁, r₂, r₃]
    · have lift : ∀ (S' : List (Term × Term)), (∀ e ∈ S', e ∈ S₃) →
          ∀ u, (Above ok lit u ∧ SeenNamed S' u) → Above (fun u => ok u ∧ SeenNamed S₃ u) lit u :=
        fun S' sub u ⟨⟨o, lt⟩, nt⟩ => ⟨⟨o, seenNamed_mono sub nt⟩, lt⟩
      exact Bdd.node_iff.mpr ⟨isLeaf, ⟨okl, seenNamed_mono t₀ n₀⟩,
        k₁.mono (lift S₁ fun e me => s₃ e (s₂ e me)), k₂.mono (lift S₂ fun e me => s₃ e me),
        k₃.mono (lift S₃ fun e me => me)⟩


/-- `map_to_list_static/3` on the lines of a map type, over a class: the pairs of `term()` when a line is open,
otherwise the pairs of the domains of its lines and of its atom keys. -/
theorem mtl_static3G {Kt : Nat} (spH : SPkg Fn Nd TyH nodeExp Kt) (hN : H 0 (.map []))
    (kT : ∀ d ∈ domainKinds, Ty (dkdT d)) {Mc : Nat} (hM : Kf + 4 + Ke + Kh ≤ Mc) {b : Term} (fb : MField B b)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine (TDen Nd Ty) L w) (hc : fcost lines ≤ M)
    (hj : domCostTL lines + (bddKeysTL b).length ≤ J) :
    (∃ L ∈ lines, OpenLine L ∧ ∃ P, Elixir.Module.Types.Descr.«map_to_list_static/3» (D (Mc + 5)) b (Term.list lines)
        mtlF = .ok P ∧ Tp P ∧ ∀ w, TDen Nd TyH P w ↔ PairTL Nd Ty (.atom "term") (.atom "term") w) ∨
      ((∀ L ∈ lines, ¬OpenLine L) ∧ ∃ S inner,
        Elixir.Module.Types.Descr.«map_to_list_static/3» (D (Mc + 5)) b (Term.list lines) mtlF = .ok inner ∧
        SeenOk S ∧ ((∃ k : Int, b = .tuple #[.integer k, .atom "open", .nil]) ∨
          Bdd (fun u => MLit B u ∧ SeenNamed S u) b) ∧ H J inner ∧
        ∀ w, TDen Nd TyH inner w ↔ (∃ L ∈ lines, LinePairsTL Nd Ty L w) ∨
          ∃ s, (Term.atom s, Term.nil) ∈ S ∧ AtomPairTL Nd Ty lines s w) := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  have tyB : ∀ {a}, B a → Ty a := fun h => fT (inB h)
  have empB : ∀ {a}, B a → ∃ b : Bool, (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, ¬TDen Nd Ty a v) := fun h => empF (inB h)
  rcases lines_pairsG sp sp' mapC up tr trH tyB empB kT hmono inH opsH spH hN (M := Mc + 3) (by omega) lines hl'
      (j₀ := 0) (by omega) with ⟨L, mL, o, run⟩ | ⟨acc₀, run, no, d₀, s₀⟩
  · obtain ⟨P, rP, dP, sP⟩ := mtl_pairG sp sp' mapC up tr trH sp.gc.ops.term sp.gc.ops.term (Mc + 5)
    refine Or.inl ⟨L, mL, o, P, ?_, dP, sP⟩
    simp only [Elixir.Module.Types.Descr.«map_to_list_static/3», Lynx.Except.tryWith]
    simp [run, Lynx.Exception.classTerm, Lynx.Exception.reason, rP]
  · have ha : AccOkTL Nd Ty TyH lines acc₀ [] acc₀ := fun w => by simp
    have hS₀ : SeenInTL (bddKeysTL b) [] := ⟨by simp [SeenOk], by simp, by simp⟩
    have d₀' : H (domCostTL lines + ([] : List (Term × Term)).length) acc₀ := by simpa using d₀
    obtain ⟨S, a, rr, hS, ha', hla, named⟩ : ∃ S a, Elixir.Module.Types.Descr.«bdd_reduce/3» (D (Mc + 5)) b
        (.tuple #[.map [], acc₀])
        (.function false "Elixir.Module.Types.Descr" "-map_to_list_static/3-fun-3-" 2 #[Term.list lines, mtlF]) =
          .ok (.tuple #[.map S, a]) ∧ SeenInTL (bddKeysTL b) S ∧ AccOkTL Nd Ty TyH lines acc₀ S a ∧
        H (domCostTL lines + S.length) a ∧
        ((∃ k : Int, b = .tuple #[.integer k, .atom "open", .nil]) ∨
          Bdd (fun u => MLit B u ∧ SeenNamed S u) b) := by
      rcases fb with ⟨k, rfl⟩ | wb
      · obtain ⟨S, a, run, hS, -, -, ha', hla⟩ :=
          fetch_leafG sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH hM lines hl hc acc₀ hj
            (lit := .tuple #[.integer k, .atom "open", .nil]) ⟨k, .atom "open", [], rfl, Or.inl rfl, ⟨by simp, by simp⟩⟩
            (fun s ms => ms) [] acc₀ hS₀ ha d₀'
        exact ⟨S, a, by rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def]; simpa using run, hS, ha', hla,
          Or.inl ⟨k, rfl⟩⟩
      · obtain ⟨S, a, run, hS, -, ha', hla, named⟩ :=
          fetch_reduceG sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH hM lines hl hc acc₀ hj wb
            (fun s ms => ms) [] acc₀ hS₀ ha d₀'
        exact ⟨S, a, run, hS, ha', hla, Or.inr named⟩
    have len := seenInTL_len hS
    refine Or.inr ⟨no, S, a, ?_, hS.1, named, lvl_le hmono (by omega) hla, fun w => ?_⟩
    · simp only [Elixir.Module.Types.Descr.«map_to_list_static/3», Lynx.Except.tryWith]
      simp [run, rr]
    · rw [ha' w, s₀]

end

/-! The pairs of the maps of a type, over a class. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {Safe : List (Term × Term) → Prop}

/-- Map types none of whose literals mention two atom keys hold the same maps with those keys swapped. -/
theorem swap_seenO (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {b : Term}
    {S : List (Term × Term)}
    (wb : (∃ k : Int, b = .tuple #[.integer k, .atom "open", .nil]) ∨ Bdd (fun u => MLit E u ∧ SeenNamed S u) b)
    {s c : String} (hs : (Term.atom s, Term.nil) ∉ S) (hc : (Term.atom c, Term.nil) ∉ S) (w : MW V) :
    denMF E den b (swapW s c w) = denMF E den b w := by
  rcases wb with ⟨k, rfl⟩ | wb
  · rw [denMF_top, denMF_top]
  rw [denMF_bdd (wb.mono fun _ h => h.1), denMF_bdd (wb.mono fun _ h => h.1)]
  refine eval_ext wb fun u ⟨lt, nt⟩ => ?_
  obtain ⟨k, tag, l, rfl, -, -⟩ := lt.1
  have fresh : ∀ a, (Term.atom a, Term.nil) ∉ S → mapLookup l (.atom a) = none := fun a na =>
    lookup_fresh' fun ma => na (nt k tag l rfl a ma)
  have lit : MapLitV E (.tuple #[.integer k, tag, fieldsTerm l]) := lt.1
  rw [Bool.eq_iff_iff, valM_iff ops dops esem lit, valM_iff ops dops esem lit, nsem_lit,
    nsem_lit, msem_swapW_iff (fresh s hs) (fresh c hc)]

end

/-- The pairs `map_to_list/1` lists for the maps of a map type, over a class: each key and value of its maps, for
every value of the type of an atom key and every value of the kind of other keys, and only pairs whose value is at a
key of its maps. -/
def InnerSemG (Nd : List Term) (B Ty TyH : Term → Prop) (b inner : Term) : Prop :=
  (∀ w, denMF B (TDen Nd Ty) b w = Bool.true → ∀ s x, w (.atom s) = some x →
    ∀ k, TDen Nd Ty (atomT s) k → TDen Nd TyH inner (gwTup [k, x])) ∧
  (∀ w, denMF B (TDen Nd Ty) b w = Bool.true → ∀ kk i x, w (.dom kk i) = some x →
    ∀ k : GW, gvKindKG k.1 = domKind kk → TDen Nd TyH inner (gwTup [k, x])) ∧
  (∀ v, TDen Nd TyH inner v → ∃ k x, v = gwTup [k, x] ∧
    ∃ w, denMF B (TDen Nd Ty) b w = Bool.true ∧ ∃ κ, w κ = some x)

section
variable {Fn : Term → Prop} {Nd : List Term} {B Ty Tp TyH : Term → Prop} {K Kp Ke Kh J Kf M : Nat}
  {H F : Nat → Term → Prop}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (trH : ∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd TyH x w)
  (ob : OptBase B GW (TDen Nd Ty) Kf) (mz : MapEx B GW (TDen Nd Ty) (Kf + 4))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) Kf [])
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → TDen Nd Ty e' v → TDen Nd Ty e v)
  (fT : ∀ {i a}, F i a → Ty a)
  (empF : ∀ {i a}, F i a → ∃ b : Bool, (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ v, ¬TDen Nd Ty a v))
  (aT : ∀ s, Ty (atomT s))
  (hmono : ∀ {j a}, H j a → H (j + 1) a) (inH : ∀ {a}, Tp a → H 0 a)
  (opsH : ∀ j, j < J → OptUAt (H j) (H j) (H (j + 1)) GW (gdw TyH Nd nodeExp) Kh [])
include sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH

theorem inner_runG {Kt : Nat} (spH : SPkg Fn Nd TyH nodeExp Kt) (hN : H 0 (.map []))
    (kT : ∀ d ∈ domainKinds, Ty (dkdT d)) (esem : ElemSem B Kf GW (TDen Nd Ty) (fun S => S = []))
    {Mc : Nat} (hM : Kf + 4 + Ke + Kh ≤ Mc) {b : Term} (fb : MField B b)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine (TDen Nd Ty) L w) (hc : fcost lines ≤ M)
    (hj : domCostTL lines + (bddKeysTL b).length ≤ J)
    (sl : ∀ w, denMF B (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w) :
    ∃ inner, Elixir.Module.Types.Descr.«map_to_list_static/3» (D (Mc + 5)) b (Term.list lines) mtlF = .ok inner ∧
      H J inner ∧ InnerSemG Nd B Ty TyH b inner := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  have hnone : ∀ x, ¬TDen Nd Ty (.map []) x := fun x h => ob.den_none x h
  rcases mtl_static3G sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH spH hN kT hM fb lines hl
      hc hj with ⟨L, mL, ⟨l, negs, rfl⟩, P, rP, dP, sP⟩ | ⟨no, S, inner, run, hS, named, dI, sI⟩
  · refine ⟨P, rP, lvl_le hmono (Nat.zero_le _) (inH dP),
      fun w hw s x hx k hk => (sP _).mpr ⟨k, x, rfl, ob.den_term k, ob.den_term x⟩,
      fun w hw kk i x hx k hk => (sP _).mpr ⟨k, x, rfl, ob.den_term k, ob.den_term x⟩, fun v hv => ?_⟩
    obtain ⟨k, x, rfl, -, -⟩ := (sP v).mp hv
    refine ⟨k, x, rfl, ?_⟩
    obtain ⟨⟨tag, l', negs', e, -, sl', -⟩, w₀, h₀⟩ := hl _ mL
    obtain ⟨-, rfl, rfl⟩ := tuple3_inj e
    let Mx := ((keyStrs l').map String.length).foldr max 0
    have fr : ∀ c ∈ freshStrs Mx (negs'.length + 1), c ∉ keyStrs l' := fun c mc m => by
      have := le_maxLen _ c m; have := freshStrs_len mc; omega
    obtain ⟨κ, -, w, hw, wκ⟩ := line_witness h₀ ((freshStrs Mx (negs'.length + 1)).map MKey.atom)
      (List.Pairwise.map MKey.atom (fun _ _ ne e => ne (MKey.atom.inj e)) (freshStrs_nodup Mx _)) (by simp [freshStrs_length])
      fun κ mκ => by
        obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mκ
        show FSem (TDen Nd Ty) (.atom "open") l' c (some x)
        unfold FSem; rw [lookup_fresh' (fr c mc)]; exact Or.inl rfl
    exact ⟨w, (sl w).mpr ⟨_, mL, hw⟩, κ, wκ⟩
  · refine ⟨inner, run, dI, fun w hw s x hx k hk => ?_, fun w hw kk i x hx k hk => ?_, fun v hv => ?_⟩
    · by_cases hs : (Term.atom s, Term.nil) ∈ S
      · obtain ⟨L, mL, hL⟩ := (sl w).mp hw
        exact (sI _).mpr (Or.inr ⟨s, hs, k, x, rfl, hk, L, mL, w, hL, hx⟩)
      have notR : ∀ a, Term.atom a ∈ S.map Prod.fst → (Term.atom a, Term.nil) ∈ S := fun a h => by
        obtain ⟨e, me, he⟩ := List.mem_map.mp h
        obtain ⟨s', rfl⟩ := hS e me
        simp only [Term.atom.injEq] at he
        subst he
        exact me
      obtain ⟨L, mL, tag, l, negs, rfl, hx'⟩ := unnamed_tagO ob (N := []) (R := S.map Prod.fst) lines hl' sl
        (fun s' c _ _ ns nc w => swap_seenO ob.mopsE ob.mdopsE esem named
          (fun h => ns (List.mem_map.mpr ⟨_, h, rfl⟩)) (fun h => nc (List.mem_map.mpr ⟨_, h, rfl⟩)) w)
        (by simp [mapLookup]) (fun h => hs (notR s h)) hw hx
      obtain ⟨tag', l', negs', e, g, -, -⟩ := hl' _ mL
      obtain ⟨rfl, -, -⟩ := tuple3_inj e
      rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
      · exact absurd ⟨_, _, rfl⟩ (no _ mL)
      · simp [tagType] at hx'; exact absurd hx' (hnone x)
      · rw [tagType_dom] at hx'
        cases hv : mapLookup dl (.atom "atom") with
        | none => rw [hv] at hx'; exact absurd hx' (hnone x)
        | some v =>
          rw [hv] at hx'
          have kd : TDen Nd Ty (dkdT "atom") k := by
            refine dkdT_atomG sp.gc k ?_
            rw [atomT_tdenG sp.gc] at hk
            rw [hk]; rfl
          exact (sI _).mpr (Or.inl ⟨_, mL, dl, l, negs, rfl, "atom", v, dom_mem_of_lookup hv, by simp [domainKinds],
            ⟨x, hx'⟩, k, x, rfl, kd, hx'⟩)
    · obtain ⟨L, mL, hL⟩ := (sl w).mp hw
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl' L mL
      have hd := (inMLine_iff.mp hL).1.doms kk i
      rw [hx] at hd
      rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
      · exact absurd ⟨_, _, rfl⟩ (no _ mL)
      · simp [TagSem] at hd
      · rw [tagSem_dom_iff hnone] at hd
        obtain ⟨v, T, ev, hT, hvT⟩ := hd.resolve_left (by simp)
        cases ev
        have kd : TDen Nd Ty (dkdT (domKind kk)) k := dkdT_kindG sp.gc kk k hk
        exact (sI _).mpr (Or.inl ⟨_, mL, dl, l, negs, rfl, domKind kk, T, dom_mem_of_lookup hT, domKind_mem kk,
          ⟨_, hvT⟩, k, _, rfl, kd, hvT⟩)
    · rcases (sI v).mp hv with ⟨L, mL, dl, l, negs, rfl, d, v', mem, md, -, k, x, rfl, -, hvx⟩ |
        ⟨s, -, k, x, rfl, -, L, mL, w, hL, hws⟩
      · obtain ⟨tag, l', negs', e, g, -, -⟩ := (hl _ mL).1
        obtain ⟨e₁, -, -⟩ := tuple3_inj e
        have dv : DomsV B dl := by
          rcases g with rfl | rfl | ⟨dl', rfl, dv⟩
          · exact absurd e₁ (fieldsTerm_ne_atom dl "open")
          · exact absurd e₁ (fieldsTerm_ne_atom dl "closed")
          · rwa [fieldsTerm_inj e₁]
        obtain ⟨w, hw, κ, -, wκ⟩ := tag_witnessO ob (hl _ mL).1 (hl _ mL).2 md
          ⟨fieldsTerm dl, l, negs, rfl, by rw [tagType_dom, dom_lookup_of_mem dv mem]; exact hvx⟩ []
        exact ⟨k, x, rfl, w, (sl w).mpr ⟨_, mL, hw⟩, κ, wκ⟩
      · exact ⟨k, x, rfl, w, (sl w).mpr ⟨L, mL, hL⟩, .atom s, hws⟩

end


/-! Bounds on the lines of a map BDD of any literals. -/

theorem domsV_lenTL {E : Term → Prop} {dl : List (Term × Term)} (dv : DomsV E dl) : dl.length ≤ 12 := by
  let f : Term × Term → String := fun e => match e.1 with | .atom s => s | _ => ""
  have nd : (dl.map f).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} mx my lt e => ?_) dv.2)
    obtain ⟨⟨s, hs, -⟩, -⟩ := dv.1 x mx
    obtain ⟨⟨s', hs', -⟩, -⟩ := dv.1 y my
    simp only [f, hs, hs'] at e
    subst e
    rw [hs, hs'] at lt
    exact cmp_lt_ne lt rfl
  have sub : dl.map f ⊆ domainKinds := by
    intro c mc
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mc
    obtain ⟨⟨s, hs, md⟩, -⟩ := dv.1 e me
    simp only [f, hs]
    exact md
  simpa [domainKinds] using List.Nodup.length_le_of_subset nd sub

theorem lineDomLenTL_le {E : Term → Prop} {L : Term} (hL : MLine E L) : lineDomLenTL L ≤ 12 := by
  obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hL
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · simp [lineDomLenTL, domFields]
  · simp [lineDomLenTL, domFields]
  · simpa [lineDomLenTL, domFields_fieldsTerm] using domsV_lenTL dv

theorem domCostTL_le {E : Term → Prop} : ∀ (lines : List Term), (∀ L ∈ lines, MLine E L) →
    domCostTL lines ≤ 12 * lines.length
  | [], _ => by simp [domCostTL]
  | L :: rest, h => by
    have := lineDomLenTL_le (h L List.mem_cons_self)
    have := domCostTL_le rest fun L' m => h L' (List.mem_cons_of_mem _ m)
    simp only [domCostTL, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- `map_bdd_to_dnf_remove_empty/1` lists at most `sizeOf r` lines of a map BDD of any literals, which climb boundedly
many levels. -/
theorem dnf_lit_bound (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSemS E K V den Safe)
    (jops : ElemDisj E K) (jsem : ElemDisjSem E K V den Safe) (hS : Safe []) {m : Nat}
    (hm : K + 4 ≤ m) {r : Term} (wr : Bdd (MapLitV E) r) {lines : List Term}
    (run : Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1» (D m) r = .ok (Term.list lines)) :
    fcost lines ≤ sizeOf r * (sizeOf r + 2 ^ sizeOf r + 1) ∧ domCostTL lines ≤ 12 * sizeOf r := by
  obtain ⟨all, runA, tl, nA, bA⟩ := dnf_map_bound (den := den) ops dops sem.toElemSem (m := m) (by omega) hS wr
    (fun t h => h) [] (.tuple #[.atom "open", .nil]) [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
  have keeps : ∀ L ∈ all, ∃ keep : Bool, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep then .cons L acc else acc)) ∧ (keep = Bool.true ↔ ∃ w, InMLine den L w) :=
    fun L mL => mline_keep ops dops sem jops jsem hS (tl L mL)
  classical
  let keep : Term → Bool := fun L => if h : L ∈ all then Classical.choose (keeps L h) else Bool.false
  have hk : ∀ L ∈ all, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep L then .cons L acc else acc)) := by
    intro L mL
    simp only [keep, dite_eq_left mL]
    exact (Classical.choose_spec (keeps L mL)).1
  have fold := foldl_det (K := K + 4) "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" #[]
    (fun x a => if keep x then .cons x a else a) all (fun x mx a m hm => hk x mx m a hm) .nil hm
  have e := foldl_filter keep all []
  simp only [List.append_nil] at e
  simp only [Term.list] at e
  have run' : Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1» (D m) r =
      .ok (Term.list (all.filter keep).reverse) := by
    unfold Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1»
    have runA' : Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") .nil (.tuple #[.atom "open", .nil])
        .nil r (.map []) = .ok (Term.list all) := by simpa using runA
    simp only [runA', Lynx.Except.ok_bind]
    rw [show (do
        let f ← (pure (Term.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) :
          Except Exception Term)
        Erlang.lists.«foldl/3» (D m) f .nil (Term.list all)) =
        Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[])
          .nil (Term.list all) from rfl, fold, e]
  rw [run'] at run
  obtain rfl := list_inj (Except.ok.inj run)
  have len : ((all.filter keep).reverse).length ≤ sizeOf r := by
    simp only [List.length_reverse]
    exact Nat.le_trans (List.length_filter_le _ _) nA
  refine ⟨Nat.le_trans (fcost_le _ (sizeOf r) fun L mL => ?_) (Nat.mul_le_mul_right _ len), ?_⟩
  · simp only [List.mem_reverse, List.mem_filter] at mL
    simpa using bA L mL.1
  · refine Nat.le_trans (domCostTL_le (E := E) _ fun L mL => ?_) (by omega)
    simp only [List.mem_reverse, List.mem_filter] at mL
    exact tl L mL.1

end


/-! `map_to_list/2` on the static types of a group. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp TyH : Term → Prop} {K Kp Kl Kh Kt M J : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F H : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (spH : SPkg Fn Nd TyH nodeExp Kt) (hmono : ∀ {j a}, H j a → H (j + 1) a) (inH : ∀ {a}, Tp a → H 0 a)
  (subH : ∀ {j a}, H j a → TyH a)
  (opsH : ∀ j, j < J → OptUAt (H j) (H j) (H (j + 1)) GW (gdw TyH Nd nodeExp) Kh [])
  (trH : ∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd TyH x w)
  (kT : ∀ d ∈ domainKinds, Ty (dkdT d)) (aT : ∀ s, Ty (atomT s))
include pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT

/-- `map_to_list/2` with the pair function on a static map type of a group: `:badmap` for types other than non-empty
map types, otherwise lists of the pairs of their maps, holding the empty list exactly when they hold the empty map. -/
theorem g_tolist {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none)
    (hM : ∀ b, mapLookup X (.atom "map") = some b →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) ≤ M ∧ 12 * sizeOf b + (bddKeysTL b).length ≤ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_to_list/2» (D m) (.map X) mtlF = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        (MOnlyT Nd Tp X ∧ ∃ b inner Lt, mapLookup X (.atom "map") = some b ∧ res = .tuple #[.atom "ok", Lt] ∧
          (∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true) ∧
          H J inner ∧ InnerSemG Nd (TDA Nd L N n) Ty TyH b inner ∧
          ((Lt = nilT ∧ ∀ w, ¬TDen Nd TyH inner w) ∨
            ∃ nil k, Lt = lTy nil k inner ∧
              (nil = Bool.true ↔ denMF (TDA Nd L N n) (TDen Nd Ty) b wNone = Bool.true)))) := by
  obtain ⟨Mc, rfl⟩ : ∃ Mc, m = Mc + 5 := ⟨m - 5, by omega⟩
  obtain ⟨ob, -, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + 4) := fun fx =>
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
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) := pl.gc.jops.mono (by omega)
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  have hN : H 0 (.map []) := inH (mapC ⟨[], rfl, descrC_nil⟩)
  have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
  have rE := g_empty1T sp' (up (sub (inF hR))) (m := Mc + 5) (by omega)
  have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
      TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
    rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
    by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
    · simp [h, dn_none]
    · simp [h]
  have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (Mc + 5)) (.map X) =
      .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
    simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
      equalExact_eq_decide]
    exact rE
  rw [Elixir.Module.Types.Descr.«map_to_list/2».eq_def]
  simp only [Erlang.maps.«take/2», sD, mo]
  by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
  · rw [bp_true.mpr restE]
    cases hb : mapLookup X (.atom "map") with
    | none =>
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun ⟨h₁, w, hw⟩ => ?_⟩⟩
      · simp [boolAtom, Lynx.Term.isMember, Elixir.Module.Types.Descr.«map_to_list_static/2», getMapKeys_single, hb]
      · have hn := h₁ w hw
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
        cases hw
    | some b =>
      have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
      have only : MOnlyT Nd Tp X ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
        constructor
        · rintro ⟨h₁, w, hw⟩
          have hn := h₁ w hw
          obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
          rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hw
          exact ⟨w', hw⟩
        · rintro ⟨w, hw⟩
          refine ⟨fun v hv => Classical.byContradiction fun ne => restE v ((sR v).mpr ⟨hv, ne⟩), ?_⟩
          obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
          refine ⟨gwMp fs, ?_⟩
          have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
          rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
          exact hw
      have wb : Bdd (MapLitV (TDA Nd L N n)) b := by
        rcases fb with ⟨k, rfl⟩ | wb
        · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, Or.inl rfl, ⟨by simp, by simp⟩⟩
        · exact wb.mono fun _ h => h.1
      obtain ⟨lines, rl, hl, sl⟩ := dnf_lit_map (den := TDen Nd Ty) ob.mopsE ob.mdopsE esem jops jsem rfl
        (m := Mc + 5) (by omega) wb
      obtain ⟨hcost, hdom⟩ := dnf_lit_bound ob.mopsE ob.mdopsE esem jops jsem rfl (m := Mc + 5) (by omega) wb rl
      have inBd : ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ↔
          ∃ L ∈ lines, InMLine (TDen Nd Ty) L w := by
        intro w
        rw [← sl w]
        rcases fb with ⟨k, rfl⟩ | wb'
        · have lit : MapLitV (TDA Nd L N n) (.tuple #[.integer k, .atom "open", fieldsTerm []]) :=
            ⟨k, .atom "open", [], rfl, Or.inl rfl, ⟨by simp, by simp⟩⟩
          have v := (valM_iff (w := w) ob.mopsE ob.mdopsE esem.toElemSem lit).mpr (nsem_lit.mpr (msem_open_nil w))
          rw [denMF_top, eval_leaf]
          exact ⟨fun _ => v, fun _ => rfl⟩
        · rw [denMF_bdd wb']
      obtain ⟨hMb, hJb⟩ := hM b hb
      cases lines with
      | nil =>
        refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · simp [boolAtom, Lynx.Term.isMember, Elixir.Module.Types.Descr.«map_to_list_static/2», getMapKeys_single, hb,
            rl, Term.list]
        · obtain ⟨w, hw⟩ := only.mp h
          simpa using (inBd w).mp hw
      | cons L₀ rest =>
        obtain ⟨w₀, h₀⟩ := (hl L₀ List.mem_cons_self).2
        have ok : MOnlyT Nd Tp X := only.mpr ⟨w₀, (inBd w₀).mpr ⟨L₀, List.mem_cons_self, h₀⟩⟩
        obtain ⟨inner, ri, di, si⟩ := inner_runG sp sp' mapC up tr trH ob mz mono inB (fun i hi => (ops' i hi).toU)
          resp sub emp aT hmono inH opsH spH hN kT esem.toElemSem (Mc := Mc) (by omega) fb (L₀ :: rest) hl
          (by omega) (by omega) inBd
        have ne₀ : ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true :=
          ⟨w₀, (inBd w₀).mpr ⟨L₀, List.mem_cons_self, h₀⟩⟩
        by_cases ce : Term.compare (Term.fuel inner (.map [])) inner (.map []) = .eq
        · refine ⟨_, ?_, Or.inr ⟨ok, b, inner, nilT, rfl, rfl, ne₀, di, si, Or.inl ⟨rfl, fun w hw => ?_⟩⟩⟩
          · simp [boolAtom, Lynx.Term.isMember, Elixir.Module.Types.Descr.«map_to_list_static/2», getMapKeys_single, hb,
              rl, ri, Erlang.erlang.«==/2», ce, Elixir.Module.Types.Descr.«empty_list/0», nilT]
          · have := gdw_resp spH.gc (subH hN) (subH di) (Lynx.Term.compare_eq_symm ce) w hw
            exact gdw_none spH.gc w this
        · obtain ⟨hb', rh, sh⟩ := has_empty (den := TDen Nd Ty) (L₀ :: rest) (fun L m => (hl L m).1) (Mc + 2)
          obtain ⟨k, rlist, rnel⟩ := list_run (staticFA spH.gc (subH di)) (Mc + 5)
          refine ⟨_, ?_, Or.inr ⟨ok, b, inner, lTy hb' k inner, rfl, rfl, ne₀, di, si, Or.inr ⟨hb', k, rfl, ?_⟩⟩⟩
          · cases hb' <;> simp [boolAtom, Lynx.Term.isMember, Elixir.Module.Types.Descr.«map_to_list_static/2»,
              getMapKeys_single, hb, rl, ri, Erlang.erlang.«==/2», ce, rh, rlist, rnel, lTy]
          · rw [sh, inBd]
  · rw [bp_false.mpr restE]
    refine ⟨.atom "badmap", by simp [boolAtom, Lynx.Term.isMember], Or.inl ⟨rfl, fun ⟨h₁, _⟩ => restE fun v hv => ?_⟩⟩
    exact ((sR v).mp hv).2 (h₁ v ((sR v).mp hv).1)

end


/-! List types over a class. -/

/-- The empty list value. -/
def gwNilTL : GW := gwBit 2 (by omega)

theorem gw_lstTL {w : GW} {xs : List GVal} {last : GVal} (h : w.1 = .lst xs last) :
    ∃ ys l ne nl, w = gwLst ys l ne nl := by
  obtain ⟨v, hv⟩ := w
  simp only at h
  subst h
  have lv := hv.local
  refine ⟨xs.map toW, toW last, by simpa using lv.1, ?_, Subtype.ext ?_⟩
  · simp only [tlw]
    rw [toW_val (hv.comp (show GVal.Comp last (.lst xs last) from Or.inr rfl))]
    exact lv.2
  · simp only [gwLst]
    rw [toW_val (hv.comp (show GVal.Comp last (.lst xs last) from Or.inr rfl))]
    have : (xs.map toW).map Subtype.val = xs := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id xs]
      exact List.map_congr_left fun x mx => toW_val (hv.comp (show GVal.Comp x (.lst xs last) from Or.inl mx))
    rw [this]

section
variable {Fn : Term → Prop} {Nd : List Term} {C : Term → Prop} {K : Nat} (gc : GClass Fn Nd C nodeExp K)
include gc

theorem nilT_tdenL (w : GW) : TDen Nd C nilT w ↔ w.1 = .bit 2 := by
  rw [TDen, nilT, single_gdw gc]
  obtain ⟨v, hv⟩ := w
  cases v with
  | bit i =>
    have hi : i < 8 := hv.local
    simp only [gptW, gpoint, dn_bitmap, bitOf]
    constructor
    · rintro ⟨-, h⟩
      have : (4 : Nat).testBit i = Bool.true := by simpa using h
      rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_two_pow] at this
      simp at this; subst this; rfl
    · intro h; cases h; simp; decide
  | _ => simp [gptW, gpoint]

/-- The values of a list type: the empty list when it holds it, and the non-empty lists of its element type ending in
the empty list. -/
theorem lTy_tdenL (nil : Bool) (k : Int) {inner : Term} (hi : C inner) (hn : C nilT) (w : GW) :
    TDen Nd C (lTy nil k inner) w ↔ (nil = Bool.true ∧ w.1 = .bit 2) ∨
      ∃ ys l ne nl, w = gwLst ys l ne nl ∧ (∀ y ∈ ys, TDen Nd C inner y) ∧ l.1 = .bit 2 := by
  have lf : LF C (.tuple #[.integer k, inner, nilT]) := Bdd.leaf_iff.mpr ⟨k, inner, nilT, rfl, hi, hn⟩
  have tb := tyBase gc
  obtain ⟨v, hv⟩ := w
  cases v with
  | lst xs last =>
    obtain ⟨ys, l, ne, nl, e⟩ := gw_lstTL (w := ⟨.lst xs last, hv⟩) rfl
    rw [e]
    have key : TDen Nd C (lTy nil k inner) (gwLst ys l ne nl) ↔
        (∀ y ∈ ys, TDen Nd C inner y) ∧ TDen Nd C nilT l := by
      have dn' : dn "list" (some (.tuple #[.integer k, inner, nilT])) (gptW C Nd nodeExp (gwLst ys l ne nl)).1.2 =
          Bool.true ↔ (∀ y ∈ ys, TDen Nd C inner y) ∧ TDen Nd C nilT l := by
        rw [gptW_lst, dn_listL tb lf rfl, dL, eval_leaf, valL_iffR (E := C) (den := gdw C Nd nodeExp)
          tb.resp ⟨k, inner, nilT, rfl, hi, hn⟩, llitSem_iff]
      cases nil <;> simp [lTy, TDen, gdw_map_iff gc, gptW_lst, mapLookup] <;> simpa [gptW_lst] using dn'
    rw [key, nilT_tdenL gc]
    constructor
    · intro h; exact Or.inr ⟨ys, l, ne, nl, rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨ys', l', ne', nl', e', h₁, h₂⟩)
      · simp [gwLst] at h
      · have e₁ := congrArg Subtype.val e'
        simp only [gwLst, GVal.lst.injEq] at e₁
        obtain ⟨e₁, e₂⟩ := e₁
        have : ys = ys' := by
          rw [← map_toW_val ys, ← map_toW_val ys', e₁]
        subst this
        have : l = l' := Subtype.ext e₂
        subst this
        exact ⟨h₁, h₂⟩
  | bit i =>
    have hi' : i < 8 := hv.local
    cases nil
    · simp [lTy, TDen, gdw_map_iff gc, gptW, gpoint, mapLookup, gwLst, dn_none]
    · simp only [lTy, ite_true, TDen, gdw_map_iff gc]
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf, gwLst]
      constructor
      · intro h
        rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_two_pow] at h
        simp at h; exact h.symm
      · intro h; subst h; decide
  | _ => cases nil <;> simp [lTy, TDen, gdw_map_iff gc, gptW, gpoint, mapLookup, gwLst, dn_none]


omit gc in
theorem nilTL_ok : ¬tlw gwNilTL := by simp [tlw, gwNilTL, gwBit, GVal.IsList]

/-- Lists of a type are only the empty list exactly when the type is empty. -/
theorem lTy_sub_nilL (nil : Bool) (k : Int) {inner : Term} (hi : C inner) (hn : C nilT) :
    TSub Nd C (lTy nil k inner) nilT ↔ ∀ y, ¬TDen Nd C inner y := by
  constructor
  · intro h y hy
    have hw := h (gwLst [y] gwNilTL (by simp) nilTL_ok) ((lTy_tdenL gc nil k hi hn _).mpr
      (Or.inr ⟨[y], gwNilTL, by simp, nilTL_ok, rfl, by simpa using hy, rfl⟩))
    rw [nilT_tdenL gc] at hw
    simp [gwLst] at hw
  · intro h w hw
    rw [nilT_tdenL gc]
    rcases (lTy_tdenL gc nil k hi hn w).mp hw with ⟨-, e⟩ | ⟨ys, l, ne, nl, rfl, hys, -⟩
    · exact e
    · obtain ⟨y, my⟩ := List.exists_mem_of_ne_nil ys ne
      exact absurd (hys y my) (h y)

/-- The empty list is a list of a type exactly when the list type holds it. -/
theorem nil_sub_lTyL (nil : Bool) (k : Int) {inner : Term} (hi : C inner) (hn : C nilT) :
    TSub Nd C nilT (lTy nil k inner) ↔ nil = Bool.true := by
  constructor
  · intro h
    have hw := h gwNilTL ((nilT_tdenL gc _).mpr rfl)
    rcases (lTy_tdenL gc nil k hi hn _).mp hw with ⟨e, -⟩ | ⟨ys, l, ne, nl, e, -, -⟩
    · exact e
    · have := congrArg Subtype.val e
      simp [gwNilTL, gwBit, gwLst] at this
  · intro h w hw
    exact (lTy_tdenL gc nil k hi hn w).mpr (Or.inl ⟨h, (nilT_tdenL gc w).mp hw⟩)

/-- List types are monotone in their element types and the empty list. -/
theorem lTy_monoL {nA nB : Bool} (hnb : nA = Bool.true → nB = Bool.true) (kA kB : Int) {A B : Term} (hA : C A) (hB : C B)
    (hn : C nilT) (incl : ∀ y, TDen Nd C A y → TDen Nd C B y) : TSub Nd C (lTy nA kA A) (lTy nB kB B) := by
  intro w hw
  rcases (lTy_tdenL gc nA kA hA hn w).mp hw with ⟨e, h⟩ | ⟨ys, l, ne, nl, rfl, hys, hl⟩
  · exact (lTy_tdenL gc nB kB hB hn _).mpr (Or.inl ⟨hnb e, h⟩)
  · exact (lTy_tdenL gc nB kB hB hn _).mpr (Or.inr ⟨ys, l, ne, nl, rfl, fun y my => incl y (hys y my), hl⟩)

end

/-! The key types of kinds. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty nodeExp K)
include gc

/-- The values of the type of the keys of a kind other than atoms are the values of that kind. -/
theorem dkdT_kind_invG (kk : Fin 11) (k : GW) (h : TDen Nd Ty (dkdT (domKind kk)) k) : gvKindKG k.1 = domKind kk := by
  rw [dkdT_tabTL] at h
  obtain ⟨v, hv⟩ := k
  match kk with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
    simp only [dkdTabTL] at h
    rw [TDen, gdw_map_iff gc] at h
    cases v with
    | bit i =>
      have hi : i < 8 := hv.local
      simp [gptW, gpoint, mapLookup, dn_bitmap, bitOf, dn_none] at h
      all_goals
        show gvKindKG (GVal.bit i) = _
        clear hv
        revert i
        decide
    | _ => simp [gptW, gpoint, mapLookup, dn_none] at h <;> rfl

end


/-- The fields of the type of the keys of a kind. -/
def dkdFieldsTL (kk : Fin 11) : List (Term × Term) :=
  match dkdTabTL kk with
  | .map Z => Z
  | _ => []

theorem dkdTabTL_map (kk : Fin 11) : dkdTabTL kk = .map (dkdFieldsTL kk) := by
  match kk with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl

/-- `key_type/2` of a kind other than atoms: a map with the fields of the type of its keys. -/
theorem kind_key_runTL (kk : Fin 11) (m : Nat) : ∃ Y,
    Elixir.STTDescrProofsTest.«key_type/2» (D (m + 1)) (Term.list []) (Term.list [.atom (domKind kk)]) = .ok (.map Y) ∧
      ∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q := by
  have hnone : Elixir.Module.Types.Descr.«none/0» = .ok (.map []) := rfl
  have ne : ∀ (Z : List (Term × Term)) (q x : Term), mapLookup Z q = some x →
      Term.compare (Term.fuel (.map Z) (.map [])) (.map Z) (.map []) ≠ .eq := by
    intro Z q x h
    refine map_ne_none fun e => ?_
    subst e
    simp [mapLookup] at h
  match kk with
  | 5 =>
    obtain ⟨U, rU, sU⟩ := union_any m [(.atom "bitmap", .integer 4)]
      [(.atom "list", .tuple #[.integer 46675407, .atom "term", .atom "term"])] (by simp [mapLookup])
      (by simp [mapLookup])
      (fun q h => by
        simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
        by_cases e : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
        · exact ⟨"list", (compareExact_eq_atom _ _).mp e⟩
        · simp [e] at h)
      (fun q x y hx hy => by
        exfalso
        simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at hx hy
        by_cases e : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
        · have := (compareExact_eq_atom _ _).mp e
          subst this
          simp at hx
        · simp [e] at hy)
    have lk : ∀ q, mapLookup U q = mapLookup (dkdFieldsTL 5) q := by
      intro q
      obtain ⟨s₁, s₂, -⟩ := sU q
      by_cases e : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
      · have := (compareExact_eq_atom _ _).mp e
        subst this
        rw [s₂ (.tuple #[.integer 46675407, .atom "term", .atom "term"]) (by simp [mapLookup]) (by simp [mapLookup])]
        simp [dkdFieldsTL, dkdTabTL, mapLookup]
      · have hR : mapLookup [(Term.atom "list", Term.tuple #[.integer 46675407, .atom "term", .atom "term"])] q = none := by
          simp [mapLookup, equalExact_eq_decide, e]
        rw [s₁ hR]
        simp [dkdFieldsTL, dkdTabTL, mapLookup, equalExact_eq_decide, e]
    have hl : mapLookup U (.atom "list") = some (.tuple #[.integer 46675407, .atom "term", .atom "term"]) := by
      rw [lk]; simp [dkdFieldsTL, dkdTabTL, mapLookup]
    refine ⟨U, ?_, lk⟩
    have dk : domKind 5 = "list" := rfl
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone,
      Elixir.STTDescrProofsTest.«kind_type/1», Elixir.Module.Types.Descr.«empty_list/0»,
      Elixir.Module.Types.Descr.«term/0», non_empty_list_top, rU, Term.list,
      union_none_r _ (show Term.map U ≠ .atom "term" by simp) (ne U _ _ hl)]
  | 0 =>
    have dk : domKind 0 = "binary" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "binary") = .ok (.map (dkdFieldsTL 0)) := rfl
    refine ⟨dkdFieldsTL 0, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 0) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 1 =>
    have dk : domKind 1 = "bitstring_no_binary" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "bitstring_no_binary") = .ok (.map (dkdFieldsTL 1)) := rfl
    refine ⟨dkdFieldsTL 1, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 1) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 2 =>
    have dk : domKind 2 = "float" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "float") = .ok (.map (dkdFieldsTL 2)) := rfl
    refine ⟨dkdFieldsTL 2, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 2) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 3 =>
    have dk : domKind 3 = "fun" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "fun") = .ok (.map (dkdFieldsTL 3)) := rfl
    refine ⟨dkdFieldsTL 3, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 3) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 4 =>
    have dk : domKind 4 = "integer" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "integer") = .ok (.map (dkdFieldsTL 4)) := rfl
    refine ⟨dkdFieldsTL 4, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 4) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 6 =>
    have dk : domKind 6 = "map" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "map") = .ok (.map (dkdFieldsTL 6)) := rfl
    refine ⟨dkdFieldsTL 6, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 6) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 7 =>
    have dk : domKind 7 = "pid" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "pid") = .ok (.map (dkdFieldsTL 7)) := rfl
    refine ⟨dkdFieldsTL 7, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 7) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 8 =>
    have dk : domKind 8 = "port" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "port") = .ok (.map (dkdFieldsTL 8)) := rfl
    refine ⟨dkdFieldsTL 8, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 8) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 9 =>
    have dk : domKind 9 = "reference" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "reference") = .ok (.map (dkdFieldsTL 9)) := rfl
    refine ⟨dkdFieldsTL 9, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 9) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]
  | 10 =>
    have dk : domKind 10 = "tuple" := rfl
    have hk : Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "tuple") = .ok (.map (dkdFieldsTL 10)) := rfl
    refine ⟨dkdFieldsTL 10, ?_, fun _ => rfl⟩
    rw [dk]
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», hnone, hk, Term.list,
      union_none_r _ (show Term.map (dkdFieldsTL 10) ≠ .atom "term" by simp) (map_ne_none (by simp [dkdFieldsTL, dkdTabTL]))]

/-! Key types of kinds and atoms in the classes of a group. -/

section
variable {Fn TF LF MF : Term → Prop}

theorem descrC_singleTL {name : String} (hn : name ∈ names) {x : Term} (hx : FieldC Fn TF LF MF name x) :
    DescrC Fn TF LF MF [(.atom name, x)] :=
  ⟨fun q h => by
    simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
    by_cases e : compareExact (fuel q (.atom name)) q (.atom name) = .eq
    · exact ⟨name, hn, (compareExact_eq_atom _ _).mp e⟩
    · simp [e] at h,
  fun name' w h => by
    simp only [mapLookup, List.find?_cons, List.find?_nil, compareExact_eq_atom, Term.atom.injEq,
      equalExact_eq_decide] at h
    by_cases e : name' = name
    · subst e
      simp at h
      subst h
      exact hx
    · simp [e] at h⟩

end

section
variable {Fn E : Term → Prop} (fT : Fn funTopT) (eT : E (.atom "term"))
include fT eT

theorem atomT_mapC (s : String) : MapC Fn E (atomT s) :=
  ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, _, rfl, by simp [Lynx.Sets.elements?]⟩,
    .atom s, by simp [amemV, mapLookup]⟩))⟩

theorem dkdT_mapC {d : String} (hd : d ∈ domainKinds) : MapC Fn E (dkdT d) := by
  by_cases ha : d = "atom"
  · subst ha
    exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inr (Or.inl ⟨rfl, ⟨Bool.false, [], rfl,
      by simp [Lynx.Sets.elements?]⟩, .nil, by simp [amemV, mapLookup]⟩))⟩
  obtain ⟨kk, rfl⟩ := domKind_of hd ha
  rw [dkdT_tabTL]
  match kk with
  | 0 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inl ⟨rfl, 1, rfl, by omega, by omega⟩)⟩
  | 1 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inl ⟨rfl, 2, rfl, by omega, by omega⟩)⟩
  | 2 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inl ⟨rfl, 16, rfl, by omega, by omega⟩)⟩
  | 3 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inr (Or.inr (Or.inl ⟨rfl, fT⟩)))⟩
  | 4 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inl ⟨rfl, 8, rfl, by omega, by omega⟩)⟩
  | 5 =>
    refine ⟨_, rfl, fun q h => ?_, fun name w h => ?_⟩
    · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
      by_cases e : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
      · exact ⟨"list", by simp [names], (compareExact_eq_atom _ _).mp e⟩
      · by_cases e' : compareExact (fuel q (.atom "bitmap")) q (.atom "bitmap") = .eq
        · exact ⟨"bitmap", by simp [names], (compareExact_eq_atom _ _).mp e'⟩
        · simp [e, e'] at h
    · rw [lookup_cons_atom, lookup_cons_atom] at h
      by_cases e : "list" = name
      · subst e; simp at h; subst h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Bdd.leaf_iff.mpr ⟨_, _, _, rfl, eT, eT⟩⟩)))
      · by_cases e' : "bitmap" = name
        · subst e'; simp at h; subst h; exact Or.inl ⟨rfl, 4, rfl, by omega, by omega⟩
        · simp [e, e', mapLookup] at h
  | 6 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
      Or.inl ⟨_, rfl⟩⟩)))))⟩
  | 7 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inl ⟨rfl, 32, rfl, by omega, by omega⟩)⟩
  | 8 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inl ⟨rfl, 64, rfl, by omega, by omega⟩)⟩
  | 9 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inl ⟨rfl, 128, rfl, by omega, by omega⟩)⟩
  | 10 => exact ⟨_, rfl, descrC_singleTL (by simp [names]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      Or.inl ⟨_, rfl⟩⟩)))))⟩

end


/-- The levels of `map_to_list/2` over a group: the leveled classes of the fetch (as `group_fold_setup`), and a chain
of leveled classes above the maps over the fetch's class for the accumulated pairs, whose top class and the maps over it
have exact checks. -/
theorem group_tolist_setup {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧ ∀ d M J, ∃ (K Kp Kl Kh KH KpH : Nat) (Fn Ty Tp TyH TpH : Term → Prop)
        (F H : Nat → Term → Prop),
        SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
        (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
        (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
        (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
        (∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) ∧
        (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
        SPkg Fn Nd TyH nodeExp KH ∧ SPkg Fn Nd TpH nodeExp KpH ∧
        (∀ {j a}, H j a → H (j + 1) a) ∧ (∀ {a}, Tp a → H 0 a) ∧ (∀ {j a}, H j a → TyH a) ∧
        (∀ j, j < J → OptUAt (H j) (H j) (H (j + 1)) GW (gdw TyH Nd nodeExp) Kh []) ∧
        (∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd TyH x w) ∧
        (∀ {x}, TyH x → TpH x) ∧ (∀ {x}, TyH x → ∀ w, TDen Nd TyH x w ↔ TDen Nd TpH x w) ∧
        (∀ {x}, MapC Fn TyH x → TpH x) ∧ (∀ d ∈ domainKinds, Ty (dkdT d)) ∧ (∀ s, Ty (atomT s)) ∧ TyH nilT ∧
        (∀ (kk : Fin 11) (Y : List (Term × Term)), (∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) → Ty (.map Y)) := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun d M J => ?_⟩
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no d M
  have acov := acov_env (k := k) env hn dis
  obtain ⟨Kp, sp'⟩ := spkg_FA G.g G.no acov d (C + 1)
  have e : d + 1 + (C + 1) = d + 1 + C + 1 := by omega
  rw [e] at sp'
  have up : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) x :=
    fun h => td_monoNA (Nat.le_succ _) h
  obtain ⟨Kh, KH, KpH, cJ, H, spH, spH', hcJ, hmono, inH, subH, opsH⟩ :=
    tl_chain env hn dis G.g G.no d (d + 1 + C + 1) J (by omega)
  have upH : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N cJ x := fun h => td_mono hcJ h
  have upH' : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N cJ x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (cJ + 1) x := fun h => td_mono (Nat.le_succ _) h
  refine ⟨K, Kp, Kl, Kh, KH, KpH, _, _, _, _, _, F, H, sp, sp', up, fun hx w => gdw_transferFA sp.gc sp'.gc up hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, fun i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w,
    spH, spH', hmono, inH, subH, opsH, fun hx w => gdw_transferA sp'.gc spH.gc upH hx w, upH',
    fun hx w => gdw_transferA spH.gc spH'.gc upH' hx w, fun h => Or.inr h,
    fun dk hd => td_monoNA (show 1 ≤ d + 1 + C by omega) (Or.inr (dkdT_mapC funA_top (td_termFA 0) hd)),
    fun s => td_monoNA (show 1 ≤ d + 1 + C by omega) (Or.inr (atomT_mapC funA_top (td_termFA 0) s)),
    td_monoNA (show 1 ≤ cJ by omega) (Or.inr ⟨_, rfl, descrC_singleTL (by simp [names])
      (Or.inl ⟨rfl, 4, rfl, by omega, by omega⟩)⟩), fun kk Y hY => ?_⟩
  · obtain ⟨od, oi, ou⟩ := ops [] i hi
    exact OptAt.mk3 ou oi od
  · obtain ⟨C', eC, sC⟩ := dkdT_mapC (Fn := FA (groupNodes k S A v) L N d)
      (E := TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N 0) funA_top (td_termFA 0) (domKind_mem kk)
    rw [dkdT_tabTL, dkdTabTL_map] at eC
    cases eC
    exact td_monoNA (show 1 ≤ d + 1 + C by omega) (Or.inr ⟨Y, rfl, sC.congr hY⟩)

/-! The empty map, and the laws of `map_to_list/1`. -/

/-- The literal of the empty map. -/
abbrev emptyLitG : Term := .tuple #[.integer (-288230376038284242), .atom "closed", .nil]

theorem emptyLit_field {E : Term → Prop} : MField E emptyLitG :=
  mleaf_field (l := []) (Or.inr (Or.inl rfl)) ⟨by simp, by simp⟩ fun k tag l e => by
    obtain ⟨e₁, e₂, -⟩ := tuple3_inj e
    simp only [Term.integer.injEq, Term.atom.injEq] at e₁ e₂
    subst e₁ e₂
    exact ⟨fun _ => by omega, fun h => by simp at h⟩

theorem denMF_emptyLit {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} (ob : OptBase E V den K)
    (w : MW V) : denMF E den emptyLitG w = Bool.true ↔ w = wNone := by
  rw [show emptyLitG = .tuple #[.integer (-288230376038284242), .atom "closed", fieldsTerm []] from rfl,
    denMF_leaf ob ⟨by simp, by simp⟩ (Or.inr (Or.inl rfl))]
  constructor
  · intro h
    funext κ
    cases κ with
    | atom s => simpa [FSem, TagSem, mapLookup, wNone] using h.atoms s
    | dom k i => simpa [TagSem, wNone] using h.doms k i
  · rintro rfl
    exact ⟨fun s => by simp [FSem, TagSem, mapLookup, wNone], fun k i => by simp [TagSem, wNone]⟩

section
variable {Nd : List Term} {B Ty TyH : Term → Prop} {b inner : Term}

/-- A map holding a value at some key gives `map_to_list/1` a pair. -/
theorem inner_of_valueG (sI : InnerSemG Nd B Ty TyH b inner) (aK : ∀ s, ∃ k, TDen Nd Ty (atomT s) k)
    {w : MW GW} (hw : denMF B (TDen Nd Ty) b w = Bool.true) {κ : MKey} {x : GW}
    (hx : w κ = some x) : ∃ y, TDen Nd TyH inner y := by
  cases κ with
  | atom s =>
    obtain ⟨k, hk⟩ := aK s
    exact ⟨_, sI.1 w hw s x hx k hk⟩
  | dom kk i =>
    obtain ⟨v, hv⟩ := kind_witKG kk
    exact ⟨_, sI.2.1 w hw kk i x hx v hv⟩

theorem inner_empty_iffG (sI : InnerSemG Nd B Ty TyH b inner) (aK : ∀ s, ∃ k, TDen Nd Ty (atomT s) k) :
    (∀ y, ¬TDen Nd TyH inner y) ↔ ∀ w, denMF B (TDen Nd Ty) b w = Bool.true → w = wNone := by
  constructor
  · intro h w hw
    funext κ
    cases e : w κ with
    | none => rfl
    | some x => obtain ⟨y, hy⟩ := inner_of_valueG sI aK hw e; exact absurd hy (h y)
  · intro h y hy
    obtain ⟨k, x, -, w, hw, κ, wκ⟩ := sI.2.2 y hy
    rw [h w hw] at wκ
    cases wκ

end


section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono inF sub ops lift

/-- Types of maps only are types of the empty map exactly when their maps are all empty. -/
theorem maps_sub_emptyG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X)) (only : MOnlyT Nd Tp X) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) :
    TSub Nd Tp (.map X) emptyMapT ↔ ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true → w = wNone := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape hX).fields "map" b hb)
  constructor
  · intro h w hw
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b, emptyLitG]
      (by simp [fb, emptyLit_field])
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    have hv : TDen Nd Tp (.map X) (gwMp fs) := by
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
      exact hw
    have he := h _ hv
    rw [emptyMapT, TDen, gdw_map_iff sp'.gc, hn] at he
    simp only [mapLookup, List.find?_cons, compareExact_eq_atom, decide_true, Option.map_some, List.find?_nil,
      equalExact_eq_decide, cond_true] at he
    rw [show (Term.tuple #[.integer (-288230376038284242), .atom "closed", .nil]) = emptyLitG from rfl,
      hfs emptyLitG (by simp)] at he
    exact (denMF_emptyLit ob w).mp he
  · intro h v hv
    have hn := only.1 v hv
    obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hv
    have e := h w' hv
    rw [emptyMapT, TDen, gdw_map_iff sp'.gc, hn]
    simp only [mapLookup, List.find?_cons, compareExact_eq_atom, decide_true, Option.map_some, List.find?_nil,
      equalExact_eq_decide, cond_true]
    rw [show (Term.tuple #[.integer (-288230376038284242), .atom "closed", .nil]) = emptyLitG from rfl,
      hw' emptyLitG emptyLit_field]
    exact (denMF_emptyLit ob w').mpr e


/-- A type of maps meets the empty map exactly when its maps include the empty one. -/
theorem maps_disj_emptyG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X)) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) :
    (∀ v, TDen Nd Tp (.map X) v → TDen Nd Tp emptyMapT v → False) ↔
      ¬denMF (TDA Nd L N n) (TDen Nd Ty) b wNone = Bool.true := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape hX).fields "map" b hb)
  have look : mapLookup [(Term.atom "map", emptyLitG)] (.atom "map") = some emptyLitG := by simp [mapLookup]
  constructor
  · intro h hw
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB wNone [b, emptyLitG]
      (by simp [fb, emptyLit_field])
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    refine h (gwMp fs) ?_ ?_
    · rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
      exact hw
    · rw [emptyMapT, TDen, gdw_map_iff sp'.gc, hn, show (Term.tuple #[.integer (-288230376038284242), .atom "closed",
        .nil]) = emptyLitG from rfl, look, hfs emptyLitG (by simp)]
      exact (denMF_emptyLit ob wNone).mpr rfl
  · intro h v hv he
    have hn : (gptW Tp Nd nodeExp v).1.1 = "map" := by
      rw [emptyMapT, TDen, gdw_map_iff sp'.gc] at he
      by_cases e : (gptW Tp Nd nodeExp v).1.1 = "map"
      · exact e
      · simp [mapLookup, e, dn_none] at he
    obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hv
    rw [emptyMapT, TDen, gdw_map_iff sp'.gc, hn, show (Term.tuple #[.integer (-288230376038284242), .atom "closed",
        .nil]) = emptyLitG from rfl, look, hw' emptyLitG emptyLit_field] at he
    have e := (denMF_emptyLit ob w').mp he
    subst e
    exact h hv

end


theorem lTy_mapCTL {Fn E : Term → Prop} (nil : Bool) (k : Int) {inner : Term} (hi : E inner) (hn : E nilT) :
    MapC Fn E (lTy nil k inner) := by
  have fl : FieldC Fn (TField E) (LF E) (MField E) "list" (.tuple #[.integer k, inner, nilT]) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Bdd.leaf_iff.mpr ⟨k, inner, nilT, rfl, hi, hn⟩⟩)))
  cases nil
  · exact ⟨_, rfl, descrC_singleTL (by simp [names]) fl⟩
  · refine ⟨_, rfl, fun q h => ?_, fun name w h => ?_⟩
    · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
      by_cases e : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
      · exact ⟨"list", by simp [names], (compareExact_eq_atom _ _).mp e⟩
      · by_cases e' : compareExact (fuel q (.atom "bitmap")) q (.atom "bitmap") = .eq
        · exact ⟨"bitmap", by simp [names], (compareExact_eq_atom _ _).mp e'⟩
        · simp [e, e'] at h
    · rw [lookup_cons_atom, lookup_cons_atom] at h
      by_cases e : "list" = name
      · subst e; simp at h; subst h; exact fl
      · by_cases e' : "bitmap" = name
        · subst e'; simp at h; subst h; exact Or.inl ⟨rfl, 4, rfl, by omega, by omega⟩
        · simp [e, e', mapLookup] at h

/-- The levels of `map_to_list/2` on a map type are bounded by the size of its map field. -/
theorem tl_bound (X : List (Term × Term)) : ∃ M J, ∀ b, mapLookup X (.atom "map") = some b →
    sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) ≤ M ∧ 12 * sizeOf b + (bddKeysTL b).length ≤ J := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, 0, fun b h => by cases h⟩
  | some b => exact ⟨_, _, fun b' h => by obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

/-! The laws of `map_to_list/1`, for any recursive node. -/

/-- On a static type of a group, `map_to_list/1` gives `:badmap` exactly on types that are not non-empty types of
maps. -/
theorem g_tolist_badmap {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res s e, Elixir.Module.Types.Descr.«map_to_list/1» (D m) map = .ok res ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) map gMapTop = .ok (boolAtom s) ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) map = .ok (boolAtom e) ∧
      ((res = .atom "badmap" ∧ ¬(s = Bool.true ∧ e = Bool.false)) ∨
        ((∃ T, res = .tuple #[.atom "ok", T]) ∧ s = Bool.true ∧ e = Bool.false)) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_tolist_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, J, hMJ⟩ := tl_bound (match map with | .map X => X | _ => [])
  obtain ⟨K, Kp, Kl, Kh, KH, KpH, Fn, Ty, Tp, TyH, TpH, F, H, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    spH, spH', hmono, inH, subH, opsH, trH, upH, trH', mapCH, kT, aT, nT, -⟩ := lev (n + 1) M J
  clear lev
  have tTop : Tp gMapTop := mapC ⟨_, rfl, descrC_single_map (Or.inl ⟨_, rfl⟩)⟩
  have tyT : Ty map := sub (inF tT)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + K + Kp, fun m hm => ?_⟩
  have rs₂ : Elixir.Module.Types.Descr.«subtype?/2» (D m) map gMapTop =
      .ok (boolAtom (bp (TSub Nd Tp map gMapTop))) := by
    rw [sub2_eq, g_sub3T sp' (up tyT) tTop (by omega)]
  have re := g_empty1T sp tyT (m := m) (by omega)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · obtain ⟨n₁, -⟩ := term_not_mapT sp sp'
    exact ⟨_, _, _, by rw [tolist_one, tolist_term], rs₂, re, Or.inl ⟨rfl, fun h' => n₁ (bp_true.mp h'.1)⟩⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨only, b, inner, Lt, hb, rfl, -, -⟩⟩ :=
    g_tolist pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT tT sD hMJ (m := m) (by omega)
  all_goals refine ⟨_, _, _, by rw [tolist_one]; exact run, rs₂, re, ?_⟩
  · refine Or.inl ⟨rfl, fun ⟨h₁, h₂⟩ => nonly ((monly_iffT sp sp' up tr tyT).mpr ⟨bp_true.mp h₁, ?_⟩)⟩
    exact fun h => absurd (bp_true.mpr h) (by rw [h₂]; simp)
  · obtain ⟨h₁, h₂⟩ := (monly_iffT sp sp' up tr tyT).mp only
    rw [bp_true.mpr h₁, bp_false.mpr h₂]
    exact Or.inr ⟨⟨Lt, rfl⟩, rfl, rfl⟩


/-- On a static type of a group, the lists `map_to_list/1` gives are only the empty list exactly when the maps of the
type are all empty. -/
theorem g_tolist_empty {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_to_list/1» (D m) map = .ok res ∧
      (res = .atom "badmap" ∨ ∃ T s, res = .tuple #[.atom "ok", T] ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T nilT = .ok (boolAtom s) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) map emptyMapT = .ok (boolAtom s)) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_tolist_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, J, hMJ⟩ := tl_bound (match map with | .map X => X | _ => [])
  obtain ⟨K, Kp, Kl, Kh, KH, KpH, Fn, Ty, Tp, TyH, TpH, F, H, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    spH, spH', hmono, inH, subH, opsH, trH, upH, trH', mapCH, kT, aT, nT, -⟩ := lev (n + 1) M J
  clear lev
  have tyT : Ty map := sub (inF tT)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + K + Kp + KpH, fun m hm => ?_⟩
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨_, by rw [tolist_one, tolist_term], Or.inl rfl⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨only, b, inner, Lt, hb, rfl, ne₀, di, si, hL⟩⟩ :=
    g_tolist pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT tT sD hMJ (m := m) (by omega)
  · exact ⟨_, by rw [tolist_one]; exact run, Or.inl rfl⟩
  have tE : Tp emptyMapT := mapC ⟨_, rfl, descrC_single_map emptyLit_field⟩
  have nH : TpH nilT := upH nT
  have aK : ∀ s, ∃ k, TDen Nd Ty (atomT s) k := fun s => ⟨⟨.atm (.atom s), wf_atm _⟩, (atomT_tdenG sp.gc s _).mpr rfl⟩
  have sE := maps_sub_emptyG pl sp sp' up tr mapC mono inF sub ops lift tT only hb
  have iE := inner_empty_iffG si aK
  have rM : Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map X) emptyMapT =
      .ok (boolAtom (bp (TSub Nd Tp (.map X) emptyMapT))) := by
    rw [sub2_eq, g_sub3T sp' (up tyT) tE (by omega)]
  refine ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨Lt, _, rfl, ?_, rM⟩⟩
  rcases hL with ⟨rfl, emp⟩ | ⟨nil, k, rfl, -⟩
  · rw [sub2_eq, g_sub3T spH' nH nH (by omega), bp_true.mpr (show TSub Nd TpH nilT nilT from fun w hw => hw),
      bp_true.mpr (sE.mpr (iE.mp emp))]
  · have tL : TpH (lTy nil k inner) := mapCH (lTy_mapCTL nil k (subH di) nT)
    rw [sub2_eq, g_sub3T spH' tL nH (by omega)]
    congr 2
    rw [Bool.eq_iff_iff, bp_true, bp_true, lTy_sub_nilL spH'.gc nil k (upH (subH di)) nH, sE, ← iE]
    exact forall_congr' fun y => not_congr (trH' (subH di) y).symm

/-- On a static type of a group, the lists `map_to_list/1` gives hold the empty list exactly when the type meets the
empty map. -/
theorem g_tolist_nil {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_to_list/1» (D m) map = .ok res ∧
      (res = .atom "badmap" ∨ ∃ T s, res = .tuple #[.atom "ok", T] ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) nilT T = .ok (boolAtom s) ∧
        Elixir.Module.Types.Descr.«disjoint?/2» (D m) map emptyMapT = .ok (boolAtom (!s))) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_tolist_setup cn rn [map, emptyMapT]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, J, hMJ⟩ := tl_bound (match map with | .map X => X | _ => [])
  obtain ⟨K, Kp, Kl, Kh, KH, KpH, Fn, Ty, Tp, TyH, TpH, F, H, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    spH, spH', hmono, inH, subH, opsH, trH, upH, trH', mapCH, kT, aT, nT, -⟩ := lev (n + 1) M J
  clear lev
  have tyT : Ty map := sub (inF tT)
  have tE' : TDA Nd L N (n + 1) emptyMapT := tda_map (descrC_single_map emptyLit_field) (hx emptyMapT (by simp))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + K + Kp + KpH, fun m hm => ?_⟩
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨_, by rw [tolist_one, tolist_term], Or.inl rfl⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨only, b, inner, Lt, hb, rfl, ne₀, di, si, hL⟩⟩ :=
    g_tolist pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT tT sD hMJ (m := m) (by omega)
  · exact ⟨_, by rw [tolist_one]; exact run, Or.inl rfl⟩
  have nH : TpH nilT := upH nT
  have aK : ∀ s, ∃ k, TDen Nd Ty (atomT s) k := fun s => ⟨⟨.atm (.atom s), wf_atm _⟩, (atomT_tdenG sp.gc s _).mpr rfl⟩
  have dE := maps_disj_emptyG pl sp sp' up tr mapC mono inF sub ops lift tT hb
  have rD : Elixir.Module.Types.Descr.«disjoint?/2» (D m) (.map X) emptyMapT =
      .ok (boolAtom (bp (¬denMF (TDA Nd L N n) (TDen Nd Ty) b wNone = Bool.true))) := by
    rw [g_disj2 pl.pk tT tE' (by omega)]
    congr 2
    rw [Bool.eq_iff_iff, bp_true, bp_true, ← dE]
    exact forall_congr' fun w => by
      rw [lift tT w, lift tE' w, tr tyT w, tr (sub (inF tE')) w]
  have bnot : ∀ (P : Prop), bp (¬P) = !bp P := fun P => by
    by_cases hp : P
    · rw [bp_true.mpr hp, bp_false.mpr (fun h => h hp)]; rfl
    · rw [bp_false.mpr hp, bp_true.mpr hp]; rfl
  rcases hL with ⟨rfl, emp⟩ | ⟨nil, k, rfl, hnil⟩
  · obtain ⟨w₀, hw₀⟩ := ne₀
    have e₀ := (inner_empty_iffG si aK).mp emp w₀ hw₀
    subst e₀
    refine ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨nilT, Bool.true, rfl, ?_, ?_⟩⟩
    · rw [sub2_eq, g_sub3T spH' nH nH (by omega), bp_true.mpr (show TSub Nd TpH nilT nilT from fun w hw => hw)]
    · rw [rD, bp_false.mpr (fun h => h hw₀)]; rfl
  · have tL : TpH (lTy nil k inner) := mapCH (lTy_mapCTL nil k (subH di) nT)
    refine ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨lTy nil k inner, bp (nil = Bool.true), rfl, ?_, ?_⟩⟩
    · rw [sub2_eq, g_sub3T spH' nH tL (by omega), bp_congr (nil_sub_lTyL spH'.gc nil k (upH (subH di)) nH)]
    · rw [rD, bnot, bp_congr hnil]


/-- `map_split_keys_and_domains/1` on the top type selects every key, with the same split at every call depth from a
bound on. -/
theorem term_split_unifTL :
    ∃ rs neg ds B, (∀ m, B ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.atom "term") = .ok (splitT rs neg ds)) ∧
      SplitOk rs neg ds ∧ ∀ κ, SplitKey rs neg ds κ := by
  obtain ⟨T, rT, sT, -, -⟩ := termT (level .nil 0)
  have dT : DE (level .nil 0).E (.map T) := Or.inr ⟨T, rfl, sT⟩
  obtain ⟨rs, neg, ds, rS⟩ := split_mapU dT
  have hm₀ : (level .nil 0).K + 23 ≤ (level .nil 0).K + 23 := Nat.le_refl _
  obtain ⟨rs₁, neg₁, ds₁, run₁, ok, all⟩ := term_split (t := .nil) (n := 0) hm₀
  have eq : ∀ d, Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» d (.atom "term") =
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» d (.map T) := fun d => by
    rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
    simp [rT]
  have e' := (rS ((level .nil 0).K + 23) (Nat.le_refl _)).symm.trans ((eq _).symm.trans run₁)
  obtain ⟨rfl, rfl, rfl⟩ := splitT_eq (Except.ok.inj e')
  refine ⟨rs, neg, ds, (level .nil 0).K + 24, fun m hm => ?_, ok, all⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [eq]
  exact rS k (by omega)

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp TyH : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (trH : ∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd TyH x w)
include sp sp' mapC up tr trH

/-- `tuple/1` of two types of a class: a map over the class holding the pairs of their values. -/
theorem tuple_pairTL {a b : Term} (ha : Ty a) (hb : Ty b) :
    ∃ P, Elixir.Module.Types.Descr.«tuple/1» (Term.list [a, b]) = .ok P ∧ Tp P ∧ Static P ∧
      ∀ w, TDen Nd TyH P w ↔ PairTL Nd Ty a b w := by
  obtain ⟨P, rP, tP, sP⟩ := mtl_pairG sp sp' mapC up tr trH ha hb 0
  obtain ⟨k, run, -⟩ := tuple_run [a, b] (by simp [staticFA sp.gc ha, staticFA sp.gc hb])
  have e : P = .map [(.atom "tuple", .tuple #[.integer k, .atom "closed", Term.list [a, b]])] := by
    rw [mtlF, Erlang.program.«Elixir.Module.Types.Descr:-map_to_list/1-fun-0-/2».pure] at rP
    simp [Elixir.Module.Types.Descr.«-map_to_list/1-fun-0-/2», run] at rP
    exact rP.symm
  subst e
  exact ⟨_, run, tP, Or.inr (Or.inl ⟨_, rfl, by simp [mapLookup]⟩), sP⟩

end


/-- On a static type of a group, the lists `map_to_list/1` gives are lists of pairs of a key and a value `map_get/2`
gets at any key. -/
theorem g_tolist_values {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_to_list/1» (D m) map = .ok res ∧
      (res = .atom "badmap" ∨ ∃ T, res = .tuple #[.atom "ok", T] ∧ ∃ res',
        Elixir.Module.Types.Descr.«map_get/2» (D m) map (.atom "term") = .ok res' ∧
        (res' = .atom "badmap" ∨ res' = .atom "error" ∨ ∃ G P Lq, res' = .tuple #[.atom "ok", G] ∧
          Elixir.Module.Types.Descr.«tuple/1» (Term.list [.atom "term", G]) = .ok P ∧
          Elixir.Module.Types.Descr.«list/1» (D m) P = .ok Lq ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) T Lq = .ok (.atom "true"))) := by
  obtain ⟨rs, neg, ds, Bk, rK, ok, allK⟩ := term_split_unifTL
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_tolist_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨Mt, J, hMJ⟩ := tl_bound (match map with | .map X => X | _ => [])
  obtain ⟨Mg, hMg⟩ := get_bound (match map with | .map X => X | _ => []) rs ds neg
  obtain ⟨K, Kp, Kl, Kh, KH, KpH, Fn, Ty, Tp, TyH, TpH, F, H, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    spH, spH', hmono, inH, subH, opsH, trH, upH, trH', mapCH, kT, aT, nT, -⟩ := lev (n + 1) (Mt + Mg) J
  clear lev
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + K + Kp + KpH, fun m hm => ?_⟩
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨_, by rw [tolist_one, tolist_term], Or.inl rfl⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨only, b, inner, Lt, hb, rfl, ne₀, di, si, hL⟩⟩ :=
    g_tolist pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT tT sD
      (fun b hb => let ⟨h₁, h₂⟩ := hMJ b hb; ⟨by omega, h₂⟩) (m := m) (by omega)
  · exact ⟨_, by rw [tolist_one]; exact run, Or.inl rfl⟩
  obtain ⟨res', run', ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨T', b', rfl, hT', -, hb', -, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift tT sD ok
      (fun b R hb hR => Nat.le_trans (hMg b R hb hR) (by omega)) (m := m) (by omega) (rK m (by omega))
  · exact ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inl rfl⟩⟩
  · exact ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inr (Or.inl rfl)⟩⟩
  refine ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inr (Or.inr ⟨T', ?_⟩)⟩⟩
  rw [hb] at hb'
  cases hb'
  have tyT : Ty (.atom "term") := sp.gc.ops.term
  obtain ⟨P, rP, tP, stP, sP⟩ := tuple_pairTL sp sp' mapC up tr trH tyT (sub hT')
  obtain ⟨k', rlist, -⟩ := list_run stP m
  have hPH : TyH P := subH (inH tP)
  have tLq : TpH (lTy Bool.true k' P) := mapCH (lTy_mapCTL Bool.true k' hPH nT)
  refine ⟨P, lTy Bool.true k' P, rfl, rP, rlist, ?_⟩
  have nH : TpH nilT := upH nT
  rcases hL with ⟨rfl, -⟩ | ⟨nil, k, rfl, -⟩
  · rw [sub2_eq, g_sub3T spH' nH tLq (by omega),
      bp_true.mpr ((nil_sub_lTyL spH'.gc Bool.true k' (upH hPH) nH).mpr rfl)]
    rfl
  · have tL : TpH (lTy nil k inner) := mapCH (lTy_mapCTL nil k (subH di) nT)
    rw [sub2_eq, g_sub3T spH' tL tLq (by omega), bp_true.mpr ?_]
    · rfl
    refine lTy_monoL spH'.gc (fun _ => rfl) k k' (upH (subH di)) (upH hPH) nH fun y hy => ?_
    rw [← trH' (subH di)] at hy
    rw [← trH' hPH, sP]
    obtain ⟨kk, x, rfl, w, hw, κ, wκ⟩ := si.2.2 y hy
    exact ⟨kk, x, rfl, (tyBase sp.gc).den_term kk, (sT' x).mpr ⟨w, hw, κ, allK κ, wκ⟩⟩


/-- On a static type of a group, the lists `map_to_list/1` gives hold the non-empty lists of pairs of an atom key and
a value `map_get/2` gets at that key. -/
theorem g_tolist_atom {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_to_list/1» (D m) map = .ok res ∧
      (res = .atom "badmap" ∨ ∃ T, res = .tuple #[.atom "ok", T] ∧ ∃ res',
        Elixir.Module.Types.Descr.«map_get/2» (D m) map (atomT a) = .ok res' ∧
        (res' = .atom "badmap" ∨ res' = .atom "error" ∨ ∃ G P Lq, res' = .tuple #[.atom "ok", G] ∧
          Elixir.Module.Types.Descr.«tuple/1» (Term.list [atomT a, G]) = .ok P ∧
          Elixir.Module.Types.Descr.«non_empty_list/1» (D m) P = .ok Lq ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) Lq T = .ok (.atom "true"))) := by
  obtain ⟨Y, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif [.atom a] [] (by simp) (by simp)
  have eY : atomT a = .map Y := by
    have rY := (rK Bk (Nat.le_refl _)).1
    have := atom_one a
    simp only [Term.list] at this
    simpa [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2», Term.list, this] using rY
  have keyA : ∀ κ, SplitKey rs neg ds κ ↔ κ = .atom a := fun κ => by
    rw [sk]
    cases κ with
    | atom s => simp [KeysOf]
    | dom k i => simp [KeysOf]
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_tolist_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨Mt, J, hMJ⟩ := tl_bound (match map with | .map X => X | _ => [])
  obtain ⟨Mg, hMg⟩ := get_bound (match map with | .map X => X | _ => []) rs ds neg
  obtain ⟨K, Kp, Kl, Kh, KH, KpH, Fn, Ty, Tp, TyH, TpH, F, H, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    spH, spH', hmono, inH, subH, opsH, trH, upH, trH', mapCH, kT, aT, nT, -⟩ := lev (n + 1) (Mt + Mg) J
  clear lev
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + K + Kp + KpH, fun m hm => ?_⟩
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨_, by rw [tolist_one, tolist_term], Or.inl rfl⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨only, b, inner, Lt, hb, rfl, ne₀, di, si, hL⟩⟩ :=
    g_tolist pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT tT sD
      (fun b hb => let ⟨h₁, h₂⟩ := hMJ b hb; ⟨by omega, h₂⟩) (m := m) (by omega)
  · exact ⟨_, by rw [tolist_one]; exact run, Or.inl rfl⟩
  obtain ⟨res', run', ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨T', b', rfl, hT', -, hb', ⟨x₀, hx₀⟩, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift tT sD ok
      (fun b R hb hR => Nat.le_trans (hMg b R hb hR) (by omega)) (m := m) (by omega) (rK m (by omega)).2
  all_goals rw [← eY] at run'
  · exact ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inl rfl⟩⟩
  · exact ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inr (Or.inl rfl)⟩⟩
  refine ⟨_, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inr (Or.inr ⟨T', ?_⟩)⟩⟩
  rw [hb] at hb'
  cases hb'
  obtain ⟨P, rP, tP, stP, sP⟩ := tuple_pairTL sp sp' mapC up tr trH (aT a) (sub hT')
  obtain ⟨k', -, rnel⟩ := list_run stP m
  have hPH : TyH P := subH (inH tP)
  have tLq : TpH (lTy Bool.false k' P) := mapCH (lTy_mapCTL Bool.false k' hPH nT)
  refine ⟨P, lTy Bool.false k' P, rfl, rP, rnel, ?_⟩
  have nH : TpH nilT := upH nT
  have pairs : ∀ y, TDen Nd TyH P y → TDen Nd TyH inner y := by
    intro y hy
    obtain ⟨kk, x, rfl, hk, hx⟩ := (sP y).mp hy
    obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT' x).mp hx
    obtain rfl := (keyA κ).mp hκ
    exact si.1 w hw a x wκ kk hk
  rcases hL with ⟨rfl, emp⟩ | ⟨nil, k, rfl, -⟩
  · exfalso
    have hk : TDen Nd Ty (atomT a) ⟨.atm (.atom a), wf_atm _⟩ := (atomT_tdenG sp.gc a _).mpr rfl
    exact emp _ (pairs _ ((sP _).mpr ⟨_, x₀, rfl, hk, hx₀⟩))
  · have tL : TpH (lTy nil k inner) := mapCH (lTy_mapCTL nil k (subH di) nT)
    rw [sub2_eq, g_sub3T spH' tLq tL (by omega), bp_true.mpr ?_]
    · rfl
    refine lTy_monoL spH'.gc (fun h => by cases h) k' k (upH hPH) (upH (subH di)) nH fun y hy => ?_
    rw [← trH' hPH] at hy
    rw [← trH' (subH di)]
    exact pairs y hy


/-- On a static type of a group, the lists `map_to_list/1` gives hold the non-empty lists of pairs of a key of a kind
other than atoms and a value `map_get/2` gets at the keys of that kind. -/
theorem g_tolist_kind {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) (kk : Fin 11) :
    ∃ B, ∀ m, B ≤ m → ∃ res Y,
      Elixir.STTDescrProofsTest.«key_type/2» (D m) (Term.list []) (Term.list [.atom (domKind kk)]) = .ok (.map Y) ∧
      Elixir.Module.Types.Descr.«map_to_list/1» (D m) map = .ok res ∧
      (res = .atom "badmap" ∨ ∃ T, res = .tuple #[.atom "ok", T] ∧ ∃ res',
        Elixir.Module.Types.Descr.«map_get/2» (D m) map (.map Y) = .ok res' ∧
        (res' = .atom "badmap" ∨ res' = .atom "error" ∨ ∃ G P Lq, res' = .tuple #[.atom "ok", G] ∧
          Elixir.Module.Types.Descr.«tuple/1» (Term.list [.map Y, G]) = .ok P ∧
          Elixir.Module.Types.Descr.«non_empty_list/1» (D m) P = .ok Lq ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) Lq T = .ok (.atom "true"))) := by
  obtain ⟨Y, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif [] [.atom (domKind kk)] (by simp)
    (by simp; exact domKind_mem kk)
  obtain ⟨Y', rY', lY⟩ := kind_key_runTL kk Bk
  have eY : Y' = Y := by
    have := (rK (Bk + 1) (by omega)).1
    rw [rY'] at this
    simpa using this
  subst eY
  have keyK : ∀ κ, SplitKey rs neg ds κ ↔ ∃ kk' i, κ = .dom kk' i ∧ domKind kk' = domKind kk := fun κ => by
    rw [sk]
    cases κ with
    | atom s => simp [KeysOf, Ne.symm (domKind_ne_atom kk)]
    | dom k i => simp [KeysOf]
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_tolist_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨Mt, J, hMJ⟩ := tl_bound (match map with | .map X => X | _ => [])
  obtain ⟨Mg, hMg⟩ := get_bound (match map with | .map X => X | _ => []) rs ds neg
  obtain ⟨K, Kp, Kl, Kh, KH, KpH, Fn, Ty, Tp, TyH, TpH, F, H, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    spH, spH', hmono, inH, subH, opsH, trH, upH, trH', mapCH, kT, aT, nT, kY⟩ := lev (n + 1) (Mt + Mg) J
  clear lev
  have tY : Ty (.map Y') := kY kk Y' lY
  have semY : ∀ k, TDen Nd Ty (.map Y') k ↔ TDen Nd Ty (dkdT (domKind kk)) k := fun k => by
    rw [dkdT_tabTL, dkdTabTL_map]
    exact gdw_lookup_congr sp.gc lY k
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + K + Kp + KpH, fun m hm => ?_⟩
  have rKm := rK m (by omega)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨_, Y', rKm.1, by rw [tolist_one, tolist_term], Or.inl rfl⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨only, b, inner, Lt, hb, rfl, ne₀, di, si, hL⟩⟩ :=
    g_tolist pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT tT sD
      (fun b hb => let ⟨h₁, h₂⟩ := hMJ b hb; ⟨by omega, h₂⟩) (m := m) (by omega)
  · exact ⟨_, Y', rKm.1, by rw [tolist_one]; exact run, Or.inl rfl⟩
  obtain ⟨res', run', ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨T', b', rfl, hT', -, hb', ⟨x₀, hx₀⟩, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift tT sD ok
      (fun b R hb hR => Nat.le_trans (hMg b R hb hR) (by omega)) (m := m) (by omega) rKm.2
  · exact ⟨_, Y', rKm.1, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inl rfl⟩⟩
  · exact ⟨_, Y', rKm.1, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inr (Or.inl rfl)⟩⟩
  refine ⟨_, Y', rKm.1, by rw [tolist_one]; exact run, Or.inr ⟨Lt, rfl, _, run', Or.inr (Or.inr ⟨T', ?_⟩)⟩⟩
  rw [hb] at hb'
  cases hb'
  obtain ⟨P, rP, tP, stP, sP⟩ := tuple_pairTL sp sp' mapC up tr trH tY (sub hT')
  obtain ⟨k', -, rnel⟩ := list_run stP m
  have hPH : TyH P := subH (inH tP)
  have tLq : TpH (lTy Bool.false k' P) := mapCH (lTy_mapCTL Bool.false k' hPH nT)
  refine ⟨P, lTy Bool.false k' P, rfl, rP, rnel, ?_⟩
  have nH : TpH nilT := upH nT
  have pairs : ∀ y, TDen Nd TyH P y → TDen Nd TyH inner y := by
    intro y hy
    obtain ⟨kv, x, rfl, hk, hx⟩ := (sP y).mp hy
    obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT' x).mp hx
    obtain ⟨kk', i, rfl, ek⟩ := (keyK κ).mp hκ
    refine si.2.1 w hw kk' i x wκ kv ?_
    rw [ek]
    exact dkdT_kind_invG sp.gc kk kv ((semY kv).mp hk)
  rcases hL with ⟨rfl, emp⟩ | ⟨nil, k, rfl, -⟩
  · exfalso
    obtain ⟨v, hv⟩ := kind_witKG kk
    have hk : TDen Nd Ty (.map Y') v := (semY v).mpr (dkdT_kindG sp.gc kk v hv)
    exact emp _ (pairs _ ((sP _).mpr ⟨_, x₀, rfl, hk, hx₀⟩))
  · have tL : TpH (lTy nil k inner) := mapCH (lTy_mapCTL nil k (subH di) nT)
    rw [sub2_eq, g_sub3T spH' tLq tL (by omega), bp_true.mpr ?_]
    · rfl
    refine lTy_monoL spH'.gc (fun h => by cases h) k' k (upH hPH) (upH (subH di)) nH fun y hy => ?_
    rw [← trH' hPH] at hy
    rw [← trH' (subH di)]
    exact pairs y hy

end Elixir.STTDescrProofsTest.Nest
