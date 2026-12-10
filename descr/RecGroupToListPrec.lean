module

public import Erlang.program
public import RecGroupToList
public import RecGroupGradTuple

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_to_list/2` on the gradual types of a group, and its precision law, for any recursive node.

`map_to_list/2` lists the static part and the dynamic part with `map_to_list_static/2`, and unites the list of the
static part with the list of the dynamic part wrapped as a dynamic type (`opt_union/2`). The lists are exact on the
maps of the parts (`InnerXTP`, `ListXTP`: the pairs at named atoms, at keys of other kinds, and at infinitely many atoms
with any atom), so they are monotone in the maps (`listXTP_sub`), which `precise?/2` compares through finite maps
(`mtTP_sub`). The optimized union runs one level above the lists' class (`group_tolist_setupTP`). -/

/-! The pairs and lists `map_to_list/1` gives, from the maps of a type, over a class. -/

/-- The pairs `map_to_list/1` gives, from the maps of a type, over a class: the values at named atoms with those atoms,
the values at keys of other kinds with keys of their kind, and the values at infinitely many atoms with any atom. -/
def InnerXTP (Nd : List Term) (Ty : Term → Prop) (M : MW GW → Prop) (v : GW) : Prop :=
  (∃ s k x, v = gwTup [k, x] ∧ TDen Nd Ty (atomT s) k ∧ ∃ w, M w ∧ w (.atom s) = some x) ∨
  (∃ kk i k x, v = gwTup [k, x] ∧ gvKindKG k.1 = domKind kk ∧ ∃ w, M w ∧ w (.dom kk i) = some x) ∨
  (∃ k x, v = gwTup [k, x] ∧ TDen Nd Ty (dkdT "atom") k ∧
    ∀ F : List String, ∃ w, M w ∧ ∃ c, c ∉ F ∧ w (.atom c) = some x)

theorem innerXTP_mono {Nd : List Term} {Ty : Term → Prop} {M₁ M₂ : MW GW → Prop} (hM : ∀ u, M₁ u → M₂ u) {v : GW}
    (h : InnerXTP Nd Ty M₁ v) : InnerXTP Nd Ty M₂ v := by
  rcases h with ⟨s, k, x, e, hk, w, hw, wx⟩ | ⟨kk, i, k, x, e, hk, w, hw, wx⟩ | ⟨k, x, e, hk, hF⟩
  · exact Or.inl ⟨s, k, x, e, hk, w, hM w hw, wx⟩
  · exact Or.inr (Or.inl ⟨kk, i, k, x, e, hk, w, hM w hw, wx⟩)
  · exact Or.inr (Or.inr ⟨k, x, e, hk, fun F => let ⟨w, hw, c, hc, wc⟩ := hF F; ⟨w, hM w hw, c, hc, wc⟩⟩)

/-- The list types of `map_to_list/1`, over a class: the empty list when there are no pairs, otherwise lists of the
pairs, holding the empty list exactly when the maps hold the empty map. -/
def ListXTP (Nd : List Term) (Ty TyH : Term → Prop) (M : MW GW → Prop) (Lt : Term) : Prop :=
  (Lt = nilT ∧ (∀ v, ¬InnerXTP Nd Ty M v) ∧ ∀ w, M w → w = wNone) ∨
  ∃ nil k inner, Lt = lTy nil k inner ∧ TyH inner ∧ (∀ v, TDen Nd TyH inner v ↔ InnerXTP Nd Ty M v) ∧
    (nil = Bool.true ↔ M wNone)

/-- The maps of a static map type or of the top type, over a class of fields. -/
def MTTP (B : Term → Prop) (Nd : List Term) (Ty : Term → Prop) (Z : Term) (w : MW GW) : Prop :=
  Z = .atom "term" ∨ ∃ Y b, Z = .map Y ∧ mapLookup Y (.atom "map") = some b ∧ denMF B (TDen Nd Ty) b w = Bool.true

theorem atoms_outTP (F : List String) {c : String}
    (h : mapLookup ((F.map Term.atom).map (·, Term.nil)) (.atom c) = none) : c ∉ F := fun mc => by
  have := (lookup_nil_pairs (F.map Term.atom) (fun a ma => let ⟨s, _, e⟩ := List.mem_map.mp ma; ⟨s, e.symm⟩)
    (.atom c)).mpr (List.mem_map_of_mem mc)
  rw [h] at this; cases this

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- The values a line's tag allows at atoms are at infinitely many atoms of its maps. -/
theorem atom_valsTP (ob : OptBase E V den K) {L : Term} (hL : MLine E L) (ne : ∃ w, InMLine den L w) {x : V}
    (hx : LineTag den L "atom" x) (F : List String) :
    ∃ w, InMLine den L w ∧ ∃ c, c ∉ F ∧ w (.atom c) = some x := by
  obtain ⟨w, hw, κ, hκ, wκ⟩ := tag_witnessO ob hL ne (by simp [domainKinds]) hx ((F.map Term.atom).map (·, Term.nil))
  rcases hκ with ⟨-, c, rfl, hc⟩ | ⟨k, i, e, -⟩
  · exact ⟨w, hw, c, atoms_outTP F hc, wκ⟩
  · exact absurd e.symm (domKind_ne_atom k)

end

/-- The kind of keys of a value other than an atom is a kind of the domains. -/
theorem kind_of_gvTP (v : GVal) (h : gvNameKG v ≠ "atom") : ∃ kk, gvKindKG v = domKind kk := by
  suffices h' : gvKindKG v ≠ "atom" by
    obtain ⟨kk, e⟩ := domKind_of (gvKind_memKG v) h'
    exact ⟨kk, e.symm⟩
  cases v with
  | bit i =>
    intro e
    have := bitKind_mem i
    simp only [gvKindKG] at e
    rw [e] at this
    simp at this
  | atm _ => exact absurd rfl h
  | _ => simp [gvKindKG]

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

/-- `map_to_list_static/3` on the lines of a map field, over a class: exactly the pairs `InnerXTP` gives. -/
theorem inner_exactTP {Kt : Nat} (spH : SPkg Fn Nd TyH nodeExp Kt) (hN : H 0 (.map []))
    (kT : ∀ d ∈ domainKinds, Ty (dkdT d)) (esem : ElemSem B Kf GW (TDen Nd Ty) (fun S => S = []))
    {Mc : Nat} (hM : Kf + 4 + Ke + Kh ≤ Mc) {b : Term} (fb : MField B b)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine (TDen Nd Ty) L w) (hc : fcost lines ≤ M)
    (hj : domCostTL lines + (bddKeysTL b).length ≤ J)
    (sl : ∀ w, denMF B (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w) :
    ∃ inner, Elixir.Module.Types.Descr.«map_to_list_static/3» (D (Mc + 5)) b (Term.list lines) mtlF = .ok inner ∧
      H J inner ∧
      ∀ v, TDen Nd TyH inner v ↔ InnerXTP Nd Ty (fun w => denMF B (TDen Nd Ty) b w = Bool.true) v := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  have hnone : ∀ x, ¬TDen Nd Ty (.map []) x := fun x h => ob.den_none x h
  obtain ⟨inner, run, dI, sIs⟩ := inner_runG sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH
    spH hN kT esem hM fb lines hl hc hj sl
  refine ⟨inner, run, dI, fun v => ?_⟩
  rcases mtl_static3G sp sp' mapC up tr trH ob mz mono inB ops resp fT empF aT hmono inH opsH spH hN kT hM fb lines hl
      hc hj with ⟨L, mL, ⟨l, negs, eL⟩, P, rP, dP, sP⟩ | ⟨no, S, inner', run', hS, named, dI', sI⟩
  · rw [run] at rP; cases rP
    rw [sP]
    obtain ⟨tag, l', negs', e, g, -, -⟩ := hl' L mL
    subst e
    obtain ⟨rfl, -, -⟩ := tuple3_inj eL
    have tagAny : ∀ d x, LineTag (TDen Nd Ty) (.tuple #[.atom "open", fieldsTerm l', Term.list negs']) d x :=
      fun d x => ⟨_, l', negs', rfl, by simp [tagType]; exact ob.den_term x⟩
    constructor
    · rintro ⟨k, x, rfl, -, -⟩
      by_cases ka : gvNameKG k.1 = "atom"
      · refine Or.inr (Or.inr ⟨k, x, rfl, dkdT_atomG sp.gc k ka, fun F' => ?_⟩)
        obtain ⟨w, hw, c, hc, wc⟩ := atom_valsTP ob (hl' _ mL) (hl _ mL).2 (tagAny "atom" x) F'
        exact ⟨w, (sl w).mpr ⟨_, mL, hw⟩, c, hc, wc⟩
      · obtain ⟨kk, ek⟩ := kind_of_gvTP k.1 ka
        obtain ⟨w, hw, κ, hκ, wκ⟩ := tag_witnessO ob (hl' _ mL) (hl _ mL).2 (domKind_mem kk) (tagAny _ x) []
        rcases hκ with ⟨h, -⟩ | ⟨kk', i, e, rfl⟩
        · exact absurd h (domKind_ne_atom kk)
        exact Or.inr (Or.inl ⟨kk', i, k, x, rfl, ek.trans e, w, (sl w).mpr ⟨_, mL, hw⟩, wκ⟩)
    · rintro (⟨s, k, x, rfl, -⟩ | ⟨kk, i, k, x, rfl, -⟩ | ⟨k, x, rfl, -⟩) <;>
        exact ⟨k, x, rfl, ob.den_term k, ob.den_term x⟩
  · rw [run] at run'; cases run'
    rw [sI]
    constructor
    · rintro (⟨L, mL, dl, l, negs, rfl, d, v', mem, md, -, k, x, rfl, hk, hvx⟩ |
        ⟨s, -, k, x, rfl, hk, L, mL, w, hL, hws⟩)
      · obtain ⟨tag, l', negs', e, g, -, -⟩ := (hl _ mL).1
        obtain ⟨e₁, -, -⟩ := tuple3_inj e
        have dv : DomsV B dl := by
          rcases g with rfl | rfl | ⟨dl', rfl, dv⟩
          · exact absurd e₁ (fieldsTerm_ne_atom dl "open")
          · exact absurd e₁ (fieldsTerm_ne_atom dl "closed")
          · rwa [fieldsTerm_inj e₁]
        have lt : LineTag (TDen Nd Ty) (.tuple #[fieldsTerm dl, fieldsTerm l, Term.list negs]) d x :=
          ⟨fieldsTerm dl, l, negs, rfl, by rw [tagType_dom, dom_lookup_of_mem dv mem]; exact hvx⟩
        by_cases da : d = "atom"
        · subst da
          refine Or.inr (Or.inr ⟨k, x, rfl, hk, fun F' => ?_⟩)
          obtain ⟨w, hw, c, hc, wc⟩ := atom_valsTP ob (hl _ mL).1 (hl _ mL).2 lt F'
          exact ⟨w, (sl w).mpr ⟨_, mL, hw⟩, c, hc, wc⟩
        · obtain ⟨w, hw, κ, hκ, wκ⟩ := tag_witnessO ob (hl _ mL).1 (hl _ mL).2 md lt []
          rcases hκ with ⟨h, -⟩ | ⟨kk, i, rfl, rfl⟩
          · exact absurd h da
          exact Or.inr (Or.inl ⟨kk, i, k, x, rfl, dkdT_kind_invG sp.gc kk k hk, w, (sl w).mpr ⟨_, mL, hw⟩, wκ⟩)
      · exact Or.inl ⟨s, k, x, rfl, hk, w, (sl w).mpr ⟨L, mL, hL⟩, hws⟩
    · rintro (⟨s, k, x, rfl, hk, w, hw, hx⟩ | ⟨kk, i, k, x, rfl, hk, w, hw, hx⟩ | ⟨k, x, rfl, hk, hF⟩)
      · rw [← sI]
        exact sIs.1 w hw s x hx k hk
      · rw [← sI]
        exact sIs.2.1 w hw kk i x hx k hk
      · let F' : List String := S.map fun e => match e.1 with | .atom s => s | _ => ""
        obtain ⟨w, hw, c, hc, wc⟩ := hF F'
        have cS : (Term.atom c, Term.nil) ∉ S := fun m => hc (List.mem_map.mpr ⟨_, m, rfl⟩)
        have notR : ∀ a, Term.atom a ∈ S.map Prod.fst → (Term.atom a, Term.nil) ∈ S := fun a h => by
          obtain ⟨e, me, he⟩ := List.mem_map.mp h
          obtain ⟨s', rfl⟩ := hS e me
          simp only [Term.atom.injEq] at he
          subst he
          exact me
        obtain ⟨L, mL, tag, l, negs, rfl, hx'⟩ := unnamed_tagO ob (N := []) (R := S.map Prod.fst) lines hl' sl
          (fun s c _ _ ns nc w => swap_seenO ob.mopsE ob.mdopsE esem named
            (fun h => ns (List.mem_map.mpr ⟨_, h, rfl⟩)) (fun h => nc (List.mem_map.mpr ⟨_, h, rfl⟩)) w)
          (by simp [mapLookup]) (fun h => cS (notR c h)) hw wc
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
            exact Or.inl ⟨_, mL, dl, l, negs, rfl, "atom", v, dom_mem_of_lookup hv, by simp [domainKinds],
              ⟨x, hx'⟩, k, x, rfl, hk, hx'⟩

end

/-! The lists `map_to_list_static/2` gives on the static map types of a group and on the top type. -/

section
variable {Nd : List Term} {Ty : Term → Prop} {M : MW GW → Prop}

/-- A map holding a value at some key gives a pair. -/
theorem innerXTP_of_value {Fn : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty nodeExp K) {w : MW GW} (hw : M w)
    {κ : MKey} {x : GW} (hx : w κ = some x) : ∃ v, InnerXTP Nd Ty M v := by
  cases κ with
  | atom s => exact ⟨_, Or.inl ⟨s, ⟨.atm (.atom s), wf_atm _⟩, x, rfl, (atomT_tdenG gc s _).mpr rfl, w, hw, hx⟩⟩
  | dom kk i =>
    obtain ⟨k, hk⟩ := kind_witKG kk
    exact ⟨_, Or.inr (Or.inl ⟨kk, i, k, x, rfl, hk, w, hw, hx⟩)⟩

theorem innerXTP_none {Fn : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty nodeExp K) (h : ∀ v, ¬InnerXTP Nd Ty M v)
    {w : MW GW} (hw : M w) : w = wNone := by
  funext κ
  cases e : w κ with
  | none => rfl
  | some x => obtain ⟨v, hv⟩ := innerXTP_of_value gc hw e; exact absurd hv (h v)

end

theorem mtTP_map {B : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {Z : List (Term × Term)} {b : Term}
    (hb : mapLookup Z (.atom "map") = some b) (w : MW GW) :
    MTTP B Nd Ty (.map Z) w ↔ denMF B (TDen Nd Ty) b w = Bool.true := by
  constructor
  · rintro (h | ⟨Y, b', e, hb', h⟩)
    · cases h
    · cases e; rw [hb] at hb'; cases hb'; exact h
  · exact fun h => Or.inr ⟨Z, b, rfl, hb, h⟩

theorem mtTP_none {B : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {Z : List (Term × Term)}
    (hb : mapLookup Z (.atom "map") = none) (w : MW GW) : ¬MTTP B Nd Ty (.map Z) w := by
  rintro (h | ⟨Y, b', e, hb', -⟩)
  · cases h
  · cases e; rw [hb] at hb'; cases hb'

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

/-- `map_to_list_static/2` with the pair function on a map type of a group: `:badmap` when it holds no maps,
otherwise the lists of the pairs of its maps. -/
theorem g_tlsTP {Z : List (Term × Term)} (hZ : TDA Nd L N (n + 1) (.map Z))
    (hM : ∀ b, mapLookup Z (.atom "map") = some b →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) ≤ M ∧ 12 * sizeOf b + (bddKeysTL b).length ≤ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_to_list_static/2» (D m) (.map Z) mtlF = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, ¬MTTP (TDA Nd L N n) Nd Ty (.map Z) w) ∨
        (∃ w, MTTP (TDA Nd L N n) Nd Ty (.map Z) w) ∧ ∃ Lt, res = .tuple #[.atom "ok", Lt] ∧
          ListXTP Nd Ty TyH (MTTP (TDA Nd L N n) Nd Ty (.map Z)) Lt) := by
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
  have sX : DescrT Nd L N n Z := tda_succ_fields pl.pk.gc.shape hZ
  have hN : H 0 (.map []) := inH (mapC ⟨[], rfl, descrC_nil⟩)
  cases hb : mapLookup Z (.atom "map") with
  | none =>
    refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, mtTP_none hb⟩⟩
    simp [Elixir.Module.Types.Descr.«map_to_list_static/2», getMapKeys_single, hb]
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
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
    have mt := mtTP_map (B := TDA Nd L N n) (Nd := Nd) (Ty := Ty) hb
    have conv : (fun w => denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true) = MTTP (TDA Nd L N n) Nd Ty (.map Z) :=
      funext fun w => propext (mt w).symm
    obtain ⟨hMb, hJb⟩ := hM b hb
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w hw => ?_⟩⟩
      · simp [Elixir.Module.Types.Descr.«map_to_list_static/2», getMapKeys_single, hb, rl, Term.list]
      · simpa using (inBd w).mp ((mt w).mp hw)
    | cons L₀ rest =>
      obtain ⟨w₀, h₀⟩ := (hl L₀ List.mem_cons_self).2
      have ex : ∃ w, MTTP (TDA Nd L N n) Nd Ty (.map Z) w :=
        ⟨w₀, (mt w₀).mpr ((inBd w₀).mpr ⟨L₀, List.mem_cons_self, h₀⟩)⟩
      obtain ⟨inner, ri, di, sx⟩ := inner_exactTP sp sp' mapC up tr trH ob mz mono inB (fun i hi => (ops' i hi).toU)
        resp sub emp aT hmono inH opsH spH hN kT esem.toElemSem (Mc := Mc) (by omega) fb (L₀ :: rest) hl
        (by omega) (by omega) inBd
      rw [conv] at sx
      by_cases ce : Term.compare (Term.fuel inner (.map [])) inner (.map []) = .eq
      · have emp' : ∀ v, ¬TDen Nd TyH inner v := fun v hv =>
          gdw_none spH.gc v (gdw_resp spH.gc (subH hN) (subH di) (Lynx.Term.compare_eq_symm ce) v hv)
        refine ⟨_, ?_, Or.inr ⟨ex, nilT, rfl, Or.inl ⟨rfl, fun v hv => emp' v ((sx v).mpr hv),
          fun w hw => innerXTP_none sp.gc (fun v hv => emp' v ((sx v).mpr hv)) hw⟩⟩⟩
        simp [Elixir.Module.Types.Descr.«map_to_list_static/2», getMapKeys_single, hb,
          rl, ri, Erlang.erlang.«==/2», ce, Elixir.Module.Types.Descr.«empty_list/0», nilT]
      · obtain ⟨hb', rh, sh⟩ := has_empty (den := TDen Nd Ty) (L₀ :: rest) (fun L m => (hl L m).1) (Mc + 2)
        obtain ⟨k, rlist, rnel⟩ := list_run (staticFA spH.gc (subH di)) (Mc + 5)
        refine ⟨_, ?_, Or.inr ⟨ex, lTy hb' k inner, rfl, Or.inr ⟨hb', k, inner, rfl, subH di, sx, ?_⟩⟩⟩
        · cases hb' <;> simp [Elixir.Module.Types.Descr.«map_to_list_static/2»,
            getMapKeys_single, hb, rl, ri, Erlang.erlang.«==/2», ce, rh, rlist, rnel, lTy]
        · rw [sh, mt, inBd]

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp TyH : Term → Prop} {K Kp Kt : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (trH : ∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd TyH x w) (subH : ∀ {x}, Tp x → TyH x)
  (spH : SPkg Fn Nd TyH nodeExp Kt)
include sp sp' mapC up tr trH subH spH

/-- `map_to_list_static/2` on the top type: lists of all pairs, the pairs of all maps. -/
theorem g_tls_termTP (B : Term → Prop) (m : Nat) :
    ∃ Lt, Elixir.Module.Types.Descr.«map_to_list_static/2» (D (m + 1)) (.atom "term") mtlF =
        .ok (.tuple #[.atom "ok", Lt]) ∧ ListXTP Nd Ty TyH (MTTP B Nd Ty (.atom "term")) Lt := by
  have tt := fun w => (tyBase sp.gc).den_term w
  obtain ⟨P, rP, tP, sP⟩ := mtl_pairG sp sp' mapC up tr trH sp.gc.ops.term sp.gc.ops.term (m + 1)
  obtain ⟨k, rlist, -⟩ := list_run (staticFA spH.gc (subH tP)) (m + 1)
  refine ⟨lTy Bool.true k P, ?_, Or.inr ⟨Bool.true, k, P, rfl, subH tP, fun v => ?_,
    ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩⟩
  · rw [Elixir.Module.Types.Descr.«map_to_list_static/2».eq_def]
    simp [rP, rlist, lTy, getMapKeys]
  · rw [sP]
    constructor
    · rintro ⟨k, x, rfl, -, -⟩
      by_cases ka : gvNameKG k.1 = "atom"
      · refine Or.inr (Or.inr ⟨k, x, rfl, dkdT_atomG sp.gc k ka, fun F => ?_⟩)
        obtain ⟨c, hc⟩ := fresh_str F
        exact ⟨fun κ => if κ = .atom c then some x else none, Or.inl rfl, c, hc, by simp⟩
      · obtain ⟨kk, ek⟩ := kind_of_gvTP k.1 ka
        exact Or.inr (Or.inl ⟨kk, 0, k, x, rfl, ek, fun κ => if κ = .dom kk 0 then some x else none, Or.inl rfl,
          by simp⟩)
    · rintro (⟨s, k, x, rfl, -⟩ | ⟨kk, i, k, x, rfl, -⟩ | ⟨k, x, rfl, -⟩) <;> exact ⟨k, x, rfl, tt k, tt x⟩

end

/-! Lists of more maps hold more lists. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty TyH C : Term → Prop} {K : Nat} (gc : GClass Fn Nd C nodeExp K)
  (upH : ∀ {x}, TyH x → C x) (trH : ∀ {x}, TyH x → ∀ w, TDen Nd TyH x w ↔ TDen Nd C x w) (nT : TyH nilT)
include gc upH trH nT

theorem listXTP_sub {M₁ M₂ : MW GW → Prop} (hM : ∀ u, M₁ u → M₂ u) (ne : ∃ u, M₁ u) {L₁ L₂ : Term}
    (h₁ : ListXTP Nd Ty TyH M₁ L₁) (h₂ : ListXTP Nd Ty TyH M₂ L₂) : TSub Nd C L₁ L₂ := by
  have nC : C nilT := upH nT
  rcases h₁ with ⟨rfl, -, e₁⟩ | ⟨nil₁, k₁, i₁, rfl, d₁, s₁, n₁⟩ <;>
    rcases h₂ with ⟨rfl, x₂, -⟩ | ⟨nil₂, k₂, i₂, rfl, d₂, s₂, n₂⟩
  · exact fun q h => h
  · obtain ⟨u, hu⟩ := ne
    have := e₁ u hu; subst this
    exact (nil_sub_lTyL gc nil₂ k₂ (upH d₂) nC).mpr (n₂.mpr (hM _ hu))
  · refine (lTy_sub_nilL gc nil₁ k₁ (upH d₁) nC).mpr fun y hy => ?_
    rw [← trH d₁] at hy
    exact x₂ y (innerXTP_mono hM ((s₁ y).mp hy))
  · refine lTy_monoL gc (fun h => n₂.mpr (hM _ (n₁.mp h))) k₁ k₂ (upH d₁) (upH d₂) nC fun y hy => ?_
    rw [← trH d₁] at hy
    rw [← trH d₂]
    exact (s₂ y).mpr (innerXTP_mono hM ((s₁ y).mp hy))

end

/-! Optimized unions of gradual types over a class with optimized unions only (as `ggR_opt_union`). -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp

variable {E R : Term → Prop} {Ke : Nat} (eR : ∀ {a}, E a → R a) (rT : ∀ {a}, R a → Ty a)
  (oa : OptUAt E E R GW (gdw Ty Nd nodeExp) Ke [])
  (rcong : ∀ {A B : List (Term × Term)}, R (.map B) → (∀ q, mapLookup A q = mapLookup B q) → R (.map A))
  (rt : R (.atom "term"))
include eR rT oa

/-- The merge of static maps of `E` with the optimized unions of their fields, from call depth `Ke`: its lookups
are those of a type of `R` holding the union of their values. -/
theorem static_unionTP {A B : List (Term × Term)} (hA : E (.map A)) (hB : E (.map B))
    (sA : mapLookup A (.atom "dynamic") = none) (sB : mapLookup B (.atom "dynamic") = none) {k : Nat}
    (hk : Ke ≤ k + 1) :
    ∃ Us, MergeR (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map [])) A B Us ∧
      R (.map Us) ∧ (∀ w, TDen Nd Ty (.map Us) w ↔ TDen Nd Ty (.map A) w ∨ TDen Nd Ty (.map B) w) ∧
      ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
        ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) = .ok u := by
  have nn := fun w => gdw_none sp.gc w
  by_cases nA : A = []
  · subst nA
    exact ⟨B, mergeR_nil_lGO B, eR hB, fun w => ⟨Or.inr, fun h => h.elim (fun h => absurd h (nn w)) id⟩,
      fun q x y h => by simp [mapLookup] at h⟩
  by_cases nB : B = []
  · subst nB
    exact ⟨A, mergeR_nil_rGO A, eR hA, fun w => ⟨Or.inl, fun h => h.elim id (fun h => absurd h (nn w))⟩,
      fun q x y _ h => by simp [mapLookup] at h⟩
  obtain ⟨c, hc, run, sem⟩ := oa.opt_union hA hB (m := k + 1) hk
  rw [opt_union_static_runGO _ _ nA nB sA sB] at run
  have calls₁ := merge_callsGO run (keysT sp (rT <| eR hB))
  have calls : ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) = .ok u := fun q x y hx hy => by
    obtain ⟨u, hu⟩ := calls₁ q x y hx hy
    exact ⟨u, by rw [← ouF_callGO]; exact hu⟩
  obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map [])) (fun q x y => ouF_callGO k _ q x y)
    A B (keysT sp (rT <| eR hB)) calls
  have e := run.symm.trans rU
  cases e
  exact ⟨U, lU, hc, sem, calls⟩

include rcong rt in
/-- Unions of the dynamic parts, as `opt_union/4` takes them. -/
theorem dyn_unionTP {x y : Term} (hx : E x) (hy : E y) (sx : x = .atom "term" ∨ ∃ X, x = .map X)
    (sy : y = .atom "term" ∨ ∃ Y, y = .map Y) {k : Nat} (hk : Ke ≤ k + 1) :
    ∃ u, Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) x y (ouDGO (.map [])) = .ok u ∧ R u ∧
      (u = .atom "term" ∨ ∃ U, u = .map U) ∧ ∀ w, TDen Nd Ty u w ↔ TDen Nd Ty x w ∨ TDen Nd Ty y w := by
  have tt := fun w => (tyBase sp.gc).den_term w
  rcases sx with rfl | ⟨X, rfl⟩
  · exact ⟨_, dyn_union_term_l _ _ _, rt, Or.inl rfl, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  rcases sy with rfl | ⟨Y, rfl⟩
  · exact ⟨_, dyn_union_term_r _ _ _, rt, Or.inl rfl, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  have sX := g_staticT sp (rT <| eR hx) X rfl
  have sY := g_staticT sp (rT <| eR hy) Y rfl
  obtain ⟨Us, mU, tU, semU, calls⟩ := static_unionTP sp eR rT oa hx hy sX sY (k := k) hk
  obtain ⟨V, rV, lV⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "-opt_union/4-fun-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map [])) (fun q x y => ouD_callGO k _ q x y)
    X Y (keysT sp (rT <| eR hy)) calls
  have look : ∀ q, mapLookup V q = mapLookup Us q := mergeR_lookup lV mU calls
  refine ⟨_, by rw [dyn_union_maps]; exact rV, rcong tU look, Or.inr ⟨V, rfl⟩, fun w => ?_⟩
  exact (gdw_lookup_congr sp.gc look w).trans (semU w)

include rcong rt in
/-- Optimized unions of gradual types over a class unite both bounds; with the bounds of the inputs in `E`, the bounds
of the result are in the result class `R` of the operations of `E`. -/
theorem ggR_opt_unionTP {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map []) = .ok c ∧ GGT Nd Ty c ∧
      (R (lower c) ∧ R (upper c)) ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∨ TDen Nd Ty (lower b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∨ TDen Nd Ty (upper b) w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have tt := fun w => (tyBase sp.gc).den_term w
  have nn := fun w => gdw_none sp.gc w
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact ⟨_, opt_union_term_left _ _ _, ggT_term sp, ⟨rt, rt⟩, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩,
      fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨_, opt_union_term_r _ _ _, ggT_term sp, ⟨rt, rt⟩, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩,
      fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  by_cases nX : X = []
  · subst nX
    exact ⟨_, opt_union_nil_l _ _ _, gb, ⟨eR elb, eR eub⟩, fun w => ⟨Or.inr, fun h => h.elim (fun h => absurd h (nn w)) id⟩,
      fun w => ⟨Or.inr, fun h => h.elim (fun h => absurd h (nn w)) id⟩⟩
  by_cases nY : Y = []
  · subst nY
    exact ⟨_, opt_union_nil_r _ _ _, ga, ⟨eR ela, eR eua⟩, fun w => ⟨Or.inl, fun h => h.elim id (fun h => absurd h (nn w))⟩,
      fun w => ⟨Or.inl, fun h => h.elim id (fun h => absurd h (nn w))⟩⟩
  by_cases st : mapLookup X (.atom "dynamic") = none ∧ mapLookup Y (.atom "dynamic") = none
  · have eX : E (.map X) := by rw [← lower_static st.1]; exact ela
    have eY : E (.map Y) := by rw [← lower_static st.2]; exact elb
    obtain ⟨Us, -, tU, semU, calls⟩ := static_unionTP sp eR rT oa eX eY st.1 st.2 (k := k + 1) (by omega)
    obtain ⟨c, hc, run, sem⟩ := oa.opt_union eX eY (m := k + 2) (by omega)
    obtain ⟨U, rU, -⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
      (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []))
      (fun q x y => ouF_callGO (k + 1) _ q x y) X Y (keysT sp (rT <| eR eY)) calls
    rw [opt_union_static_runGO _ _ nX nY st.1 st.2] at run
    have e := run.symm.trans rU
    cases e
    have sU := g_staticT sp (rT hc) U rfl
    rw [lower_static st.1, lower_static st.2, upper_static st.1, upper_static st.2]
    exact ⟨_, by rw [opt_union_static_runGO _ _ nX nY st.1 st.2]; exact rU, Or.inl ⟨rT hc, Or.inr ⟨U, rfl, sU⟩⟩,
      by rw [lower_static sU, upper_static sU]; exact ⟨hc, hc⟩,
      by rw [lower_static sU]; exact sem, by rw [upper_static sU]; exact sem⟩
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp_all
  have hlX : E (.map (rmDyn X)) := ela
  have hlY : E (.map (rmDyn Y)) := elb
  obtain ⟨Us, mU, tU, semU, calls⟩ := static_unionTP sp eR rT oa hlX hlY (rmDyn_staticGO X) (rmDyn_staticGO Y)
    (k := k + 1) (by omega)
  obtain ⟨Du, rDu, tDu, shDu, semDu⟩ := dyn_unionTP sp eR rT oa rcong rt eua eub (GGT.up_shape ga) (GGT.up_shape gb)
    (k := k) (by omega)
  have callsA : ∀ q x y, mapLookup (alignT X) q = some x → mapLookup (alignT Y) q = some y →
      ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []) = .ok u := by
    intro q x y hx hy
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · obtain rfl := (compareExact_eq_atom q _).mp e
      rw [align_dyn] at hx hy; cases hx; cases hy
      exact ⟨Du, by rw [opt_union_dyn]; exact rDu⟩
    · rw [align_lookup X e] at hx; rw [align_lookup Y e] at hy
      exact calls q x y hx hy
  have keysY : ∀ q, (mapLookup (alignT Y) q).isSome → ∃ n, q = .atom n := by
    intro q h
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
    · rw [align_lookup Y e] at h; exact keysT sp (rT <| eR hlY) q h
  obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []))
    (fun q x y => ouF_callGO (k + 1) _ q x y) (alignT X) (alignT Y) keysY callsA
  have run : Elixir.Module.Types.Descr.«opt_union/3» (D (k + 2)) (.map X) (.map Y) (.map []) = .ok (.map U) :=
    (opt_union_run_grad _ _ nX nY g).trans rU
  have lookL : ∀ q, mapLookup (rmDyn U) q = mapLookup Us q := by
    have m₁ := mergeR_rmDyn lU
    rw [rmDyn_alignT, rmDyn_alignT] at m₁
    exact mergeR_lookup m₁ mU calls
  have tL := rcong tU lookL
  have eL : ∀ w, TDen Nd Ty (.map (rmDyn U)) w ↔ TDen Nd Ty (.map Us) w := gdw_lookup_congr sp.gc lookL
  have dU : mapLookup U (.atom "dynamic") = some Du :=
    (lU _).2.2 _ _ _ (align_dyn X) (align_dyn Y) (by rw [opt_union_dyn]; exact rDu)
  have lo : ∀ w, TDen Nd Ty (lower (.map U)) w ↔
      TDen Nd Ty (lower (.map X)) w ∨ TDen Nd Ty (lower (.map Y)) w := fun w => (eL w).trans (semU w)
  have up : ∀ w, TDen Nd Ty (upper (.map U)) w ↔
      TDen Nd Ty (upper (.map X)) w ∨ TDen Nd Ty (upper (.map Y)) w := fun w => by
    rw [upper_dyn dU]; exact semDu w
  refine ⟨_, run, Or.inr ⟨U, Du, rfl, dU, rT tL, rT tDu, fun w h => ?_, shDu⟩, ⟨tL, by rw [upper_dyn dU]; exact tDu⟩,
    lo, up⟩
  have := (up w).mpr (((lo w).mp h).imp (ga.inv w) (gb.inv w))
  rwa [upper_dyn dU] at this

end

/-! The levels of `map_to_list/2` on gradual types. -/

/-- The levels of `map_to_list/2` over a group (as `group_tolist_setup`), with a class `R` one optimized union above
the lists' class `TpH`, with exact checks, closed under maps with the same lookups. -/
theorem group_tolist_setupTP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧ ∀ d M J, ∃ (K Kp Kl Kh KH KpH KR Ko : Nat)
        (Fn Ty Tp TyH TpH R : Term → Prop) (F H : Nat → Term → Prop),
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
        SPkg Fn Nd R nodeExp KR ∧ (∀ {x}, TpH x → R x) ∧ (∀ {x}, TpH x → ∀ w, TDen Nd TpH x w ↔ TDen Nd R x w) ∧
        OptUAt TpH TpH R GW (gdw R Nd nodeExp) Ko [] ∧
        (∀ {A B : List (Term × Term)}, R (.map B) → (∀ q, mapLookup A q = mapLookup B q) → R (.map A)) ∧
        R (.atom "term") := by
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
  -- One optimized union above the lists' class.
  have fo := fnOk_FA G.g G.no acov d
  obtain ⟨B, Ko, hB, ou⟩ := td_opt_union G.g G.no fo (group_mfx env hn G.g) (env_covers env hn) (cJ + 1)
  obtain ⟨KR, spR⟩ := spkg_FA G.g G.no acov d (B - (d + 1))
  have eB : d + 1 + (B - (d + 1)) = B := by omega
  rw [eB] at spR
  have upR : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (cJ + 1) x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N B x := fun h => td_mono (by omega) h
  have rcong : ∀ {A' B' : List (Term × Term)}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N B (.map B') →
      (∀ q, mapLookup A' q = mapLookup B' q) →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N B (.map A') := fun {A' B'} hB' look => by
    obtain ⟨B₁, rfl⟩ : ∃ B₁, B = B₁ + 1 := ⟨B - 1, by omega⟩
    exact td_lookup_congrGO (map_notin spR.gc) _ hB' look
  refine ⟨K, Kp, Kl, Kh, KH, KpH, KR, Ko, _, _, _, _, _, _, F, H, sp, sp', up,
    fun hx w => gdw_transferFA sp.gc sp'.gc up hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, fun i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w,
    spH, spH', hmono, inH, subH, opsH, fun hx w => gdw_transferA sp'.gc spH.gc upH hx w, upH',
    fun hx w => gdw_transferA spH.gc spH'.gc upH' hx w, fun h => Or.inr h,
    fun dk hd => td_monoNA (show 1 ≤ d + 1 + C by omega) (Or.inr (dkdT_mapC funA_top (td_termFA 0) hd)),
    fun s => td_monoNA (show 1 ≤ d + 1 + C by omega) (Or.inr (atomT_mapC funA_top (td_termFA 0) s)),
    td_monoNA (show 1 ≤ cJ by omega) (Or.inr ⟨_, rfl, descrC_singleTL (by simp [names])
      (Or.inl ⟨rfl, 4, rfl, by omega, by omega⟩)⟩),
    spR, upR, fun hx w => gdw_transferA spH'.gc spR.gc upR hx w, ou [], rcong, td_termFA B⟩
  obtain ⟨od, oi, ou'⟩ := ops [] i hi
  exact OptAt.mk3 ou' oi od

/-! `map_to_list/2` on the gradual types of a group. -/

/-- Types holding only maps. -/
def OnlyTP (Nd : List Term) (Tp : Term → Prop) (Z : Term) : Prop :=
  ∀ v, TDen Nd Tp Z v → (gptW Tp Nd nodeExp v).1.1 = "map"

/-- The levels a map type's map field asks of `map_to_list_static/2`. -/
def BndTP (M J : Nat) (Z : Term) : Prop :=
  ∀ Y b, Z = .map Y → mapLookup Y (.atom "map") = some b →
    sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) ≤ M ∧ 12 * sizeOf b + (bddKeysTL b).length ≤ J

theorem bndTP_exists (Z : Term) : ∃ M J, BndTP M J Z := by
  cases Z with
  | map Y =>
    obtain ⟨M, J, h⟩ := tl_bound Y
    exact ⟨M, J, fun Y' b e hb => by cases e; exact h b hb⟩
  | _ => exact ⟨0, 0, fun Y b e => by cases e⟩

theorem bndTP_mono {M J M' J' : Nat} (hM : M ≤ M') (hJ : J ≤ J') {Z : Term} (h : BndTP M J Z) : BndTP M' J' Z :=
  fun Y b e hb => let ⟨h₁, h₂⟩ := h Y b e hb; ⟨by omega, by omega⟩

/-- The lists of `map_to_list/1` are their own bounds. -/
theorem listXTP_runs {Nd : List Term} {Ty TyH : Term → Prop} {M : MW GW → Prop} {Lt : Term}
    (h : ListXTP Nd Ty TyH M Lt) (d : Dispatcher) :
    Elixir.Module.Types.Descr.«lower_bound/1» d Lt = .ok Lt ∧ Elixir.Module.Types.Descr.«upper_bound/1» d Lt = .ok Lt ∧
      ∃ Y, Lt = .map Y ∧ mapLookup Y (.atom "dynamic") = none := by
  obtain ⟨Y, rfl, sY⟩ : ∃ Y, Lt = .map Y ∧ mapLookup Y (.atom "dynamic") = none := by
    rcases h with ⟨rfl, -⟩ | ⟨nil, k, inner, rfl, -⟩
    · exact ⟨_, rfl, by simp [nilT, mapLookup]⟩
    · cases nil <;> exact ⟨_, rfl, by simp [lTy, mapLookup]⟩
  refine ⟨?_, ?_, Y, rfl, sY⟩
  · rw [lower_bound_run (Or.inr ⟨Y, rfl⟩), lower_static sY]
  · rw [upper_bound_run (Or.inr ⟨Y, rfl, fun Dy h => by rw [sY] at h; cases h⟩), upper_static sY]

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp TyH TpH R : Term → Prop} {K Kp Kl Kh Kt KpH KR Ko M J : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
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
  (spH' : SPkg Fn Nd TpH nodeExp KpH) (upH : ∀ {x}, TyH x → TpH x)
  (trH' : ∀ {x}, TyH x → ∀ w, TDen Nd TyH x w ↔ TDen Nd TpH x w) (mapCH : ∀ {x}, MapC Fn TyH x → TpH x)
  (nT : TyH nilT) (spR : SPkg Fn Nd R nodeExp KR) (upR : ∀ {x}, TpH x → R x)
  (trR : ∀ {x}, TpH x → ∀ w, TDen Nd TpH x w ↔ TDen Nd R x w) (ou : OptUAt TpH TpH R GW (gdw R Nd nodeExp) Ko [])
  (rcong : ∀ {A B : List (Term × Term)}, R (.map B) → (∀ q, mapLookup A q = mapLookup B q) → R (.map A))
  (rT : R (.atom "term"))
include pl sp sp' up tr mapC mono inF sub ops lift

/-- `map_only?/1` on a map type of a group: whether it holds only maps. -/
theorem g_monlyTP {Z : List (Term × Term)} (hZ : TDA Nd L N (n + 1) (.map Z)) {m : Nat} (hm : Kp ≤ m) :
    Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (boolAtom (bp (OnlyTP Nd Tp (.map Z)))) := by
  have sX : DescrT Nd L N n Z := tda_succ_fields pl.pk.gc.shape hZ
  have hR : TDA Nd L N (n + 1) (.map (rmM Z)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hZ))
  have rE := g_empty1T sp' (up (sub (inF hR))) (m := m) hm
  have sR : ∀ w, TDen Nd Tp (.map (rmM Z)) w ↔
      TDen Nd Tp (.map Z) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
    rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
    by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
    · simp [h, dn_none]
    · simp [h]
  have mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) =
      .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM Z)) w))) := by
    simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
      equalExact_eq_decide]
    exact rE
  rw [mo, bp_congr]
  exact ⟨fun h v hv => Classical.byContradiction fun ne => h v ((sR v).mpr ⟨hv, ne⟩),
    fun h v hv => ((sR v).mp hv).2 (h v ((sR v).mp hv).1)⟩

/-- Maps of a map type included in another are maps of the other. -/
theorem mtTP_sub {Z₁ Z₂ : Term} (h₁ : TDA Nd L N (n + 1) Z₁) (h₂ : TDA Nd L N (n + 1) Z₂)
    (s₁ : Z₁ = .atom "term" ∨ ∃ Y, Z₁ = .map Y) (s₂ : Z₂ = .atom "term" ∨ ∃ Y, Z₂ = .map Y)
    (hs : TSub Nd Tp Z₁ Z₂) (w : MW GW) :
    MTTP (TDA Nd L N n) Nd Ty Z₁ w → MTTP (TDA Nd L N n) Nd Ty Z₂ w := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have fld : ∀ {Y b}, TDA Nd L N (n + 1) (.map Y) → mapLookup Y (.atom "map") = some b →
      MField (TDA Nd L N n) b := fun hY hb => fieldC_map ((tda_succ_fields pl.pk.gc.shape hY).fields "map" _ hb)
  rcases s₂ with rfl | ⟨Y₂, rfl⟩
  · exact fun _ => Or.inl rfl
  intro hw
  -- A finite map with the same membership in both types.
  obtain ⟨xs, hxs, mem₁⟩ : ∃ xs : List Term, (∀ x ∈ xs, MField (TDA Nd L N n) x) ∧
      ∀ fs : List (MKey × GW), (∀ x ∈ xs, dn "map" (some x) (gptW Tp Nd nodeExp (gwMp fs)).1.2 =
        denMF (TDA Nd L N n) (TDen Nd Ty) x w) → TDen Nd Tp Z₁ (gwMp fs) := by
    rcases hw with rfl | ⟨Y₁, b₁, rfl, hb₁, hw⟩
    · exact ⟨[], by simp, fun fs _ => (tyBase sp'.gc).den_term _⟩
    · refine ⟨[b₁], by simpa using fld h₁ hb₁, fun fs hfs => ?_⟩
      have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
      rw [TDen, gdw_map_iff sp'.gc, hn, hb₁, hfs b₁ (by simp)]
      exact hw
  cases hb₂ : mapLookup Y₂ (.atom "map") with
  | none =>
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w xs hxs
    have hv := hs _ (mem₁ fs hfs)
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    rw [TDen, gdw_map_iff sp'.gc, hn, hb₂, dn_none] at hv
    cases hv
  | some b₂ =>
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w (b₂ :: xs)
      (by simpa using ⟨fld h₂ hb₂, hxs⟩)
    have hv := hs _ (mem₁ fs fun x mx => hfs x (List.mem_cons_of_mem _ mx))
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    rw [TDen, gdw_map_iff sp'.gc, hn, hb₂, hfs b₂ List.mem_cons_self] at hv
    exact Or.inr ⟨Y₂, b₂, rfl, hb₂, hv⟩

end

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp TyH TpH R : Term → Prop} {K Kp Kl Kh Kt KpH KR Ko M J : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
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
  (spH' : SPkg Fn Nd TpH nodeExp KpH) (upH : ∀ {x}, TyH x → TpH x)
  (trH' : ∀ {x}, TyH x → ∀ w, TDen Nd TyH x w ↔ TDen Nd TpH x w) (mapCH : ∀ {x}, MapC Fn TyH x → TpH x)
  (nT : TyH nilT) (spR : SPkg Fn Nd R nodeExp KR) (upR : ∀ {x}, TpH x → R x)
  (trR : ∀ {x}, TpH x → ∀ w, TDen Nd TpH x w ↔ TDen Nd R x w) (ou : OptUAt TpH TpH R GW (gdw R Nd nodeExp) Ko [])
  (rcong : ∀ {A B : List (Term × Term)}, R (.map B) → (∀ q, mapLookup A q = mapLookup B q) → R (.map A))
  (rT : R (.atom "term"))
include pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT spH' upH mapCH nT spR upR ou
  rcong rT

/-- `map_to_list/2` with the pair function on a gradual type of a group: it gives lists exactly when the lower bound
holds only maps and the upper bound some map; then the lists of the static maps, with those of the dynamic maps in the
upper bound. -/
theorem g_tl_semTP {a : Term} (ga : GG Nd L N (n + 1) a) (bl : BndTP M J (lower a)) (bu : BndTP M J (upper a))
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + Kp + Ko + 2 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«map_to_list/2» (D m) a mtlF = .ok r ∧
      ((∃ Lt, r = .tuple #[.atom "ok", Lt]) ↔
        OnlyTP Nd Tp (lower a) ∧ ∃ w, MTTP (TDA Nd L N n) Nd Ty (upper a) w) ∧
      ∀ Lt, r = .tuple #[.atom "ok", Lt] → ∃ lo upB, Elixir.Module.Types.Descr.«lower_bound/1» (D m) Lt = .ok lo ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) Lt = .ok upB ∧ R lo ∧ R upB ∧
        (((∀ v, ¬TDen Nd R lo v) ∧ ∀ w, ¬MTTP (TDA Nd L N n) Nd Ty (lower a) w) ∨
          (∃ w, MTTP (TDA Nd L N n) Nd Ty (lower a) w) ∧
            ∃ sl, ListXTP Nd Ty TyH (MTTP (TDA Nd L N n) Nd Ty (lower a)) sl ∧ ∀ v, TDen Nd R lo v ↔ TDen Nd R sl v) ∧
        ∃ dl, ListXTP Nd Ty TyH (MTTP (TDA Nd L N n) Nd Ty (upper a)) dl ∧
          (∃ w, MTTP (TDA Nd L N n) Nd Ty (upper a) w) ∧ ∀ v, TDen Nd R upB v ↔ TDen Nd R lo v ∨ TDen Nd R dl v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have tt := fun w => (tyBase sp'.gc).den_term w
  have lcls : ∀ {M' : MW GW → Prop} {Lt : Term}, ListXTP Nd Ty TyH M' Lt → TpH Lt := fun h => by
    rcases h with ⟨rfl, -⟩ | ⟨nil, k, inner, rfl, hi, -⟩
    · exact upH nT
    · exact mapCH (lTy_mapCTL nil k hi nT)
  have g_tls := fun {Z : List (Term × Term)} (hZ : TDA Nd L N (n + 1) (.map Z)) (hb : ∀ b,
      mapLookup Z (.atom "map") = some b →
        sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) ≤ M ∧ 12 * sizeOf b + (bddKeysTL b).length ≤ J) =>
    g_tlsTP pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT hZ hb (m := k + 1)
      (by omega)
  rcases ga with ⟨ha, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, hX, hDy, inv, -, sh⟩
  · -- The top type gives `:badmap`.
    refine ⟨_, tolist_term _ _, ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨h, _⟩ => ?_⟩, fun _ h => by cases h⟩
    have := h ⟨.atm .nil, wf_atm _⟩ (tt _)
    rw [gptW_nameKG] at this
    simp [gvNameKG] at this
  · -- Static maps.
    rw [lower_static sA] at bl ⊢
    rw [upper_static sA]
    have mo := g_monlyTP pl sp sp' up tr mapC mono inF sub ops lift ha (m := k + 1) (by omega)
    rw [Elixir.Module.Types.Descr.«map_to_list/2».eq_def]
    simp only [Erlang.maps.«take/2», sA, mo]
    by_cases ok : OnlyTP Nd Tp (.map A)
    rotate_left
    · rw [bp_false.mpr ok]
      exact ⟨.atom "badmap", by simp [boolAtom, Lynx.Term.isMember], ⟨fun ⟨_, h⟩ => (by cases h),
        fun ⟨h, _⟩ => absurd h ok⟩, fun _ h => by cases h⟩
    rw [bp_true.mpr ok]
    obtain ⟨res, run, ⟨rfl, no⟩ | ⟨ex, Lt, rfl, hL⟩⟩ := g_tls ha (fun b hb => bl A b rfl hb)
    · exact ⟨.atom "badmap", by simp [boolAtom, Lynx.Term.isMember, run], ⟨fun ⟨_, h⟩ => (by cases h),
        fun ⟨_, w, hw⟩ => absurd hw (no w)⟩, fun _ h => by cases h⟩
    refine ⟨_, by simp [boolAtom, Lynx.Term.isMember, run], ⟨fun _ => ⟨ok, ex⟩, fun _ => ⟨Lt, rfl⟩⟩, fun L' e => ?_⟩
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at e
    subst e
    obtain ⟨lb, ub, -⟩ := listXTP_runs hL (D (k + 1))
    exact ⟨Lt, Lt, lb, ub, upR (lcls hL), upR (lcls hL), Or.inr ⟨ex, Lt, hL, fun v => Iff.rfl⟩, Lt, hL, ex,
      fun v => (or_self_iff).symm⟩
  · -- Gradual maps.
    have lX : lower (.map X) = .map (rmDyn X) := rfl
    rw [lX] at bl ⊢
    rw [upper_dyn hD] at bu ⊢
    have mo := g_monlyTP pl sp sp' up tr mapC mono inF sub ops lift hX (m := k + 1) (by omega)
    rw [Elixir.Module.Types.Descr.«map_to_list/2».eq_def]
    simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
    have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl
    rw [eS]
    simp only [Lynx.Except.ok_bind]
    by_cases ok : OnlyTP Nd Tp (.map (rmDyn X))
    rotate_left
    · rw [bp_false.mpr ok] at mo
      exact ⟨.atom "badmap", by simp [mo, boolAtom, Lynx.Term.isMember], ⟨fun ⟨_, h⟩ => (by cases h),
        fun ⟨h, _⟩ => absurd h ok⟩, fun _ h => by cases h⟩
    rw [bp_true.mpr ok] at mo
    obtain ⟨rd, rrd, hd⟩ : ∃ rd, Elixir.Module.Types.Descr.«map_to_list_static/2» (D (k + 1)) Dy mtlF = .ok rd ∧
        ((rd = .atom "badmap" ∧ ∀ w, ¬MTTP (TDA Nd L N n) Nd Ty Dy w) ∨
          (∃ w, MTTP (TDA Nd L N n) Nd Ty Dy w) ∧ ∃ dl, rd = .tuple #[.atom "ok", dl] ∧
            ListXTP Nd Ty TyH (MTTP (TDA Nd L N n) Nd Ty Dy) dl) := by
      rcases sh with rfl | ⟨BD, rfl⟩
      · obtain ⟨Lt, rL, hL⟩ := g_tls_termTP sp sp' mapC up tr trH (fun h => subH (inH h)) spH (TDA Nd L N n) k
        exact ⟨_, rL, Or.inr ⟨⟨wNone, Or.inl rfl⟩, Lt, rfl, hL⟩⟩
      · exact g_tls hDy (fun b hb => bu BD b rfl hb)
    rcases hd with ⟨rfl, noD⟩ | ⟨exD, dl, rfl, hdl⟩
    · exact ⟨.atom "badmap", by simp [mo, boolAtom, Lynx.Term.isMember, rrd], ⟨fun ⟨_, h⟩ => (by cases h),
        fun ⟨_, w, hw⟩ => absurd hw (noD w)⟩, fun _ h => by cases h⟩
    obtain ⟨-, -, Yl, rfl, sDl⟩ := listXTP_runs hdl (D (k + 1))
    have tDl : TpH (.map Yl) := lcls hdl
    have lo0 : lower (.map [(.atom "dynamic", .map Yl)]) = .map [] := by
      show Term.map (rmDyn _) = _
      rw [rmDyn_cons_dyn]; rfl
    have up0 : upper (.map [(.atom "dynamic", .map Yl)]) = .map Yl := upper_dyn (by simp [mapLookup])
    have ub0 : UB (.map [(.atom "dynamic", .map Yl)]) := Or.inr ⟨_, rfl, fun Dy' h => by
      simp [mapLookup] at h; exact Or.inr ⟨Yl, h.symm⟩⟩
    obtain ⟨rS, rrS, hS⟩ := g_tls hX (fun b hb => bl _ b rfl hb)
    rcases hS with ⟨rfl, noS⟩ | ⟨exS, sl, rfl, hsl⟩
    · refine ⟨.tuple #[.atom "ok", .map [(.atom "dynamic", .map Yl)]], ?_,
        ⟨fun _ => ⟨ok, exD⟩, fun _ => ⟨_, rfl⟩⟩, fun L' e => ?_⟩
      · simp [mo, boolAtom, Lynx.Term.isMember, rrd, rrS, getMapKeys_single, sDl]
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at e
      subst e
      refine ⟨.map [], .map Yl, by rw [lower_bound_run (Or.inr ⟨_, rfl⟩), lo0],
        by rw [upper_bound_run ub0, up0], spR.gc.ops.none, upR tDl,
        Or.inl ⟨fun v h => gdw_none spR.gc v h, noS⟩, .map Yl, hdl, exD, fun v => ?_⟩
      exact ⟨Or.inr, fun h => h.elim (fun h => absurd h (gdw_none spR.gc v)) id⟩
    obtain ⟨-, -, Ys, rfl, sYs⟩ := listXTP_runs hsl (D (k + 1))
    have tYs : TpH (.map Ys) := lcls hsl
    have ga' : GGT Nd R (.map Ys) := Or.inl ⟨upR tYs, Or.inr ⟨Ys, rfl, sYs⟩⟩
    have gb' : GGT Nd R (.map [(.atom "dynamic", .map Yl)]) := by
      refine Or.inr ⟨_, .map Yl, rfl, by simp [mapLookup], ?_, upR tDl, fun w h => ?_, Or.inr ⟨Yl, rfl⟩⟩
      · rw [rmDyn_cons_dyn]; exact spR.gc.ops.none
      · rw [rmDyn_cons_dyn] at h; exact absurd h (gdw_none spR.gc w)
    obtain ⟨c, rc, gc, ⟨lc, uc⟩, slo, sup⟩ := ggR_opt_unionTP spR upR (fun h => h) ou rcong rT ga' gb'
      (by rw [lower_static sYs]; exact tYs) (by rw [upper_static sYs]; exact tYs)
      (by rw [lo0]; exact spH'.gc.ops.none) (by rw [up0]; exact tDl) (m := k + 1) (by omega)
    have rc' : Elixir.Module.Types.Descr.«opt_union/2» (D (k + 1)) (.map Ys)
        (.map [(.atom "dynamic", .map Yl)]) = .ok c := rc
    refine ⟨.tuple #[.atom "ok", c], ?_, ⟨fun _ => ⟨ok, exD⟩, fun _ => ⟨_, rfl⟩⟩, fun L' e => ?_⟩
    · simp [mo, boolAtom, Lynx.Term.isMember, rrd, rrS, getMapKeys_single, sDl, rc']
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at e
    subst e
    refine ⟨_, _, lower_bound_run gc.shape, upper_bound_run (GGT.ubGN gc), lc, uc,
      Or.inr ⟨exS, .map Ys, hsl, fun v => ?_⟩, .map Yl, hdl, exD, fun v => ?_⟩
    · rw [slo, lower_static sYs, lo0]
      exact ⟨fun h => h.resolve_right (gdw_none spR.gc v), Or.inl⟩
    · rw [sup, slo, upper_static sYs, lower_static sYs, up0, lo0]
      exact ⟨fun h => h.imp_left Or.inl, fun h => h.imp_left fun h => h.resolve_right (gdw_none spR.gc v)⟩


include trH' trR in
/-- The lists of less precise gradual maps of a group are less precise. -/
theorem g_tl_precTP {a a₂ : Term} (ga : GG Nd L N (n + 1) a) (ga₂ : GG Nd L N (n + 1) a₂)
    (bl : BndTP M J (lower a)) (bu : BndTP M J (upper a)) (bl₂ : BndTP M J (lower a₂))
    (bu₂ : BndTP M J (upper a₂)) (hlo : GSub Nd L N (n + 1) (lower a₂) (lower a))
    (hup : GSub Nd L N (n + 1) (upper a) (upper a₂))
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + Kp + Ko + 2 + KR ≤ m)
    {Lt : Term} (run : Elixir.Module.Types.Descr.«map_to_list/2» (D m) a mtlF = .ok (.tuple #[.atom "ok", Lt])) :
    ∃ L₂, Elixir.Module.Types.Descr.«map_to_list/2» (D m) a₂ mtlF = .ok (.tuple #[.atom "ok", L₂]) ∧
      «precise?/2» (D m) Lt L₂ = .ok (.atom "true") := by
  have lcls : ∀ {M' : MW GW → Prop} {Lt : Term}, ListXTP Nd Ty TyH M' Lt → TpH Lt := fun h => by
    rcases h with ⟨rfl, -⟩ | ⟨nil, k, inner, rfl, hi, -⟩
    · exact upH nT
    · exact mapCH (lTy_mapCTL nil k hi nT)
  have toTp : ∀ {x y}, TDA Nd L N (n + 1) x → TDA Nd L N (n + 1) y → GSub Nd L N (n + 1) x y →
      TSub Nd Tp x y := fun hx hy h w hw =>
    (tr (sub (inF hy)) w).mp ((lift hy w).mp (h w ((lift hx w).mpr ((tr (sub (inF hx)) w).mpr hw))))
  have shL : ∀ {b}, GG Nd L N (n + 1) b → lower b = .atom "term" ∨ ∃ Y, lower b = .map Y := fun gb => by
    rcases gb.shape with rfl | ⟨X, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  have shU : ∀ {b}, GG Nd L N (n + 1) b → upper b = .atom "term" ∨ ∃ Y, upper b = .map Y := fun gb => by
    rcases gb.ub with rfl | ⟨X, rfl, hd⟩
    · exact Or.inl rfl
    · cases e : mapLookup X (.atom "dynamic") with
      | none => exact Or.inr ⟨X, upper_static e⟩
      | some Dy => rw [upper_dyn e]; exact hd Dy e
  have mts := fun {Z₁ Z₂ : Term} => mtTP_sub pl sp sp' up tr mapC mono inF sub ops lift (Z₁ := Z₁) (Z₂ := Z₂)
  obtain ⟨r, run', iffA, semA⟩ := g_tl_semTP pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT
    aT spH' upH mapCH nT spR upR ou rcong rT ga bl bu (m := m) (by omega)
  rw [run] at run'; cases run'
  obtain ⟨onlyA, neA⟩ := iffA.mp ⟨_, rfl⟩
  have muA : ∀ w, MTTP (TDA Nd L N n) Nd Ty (upper a) w → MTTP (TDA Nd L N n) Nd Ty (upper a₂) w :=
    mts ga.up ga₂.up (shU ga) (shU ga₂) (toTp ga.up ga₂.up hup)
  have msB : ∀ w, MTTP (TDA Nd L N n) Nd Ty (lower a₂) w → MTTP (TDA Nd L N n) Nd Ty (lower a) w :=
    mts ga₂.lo ga.lo (shL ga₂) (shL ga) (toTp ga₂.lo ga.lo hlo)
  have msA : ∀ w, MTTP (TDA Nd L N n) Nd Ty (lower a) w → MTTP (TDA Nd L N n) Nd Ty (upper a) w :=
    mts ga.lo ga.up (shL ga) (shU ga) (toTp ga.lo ga.up ga.inv)
  obtain ⟨r₂, run₂, iffB, semB⟩ := g_tl_semTP pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH
    kT aT spH' upH mapCH nT spR upR ou rcong rT ga₂ bl₂ bu₂ (m := m) (by omega)
  obtain ⟨L₂, rfl⟩ := iffB.mpr ⟨fun v h => onlyA v (toTp ga₂.lo ga.lo hlo v h),
    let ⟨w, hw⟩ := neA; ⟨w, muA w hw⟩⟩
  obtain ⟨lA, uA, rlA, ruA, tlA, tuA, hlA, dA, hdA, neUA, suA⟩ := semA Lt rfl
  obtain ⟨lB, uB, rlB, ruB, tlB, tuB, hlB, dB, hdB, neUB, suB⟩ := semB L₂ rfl
  have conv : ∀ {M₁ M₂ : MW GW → Prop} {L₁ L₂' : Term}, (∀ u, M₁ u → M₂ u) → (∃ u, M₁ u) →
      ListXTP Nd Ty TyH M₁ L₁ → ListXTP Nd Ty TyH M₂ L₂' → ∀ v, TDen Nd R L₁ v → TDen Nd R L₂' v :=
    fun hM ne h₁ h₂ v hv => (trR (lcls h₂) v).mp
      (listXTP_sub spH'.gc upH trH' nT hM ne h₁ h₂ v ((trR (lcls h₁) v).mpr hv))
  refine ⟨L₂, run₂, g_prec_bounds spR (by omega) rlA ruA rlB ruB tlA tuA tlB tuB (fun v h => ?_) (fun v h => ?_)⟩
  · rcases hlB with ⟨noB, -⟩ | ⟨neSB, slB, hslB, eB⟩
    · exact absurd h (noB v)
    obtain ⟨u, hu⟩ := neSB
    rcases hlA with ⟨-, noA⟩ | ⟨-, slA, hslA, eA⟩
    · exact absurd (msB u hu) (noA u)
    exact (eA v).mpr (conv msB ⟨u, hu⟩ hslB hslA v ((eB v).mp h))
  · refine (suB v).mpr (Or.inr ?_)
    rcases (suA v).mp h with h | h
    · rcases hlA with ⟨noA, -⟩ | ⟨neSA, slA, hslA, eA⟩
      · exact absurd h (noA v)
      exact conv (fun u h => muA u (msA u h)) neSA hslA hdB v ((eA v).mp h)
    · exact conv muA neUA hdA hdB v h

end

/-! The precision law of `map_to_list/1`, for any recursive node. -/

/-- The lists of less precise gradual maps of a group are less precise. -/
theorem g_tolist_preciseTP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map map₂ : Term} (ct : Canonical map) (ct₂ : Canonical map₂) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) map (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) map₂ (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «precise?/2» (D m) map map₂ = .ok (.atom "true") →
      ∀ Lt, Elixir.Module.Types.Descr.«map_to_list/1» (D m) map = .ok (.tuple #[.atom "ok", Lt]) →
      ∃ L₂, Elixir.Module.Types.Descr.«map_to_list/1» (D m) map₂ = .ok (.tuple #[.atom "ok", L₂]) ∧
        «precise?/2» (D m) Lt L₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_tolist_setupTP cn rn [map, map₂]
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  by_cases ex : ∃ m₀, K₀ ≤ m₀ ∧
      «arrows_gradual?/2» (D m₀) map (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m₀) map₂ (.tuple #[.integer n, node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀, fun m hm h h₂ => absurd ⟨m, hm, h, h₂⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀, h₀'⟩ := ex
  have gT := gg_of_gradual cn mt n pk hm₀ h₀ ct (hx _ (by simp))
  have gT₂ := gg_of_gradual cn mt n pk hm₀ h₀' ct₂ (hx _ (by simp))
  obtain ⟨M₁, J₁, b₁⟩ := bndTP_exists (lower map)
  obtain ⟨M₂, J₂, b₂⟩ := bndTP_exists (upper map)
  obtain ⟨M₃, J₃, b₃⟩ := bndTP_exists (lower map₂)
  obtain ⟨M₄, J₄, b₄⟩ := bndTP_exists (upper map₂)
  obtain ⟨K, Kp, Kl, Kh, KH, KpH, KR, Ko, Fn, Ty, Tp, TyH, TpH, R, F, H, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub,
    ops, lift, spH, spH', hmono, inH, subH, opsH, trH, upH, trH', mapCH, kT, aT, nT, spR, upR, trR, ou, rcong, rT⟩ :=
    lev (n + 1) (M₁ + M₂ + M₃ + M₄) (J₁ + J₂ + J₃ + J₄)
  clear lev
  refine ⟨K₀ + K₀ + K₀ + 3 + Kp + Kl + K + (K₀ + K₀ + 3 + Kp + Kl + K) + Kh + 20 + Kp + Ko + 2 + KR,
    fun m hm _ _ pr Lt run => ?_⟩
  obtain ⟨lo, hi⟩ := gg_precise_ok pk gT gT₂ (by omega) pr
  rw [tolist_one] at run ⊢
  exact g_tl_precTP pl sp sp' up tr mapC mono inF sub ops lift spH hmono inH subH opsH trH kT aT spH' upH trH' mapCH nT
    spR upR trR ou rcong rT gT gT₂ (bndTP_mono (by omega) (by omega) b₁) (bndTP_mono (by omega) (by omega) b₂)
    (bndTP_mono (by omega) (by omega) b₃) (bndTP_mono (by omega) (by omega) b₄) lo hi (m := m) (by omega) run

end Elixir.STTDescrProofsTest.Nest
