module

public import Erlang.program
public import RecGroupKrUPB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The upper-key law of `:keep` and `:reject` of a static value on a map type of a group at one call depth
(`g_kr_grad_coreUP`, `g_kr_static_coreUP`): on each part, the update at the key's split has the old values at its keys
and maps among those of static splits selecting keys of the upper bound's split, and the update at the upper bound's
split runs with exactly those maps (`g_part_krUP`); the generic cores of `RecGroupKrUPB` assemble them. -/

/-- The maps of the update of a part at the upper bound's split: none when the part has no maps, else exactly a set. -/
def MapsExUP {V : Type} (E Ty : Term → Prop) (den : Term → V → Prop) (Ex : Prop) (Y : Term) (S : MW V → Prop) :
    Prop :=
  (Y = .map [] ∧ ¬Ex) ∨ (Ex ∧ MapsYL E Ty den Y S)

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

/-- Keeping or rejecting a static value at the split of a gradual key type and at the split of its upper bound, on a
part of a map type: the old values and flags of both, the maps of the first among those the second gives exactly. -/
theorem g_part_krUP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do) (keepOp v keep)
      (.atom "true") (boolAtom st) = .ok r₁) :
    OldDelUO Nd Ty (F J) Z rk Os ng Ds Do (modeS keep) st r₁ ∧
      (∀ T Y er f, r₁ = .tuple #[T, Y, er, f] →
        MapsYLS (F J) Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
          (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) v keep)) ∧
      ∃ r₂, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk₂.map Term.atom) neg₂
          (Ds₂.map Term.atom)) (keepOp v keep) (.atom "true") (boolAtom st) = .ok r₂ ∧
        OldDelUO Nd Ty (F J) Z rk₂ [] neg₂ Ds₂ [] (modeS keep) st r₂ ∧
        (∀ T Y er f, r₂ = .tuple #[T, Y, er, f] →
          MapsExUP (F J) Ty (TDen Nd Ty) (∃ u, MOfUK Nd Ty Z u) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
            (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) v keep)) := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  have hkL : ∀ M', (∀ S i, i < M' → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) → ∀ k,
      k + 10 = m → HkLUG Nd L N n Ty F M' k (.tuple #[v, .atom "false"]) (modeS keep) := fun M' ops' k hk => by
    have := g_hkL_valUG pl sp sp' up tr mapC mono inF sub ops' lift obT hv vne keep k (by omega)
    cases keep <;> exact this
  obtain ⟨rk', Ds', e₂, gs₂, -, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk' = rk₂ := (map_atom_injUO erk).symm
  obtain rfl : Ds' = Ds₂ := (map_atom_injUO eDs).symm
  refine ⟨g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs (.tuple #[v, .atom "false"])
      (mode_modeS keep) st (fun b R hb hR => (hB b R hb).2.2.1 hR) hm (hkL J opsJ) (by cases keep <;> exact h₁),
    fun T Y er f e => ?_, ?_⟩
  · subst e
    exact g_type_krUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hsf hKP hv vne sv keep hJ
      (fun b R hb hR => (hB b R hb).1 hR) HR hm (boolAtom st) h₁
  · obtain ⟨r₂, rr, hr⟩ := g_type_kr_exactUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ ok₂ nr₂ na₂
      hv vne sv keep hJ (fun b R hb hR => (hB b R hb).2.1 hR) hm st
    refine ⟨r₂, rr, g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs₂
      (.tuple #[v, .atom "false"]) (mode_modeS keep) st (fun b R hb hR => (hB b R hb).2.2.2 hR) hm (hkL J opsJ)
      (by rw [← e₂]; cases keep <;> exact rr), fun T Y er f e => ?_⟩
    rcases hr with ⟨rfl | rfl, nm⟩ | ⟨T', Y', er', f', e', ex, hY⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact Or.inl ⟨rfl, fun ⟨u, hu⟩ => nm u hu⟩
    · rw [e] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
      obtain ⟨-, rfl, -⟩ := e'
      exact Or.inr ⟨ex, hY⟩

end

section
variable {Nd : List Term} {Ty : Term → Prop} {F : Nat → Term → Prop}

/-- The maps of a part at the key's split, from its result, as a map type with a single map field of a level, every
map of which is a map of the static splits selecting keys of the upper bound's split over maps of the part. -/
theorem kr_view₁UP {Z : Term} {rk Os : List String} {ng : Term} {Ds Do : List String} {md : String} {st : Bool}
    {J : Nat} {KP : MKey → Prop} {v : Term} {keep : Bool} {r sd : Term}
    (o : OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r)
    (ys : ∀ T Y er f, r = .tuple #[T, Y, er, f] →
      MapsYLS (F J) Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep))
    (y : YCUP r sd) :
    ∃ Yl S, sd = .map Yl ∧ MapsDL (F J) Ty (TDen Nd Ty) Yl S ∧
      ∀ w, S w → (∃ u, MOfUK Nd Ty Z u) ∧ KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep w := by
  rcases y with ⟨-, rfl⟩ | ⟨a, e, f, rfl⟩
  · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun _ h => h.elim⟩
  obtain ⟨Yl, S, eY, mY, sY⟩ := mapsDL_of_ylsUK (ys _ _ _ _ rfl)
  refine ⟨Yl, S, eY, mY, fun w hw => ⟨?_, sY w hw⟩⟩
  rcases o with ⟨e', -⟩ | ⟨T, Y, el, f', e', ex, -⟩
  · rcases e' with e' | e'
    · cases e'
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
      obtain ⟨-, rfl, -⟩ := e'
      cases eY
      obtain ⟨c, hc, -⟩ := (mY.2.2 w).mpr hw
      simp [mapLookup] at hc
  · exact ex

/-- The maps of a part at the upper bound's split, from its result: when the part has maps, all those of the static
splits. -/
theorem kr_view₂UP {Z : Term} {rk₂ Ds₂ : List String} {neg₂ : Term} {md : String} {st : Bool}
    {J : Nat} {KP : MKey → Prop} {v : Term} {keep : Bool} {r sd : Term}
    (o : OldDelUO Nd Ty (F J) Z rk₂ [] neg₂ Ds₂ [] md st r)
    (ys : ∀ T Y er f, r = .tuple #[T, Y, er, f] →
      MapsExUP (F J) Ty (TDen Nd Ty) (∃ u, MOfUK Nd Ty Z u) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep))
    (y : YCUP r sd) :
    ∃ Yl S, sd = .map Yl ∧ MapsDL (F J) Ty (TDen Nd Ty) Yl S ∧
      ((∃ u, MOfUK Nd Ty Z u) → ∀ w, KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep w → S w) := by
  rcases y with ⟨rfl, rfl⟩ | ⟨a, e, f, rfl⟩
  · rcases o with ⟨-, nm⟩ | ⟨T, Y, el, f', e', -⟩
    · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun ⟨u, hu⟩ => absurd hu (nm u)⟩
    · cases e'
  rcases ys _ _ _ _ rfl with ⟨rfl, nex⟩ | ⟨ex, hY⟩
  · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun h => absurd h nex⟩
  · obtain ⟨Yl, rfl, mY⟩ := mapsDL_of_ylUO hY
    exact ⟨Yl, _, rfl, mY, fun _ w h => h⟩

end

end Elixir.STTDescrProofsTest.Nest
