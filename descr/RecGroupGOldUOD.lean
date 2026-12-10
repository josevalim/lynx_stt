module

public import Erlang.program
public import RecGroupGOldUOC

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at the split of a gradual key type and at the split of its upper bound, on the parts of a map type of a
group, at one call depth (`g_part_delUO`): the old values and found flags of the first, with its maps among those of
the second; the second runs, its maps exactly those of the static splits selecting its keys. -/

/-- The bounds of the levels of a part, for the splits of the shapes, its static form and the upper bound's. -/
def PartBoundUO (Z : Term) (rk Os : List String) (ng : Term) (Ds Do : List String) (A Df : List String) (nf : Term)
    (rk₂ Ds₂ : List String) (neg₂ : Term) (J : Nat) : Prop :=
  ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) nf b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Df.length R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length Ds₂.length R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length +
        Os.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds₂.length + ([] : List String).length + rk₂.length +
        R.length + ([] : List String).length ≤ J)

theorem map_atom_injUO : ∀ {l l' : List String}, l.map Term.atom = l'.map Term.atom → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq, Term.atom.injEq] at h
    rw [h.1, map_atom_injUO h.2]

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

/-- Deleting at the split of a gradual key type, related to a static split of the shapes, and at the split of its upper
bound, on a part of a map type: the first's old values and flag, with its maps among those the second gives exactly;
the second runs, with its old values and flag. -/
theorem g_part_delUO {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do) (cOp (.map []) Bool.true md)
      (.atom "true") (boolAtom st) = .ok r₁) :
    OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r₁ ∧
      (∀ T Y er f, r₁ = .tuple #[T, Y, er, f] →
        MapsYLS (F J) Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
          (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md)) ∧
      ∃ r₂, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk₂.map Term.atom) neg₂
          (Ds₂.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok r₂ ∧
        OldDelUO Nd Ty (F J) Z rk₂ [] neg₂ Ds₂ [] md st r₂ ∧
        (∀ T Y er f, r₂ = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
          MapsYL (F J) Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
            (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md)) := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  obtain ⟨rk', Ds', e₂, gs₂, -, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk' = rk₂ := (map_atom_injUO erk).symm
  obtain rfl : Ds' = Ds₂ := (map_atom_injUO eDs).symm
  refine ⟨g_type_old_delUO pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs hmd st
      (fun b R hb hR => (hB b R hb).2.2.1 hR) hm h₁,
    fun T Y er f e => ?_, ?_⟩
  · subst e
    exact g_type_delUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hsf hKP hmd hJ
      (fun b R hb hR => (hB b R hb).1 hR) HR hm (boolAtom st) h₁
  · obtain ⟨r₂, rr, hr⟩ := g_type_del_exactUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ ok₂ nr₂ na₂
      hmd hJ (fun b R hb hR => (hB b R hb).2.1 hR) hm st
    refine ⟨r₂, rr, g_type_old_delUO pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs₂ hmd st
      (fun b R hb hR => (hB b R hb).2.2.2 hR) hm (by rw [← e₂]; exact rr), fun T Y er f e ex => ?_⟩
    rcases hr with ⟨-, nm⟩ | ⟨T', Y', er', f', e', -, hY⟩
    · exact absurd ex fun ⟨u, hu⟩ => nm u hu
    · rw [e] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
      obtain ⟨-, rfl, -⟩ := e'
      exact hY

end

end Elixir.STTDescrProofsTest.Nest
