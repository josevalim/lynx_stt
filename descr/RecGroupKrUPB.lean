module

public import Erlang.program
public import RecGroupKrUPA

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The upper-key law for an update at one call depth, given the old values of both parts at the split of a gradual
key type and at the split of its upper bound, and the maps of the results (`g_upd_grad_coreUP`, `g_upd_static_coreUP`):
the update at the upper bound's split runs, its old values hold those at the key's split, and its maps those the
hypothesis on the maps gives. The modes differ only in where the maps come from. -/

/-- The map component of a result of `map_update_static/5` as `map_update_unchecked/4` reads it. -/
def YCUP (r y : Term) : Prop :=
  (r = .atom "badmap" ∧ y = .map []) ∨ ∃ a e f, r = .tuple #[a, y, e, f]

/-- The old values of a part at two splits: the run at the second exists when the first does. -/
def PartOldUP (Nd : List Term) (Ty E : Term → Prop) (m : Nat) (Z s₁ s₂ op : Term) (rk Os : List String) (ng : Term)
    (Ds Do : List String) (rk₂ Ds₂ : List String) (neg₂ : Term) (md : String) (st : Bool) : Prop :=
  ∀ r₁, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s₁ op (.atom "true") (boolAtom st) = .ok r₁ →
    OldDelUO Nd Ty E Z rk Os ng Ds Do md st r₁ ∧ ∃ r₂,
      Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s₂ op (.atom "true") (boolAtom st) = .ok r₂ ∧
      OldDelUO Nd Ty E Z rk₂ [] neg₂ Ds₂ [] md st r₂

section
variable {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1) K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pk sp mono inF sub ops lift fT fN cg unf

/-- The upper-key law of an update on a gradual map type at one call depth. -/
theorem g_upd_grad_coreUP {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {op : Term} {md : String} {J : Nat} (hJ : J < M) {k : Nat} (hk : Kl + K + 4 ≤ k)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 2)) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true"))
    (PS : PartOldUP Nd Ty (F J) (k + 2) (.map (rmDyn X)) (gsT rk Os ng Ds Do)
      (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op rk Os ng Ds Do rk₂ Ds₂ neg₂ md Bool.true)
    (PD : PartOldUP Nd Ty (F J) (k + 2) Dy (gsT rk Os ng Ds Do)
      (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op rk Os ng Ds Do rk₂ Ds₂ neg₂ md Bool.false)
    (DS : ∀ s r T Y er f, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy s op (.atom "true")
      (.atom "false") = .ok r → r = .tuple #[T, Y, er, f] →
      (s = gsT rk Os ng Ds Do ∨ s = splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) →
      ∃ Y', Y = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none)
    (hF : ∃ b, MFieldOfKG Dy b)
    (MH : ∀ {rS₁ rS₂ rd₁ rd₂ sd sd₂ R : Term} {Yd Yd₂ : List (Term × Term)}, (∃ b, MFieldOfKG Dy b) →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X)) (gsT rk Os ng Ds Do) op
        (.atom "true") (.atom "true") = .ok rS₁ →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X))
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") (.atom "true") = .ok rS₂ →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy (gsT rk Os ng Ds Do) op
        (.atom "true") (.atom "false") = .ok rd₁ →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") (.atom "false") = .ok rd₂ →
      YCUP rS₁ sd → YCUP rS₂ sd₂ → (∃ a e f, rd₁ = .tuple #[a, .map Yd, e, f]) →
      (∃ a e f, rd₂ = .tuple #[a, .map Yd₂, e, f]) →
      Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) sd (.map [(.atom "dynamic", .map Yd)]) = .ok R →
      ∃ R₂, Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) sd₂ (.map [(.atom "dynamic", .map Yd₂)]) = .ok R₂ ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) R R₂ = .ok (.atom "true"))
    {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map X) (gsT rk Os ng Ds Do) op
      (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) R R₂ = .ok (.atom "true") := by
  have hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1 + 1)) Dy (gsT rk Os ng Ds Do)
      op (.atom "true") (.atom "false") = .ok (.tuple #[Td, Yd, ed, fd]) →
      ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none :=
    fun Td Yd ed fd h => DS _ _ _ _ _ _ h rfl (Or.inl rfl)
  obtain ⟨Yd₀, res, sd₀, ⟨Td₀, ed₀, fd₀, hdy⟩, sY₀, hres, hsd, hR⟩ := grad_upd_inv hD hdyn run
  obtain ⟨od, r₂d, rr₂d, od₂⟩ := PD _ hdy
  obtain ⟨os, r₂s, rr₂s, os₂⟩ := PS _ hres
  -- The static part's view at both splits.
  obtain ⟨sv, se, sS, hsv, vS⟩ : ∃ sv se, ((res = .atom "badmap" ∧ sv = .map [] ∧ sd₀ = .map [] ∧ se = []) ∨
      ∃ fs, res = .tuple #[sv, sd₀, Term.list se, fs]) ∧ F J sv ∧
      ∀ x, TDen Nd Ty sv x ↔ ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := by
    rcases os with ⟨rfl | rfl, nm⟩ | ⟨T', Y', el, f, rfl, -, hT, sT, -⟩
    · rcases hsd with ⟨-, rfl⟩ | ⟨_, _, _, e⟩
      · exact ⟨.map [], [], Or.inl ⟨rfl, rfl, rfl, rfl⟩, fN J, fun x =>
          ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
      · cases e
    · rcases hsd with ⟨e, -⟩ | ⟨_, _, _, e⟩
      · cases e
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        exact ⟨.map [], [], Or.inr ⟨.atom "false", by simp [Term.list]⟩, fN J, fun x =>
          ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
    · rcases hsd with ⟨e, -⟩ | ⟨_, _, _, e⟩
      · cases e
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        exact ⟨T', el, Or.inr ⟨boolAtom f, rfl⟩, hT, sT⟩
  obtain ⟨sv₂, sd₂, se₂, sS₂, hsv₂, vS₂⟩ : ∃ sv₂ sd₂ se₂, ((r₂s = .atom "badmap" ∧ sv₂ = .map [] ∧ sd₂ = .map [] ∧
      se₂ = []) ∨ ∃ fs, r₂s = .tuple #[sv₂, sd₂, Term.list se₂, fs]) ∧ F J sv₂ ∧
      ∀ x, TDen Nd Ty sv₂ x ↔ ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk₂ [] neg₂ Ds₂ [] κ ∧
        w κ = some x := by
    rcases os₂ with ⟨rfl | rfl, nm⟩ | ⟨T', Y', el, f, rfl, -, hT, sT, -⟩
    · exact ⟨.map [], .map [], [], Or.inl ⟨rfl, rfl, rfl, rfl⟩, fN J, fun x =>
        ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
    · exact ⟨.map [], .map [], [], Or.inr ⟨.atom "false", by simp [Term.list]⟩, fN J, fun x =>
        ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
    · exact ⟨T', Y', el, Or.inr ⟨boolAtom f, rfl⟩, hT, sT⟩
  -- The dynamic part at the key's split.
  rcases old_viewUO sp (fN J) od with ⟨e, -⟩ | ⟨Td, Yd', el, fd, e, hTd, sTd, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨dT, T', shT, rT, gT, loT, upT⟩ := g_old_unionUO pk sp mono fT fN inF sub cg ops lift unf hJ hsv hTd
    (m := k + 2) (by omega)
  have run' := gupd_runUO hD kD mo hres sS hdy sY₀ shT rT hR
  rw [run] at run'
  have ft : fd = Bool.true := by cases fd <;> simp_all
  subst ft
  simp only [↓reduceIte, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
  obtain ⟨rfl, -⟩ := run'
  -- The flag of the dynamic part carries to the upper bound's split.
  obtain ⟨rk', Ds', -, gs₂, hk₂, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk₂ = rk' := map_atom_injUO erk
  obtain rfl : Ds₂ = Ds' := map_atom_injUO eDs
  have fnd₂ := foundG_key gs gs₂ (fun κ h => (hk₂ κ).mpr ((hkey κ).mp h)) rfl nr₂ (fF rfl)
  have exD := fM rfl
  rcases old_viewUO sp (fN J) od₂ with ⟨rfl, nm⟩ | ⟨Td₂, Yd₂, el₂, fd₂, rfl, hTd₂, sTd₂, -, fF₂, -⟩
  · obtain ⟨u, hu⟩ := exD; exact absurd hu (nm u)
  obtain rfl := fF₂ exD fnd₂
  obtain ⟨Ydl₂, rfl, sY₂⟩ := DS _ _ _ _ _ _ rr₂d rfl (Or.inr rfl)
  obtain ⟨dT₂, T₂, shT₂, rT₂, gT₂, loT₂, upT₂⟩ := g_old_unionUO pk sp mono fT fN inF sub cg ops lift unf hJ hsv₂
    hTd₂ (m := k + 2) (by omega)
  have y₁ : YCUP res sd₀ := by
    rcases sS with ⟨e, -, e', -⟩ | ⟨fs, e⟩
    · exact Or.inl ⟨e, e'⟩
    · exact Or.inr ⟨_, _, _, e⟩
  have y₂ : YCUP r₂s sd₂ := by
    rcases sS₂ with ⟨e, -, e', -⟩ | ⟨fs, e⟩
    · exact Or.inl ⟨e, e'⟩
    · exact Or.inr ⟨_, _, _, e⟩
  obtain ⟨R₂, rR₂, sR⟩ := MH (sd := sd₀) (sd₂ := sd₂) (Yd := Yd₀) (Yd₂ := Ydl₂) hF hres rr₂s hdy rr₂d y₁ y₂
    ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ hR
  have run₂ := gupd_runUO hD kD mo rr₂s sS₂ rr₂d sY₂ shT₂ rT₂ rR₂
  simp only [↓reduceIte] at run₂
  have vals : ∀ {x : GW}, (∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk₂ [] neg₂ Ds₂ [] κ ∧ w κ = some x :=
    fun ⟨w, hw, κ, hκ, e⟩ => ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩
  have valsD : ∀ {x : GW}, (∃ w, MOfUK Nd Ty Dy w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Dy w ∧ ∃ κ, GKey rk₂ [] neg₂ Ds₂ [] κ ∧ w κ = some x :=
    fun ⟨w, hw, κ, hκ, e⟩ => ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩
  have lT : TSub Nd Ty (lower T) (lower T₂) := fun x hx =>
    (loT₂ x).mpr ((vS₂ x).mpr (vals ((vS x).mp ((loT x).mp hx))))
  have uT : TSub Nd Ty (upper T) (upper T₂) := fun x hx => by
    rcases (upT x).mp hx with h | h
    · exact (upT₂ x).mpr (Or.inl ((vS₂ x).mpr (vals ((vS x).mp h))))
    · exact (upT₂ x).mpr (Or.inr ((sTd₂ x).mpr (valsD ((sTd x).mp h))))
  refine ⟨T₂, R₂, Term.list (se₂ ++ el₂), run₂, ?_, sR⟩
  rw [gg_subT sp gT gT₂ (m := k + 2) (by omega), bp_true.mpr ⟨lT, uT⟩]; rfl

omit pk mono inF ops lift cg unf in
/-- The upper-key law of an update on a static map type at one call depth. -/
theorem g_upd_static_coreUP {X : List (Term × Term)} (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {op : Term} {md : String} {J : Nat} {k : Nat} (hk : K ≤ k)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 2)) (.map X) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true"))
    (PS : PartOldUP Nd Ty (F J) (k + 2) (.map X) (gsT rk Os ng Ds Do)
      (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op rk Os ng Ds Do rk₂ Ds₂ neg₂ md Bool.true)
    (MH : ∀ {T Y er f T₂ Y₂ er₂ f₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map X) (gsT rk Os ng Ds Do) op
        (.atom "true") (.atom "true") = .ok (.tuple #[T, Y, er, f]) →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") (.atom "true") =
        .ok (.tuple #[T₂, Y₂, er₂, f₂]) →
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) Y Y₂ = .ok (.atom "true"))
    {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map X) (gsT rk Os ng Ds Do) op
      (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) R R₂ = .ok (.atom "true") := by
  obtain ⟨f₀, h₁⟩ := static_upd_inv sX (m := k + 1) run
  obtain ⟨o₁, r₂, rr₂, o₂⟩ := PS _ h₁
  rcases old_viewUO sp (fN J) o₁ with ⟨e, -⟩ | ⟨T', Y', el, f, e, hT, sT, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have runE := supd_runUO sX mo kD h₁
  rw [run] at runE
  have ft : f = Bool.true := by cases f <;> simp_all
  subst ft
  have fnd := fF rfl
  obtain ⟨rk', Ds', -, gs₂, hk₂, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk₂ = rk' := map_atom_injUO erk
  obtain rfl : Ds₂ = Ds' := map_atom_injUO eDs
  have fnd₂ := foundG_key gs gs₂ (fun κ h => (hk₂ κ).mpr ((hkey κ).mp h)) rfl nr₂ fnd
  have ex := fM rfl
  rcases old_viewUO sp (fN J) o₂ with ⟨rfl, nm⟩ | ⟨T₂, Y₂, el₂, f₂, rfl, hT₂, sT₂, -, fF₂, -⟩
  · obtain ⟨u, hu⟩ := ex; exact absurd hu (nm u)
  obtain rfl := fF₂ ex fnd₂
  have run₂ := supd_runUO sX mo kD (s := splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) rr₂
  refine ⟨T₂, Y₂, Term.list el₂, by rw [run₂]; rfl, ?_, MH h₁ rr₂⟩
  rw [sub2_eq, g_sub3T sp (sub hT) (sub hT₂) (by omega), bp_true.mpr (show TSub Nd Ty T T₂ from fun x hx => by
    obtain ⟨w, hw, κ, hκ, e⟩ := (sT x).mp hx
    exact (sT₂ x).mpr ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩)]
  rfl

end

end Elixir.STTDescrProofsTest.Nest
