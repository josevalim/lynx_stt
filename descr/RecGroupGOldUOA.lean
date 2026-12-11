module

public import Erlang.program
public import RecGroupDelFlag
public import RecGroupDelOld
public import GradualPrecision

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static_dnf/6` for a constant at the split of a gradual key type (`gsT`), on the static map types of a
recursive group, asking for the old values (the phase-1 `dnf_val_g`, `dnf_flag_g` and `dnf_gvf` over leveled classes):
the old values, which climb one level per domain and per named key above the fetches, are the values at the keys, and
the found flag is `FoundG`. -/

/-- `minus_atoms` with the length of the difference. -/
theorem minus_atoms_lenUO (ks B : List String) : ∃ ks' : List String,
    Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) (Term.list (B.map Term.atom)) =
      .ok (Term.list (ks'.map Term.atom)) ∧
    (∀ s ∈ ks', s ∈ ks) ∧ (∀ s ∈ ks, s ∉ B → s ∈ ks') ∧ ks'.length ≤ ks.length := by
  have step : ∀ (B : List String) (L : List String), ∃ L' : List String,
      List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
        (L.map Term.atom) (B.map Term.atom) = L'.map Term.atom ∧
      (∀ s ∈ L', s ∈ L) ∧ (∀ s ∈ L, s ∉ B → s ∈ L') ∧ L'.length ≤ L.length := by
    intro B
    induction B with
    | nil => intro L; exact ⟨L, rfl, fun _ h => h, fun _ h _ => h, Nat.le_refl _⟩
    | cons b B ih =>
      intro L
      have e : List.eraseP (fun x => decide (compareExact (x.fuel (.atom b)) x (.atom b) = .eq)) (L.map Term.atom) =
          (L.eraseP (fun s => decide (s = b))).map Term.atom := by
        rw [List.eraseP_map]
        simp [Function.comp_def, compareExact_eq_atom]
      obtain ⟨L', e', s₁, s₂, l₂⟩ := ih (L.eraseP (fun s => decide (s = b)))
      refine ⟨L', ?_, fun s ms => List.mem_of_mem_eraseP (s₁ s ms),
        fun s ms nb => s₂ s ?_ fun m => nb (List.mem_cons_of_mem _ m),
        Nat.le_trans l₂ List.length_eraseP_le⟩
      · simp only [List.map_cons, List.foldl_cons]; rw [e]; exact e'
      · have nb' : ¬decide (s = b) = Bool.true := by simpa using fun h : s = b => nb (h ▸ List.mem_cons_self)
        exact (List.mem_eraseP_of_neg (p := fun x => decide (x = b)) (a := s) nb').mpr ms
  obtain ⟨ks', e, s₁, s₂, l⟩ := step B ks
  exact ⟨ks', by simp [Erlang.erlang.«--/2», Term.properList?_list, e], s₁, s₂, l⟩

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp

omit subB cv in
/-- `map_update_static_dnf/6` for a constant at the split of a gradual key type, asking for the old values: when it
succeeds, the old values are the values at the keys, in the top level of the fold. -/
theorem dnf_val_gUO {n : Nat} (hn : K + 4 ≤ n) (fld : Term) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject") (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {cl : Nat} (hc : fcost lines ≤ cl)
    (hlc : lines.length ≤ cl) (rk Os : List String)
    (neg : Term) (Ds Do : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (R : List String)
    (st : Term)
    (hM : cl + Ds.length + Do.length + rk.length + R.length + Os.length ≤ M) (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hk : ∀ (bd : Bool) a r, Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5)) (Term.list lines) (.atom a)
      (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") = .ok r →
      ∃ bdds Fo, r = .tuple #[bdds, Fo] ∧ FieldValue (F cl) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (.tuple #[Term.list (rk.map Term.atom), Term.list (Os.map Term.atom), neg, Term.list (Ds.map Term.atom),
        Term.list (Do.map Term.atom)]) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
      (.atom "true") st = .ok r) :
    ∃ T Y er f, r = .tuple #[T, Y, er, f] ∧ F M T ∧
      ∀ x, den T x ↔ (∃ s, (s ∈ Ds ∨ s ∈ Do) ∧ ∃ L ∈ lines, LineTag den L s x) ∨
        ∃ a, (a ∈ rk ∨ a ∈ Os ∨ a ∈ R) ∧ ∃ L ∈ lines, LongM den L a (some x) := by
  classical
  obtain ⟨R1, m₀, R1s, R1c, R1l⟩ := minus_atoms_lenUO R Os
  obtain ⟨R2, m₁, R2s, R2c, R2l⟩ := minus_atoms_lenUO R1 rk
  have m₂ : Erlang.erlang.«++/2» (Term.list (R2.map Term.atom)) (Term.list (Os.map Term.atom)) =
      .ok (Term.list (R2.map Term.atom ++ Os.map Term.atom)) := by
    exact append_list (R2.map Term.atom) (Os.map Term.atom)
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) (Term.list (Do.map Term.atom)) =
      .ok (Term.list (Ds.map Term.atom ++ Do.map Term.atom)) := by
    exact append_list (Ds.map Term.atom) (Do.map Term.atom)
  obtain ⟨c, hc'⟩ := any_named_ok ob mz obT mono inB sub ops resp (n := n) (by omega) lines hl (by omega)
    (rk ++ (R2 ++ Os))
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (R2.map Term.atom ++ Os.map Term.atom), Term.list (rk.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc'
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁⟩ := upd_domains obT mono sub (F := F) (fun g s => inB (tagType_value ob.mopsE g s)) (inB ob.none)
    (fun i hi => ops [] i hi) (n := n + 2) (by omega)
    lines (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (lvl_le mono (Nat.zero_le cl) (inB ob.none)) hlc (by omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R2.map Term.atom ++ Os.map Term.atom),
          Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  obtain ⟨f₂, val₂, mis₂, T₂, r₂, hT₂, sT₂, -, -⟩ := upd_domains obT mono sub (F := F) (fun g s => inB (tagType_value ob.mopsE g s)) (inB ob.none)
    (fun i hi => ops [] i hi) (n := n + 2) (by omega)
    lines (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Do hT₁ (by omega) (by omega)
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Do.map Term.atom)) T₁ (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R2.map Term.atom ++ Os.map Term.atom),
          Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₂, Term.list val₂, Term.list mis₂, T₂]) := r₂
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) (Term.list val₂) = .ok (Term.list (val₁ ++ val₂)) :=
    append_list val₁ val₂
  have sem : ∀ T' T'' : Term, (∀ x, den T' x ↔ den T₂ x ∨ ∃ a ∈ rk, ∃ L ∈ lines, LongM den L a (some x)) →
      (∀ x, den T'' x ↔ den T' x ∨ ∃ a ∈ R2 ++ Os, ∃ L ∈ lines, LongM den L a (some x)) →
      ∀ x, den T'' x ↔ (∃ s, (s ∈ Ds ∨ s ∈ Do) ∧ ∃ L ∈ lines, LineTag den L s x) ∨
        ∃ a, (a ∈ rk ∨ a ∈ Os ∨ a ∈ R) ∧ ∃ L ∈ lines, LongM den L a (some x) := fun T' T'' s' s'' x => by
    rw [s'', s', sT₂, sT₁]
    simp only [ob.den_none x, false_or, List.mem_append]
    constructor
    · rintro (((⟨s, ms, hh⟩ | ⟨s, ms, hh⟩) | ⟨a, ma, hh⟩) | ⟨a, ma | ma, hh⟩)
      · exact Or.inl ⟨s, Or.inl ms, hh⟩
      · exact Or.inl ⟨s, Or.inr ms, hh⟩
      · exact Or.inr ⟨a, Or.inl ma, hh⟩
      · exact Or.inr ⟨a, Or.inr (Or.inr (R1s a (R2s a ma))), hh⟩
      · exact Or.inr ⟨a, Or.inr (Or.inl ma), hh⟩
    · rintro (⟨s, ms | ms, hh⟩ | ⟨a, ma | ma | ma, hh⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨s, ms, hh⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨s, ms, hh⟩))
      · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
      · exact Or.inr ⟨a, Or.inr ma, hh⟩
      · by_cases ao : a ∈ Os
        · exact Or.inr ⟨a, Or.inr ao, hh⟩
        by_cases ar : a ∈ rk
        · exact Or.inl (Or.inr ⟨a, ar, hh⟩)
        · exact Or.inr ⟨a, Or.inl (R2c a (R1c a ma ao) ar), hh⟩
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h
  rcases hmd with rfl | rfl | rfl <;>
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂, m₃, mv,
      r₁', r₂', rE', Lynx.Except.andAlso] at h
  all_goals
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨X, hX, h⟩ := bind_ok h
    have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
      clear h
      simp only [bind, Except.bind, Except.tryWith] at hX
      repeat' split at hX
      all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
      all_goals done
    obtain ⟨B96, -, h⟩ := bind_ok h
    obtain ⟨r97, h97, h⟩ := bind_ok h
    obtain ⟨T', B', Er', F', rfl, hT', sT'⟩ := named_val obT mono sub ops (n := n + 2) (by omega) lines fld _
      (by simp) _ _ _ (hk Bool.true) rk _ _ _ _ _ _ hT₂ (by omega) (by omega) h97
    obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
      rcases hb with hb | hb
      · exact ⟨Bool.false, hb⟩
      · exact ⟨Bool.true, hb⟩
    rw [ebd] at h
    obtain ⟨r5, h5, h⟩ := bind_ok h
    obtain ⟨T'', B'', Er'', F'', rfl, hT'', sT''⟩ := named_val obT mono sub ops (n := n + 2) (by omega) lines
      fld _ (by simp) _ _ _ (hk bd) (R2 ++ Os) _ _ _ _ _ _ hT' (by omega) (by simp; omega) (by simpa using h5)
    have hTM : F M T'' := lvl_le mono (by simp at hT'' ⊢; omega) hT''
    obtain ⟨u, -, h⟩ := bind_ok h
    split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, hTM, sem T' T'' sT' sT''⟩)


omit subB cv in
/-- `map_update_static_dnf/6` for a constant at the split of a gradual key type, asking for the old values: the found
flag, from the domains some line holds and the named keys. -/
theorem dnf_flag_gUO {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {cl : Nat}
    (hc : fcost lines ≤ cl) (hlc : lines.length ≤ cl) (rk Os : List String)
    (neg : Term) (Ds Do : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (hDo : ∀ s ∈ Do, s ∈ domainKinds)
    (R : List String) (hM : cl + Ds.length + Do.length + rk.length + R.length + Os.length ≤ M)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hk : ∀ (bd : Bool) a, ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F cl) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (.tuple #[Term.list (rk.map Term.atom), Term.list (Os.map Term.atom), neg, Term.list (Ds.map Term.atom),
        Term.list (Do.map Term.atom)]) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
      (.atom "true") (boolAtom st) = .ok r) :
    ∃ (T Y : Term) (el : List Term) (f : Bool), r = .tuple #[T, Y, Term.list el, boolAtom f] ∧
      (md ≠ "force" → (f = Bool.true ↔ (∃ s, (s ∈ Ds ∨ s ∈ Do) ∧ ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        ("atom" ∈ Ds ++ Do ∧ ∃ a, (a ∈ rk ∨ a ∈ Os ∨ a ∈ R) ∧ ∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∨
        ∃ a, (a ∈ rk ∨ a ∈ Os ∨ a ∈ R) ∧ (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧
          (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none))) ∧
      (md = "force" → (f = Bool.true ↔ Ds ++ Do ≠ [] ∨ rk ≠ [] ∨ Os ≠ [] ∨ R ≠ [])) := by
  classical
  obtain ⟨R1, m₀, R1s, R1c, R1l⟩ := minus_atoms_lenUO R Os
  obtain ⟨R2, m₁, R2s, R2c, R2l⟩ := minus_atoms_lenUO R1 rk
  have m₂ : Erlang.erlang.«++/2» (Term.list (R2.map Term.atom)) (Term.list (Os.map Term.atom)) =
      .ok (Term.list (R2.map Term.atom ++ Os.map Term.atom)) := append_list _ _
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) (Term.list (Do.map Term.atom)) =
      .ok (Term.list (Ds.map Term.atom ++ Do.map Term.atom)) := append_list _ _
  obtain ⟨c, hc', sc⟩ := any_named_sem ob mz obT mono inB sub ops resp (n := n) (by omega) lines hl (by omega)
    (rk ++ (R2 ++ Os))
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (R2.map Term.atom ++ Os.map Term.atom), Term.list (rk.map Term.atom)]) #[] =
        .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc'
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, fD₁, mD₁⟩ := upd_found ob obT mono inB sub ops (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ c hcb Ds (lvl_le mono (Nat.zero_le cl) (inB ob.none)) hlc (by omega)
  obtain ⟨f₂, val₂, mis₂, T₂, r₂, hT₂, fD₂, -⟩ := upd_found ob obT mono inB sub ops (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ c hcb Do hT₁ (by omega) (by omega)
  -- The atoms the named keys hold: required, optional and those outside a negated set.
  have memK : ∀ a, a ∈ rk ++ (R2 ++ Os) ↔ a ∈ rk ∨ a ∈ Os ∨ a ∈ R := fun a => by
    simp only [List.mem_append]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (R1s a (R2s a h)))
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · by_cases ao : a ∈ Os
        · exact Or.inr (Or.inr ao)
        by_cases ar : a ∈ rk
        · exact Or.inl ar
        · exact Or.inr (Or.inl (R2c a (R1c a h ao) ar))
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list (mis₁.map bdErr)) := by
    refine map_list _ _ _ _ bdErr _ fun x mx => ?_
    obtain ⟨s, ms, rfl, -⟩ := (mD₁ x).mp mx
    obtain ⟨y, hy⟩ := domain_descr_ok (hDs s ms)
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-1-/1».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-1-/1», hy, bdErr, domDescr]
  have r₁'' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R2.map Term.atom ++ Os.map Term.atom),
          Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Do.map Term.atom)) T₁ (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R2.map Term.atom ++ Os.map Term.atom),
          Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₂, Term.list val₂, Term.list mis₂, T₂]) := r₂
  have mv : Erlang.erlang.«++/2» (Term.list val₁) (Term.list val₂) = .ok (Term.list (val₁ ++ val₂)) :=
    append_list val₁ val₂
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h
  have hmd₀ := hmd
  obtain ⟨md', hmd'⟩ : ∃ m, m = md := ⟨md, rfl⟩
  rcases hmd with rfl | rfl | rfl <;>
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂, m₃, mv,
      r₁'', r₂', rE', Lynx.Except.andAlso] at h
  all_goals
    obtain ⟨v44, h44, h⟩ := bind_ok h
    obtain ⟨v51, h51, h⟩ := bind_ok h
    -- The found flag the named keys start with.
    obtain ⟨f₀, rfl, ef₀, ff₀⟩ : ∃ f₀ : Bool, v51 = boolAtom f₀ ∧
        (md' ≠ "force" → (f₀ = Bool.true ↔ (f₁ || f₂) = Bool.true)) ∧
        (md' = "force" → (f₀ = Bool.true ↔ Ds ++ Do ≠ [] ∨ (f₁ || f₂) = Bool.true)) := by
      subst hmd'
      clear h hk hcb hc r₁'' r₂' rE' r₁ r₂
      have hl : (Term.list (List.map Term.atom Ds ++ List.map Term.atom Do) = Term.nil) ↔ Ds ++ Do = [] := by
        rcases Ds with _ | ⟨_, _⟩ <;> rcases Do with _ | ⟨_, _⟩ <;> simp [Term.list]
      generalize (f₁ || f₂) = b at h44 h51 ⊢
      by_cases hE : Ds ++ Do = []
      all_goals
        cases b <;> (try simp only [hl, hE] at h44) <;> (try (split at h44 <;> rename_i hq <;> simp at hq)) <;>
          simp [Lynx.Except.orElse, boolAtom] at h44 <;> subst h44 <;>
          simp [Lynx.Except.orElse, boolAtom] at h51 <;> subst h51 <;>
          first
          | exact ⟨Bool.true, rfl, by simp, by simp [hE]⟩
          | exact ⟨Bool.false, rfl, by simp, by simp [hE]⟩
    obtain ⟨X, hX, h⟩ := bind_ok h
    have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
      clear h
      simp only [bind, Except.bind, Except.tryWith] at hX
      repeat' split at hX
      all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
      all_goals done
    obtain ⟨B96, -, h⟩ := bind_ok h
    obtain ⟨r97, h97, h⟩ := bind_ok h
    obtain ⟨T', B', extra, f₃, e97, hT', hx₁, hf₃⟩ := named_flag obT mono sub ops (n := n + 2) (by omega) lines fld hmd₀
      Bool.true st (.atom "true") (fun a => hk Bool.true a) rk T₂ B96 (mis₁.map bdErr) f₀ _ hT₂ (by omega) (by omega)
    have e₁ := h97.symm.trans e97
    cases e₁
    obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
      rcases hb with hb | hb
      · exact ⟨Bool.false, hb⟩
      · exact ⟨Bool.true, hb⟩
    rw [ebd] at h
    obtain ⟨r5, h5, h⟩ := bind_ok h
    obtain ⟨T'', B'', extra', f₄, e5, -, -, hf₄⟩ := named_flag obT mono sub ops (n := n + 2) (by omega) lines fld hmd₀
      Bool.false st (boolAtom bd) (fun a => hk bd a) (R2 ++ Os) T' B' (extra ++ mis₁.map bdErr) f₃ _ hT' (by omega)
      (by simp; omega)
    have e₂ := h5.symm.trans (by simpa using e5)
    cases e₂
    obtain ⟨u, -, h⟩ := bind_ok h
    subst hmd'
    split at h <;> (simp only [Except.ok.injEq] at h; subst h)
    all_goals
      refine ⟨T'', _, _, f₄, rfl, ?_, ?_⟩
      all_goals first | (intro nf; exact absurd rfl nf) | (intro hf; simp at hf; done) | skip
    all_goals
      first
      | (intro hf
         have fD : (f₁ || f₂) = Bool.true → Ds ++ Do ≠ [] := fun h1 => by
           rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1
           · rcases fD₁.mp h1 with ⟨s, ms, -⟩ | ⟨ms, -⟩ <;> exact List.ne_nil_of_mem (List.mem_append_left _ ms)
           · rcases fD₂.mp h1 with ⟨s, ms, -⟩ | ⟨ms, -⟩ <;> exact List.ne_nil_of_mem (List.mem_append_right _ ms)
         have r2os : R2 ++ Os ≠ [] → Os ≠ [] ∨ R ≠ [] := fun h => by
           obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ h
           rcases List.mem_append.mp ma with m | m
           · exact Or.inr (List.ne_nil_of_mem (R1s a (R2s a m)))
           · exact Or.inl (List.ne_nil_of_mem m)
         rw [hf₄, hf₃, ff₀ hf]
         simp only [true_and]
         constructor
         · rintro (((h0 | h1) | h2 | ⟨a, ma, -⟩) | h3 | ⟨a, ma, -⟩)
           · exact Or.inl h0
           · exact Or.inl (fD h1)
           · exact Or.inr (Or.inl h2)
           · exact Or.inr (Or.inl (List.ne_nil_of_mem ma))
           · exact Or.inr (Or.inr (r2os h3))
           · exact Or.inr (Or.inr (r2os (List.ne_nil_of_mem ma)))
         · rintro (h0 | h2 | h3 | h4)
           · exact Or.inl (Or.inl (Or.inl h0))
           · exact Or.inl (Or.inr (Or.inl h2))
           · exact Or.inr (Or.inl fun e => h3 (List.append_eq_nil_iff.mp e).2)
           · obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ h4
             rcases List.mem_append.mp ((memK a).mpr (Or.inr (Or.inr ma))) with m | m
             · exact Or.inl (Or.inr (Or.inl (List.ne_nil_of_mem m)))
             · exact Or.inr (Or.inl (List.ne_nil_of_mem m)))
      | (intro nf
         rw [hf₄, hf₃, ef₀ nf, Bool.or_eq_true, fD₁, fD₂, sc]
         simp only [nf, false_and, false_or]
         constructor
         · rintro (((((h | ⟨ha, hc'⟩) | (h | ⟨ha, hc'⟩)) | ⟨a, ma, hh⟩) | ⟨a, ma, hh⟩))
           · obtain ⟨s, ms, h⟩ := h; exact Or.inl ⟨s, Or.inl ms, h⟩
           · obtain ⟨a, ma, h⟩ := hc'; exact Or.inr (Or.inl ⟨List.mem_append_left _ ha, a, (memK a).mp ma, h⟩)
           · obtain ⟨s, ms, h⟩ := h; exact Or.inl ⟨s, Or.inr ms, h⟩
           · obtain ⟨a, ma, h⟩ := hc'; exact Or.inr (Or.inl ⟨List.mem_append_right _ ha, a, (memK a).mp ma, h⟩)
           · exact Or.inr (Or.inr ⟨a, (memK a).mp (List.mem_append_left _ ma), hh⟩)
           · exact Or.inr (Or.inr ⟨a, (memK a).mp (List.mem_append_right _ ma), hh⟩)
         · rintro (⟨s, ms | ms, h⟩ | ⟨ha, a, ma, h⟩ | ⟨a, ma, hh⟩)
           · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨s, ms, h⟩)))
           · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨s, ms, h⟩)))
           · rcases List.mem_append.mp ha with ha | ha
             · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ha, a, (memK a).mpr ma, h⟩)))
             · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨ha, a, (memK a).mpr ma, h⟩)))
           · rcases List.mem_append.mp ((memK a).mpr ma) with m | m
             · exact Or.inl (Or.inr ⟨a, m, hh⟩)
             · exact Or.inr ⟨a, m, hh⟩)

omit subB cv in
/-- `map_update_static_dnf/6` for a constant at the split of a gradual key type, asking for the old values: the old
values are those the maps hold at the keys, in the top level of the fold, and the found flag is `FoundG` of the maps. -/
theorem dnf_gvfUO {n : Nat} (hn : K + 4 ≤ n)
    {b : Term} (fb : MField B b) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Os : List String} {neg : Term}
    {Ds Do : List String} (gs : GSplit rk Os neg Ds Do) {md : String} (hmd : Mode md) (st : Bool) {cl : Nat}
    (hc : fcost lines ≤ cl) (hlc : lines.length ≤ cl)
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → cl + Ds.length + Do.length + rk.length + R.length + Os.length ≤ M) (fld : Term)
    (hk : ∀ (bd : Bool) a, ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5»
      (D (n + 5)) (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd)
        (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F cl) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines) (gsT rk Os neg Ds Do)
      (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) = .ok r) :
    ∃ T Y el f, r = .tuple #[T, Y, Term.list el, boolAtom f] ∧ F M T ∧
      (∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, GKey rk Os neg Ds Do κ ∧ w κ = some x) ∧
      (f = Bool.true ↔ FoundG (fun u => denMF B den b u = Bool.true) rk Os neg Ds Do md st) := by
  have hD : ∀ s ∈ Ds ++ Do, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := gs.ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  obtain ⟨R, rR, hR, swR⟩ := neg_keys_split (den := den) ob fb gs.ok
  have hMR := hM R rR
  obtain ⟨R', rfl⟩ := atoms_strs fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩
  simp only [List.length_map] at hMR
  obtain ⟨T, Y, er, f, rfl, hT, sT⟩ := dnf_val_gUO ob mz obT mono inB sub ops resp hn fld md
    (by rcases hmd with h | h | h <;> simp [h]) b lines hl hc hlc rk Os neg
    Ds Do (fun s ms => hD s (List.mem_append_left _ ms)) R' (boolAtom st) hMR (rR (n + 5))
    (fun bd a r hr => by
      obtain ⟨ba, Fo, e, hF, sF⟩ := hk bd a
      rw [e] at hr; cases hr; exact ⟨_, Fo, rfl, hF, sF⟩) r h
  obtain ⟨T', Y', el, f', e, nf, ff⟩ := dnf_flag_gUO ob mz obT mono inB sub ops resp hn fld hmd st b lines hl hc hlc rk Os
    neg Ds Do (fun s ms => hD s (List.mem_append_left _ ms)) (fun s ms => hD s (List.mem_append_right _ ms)) R' hMR
    (rR (n + 5)) hk _ h
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have pe := fun x => pieces_sem ob lines hl sl gs.ok hR swR x
  have lm := fun a o => longM_iff (E := B) (den := den) sl a o
  -- An atom outside the negated set means the split holds the atom kind.
  have rAt : ∀ a ∈ R', "atom" ∈ Ds ++ Do := fun a ma => by
    obtain ⟨s, e, N, eN, -⟩ := hR _ (List.mem_map_of_mem ma)
    obtain ⟨s', ms', e'⟩ := List.mem_map.mp (gs.ok.hatom.mpr ⟨N, eN⟩)
    cases e'; exact ms'
  have gk : ∀ x, (∃ w, denMF B den b w = Bool.true ∧ ∃ κ, GKey rk Os neg Ds Do κ ∧ w κ = some x) ↔
      (∃ a, (a ∈ rk ∨ a ∈ Os) ∧ ∃ L ∈ lines, LongM den L a (some x)) ∨
        ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey [] neg ((Ds ++ Do).map Term.atom) κ ∧ w κ = some x := by
    intro x
    constructor
    · rintro ⟨w, hw, κ, ⟨a, ma, rfl⟩ | hκ, e⟩
      · exact Or.inl ⟨a, ma, (lm a _).mpr ⟨w, hw, e⟩⟩
      · exact Or.inr ⟨w, hw, κ, hκ, e⟩
    · rintro (⟨a, ma, h⟩ | ⟨w, hw, κ, hκ, e⟩)
      · obtain ⟨w, hw, e⟩ := (lm a _).mp h
        exact ⟨w, hw, _, Or.inl ⟨a, ma, rfl⟩, e⟩
      · exact ⟨w, hw, κ, Or.inr hκ, e⟩
  have pe' : ∀ x, ((∃ s ∈ R', ∃ L ∈ lines, LongM den L s (some x)) ∨
      ∃ kind, (kind ∈ Ds ∨ kind ∈ Do) ∧ ∃ L ∈ lines, LineTag den L kind x) ↔
      ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey [] neg ((Ds ++ Do).map Term.atom) κ ∧ w κ = some x := by
    intro x
    rw [← pe x]
    simp only [List.mem_map, Term.atom.injEq, exists_eq_right, List.not_mem_nil, false_and, exists_false, false_or,
      List.mem_append]
  refine ⟨T, Y, el, f', rfl, hT, fun x => (sT x).trans ?_, ?_⟩
  · rw [gk, ← pe']
    constructor
    · rintro (⟨s, ms, hh⟩ | ⟨a, (ma | ma | ma), hh⟩)
      · exact Or.inr (Or.inr ⟨s, ms, hh⟩)
      · exact Or.inl ⟨a, Or.inl ma, hh⟩
      · exact Or.inl ⟨a, Or.inr ma, hh⟩
      · exact Or.inr (Or.inl ⟨a, ma, hh⟩)
    · rintro (⟨a, ma, hh⟩ | ⟨a, ma, hh⟩ | ⟨s, ms, hh⟩)
      · exact Or.inr ⟨a, ma.imp_right Or.inl, hh⟩
      · exact Or.inr ⟨a, Or.inr (Or.inr ma), hh⟩
      · exact Or.inl ⟨s, ms, hh⟩
  · by_cases hf : md = "force"
    · subst hf
      rw [ff rfl]
      simp only [FoundG, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ h
          exact Or.inl (List.ne_nil_of_mem (rAt a ma))
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · rw [nf hf]
      simp only [FoundG, hf, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      have none_iff : ∀ a, (¬∃ L ∈ lines, LongM den L a none) ↔
          ∀ w, denMF B den b w = Bool.true → w (.atom a) ≠ none := fun a => by
        rw [lm a none]; simp
      have some_iff : ∀ a, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ↔
          ∃ w x, denMF B den b w = Bool.true ∧ w (.atom a) = some x := fun a => by
        constructor
        · rintro ⟨L, mL, x, h⟩
          obtain ⟨w, hw, e⟩ := (lm a _).mp ⟨L, mL, h⟩; exact ⟨w, x, hw, e⟩
        · rintro ⟨w, x, hw, e⟩
          obtain ⟨L, mL, h⟩ := (lm a _).mpr ⟨w, hw, e⟩; exact ⟨L, mL, x, h⟩
      have s1 : (∃ x w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey [] neg ((Ds ++ Do).map Term.atom) κ ∧
          w κ = some x) ↔ (∃ a ∈ R', ∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∨
          ∃ s, (s ∈ Ds ∨ s ∈ Do) ∧ ∃ L ∈ lines, ∃ x, LineTag den L s x := by
        constructor
        · rintro ⟨x, hx⟩
          rcases (pe' x).mpr hx with ⟨a, ma, L, mL, h⟩ | ⟨s, ms, L, mL, h⟩
          · exact Or.inl ⟨a, ma, L, mL, x, h⟩
          · exact Or.inr ⟨s, ms, L, mL, x, h⟩
        · rintro (⟨a, ma, L, mL, x, h⟩ | ⟨s, ms, L, mL, x, h⟩)
          · exact ⟨x, (pe' x).mp (Or.inl ⟨a, ma, L, mL, h⟩)⟩
          · exact ⟨x, (pe' x).mp (Or.inr ⟨s, ms, L, mL, h⟩)⟩
      rw [s1]
      constructor
      · rintro (h | ⟨hat, a, (ma | ma | ma), h⟩ | ⟨a, (ma | ma | ma), h, hn⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl ⟨hat, a, Or.inl ma, (some_iff a).mp h⟩)
        · exact Or.inr (Or.inl ⟨hat, a, Or.inr ma, (some_iff a).mp h⟩)
        · exact Or.inl (Or.inl ⟨a, ma, h⟩)
        · exact Or.inr (Or.inr ⟨a, Or.inl ma, (some_iff a).mp h, fun e => (none_iff a).mp (hn e)⟩)
        · exact Or.inr (Or.inr ⟨a, Or.inr ma, (some_iff a).mp h, fun e => (none_iff a).mp (hn e)⟩)
        · exact Or.inl (Or.inl ⟨a, ma, h⟩)
      · rintro ((⟨a, ma, h⟩ | h) | ⟨hat, a, ma, h⟩ | ⟨a, ma, h, hn⟩)
        · exact Or.inr (Or.inl ⟨rAt a ma, a, Or.inr (Or.inr ma), h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hat, a, ma.imp_right Or.inl, (some_iff a).mpr h⟩)
        · exact Or.inr (Or.inr ⟨a, ma.imp_right Or.inl, (some_iff a).mpr h, fun e => (none_iff a).mpr (hn e)⟩)

omit subB cv in
/-- `map_update_static/5` for a constant at the split of a gradual key type, asking for the old values, on a map whose
map field is a field of the class, for either flag: `:badmap`, or the old values at the keys and the found flag
`FoundG` of the maps of the field. -/
theorem gvf_staticUO (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) {md : String}
    (hmd : Mode md) {rk Os : List String} {neg : Term} {Ds Do : List String} (gs : GSplit rk Os neg Ds Do) (st : Bool)
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b) (fld : Term)
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + Do.length + rk.length + R.length + Os.length ≤ M)
    (hkL : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 → ∀ (bd : Bool) a, ∃ (ba : List Term) (Fo : Term),
      Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2)) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) (res : Term)
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (gsT rk Os neg Ds Do)
      (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) =
      .ok res) :
    (res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨ ∃ T Y el f, res = .tuple #[T, Y, Term.list el, boolAtom f] ∧
      (∃ w, denMF B den b w = Bool.true) ∧ F M T ∧
      (∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, GKey rk Os neg Ds Do κ ∧ w κ = some x) ∧
      (f = Bool.true ↔ FoundG (fun u => denMF B den b u = Bool.true) rk Os neg Ds Do md st) := by
  have szle : sizeOf b ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) := by
    have := Nat.mul_le_mul_left (sizeOf b) (Nat.le_add_left 1 (sizeOf b + 2 ^ sizeOf b))
    simpa using this
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, ri⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have ri : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := ri (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := ri.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inBd : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have unf : ∀ fl : Term, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (gsT rk Os neg Ds Do)
          (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") fl =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]]) (gsT rk Os neg Ds Do)
            (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true")
            fl := by
        intro fl
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      have cost : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤
          sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) *
            (sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) +
              2 ^ sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) + 1) + 2 := by
        rw [fcost_cons, lineCost_eq]; simp [fcost]
      obtain ⟨T, Y, er, f, e, hT, sT, fT'⟩ := dnf_gvfUO ob mz obT mono inB sub ops resp hn fb _ hl inBd gs hmd st
        cost (by simp) hM fld (hkL _ hl cost) run
      exact Or.inr ⟨T, Y, er, f, e, ⟨w₀, (sem w₀).mpr h₀⟩, hT, sT, fT'⟩
    · left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom] at run
      refine ⟨run.symm, fun w => ?_⟩
      cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
      · rfl
      · obtain ⟨N', mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) ri w ((sem w).mp h)
        simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl wb
    have rl := rl (n + 6) (by omega)
    have inBd : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      left
      have nomaps : ∀ w, denMF B den b w = Bool.false := fun w => by
        cases h : denMF B den b w
        · rfl
        · simpa using (inBd w).mp h
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact ⟨run.symm, nomaps⟩
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact ⟨run.symm, nomaps⟩
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact ⟨run.symm, nomaps⟩
    | cons L rest =>
      have unf : ∀ fl : Term, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (gsT rk Os neg Ds Do)
          (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") fl =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (gsT rk Os neg Ds Do)
            (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true")
            fl := by
        intro fl
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      rw [unf] at run
      obtain ⟨cost, clen⟩ := dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6)
        (by omega) wb rl
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      obtain ⟨T, Y, er, f, e, hT, sT, fT'⟩ := dnf_gvfUO ob mz obT mono inB sub ops resp hn fb _ hl inBd gs hmd st
        (cl := sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (by omega) (by omega) hM fld (hkL _ hl (by omega)) run
      exact Or.inr ⟨T, Y, er, f, e, ⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hT, sT, fT'⟩

end

end Elixir.STTDescrProofsTest.Nest
