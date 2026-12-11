module

public import Erlang.program
public import RecGroupUpdOld
public import RecGroupUpdKeep

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` for `:keep` and `:reject` of a static value at any static key type of a static map type of a
recursive group, returning the old values (the phase-1 `named_keep`, `dnf_keep_old`, `dnf_keep_sem`,
`keep_old_static`, `update_keep_old` over leveled classes): the old values climb one level per domain and per named
key above the fetches of the keys (`updk_keep_lines`), and are the values `map_get/2` selects. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB cv

/-- `map_update_static_dnf/6` for `:keep` and `:reject` of a constant at a split of static keys, asking for the old
values: the values at the keys. -/
theorem dnf_keep_oldUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) (rk : List String)
    (neg : Term) (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (R : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hRk : R = [] ∨ rk = []) (hM : 2 * fcost lines + Ds.length + rk.length + R.length ≤ M) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") = .ok r) :
    ∃ T Y er f, r = .tuple #[T, Y, er, f] ∧ F M T ∧
      ∀ x, den T x ↔ (∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∨
        ∃ a, (a ∈ rk ∨ a ∈ R) ∧ ∃ L ∈ lines, LongM den L a (some x) := by
  have hlen : lines.length ≤ fcost lines := len_le_fcost fun L mL => (hl L mL).1
  classical
  have m₀ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have m₁ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) (Term.list (rk.map Term.atom)) =
      .ok (Term.list (R.map Term.atom)) := by
    rcases hRk with rfl | rfl
    · have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
          ([] : List Term) L = [] := fun L => by induction L <;> simp_all
      simp [Erlang.erlang.«--/2», e0, Term.properList?, Term.list]
    · simp [Erlang.erlang.«--/2», Term.properList?, Term.list]
  have m₂ : Erlang.erlang.«++/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simp
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simp
  obtain ⟨c, hc⟩ := any_named_ok ob mz obT mono inB sub (fun S i hi => (ops S i hi).toU) (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n) (by omega) lines hl (by omega) (rk ++ R)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁⟩ := upd_domains obT mono sub (F := F)
    (fun g s => tagType_valueP (fT 0) (fN 0) (TagV.mono (fun _ h => inB h) g) s) (fN 0) (fun i hi => (ops [] i hi).toU)
    (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) hlen (by omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simp
  let lk : String → Bool := fun a => decide (Lacking den lines a)
  have hlk : ∀ a, lk a = Bool.true ↔ Lacking den lines a := fun a => by simp [lk]
  have sem : ∀ T' T'' : Term, (∀ x, den T' x ↔ den T₁ x ∨ ∃ a ∈ rk, ∃ L ∈ lines, LongM den L a (some x)) →
      (∀ x, den T'' x ↔ den T' x ∨ ∃ a ∈ R, ∃ L ∈ lines, LongM den L a (some x)) →
      ∀ x, den T'' x ↔ (∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∨
        ∃ a, (a ∈ rk ∨ a ∈ R) ∧ ∃ L ∈ lines, LongM den L a (some x) := fun T' T'' s' s'' x => by
    rw [s'', s', sT₁]
    simp only [ob.den_none x, false_or]
    constructor
    · rintro ((hy | ⟨a, ma, hh⟩) | ⟨a, ma, hh⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨a, Or.inl ma, hh⟩
      · exact Or.inr ⟨a, Or.inr ma, hh⟩
    · rintro (hy | ⟨a, ma | ma, hh⟩)
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
      · exact Or.inr ⟨a, ma, hh⟩
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h
  simp only [splitT] at h
  cases keep
  · simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂,
      mv, modeT, r₁', r₂', rE'] at h
    rcases val₁ with _ | ⟨d₀, rest₀⟩
    · cases f₁
      · simp [boolAtom, Lynx.Except.orElse, Term.list] at h
        obtain ⟨X, hX, h⟩ := bind_ok h
        have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
          clear h
          simp only [bind, Except.bind, Except.tryWith] at hX
          repeat' split at hX
          all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
          all_goals done
        obtain ⟨B96, hB, h⟩ := bind_ok h
        obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
          clear h
          split at hB
          · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
          · cases hB; exact ⟨[], rfl⟩
          · cases hB
        obtain ⟨B', f', T', Er', e0, hT', sT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.false lines hl hne
          Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) rk Bl Bool.false T₁ (Term.list errs) _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T₁, Term.list Bl, Term.list errs, .atom "false"]) (Term.list lines) (Term.list (rk.map Term.atom))
            (keepOp v Bool.false) (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
            .ok (.tuple #[T', Term.list B', Er', boolAtom f']) := by simpa using e0
        rw [e0'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
          rcases hb with hb | hb
          · exact ⟨Bool.false, hb⟩
          · exact ⟨Bool.true, hb⟩
        rw [ebd] at h
        obtain ⟨B'', f'', T'', Er'', e2, hT'', sT'', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.false lines hl hne
          Bool.false bd lk hlk (by omega) _ (Nat.le_refl _) R B' f' T' Er' _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T', Term.list B', Er', boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
            (keepOp v Bool.false) (.atom "false") (.atom "true") (.atom "true") (boolAtom bd) =
            .ok (.tuple #[T'', Term.list B'', Er'', boolAtom f'']) := e2
        rw [e2'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨u, -, h⟩ := bind_ok h
        split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, lvl_le mono (by first | omega | (simp <;> omega)) hT'', sem T' T'' sT' sT''⟩)
      · simp [boolAtom, Lynx.Except.orElse, Term.list] at h
        obtain ⟨X, hX, h⟩ := bind_ok h
        have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
          clear h
          simp only [bind, Except.bind, Except.tryWith] at hX
          repeat' split at hX
          all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
          all_goals done
        obtain ⟨B96, hB, h⟩ := bind_ok h
        obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
          clear h
          split at hB
          · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
          · cases hB; exact ⟨[], rfl⟩
          · cases hB
        obtain ⟨B', f', T', Er', e0, hT', sT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.false lines hl hne
          Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) rk Bl Bool.true T₁ (Term.list errs) _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T₁, Term.list Bl, Term.list errs, .atom "true"]) (Term.list lines) (Term.list (rk.map Term.atom))
            (keepOp v Bool.false) (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
            .ok (.tuple #[T', Term.list B', Er', boolAtom f']) := by simpa using e0
        rw [e0'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
          rcases hb with hb | hb
          · exact ⟨Bool.false, hb⟩
          · exact ⟨Bool.true, hb⟩
        rw [ebd] at h
        obtain ⟨B'', f'', T'', Er'', e2, hT'', sT'', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.false lines hl hne
          Bool.false bd lk hlk (by omega) _ (Nat.le_refl _) R B' f' T' Er' _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T', Term.list B', Er', boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
            (keepOp v Bool.false) (.atom "false") (.atom "true") (.atom "true") (boolAtom bd) =
            .ok (.tuple #[T'', Term.list B'', Er'', boolAtom f'']) := e2
        rw [e2'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨u, -, h⟩ := bind_ok h
        split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, lvl_le mono (by first | omega | (simp <;> omega)) hT'', sem T' T'' sT' sT''⟩)
    · cases f₁
      · simp [boolAtom, Lynx.Except.orElse, Term.list] at h
        obtain ⟨X, hX, h⟩ := bind_ok h
        have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
          clear h
          simp only [bind, Except.bind, Except.tryWith] at hX
          repeat' split at hX
          all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
          all_goals done
        obtain ⟨B96, hB, h⟩ := bind_ok h
        obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
          clear h
          split at hB
          · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
          · cases hB; exact ⟨[], rfl⟩
          · cases hB
        obtain ⟨B', f', T', Er', e0, hT', sT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.false lines hl hne
          Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) rk Bl Bool.false T₁ (Term.list errs) _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T₁, Term.list Bl, Term.list errs, .atom "false"]) (Term.list lines) (Term.list (rk.map Term.atom))
            (keepOp v Bool.false) (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
            .ok (.tuple #[T', Term.list B', Er', boolAtom f']) := by simpa using e0
        rw [e0'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
          rcases hb with hb | hb
          · exact ⟨Bool.false, hb⟩
          · exact ⟨Bool.true, hb⟩
        rw [ebd] at h
        obtain ⟨B'', f'', T'', Er'', e2, hT'', sT'', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.false lines hl hne
          Bool.false bd lk hlk (by omega) _ (Nat.le_refl _) R B' f' T' Er' _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T', Term.list B', Er', boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
            (keepOp v Bool.false) (.atom "false") (.atom "true") (.atom "true") (boolAtom bd) =
            .ok (.tuple #[T'', Term.list B'', Er'', boolAtom f'']) := e2
        rw [e2'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨u, -, h⟩ := bind_ok h
        split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, lvl_le mono (by first | omega | (simp <;> omega)) hT'', sem T' T'' sT' sT''⟩)
      · simp [boolAtom, Lynx.Except.orElse, Term.list] at h
        obtain ⟨X, hX, h⟩ := bind_ok h
        have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
          clear h
          simp only [bind, Except.bind, Except.tryWith] at hX
          repeat' split at hX
          all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
          all_goals done
        obtain ⟨B96, hB, h⟩ := bind_ok h
        obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
          clear h
          split at hB
          · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
          · cases hB; exact ⟨[], rfl⟩
          · cases hB
        obtain ⟨B', f', T', Er', e0, hT', sT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.false lines hl hne
          Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) rk Bl Bool.true T₁ (Term.list errs) _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T₁, Term.list Bl, Term.list errs, .atom "true"]) (Term.list lines) (Term.list (rk.map Term.atom))
            (keepOp v Bool.false) (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
            .ok (.tuple #[T', Term.list B', Er', boolAtom f']) := by simpa using e0
        rw [e0'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
          rcases hb with hb | hb
          · exact ⟨Bool.false, hb⟩
          · exact ⟨Bool.true, hb⟩
        rw [ebd] at h
        obtain ⟨B'', f'', T'', Er'', e2, hT'', sT'', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.false lines hl hne
          Bool.false bd lk hlk (by omega) _ (Nat.le_refl _) R B' f' T' Er' _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T', Term.list B', Er', boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
            (keepOp v Bool.false) (.atom "false") (.atom "true") (.atom "true") (boolAtom bd) =
            .ok (.tuple #[T'', Term.list B'', Er'', boolAtom f'']) := e2
        rw [e2'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨u, -, h⟩ := bind_ok h
        split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, lvl_le mono (by first | omega | (simp <;> omega)) hT'', sem T' T'' sT' sT''⟩)
  · simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂,
      m₃, modeT, r₁', r₂', rE'] at h
    rcases Ds with _ | ⟨d₀, rest₀⟩
    · cases f₁
      · simp [boolAtom, Lynx.Except.orElse, Term.list] at h
        obtain ⟨X, hX, h⟩ := bind_ok h
        have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
          clear h
          simp only [bind, Except.bind, Except.tryWith] at hX
          repeat' split at hX
          all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
          all_goals done
        obtain ⟨B96, hB, h⟩ := bind_ok h
        obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
          clear h
          split at hB
          · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
          · cases hB; exact ⟨[], rfl⟩
          · cases hB
        obtain ⟨B', f', T', Er', e0, hT', sT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.true lines hl hne
          Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) rk Bl Bool.false T₁ (Term.list errs) _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T₁, Term.list Bl, Term.list errs, .atom "false"]) (Term.list lines) (Term.list (rk.map Term.atom))
            (keepOp v Bool.true) (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
            .ok (.tuple #[T', Term.list B', Er', boolAtom f']) := by simpa using e0
        rw [e0'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
          rcases hb with hb | hb
          · exact ⟨Bool.false, hb⟩
          · exact ⟨Bool.true, hb⟩
        rw [ebd] at h
        obtain ⟨B'', f'', T'', Er'', e2, hT'', sT'', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.true lines hl hne
          Bool.false bd lk hlk (by omega) _ (Nat.le_refl _) R B' f' T' Er' _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T', Term.list B', Er', boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
            (keepOp v Bool.true) (.atom "false") (.atom "true") (.atom "true") (boolAtom bd) =
            .ok (.tuple #[T'', Term.list B'', Er'', boolAtom f'']) := e2
        rw [e2'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨u, -, h⟩ := bind_ok h
        split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, lvl_le mono (by first | omega | (simp <;> omega)) hT'', sem T' T'' sT' sT''⟩)
      · simp [boolAtom, Lynx.Except.orElse, Term.list] at h
        obtain ⟨X, hX, h⟩ := bind_ok h
        have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
          clear h
          simp only [bind, Except.bind, Except.tryWith] at hX
          repeat' split at hX
          all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
          all_goals done
        obtain ⟨B96, hB, h⟩ := bind_ok h
        obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
          clear h
          split at hB
          · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
          · cases hB; exact ⟨[], rfl⟩
          · cases hB
        obtain ⟨B', f', T', Er', e0, hT', sT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.true lines hl hne
          Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) rk Bl Bool.true T₁ (Term.list errs) _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T₁, Term.list Bl, Term.list errs, .atom "true"]) (Term.list lines) (Term.list (rk.map Term.atom))
            (keepOp v Bool.true) (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
            .ok (.tuple #[T', Term.list B', Er', boolAtom f']) := by simpa using e0
        rw [e0'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
          rcases hb with hb | hb
          · exact ⟨Bool.false, hb⟩
          · exact ⟨Bool.true, hb⟩
        rw [ebd] at h
        obtain ⟨B'', f'', T'', Er'', e2, hT'', sT'', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.true lines hl hne
          Bool.false bd lk hlk (by omega) _ (Nat.le_refl _) R B' f' T' Er' _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T', Term.list B', Er', boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
            (keepOp v Bool.true) (.atom "false") (.atom "true") (.atom "true") (boolAtom bd) =
            .ok (.tuple #[T'', Term.list B'', Er'', boolAtom f'']) := e2
        rw [e2'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨u, -, h⟩ := bind_ok h
        split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, lvl_le mono (by first | omega | (simp <;> omega)) hT'', sem T' T'' sT' sT''⟩)
    · cases f₁
      · simp [boolAtom, Lynx.Except.orElse, Term.list] at h
        obtain ⟨X, hX, h⟩ := bind_ok h
        have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
          clear h
          simp only [bind, Except.bind, Except.tryWith] at hX
          repeat' split at hX
          all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
          all_goals done
        obtain ⟨B96, hB, h⟩ := bind_ok h
        obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
          clear h
          split at hB
          · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
          · cases hB; exact ⟨[], rfl⟩
          · cases hB
        obtain ⟨B', f', T', Er', e0, hT', sT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.true lines hl hne
          Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) rk Bl Bool.false T₁ (Term.list errs) _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T₁, Term.list Bl, Term.list errs, .atom "false"]) (Term.list lines) (Term.list (rk.map Term.atom))
            (keepOp v Bool.true) (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
            .ok (.tuple #[T', Term.list B', Er', boolAtom f']) := by simpa using e0
        rw [e0'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
          rcases hb with hb | hb
          · exact ⟨Bool.false, hb⟩
          · exact ⟨Bool.true, hb⟩
        rw [ebd] at h
        obtain ⟨B'', f'', T'', Er'', e2, hT'', sT'', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.true lines hl hne
          Bool.false bd lk hlk (by omega) _ (Nat.le_refl _) R B' f' T' Er' _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T', Term.list B', Er', boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
            (keepOp v Bool.true) (.atom "false") (.atom "true") (.atom "true") (boolAtom bd) =
            .ok (.tuple #[T'', Term.list B'', Er'', boolAtom f'']) := e2
        rw [e2'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨u, -, h⟩ := bind_ok h
        split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, lvl_le mono (by first | omega | (simp <;> omega)) hT'', sem T' T'' sT' sT''⟩)
      · simp [boolAtom, Lynx.Except.orElse, Term.list] at h
        obtain ⟨X, hX, h⟩ := bind_ok h
        have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
          clear h
          simp only [bind, Except.bind, Except.tryWith] at hX
          repeat' split at hX
          all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
          all_goals done
        obtain ⟨B96, hB, h⟩ := bind_ok h
        obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
          clear h
          split at hB
          · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
          · cases hB; exact ⟨[], rfl⟩
          · cases hB
        obtain ⟨B', f', T', Er', e0, hT', sT', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.true lines hl hne
          Bool.true Bool.true lk hlk (by omega) _ (Nat.le_refl _) rk Bl Bool.true T₁ (Term.list errs) _ hT₁ (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T₁, Term.list Bl, Term.list errs, .atom "true"]) (Term.list lines) (Term.list (rk.map Term.atom))
            (keepOp v Bool.true) (.atom "true") (.atom "true") (.atom "true") (.atom "true") =
            .ok (.tuple #[T', Term.list B', Er', boolAtom f']) := by simpa using e0
        rw [e0'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
          rcases hb with hb | hb
          · exact ⟨Bool.false, hb⟩
          · exact ⟨Bool.true, hb⟩
        rw [ebd] at h
        obtain ⟨B'', f'', T'', Er'', e2, hT'', sT'', -, -⟩ := named_keepUG ob mz obT mono sub fT fN ops inB cv (n := n + 2) (by omega) hv vne Bool.true lines hl hne
          Bool.false bd lk hlk (by omega) _ (Nat.le_refl _) R B' f' T' Er' _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
            (.tuple #[T', Term.list B', Er', boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
            (keepOp v Bool.true) (.atom "false") (.atom "true") (.atom "true") (boolAtom bd) =
            .ok (.tuple #[T'', Term.list B'', Er'', boolAtom f'']) := e2
        rw [e2'] at h; simp only [Lynx.Except.ok_bind] at h
        obtain ⟨u, -, h⟩ := bind_ok h
        split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, _, _, rfl, lvl_le mono (by first | omega | (simp <;> omega)) hT'', sem T' T'' sT' sT''⟩)

-- end dnf_keep_old

/-- The old values of `map_update_static_dnf/6` for `:keep` and `:reject` on the non-empty lines of a map field are the
values `map_get/2` selects. -/
theorem dnf_keep_semUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (keep : Bool) {b : Term} (fb : MField B b) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (hne : lines ≠ []) (sl : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String}
    {neg : Term} (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → 2 * fcost lines + Ds.length + rk.length + R.length ≤ M) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") = .ok r) :
    ∃ T Y er f, r = .tuple #[T, Y, er, f] ∧ F M T ∧
      ∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧
        w κ = some x := by
  obtain ⟨R, rR, hR, swR⟩ := neg_keys_split ob fb ok
  have hMR := hM R rR
  obtain ⟨R', rfl⟩ := atoms_of fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩
  have hRk : R' = [] ∨ rk = [] := by
    cases R' with
    | nil => exact Or.inl rfl
    | cons r rs =>
      obtain ⟨s, -, N, eN, -⟩ := hR _ List.mem_cons_self
      exact Or.inr (nr N eN)
  obtain ⟨T, Y, er, f, rfl, hT, sT⟩ := dnf_keep_oldUG ob mz obT mono sub fT fN ops inB cv hn hv vne keep b lines hl hne rk neg Ds
    (fun s ms => by obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms') R' (rR (n + 5)) hRk
    (by simpa using hMR) r h
  refine ⟨T, Y, er, f, rfl, hT, fun x => ?_⟩
  rw [sT, ← pieces_sem ob lines hl sl ok hR swR x]
  simp only [List.mem_map, Term.atom.injEq, exists_eq_right]
  constructor
  · rintro (⟨s, ms, hh⟩ | ⟨a, ma | ma, hh⟩)
    · exact Or.inr ⟨s, ms, hh⟩
    · exact Or.inl (Or.inl ⟨a, ma, hh⟩)
    · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
  · rintro ((⟨a, ma, hh⟩ | ⟨a, ma, hh⟩) | ⟨s, ms, hh⟩)
    · exact Or.inr ⟨a, Or.inl ma, hh⟩
    · exact Or.inr ⟨a, Or.inr ma, hh⟩
    · exact Or.inl ⟨s, ms, hh⟩

/-- `map_update_static/5` for `:keep` and `:reject` of a static value at a split of static keys, asking for the old
values: `:badmap`, or the values `map_get/2` selects as old values. -/
theorem keep_old_staticUG (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → 2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R.length ≤ M)
    (res : Term)
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") = .ok res) :
    res = .atom "badmap" ∨ ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ w, denMF B den b w = Bool.true) ∧ F M T ∧
      ∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧
        w κ = some x := by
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
      have inB' : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]]) (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (keepOp v keep) (.atom "true") (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      have hc : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤
          sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) *
            (sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) +
              2 ^ sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) + 1) + 2 := by
        rw [fcost_cons, lineCost_eq]; simp only [fcost, List.map_nil, List.sum_nil, List.length_nil, Nat.pow_zero]; omega
      obtain ⟨T, Y, er, f, e, hT, sT⟩ := dnf_keep_semUG ob mz obT mono sub fT fN ops inB cv hn hv vne keep fb _ hl (by simp) inB' ok nr
        (fun R hR => by have := hM R hR; omega) res run
      exact Or.inr ⟨T, Y, er, f, e, ⟨w₀, (sem w₀).mpr h₀⟩, hT, sT⟩
    · left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom] at run
      exact run.symm
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl wb
    have rl := rl (n + 6) (by omega)
    have inB' : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
    | cons L rest =>
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      rw [unf] at run
      have cost := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6) (by omega) wb
        rl).1
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      obtain ⟨T, Y, er, f, e, hT, sT⟩ := dnf_keep_semUG ob mz obT mono sub fT fN ops inB cv hn hv vne keep fb _ hl (by simp) inB' ok nr
        (fun R hR => by have := hM R hR; omega) res run
      exact Or.inr ⟨T, Y, er, f, e, ⟨w₀, (inB' w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hT, sT⟩

end

/-! `map_update/5` for `:keep` and `:reject` at a static key type of a static map type of a group, returning the old
values, and the law `map_update_old` for every group. -/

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

/-- `map_update/5` for `:keep` and `:reject` of a non-empty static value at a static key type, asking for the old
values, on a static map type of a group: `:badmap`, an error, or the values `map_get/2` selects as old values. -/
theorem g_update_keep_oldUG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rk Ds : List String} {neg : Term}
    (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) {r : Term}
    (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") = .ok r) :
    r = .atom "badmap" ∨ (∃ er, r = .tuple #[.atom "error", er]) ∨
      ∃ T Y er b, r = .tuple #[T, Y, er] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧ F M T ∧
        ∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧
          ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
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
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        Lynx.Term.getMapKeys, modeT, keepOp]
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        getMapKeys_single, sZ, modeT, keepOp]
  rw [upd] at run
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», sD] at run
  cases hb : mapLookup X (.atom "map") with
  | none =>
    left
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
      Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
    exact run.symm
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 10) (by omega)
    have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
        TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    have only : MOnlyT Nd Tp X ↔ (∀ w, ¬TDen Nd Tp (.map (rmM X)) w) ∧
        ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
      constructor
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => ((sR v).mp hv).2 (h₁ v ((sR v).mp hv).1), ?_⟩
        have hn := h₁ w hw
        obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hw
        exact ⟨w', hw⟩
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => Classical.byContradiction fun ne => h₁ v ((sR v).mpr ⟨hv, ne⟩), ?_⟩
        obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
        refine ⟨gwMp fs, ?_⟩
        have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
        exact hw
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 10)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 10)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") with
      | error e => simp [key, mo, hs, Lynx.Except.andAlso] at run
      | ok res =>
        rcases keep_old_staticUG ob' mz obT' mono sub fT fN opsA inB cv esem jops jsem (n := k + 4) (by omega) hv vne
            keep ok nr hb fb (fun R hR => hMo b R hb hR) res hs with
          rfl | ⟨T, Y, er, f, rfl, ⟨w₀, hw₀⟩, hT, sT⟩
        · left
          simp [key, mo, hs, Lynx.Except.andAlso,
            Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
          exact run.symm
        · simp [key, mo, hs, Lynx.Except.andAlso] at run
          split at run
          · right; left; simp at run; exact ⟨er, run.symm⟩
          · right; right
            simp at run
            exact ⟨T, Y, er, b, run.symm, only.mpr ⟨restE, w₀, hw₀⟩, rfl, hT, sT⟩
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm

end

/-- `map_update/5` returning the old values at a static key type, on static types with arrows of a group: the old
values of an update giving maps are those `map_get/2` selects. -/
theorem g_update_oldUG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ mode, (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") → ∀ T Y er,
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value mode (.atom "true") = .ok (.tuple #[T, Y, er]) →
      ∃ G T', Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) T T' = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, -⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨rk', rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk' = [] := fun N' e => by have := nr N' e; cases rk' <;> simp_all
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm mode hmode _ T Y er run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk := rk m' (by omega)
    exfalso
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  obtain ⟨M₁, hM₁⟩ := dput_bound X rk'.length
  obtain ⟨M₂, hM₂⟩ := old_boundUG X rk' Ds' neg
  obtain ⟨M₃, hM₃⟩ := get_bound X (rk'.map Term.atom) (Ds'.map Term.atom) neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + M₃)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm mode hmode hne T Y er run => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk := rk m' (by omega)
  -- The update holds the values the split selects in the maps of the field.
  obtain ⟨b, onlyX, hb, hT, sT⟩ : ∃ b, MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧ F (M₁ + M₂ + M₃) T ∧
      ∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N (n + 1)) (TDen Nd Ty) b w = Bool.true ∧
        ∃ κ, SplitKey (rk'.map Term.atom) neg (Ds'.map Term.atom) κ ∧ w κ = some x := by
    rcases hmode with rfl | rfl | rfl
    · obtain ⟨r₁, r₂, -, run₂, ⟨-, rfl, -⟩ | ⟨-, ⟨er', rfl⟩, -⟩ | ⟨Y', T', er', b, -, rfl, onlyX, hb, -, hT, sT, -⟩⟩ :=
        g_update_put_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD tV svV ok nr' na
          (fun b hb => by have := hM₁ b (by simpa [gMapsOf] using hb); simp at this ⊢; omega)
          (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) hk
      · rw [run₂] at run; cases run
      · rw [run₂] at run; simp at run
      · rw [run₂] at run
        obtain ⟨rfl, -, -⟩ : T' = T ∧ Y' = Y ∧ er' = er := by simpa using run
        exact ⟨b, onlyX, hb, hT, sT⟩
    all_goals
      have vne : ∃ x, TDen Nd Ty value x := by
        rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
        by_cases h : ∀ w, ¬TDen Nd Ty value w
        · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
        · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
    · rcases g_update_keep_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD tV vne svV Bool.true ok
          nr' (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) hk
          (by simpa [modeT] using run) with
        e | ⟨er', e⟩ | ⟨T', Y', er', b, e, onlyX, hb, hT, sT⟩
      · cases e
      · simp at e
      · obtain ⟨rfl, -, -⟩ : T = T' ∧ Y = Y' ∧ er = er' := by simpa using e
        exact ⟨b, onlyX, hb, hT, sT⟩
    · rcases g_update_keep_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD tV vne svV Bool.false ok
          nr' (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) hk
          (by simpa [modeT] using run) with
        e | ⟨er', e⟩ | ⟨T', Y', er', b, e, onlyX, hb, hT, sT⟩
      · cases e
      · simp at e
      · obtain ⟨rfl, -, -⟩ : T = T' ∧ Y = Y' ∧ er = er' := by simpa using e
        exact ⟨b, onlyX, hb, hT, sT⟩
  -- The values `map_get/2` selects.
  obtain ⟨G, runG, ⟨-, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', -, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tM sD ok
      (fun b R hb hR => by have := hM₃ b R hb hR; omega) (m := m' + 1) (by omega) hk
  · exact absurd onlyX nG
  · rw [hb] at hb'
    cases hb'
    refine ⟨_, .map [], runG, by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_⟩
    refine gT_eq_true sp (sub hT) (sub (fN 0)) (m := m' + 1) (by omega) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT x).mp hx
      rw [noKey w hw κ hκ] at wκ
      cases wκ
    · exact absurd hx (obT.den_none x)
  · rw [hb] at hb'
    cases hb'
    refine ⟨_, T', runG, by simp [«got/1», pure, Except.pure], ?_⟩
    exact gT_eq_true sp (sub hT) (sub hT') (m := m' + 1) (by omega) fun x => by rw [sT, sT']

end Elixir.STTDescrProofsTest.Nest
