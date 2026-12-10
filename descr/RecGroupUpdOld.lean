module

public import Erlang.program
public import RecGroupDPutLaws
public import RecGroupMapGetLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` forcing a static value at any static key type of a static map type of a recursive group and
returning the old values (the phase-1 `upd_domains`, `named_old`, `dnf_old`, `dnf_old_sem`, `upd_old_static` over
leveled classes): the maps are those of `map_put/3` (`RecGroupDPut*`), and the old values, which climb one level per
domain and per named key above the fetches, are the values `map_get/2` selects. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

/-- `map_update_get_domains/5` asking for the type, over the levels: one level per domain above the lines. -/
theorem upd_domainsUG {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (cb : Term) (hcb : ∃ c : Bool, (D (n + 3)).pure cb #[] = .ok (boolAtom c))
    (Ds : List String) {acc : Term} {c : Nat} (ha : F c acc) (hc : lines.length ≤ c) (hM : c + Ds.length ≤ M) :
    ∃ (f : Bool) (val mis : List Term) (T : Term),
      Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 4)) (Term.list lines) (Term.list (Ds.map Term.atom))
        acc (.atom "true") cb = .ok (.tuple #[boolAtom f, Term.list val, Term.list mis, T]) ∧ F (c + Ds.length) T ∧
      (∀ x, den T x ↔ den acc x ∨ ∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∧ (Ds = [] → f = Bool.false) ∧
      ∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s := by
  obtain ⟨c₀, hc₀⟩ := hcb
  obtain ⟨r, ⟨f, val, mis, T, rfl, hT, sT, fD, mD⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_get_domains/5-fun-0-" #[Term.list lines, .atom "true", cb]
    (fun pre a => ∃ (f : Bool) (val mis : List Term) (T : Term), a = .tuple #[boolAtom f, Term.list val, Term.list mis, T] ∧
      F (c + pre.length) T ∧ (∀ x, den T x ↔ den acc x ∨ ∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, LineTag den L s x) ∧
      (pre = [] → f = Bool.false) ∧ ∀ d ∈ mis, d ∈ pre)
    (Ds.map Term.atom) (fun pre x a ⟨rst, ex⟩ ⟨f, val, mis, T, ea, hT, sT, fD, mD⟩ => by
      subst ea
      have mx : x ∈ Ds.map Term.atom := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Ds.length := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨g, rg, hg, sg⟩ := get_domain1L obT mono sub fT fN ops inB (n := n + 3) (by omega) lines hl (by omega) s
      obtain ⟨b, rb, sb⟩ := (lbF obT sub fT fN lines.length).empty1 (m := n + 3) (by omega) hg
      obtain ⟨u, hu, ru, su⟩ := (ops [] (c + pre.length) (by omega)).opt_union hT (lvl_le mono (by omega) hg)
        (m := n + 3) (by omega)
      have lu : F (c + (pre ++ [Term.atom s]).length) u := by simpa [Nat.add_assoc] using hu
      have lT : F (c + (pre ++ [Term.atom s]).length) T := by simpa [Nat.add_assoc] using mono hT
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure]
      simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5», rg, rb, Lynx.Except.ok_bind,
        Elixir.Module.Types.Descr.«opt_union/2», ru, Erlang.erlang.«==/2», equal_eq_decide]
      have semU : ∀ x, den u x ↔ den acc x ∨ ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ ∃ L ∈ lines, LineTag den L s' x :=
        fun x => by
          rw [su, sT, sg]
          simp only [List.mem_append, List.mem_singleton, Term.atom.injEq]
          constructor
          · rintro ((h | ⟨s', m', h⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨s', Or.inl m', h⟩
            · exact Or.inr ⟨s, Or.inr rfl, h⟩
          · rintro (h | ⟨s', m' | rfl, h⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨s', m', h⟩)
            · exact Or.inr h
      have semT : b = Bool.true → ∀ x, den T x ↔ den acc x ∨ ∃ s', .atom s' ∈ pre ++ [.atom s] ∧
          ∃ L ∈ lines, LineTag den L s' x := fun eb x => by
        rw [sT]
        simp only [List.mem_append, List.mem_singleton, Term.atom.injEq]
        constructor
        · rintro (h | ⟨s', m', h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨s', Or.inl m', h⟩
        · rintro (h | ⟨s', m' | rfl, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨s', m', h⟩
          · exact absurd ((sg x).mpr h) (sb.mp eb x)
      by_cases sa : s = "atom"
      · subst sa
        cases b
        · refine ⟨_, ⟨Bool.true, .atom "atom" :: val, mis, u, rfl, lu, semU, by simp, fun d md => by simp [mD d md]⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list]
        · have mis' : ∀ d ∈ Term.atom "atom" :: mis, d ∈ pre ++ [.atom "atom"] := fun d md => by
            rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          cases c₀
          · refine ⟨_, ⟨f, val, .atom "atom" :: mis, T, rfl, lT, semT rfl, by simp, mis'⟩, ?_⟩
            simp [boolAtom, Term.list, hc₀, Erlang.erlang.«/=/2»]
          · refine ⟨_, ⟨Bool.true, val, .atom "atom" :: mis, T, rfl, lT, semT rfl, by simp, mis'⟩, ?_⟩
            simp [boolAtom, Term.list, hc₀, Erlang.erlang.«/=/2»]
      · have ne : Term.compare (Term.fuel (.atom s) (.atom "atom")) (.atom s) (.atom "atom") ≠ .eq := by
          rw [atoms_cmp]; exact fun e => sa (Std.compare_eq_iff_eq.mp e)
        cases b
        · refine ⟨_, ⟨Bool.true, .atom s :: val, mis, u, rfl, lu, semU, by simp, fun d md => by simp [mD d md]⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list, ne]
        · refine ⟨_, ⟨f, val, .atom s :: mis, T, rfl, lT, semT rfl, by simp, fun d md => ?_⟩, ?_⟩
          · rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          · simp [boolAtom, Term.list, ne])
    (.tuple #[.atom "false", .nil, .nil, acc])
    ⟨Bool.false, [], [], acc, rfl, by simpa using ha, fun x => by simp, fun _ => rfl, by simp⟩
  refine ⟨f, val, mis, T, ?_, by simpa using hT, fun x => by rw [sT]; simp, fun e => fD (by simp [e]), fun d md => ?_⟩
  · simpa [Elixir.Module.Types.Descr.«map_update_get_domains/5», boolAtom, Term.list] using run
  · obtain ⟨s, ms, rfl⟩ := List.mem_map.mp (mD d md); exact ⟨s, ms, rfl⟩

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB cv

omit cv in
/-- `map_update_any_named_key?/2` on non-empty lines over the levels. -/
theorem any_named_okUG {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) (ks : List String) :
    ∃ c : Bool, Elixir.Module.Types.Descr.«map_update_any_named_key?/2» (D (n + 4)) (Term.list lines)
      (Term.list (ks.map Term.atom)) = .ok (boolAtom c) := by
  simp only [Elixir.Module.Types.Descr.«map_update_any_named_key?/2»]
  exact any_ok _ _ _ _ _ fun x mx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp mx
    obtain ⟨Fv, rF, hF, -⟩ := mdnf_fetchL ob mz mono inB (fun i hi => (ops [] i hi).toU)
      (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a lines hl hc
    obtain ⟨ty, o, rfl, hty⟩ := hF
    obtain ⟨b, rb, -⟩ := (lbF obT sub fT fN (fcost lines)).empty1 (m := n + 3) (by omega) hty
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_any_named_key?/2-fun-0-/1».pure]
    exact ⟨!b, by cases b <;> simp [Elixir.Module.Types.Descr.«-map_update_any_named_key?/2-fun-0-/2», rF, rb,
      Erlang.erlang.«not/1», boolAtom]⟩

omit fT fN in
/-- `map_update_named_keys/8` forcing a value of `B`: asking for the old values gives the same maps and found flag,
the errors untouched, and the old values united with those at the keys, one level per key. -/
theorem named_oldUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (req : Bool) (st : Term) (bd : Bool) :
    ∀ (ks : List String) (Bs : List Term) (f : Bool) (T0 Er0 T Er : Term) (c : Nat), F c T → fcost lines ≤ c →
      c + ks.length ≤ M →
      ∃ (B' : List Term) (f' : Bool) (T' : Term),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T0, Term.list Bs, Er0, boolAtom f])
          (Term.list lines) (Term.list (ks.map Term.atom)) (forceOp v) (boolAtom req) st (.atom "false") (boolAtom bd) =
          .ok (.tuple #[T0, Term.list B', Er0, boolAtom f']) ∧
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T, Term.list Bs, Er, boolAtom f])
          (Term.list lines) (Term.list (ks.map Term.atom)) (forceOp v) (boolAtom req) st (.atom "true") (boolAtom bd) =
          .ok (.tuple #[T', Term.list B', Er, boolAtom f']) ∧ F (c + ks.length) T' ∧
        (∀ x, den T' x ↔ den T x ∨ ∃ a ∈ ks, ∃ L ∈ lines, LongM den L a (some x)) ∧ f' = (f || !ks.isEmpty) := by
  have loop : ∀ (ks : List String) (Bs : List Term) (f : Bool) (T0 Er0 T Er : Term) (c : Nat), F c T →
      fcost lines ≤ c → c + ks.length ≤ M →
      ∃ (B' : List Term) (f' : Bool) (T' : Term),
        Erlang.lists.«foldl_1/3» (D (n + 4))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, forceOp v, boolAtom req, st, boolAtom bd, .atom "false", .atom "true"])
          (.tuple #[T0, Term.list Bs, Er0, boolAtom f]) (Term.list (ks.map Term.atom)) =
          .ok (.tuple #[T0, Term.list B', Er0, boolAtom f']) ∧
        Erlang.lists.«foldl_1/3» (D (n + 4))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, forceOp v, boolAtom req, st, boolAtom bd, .atom "true", .atom "true"])
          (.tuple #[T, Term.list Bs, Er, boolAtom f]) (Term.list (ks.map Term.atom)) =
          .ok (.tuple #[T', Term.list B', Er, boolAtom f']) ∧ F (c + ks.length) T' ∧
        (∀ x, den T' x ↔ den T x ∨ ∃ a ∈ ks, ∃ L ∈ lines, LongM den L a (some x)) ∧ f' = (f || !ks.isEmpty) := by
    intro ks
    induction ks with
    | nil =>
      intro Bs f T0 Er0 T Er c hT _ _
      exact ⟨Bs, f, T, by simp [Erlang.lists.«foldl_1/3», Term.list], by simp [Erlang.lists.«foldl_1/3», Term.list],
        by simpa using hT, by simp, by simp⟩
    | cons a rest ih =>
      intro Bs f T0 Er0 T Er c hT hcl hcM
      have hlen : c + (a :: rest).length = c + 1 + rest.length := by simp; omega
      obtain ⟨Fv, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB (fun i hi => (ops [] i hi).toU)
        (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a lines hl (by omega)
      obtain ⟨ty, o, rfl, hty⟩ := hF
      obtain ⟨u, hu, ru, su⟩ := (ops [] c (by omega)).opt_union (lvl_le mono hcl hty) hT (m := n + 3) (by omega)
      obtain ⟨ba, rba⟩ : ∃ ba : List Term, ∀ (ow : Bool),
          Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a) (forceOp v)
            (boolAtom bd) (boolAtom ow) = .ok (.tuple #[Term.list ba, if ow then .tuple #[ty, boolAtom o] else .atom "nil"]) := by
        cases bd
        · refine ⟨[], fun ow => ?_⟩
          cases ow
          · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember, Term.list]
          · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember, Term.list, rF]
        · obtain ⟨ba, rba, -, -, -⟩ := put_linesLm ob mz obT mono inB (fun h => sub (inB h)) sub
            (fun S i hi => (ops S i hi).toU) cv hn a hv lines hl (by omega)
          exact ⟨ba, fun ow => rba ow _ fun _ => rF⟩
      have rb₀ : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a) (forceOp v)
          (boolAtom bd) (.atom "false") = .ok (.tuple #[Term.list ba, .atom "nil"]) := by simpa using rba Bool.false
      have rb₁ : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a) (forceOp v)
          (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, .tuple #[ty, boolAtom o]]) := by
        simpa using rba Bool.true
      obtain ⟨B', f', T', r₀, r₁, hT', sT', ef'⟩ := ih (ba ++ Bs) Bool.true T0 Er0 u Er (c + 1) hu (by omega)
        (by simp at hcM; omega)
      refine ⟨B', f', T', ?_, ?_, by rw [hlen]; exact hT', fun x => ?_, by simp [ef']⟩
      · rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at r₀ ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», append_list, rb₀]
        simpa [boolAtom, Term.list] using r₀
      · rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at r₁ ⊢
        cases req <;> cases f <;>
        simp [Lynx.Except.orElse, Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», append_list, rb₁, Lynx.Term.isMember,
          Elixir.Module.Types.Descr.«opt_union/2», ru, Erlang.erlang.«not/1»] <;>
        simpa [boolAtom, Term.list] using r₁
      · rw [sT', su]
        have st : ∀ x, den ty x ↔ ∃ L ∈ lines, LongM den L a (some x) := fun x => by
          rw [← sF, fieldSem_mk]
          simp
        simp only [List.mem_cons, st]
        constructor
        · rintro ((h | h) | ⟨a', m', h⟩)
          · exact Or.inr ⟨a, Or.inl rfl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨a', Or.inr m', h⟩
        · rintro (h | ⟨a', rfl | m', h⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨a', m', h⟩
  intro ks Bs f T0 Er0 T Er c hT hcl hcM
  obtain ⟨B', f', T', r₀, r₁, hT', sT', ef'⟩ := loop ks Bs f T0 Er0 T Er c hT hcl hcM
  refine ⟨B', f', T', ?_, ?_, hT', sT', ef'⟩
  · simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse]
    cases ks with
    | nil =>
      simp [Term.list, Erlang.lists.«foldl_1/3»] at r₀ ⊢
      exact r₀
    | cons k t => simp only [Term.list, List.map] at r₀ ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at r₀; simpa using r₀
  · simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse]
    cases ks with
    | nil =>
      simp [Term.list, Erlang.lists.«foldl_1/3»] at r₁ ⊢
      exact r₁
    | cons k t => simp only [Term.list, List.map] at r₁ ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at r₁; simpa using r₁

theorem dnf_oldUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (rk : List String) (neg : Term)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (st : Term) (R : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hRk : R = [] ∨ rk = []) (hM : fcost lines + Ds.length + rk.length + R.length ≤ M) (Y f : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false") st =
        .ok (.tuple #[.map [], Y, .nil, f])) :
    ∃ T er, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") st =
        .ok (.tuple #[T, Y, er, f]) ∧ F M T ∧
      (∀ x, den T x ↔ (∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∨
        ∃ a, (a ∈ rk ∨ a ∈ R) ∧ ∃ L ∈ lines, LongM den L a (some x)) ∧ (Ds = [] → er = .nil) ∧
      (rk ≠ [] → f = .atom "true") := by
  have hlen : lines.length ≤ fcost lines := len_le_fcost fun L mL => (hl L mL).1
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
    simpa using append_list (R.map Term.atom) []
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  let OK := R
  have mOK : ∀ a, a ∈ OK ↔ a ∈ R := fun a => Iff.rfl
  obtain ⟨c, hc⟩ := any_named_okUG ob mz obT mono sub fT fN ops inB (n := n) (by omega) lines hl (by omega) (rk ++ OK)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (OK.map Term.atom), Term.list (rk.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, fD₁, mD₁⟩ := upd_domainsUG obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) hlen (by omega)
  obtain ⟨f₂, val₂, mis₂, T₂, r₂, hT₂, sT₂, fD₂, mD₂⟩ := upd_domainsUG obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ [] hT₁ (by omega) (by first | omega | (simp <;> omega))
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h ⊢
  simp only [splitT] at h ⊢
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂, m₃] at h ⊢
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₂, Term.list val₂, Term.list mis₂, T₂]) := r₂
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have f₂0 : f₂ = Bool.false := fD₂ rfl
  subst f₂0
  simp only [r₁', r₂', rE', Lynx.Except.ok_bind]
  by_cases hD : Ds = []
  · subst hD
    obtain rfl : f₁ = Bool.false := fD₁ rfl
    simp [boolAtom, Lynx.Except.orElse, Term.list] at h ⊢
    obtain ⟨X, hX, h⟩ := bind_ok h
    have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
      clear h
      simp only [bind, Except.bind, Except.tryWith] at hX
      repeat' split at hX
      all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
      all_goals done
    rw [hX]; simp only [Lynx.Except.ok_bind]
    obtain ⟨B96, hB, h⟩ := bind_ok h
    rw [hB]; simp only [Lynx.Except.ok_bind]
    obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
      clear h
      split at hB
      · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
      · cases hB; exact ⟨[], rfl⟩
      · cases hB
    obtain ⟨B', f', T', e0, e1, hT', sT', ef'⟩ := named_oldUG ob mz obT mono sub ops inB cv (n := n + 2) (by omega) hv lines hl Bool.true st Bool.true rk
      Bl Bool.false (.map []) .nil T₂ (Term.list errs) _ hT₂ (by simp) (by first | omega | (simp <;> omega))
    have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[.map [], Term.list Bl, .nil, .atom "false"]) (Term.list lines) (Term.list (rk.map Term.atom))
        (forceOp v) (.atom "true") st (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Term.list B', .nil, boolAtom f']) := by simpa using e0
    have e1' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[T₂, Term.list Bl, Term.list errs, .atom "false"]) (Term.list lines) (Term.list (rk.map Term.atom))
        (forceOp v) (.atom "true") st (.atom "true") (.atom "true") =
        .ok (.tuple #[T', Term.list B', Term.list errs, boolAtom f']) := by simpa using e1
    rw [e0'] at h; rw [e1']; simp only [Lynx.Except.ok_bind] at h ⊢
    obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
      rcases hb with hb | hb
      · exact ⟨Bool.false, hb⟩
      · exact ⟨Bool.true, hb⟩
    rw [ebd] at h ⊢
    obtain ⟨B'', f'', T'', e2, e3, hT'', sT'', ef''⟩ := named_oldUG ob mz obT mono sub ops inB cv (n := n + 2) (by omega) hv lines hl Bool.false st bd R
      B' f' (.map []) .nil T' (Term.list errs) _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
    have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[.map [], Term.list B', .nil, boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
        (forceOp v) (.atom "false") st (.atom "false") (boolAtom bd) =
        .ok (.tuple #[.map [], Term.list B'', .nil, boolAtom f'']) := by simpa using e2
    have e3' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[T', Term.list B', Term.list errs, boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
        (forceOp v) (.atom "false") st (.atom "true") (boolAtom bd) =
        .ok (.tuple #[T'', Term.list B'', Term.list errs, boolAtom f'']) := by simpa using e3
    rw [e2'] at h; rw [e3']; simp only [Lynx.Except.ok_bind] at h ⊢
    obtain ⟨u, hu, h⟩ := bind_ok h
    rw [hu]; simp only [Lynx.Except.ok_bind]
    have fY : ∀ Y', (Except.ok (Term.tuple #[.map [], Y', .nil, boolAtom f'']) : Except Exception Term) =
        Except.ok (Term.tuple #[.map [], Y, .nil, f]) →
        f = boolAtom f'' := fun Y' e => by simp at e; exact e.2.symm
    refine ⟨T'', Term.list errs, ?_, lvl_le mono (by first | omega | (simp <;> omega)) hT'', fun x => ?_, ?_, fun hk => ?_⟩
    · split at h <;> simp_all
    · rw [sT'', sT', sT₂, sT₁]
      simp only [ob.den_none x, false_or, List.not_mem_nil, false_and, exists_false, or_false]
      constructor
      · rintro (⟨a, ma, hh⟩ | ⟨a, ma, hh⟩)
        · exact ⟨a, Or.inl ma, hh⟩
        · exact ⟨a, Or.inr ma, hh⟩
      · rintro ⟨a, ma | ma, hh⟩
        · exact Or.inl ⟨a, ma, hh⟩
        · exact Or.inr ⟨a, ma, hh⟩
    · obtain rfl : mis₁ = [] := by
        cases mis₁ with
        | nil => rfl
        | cons d ds => obtain ⟨s, ms, -⟩ := mD₁ d List.mem_cons_self; simp at ms
      simp [Erlang.lists.«map/2», Erlang.erlang.«is_function/2»] at rE'
      cases errs with
      | nil => rfl
      | cons e es => simp [Term.list] at rE'
    · have : f = boolAtom f'' := by split at h <;> exact fY _ h
      rw [this, ef'', ef']
      cases rk with
      | nil => exact absurd rfl hk
      | cons a rk => simp
  · have dsCmp : Term.compare ((Term.list (Ds.map Term.atom)).fuel .nil) (Term.list (Ds.map Term.atom)) .nil ≠ .eq := by
      cases Ds with
      | nil => exact absurd rfl hD
      | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep, Term.list]
    cases f₁ <;> simp [boolAtom, Lynx.Except.orElse, dsCmp] at h ⊢
    all_goals (
      obtain ⟨X, hX, h⟩ := bind_ok h
      have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
        clear h
        simp only [bind, Except.bind, Except.tryWith] at hX
        repeat' split at hX
        all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
        all_goals done
      rw [hX]; simp only [Lynx.Except.ok_bind]
      obtain ⟨B96, hB, h⟩ := bind_ok h
      rw [hB]; simp only [Lynx.Except.ok_bind]
      obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
        clear h
        split at hB
        · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
        · cases hB; exact ⟨[], rfl⟩
        · cases hB
      obtain ⟨B', f', T', e0, e1, hT', sT', ef'⟩ := named_oldUG ob mz obT mono sub ops inB cv (n := n + 2) (by omega) hv lines hl Bool.true st Bool.true rk
        Bl Bool.true (.map []) .nil T₂ (Term.list errs) _ hT₂ (by simp) (by first | omega | (simp <;> omega))
      have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[.map [], Term.list Bl, .nil, .atom "true"]) (Term.list lines) (Term.list (rk.map Term.atom))
          (forceOp v) (.atom "true") st (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Term.list B', .nil, boolAtom f']) := by simpa using e0
      have e1' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[T₂, Term.list Bl, Term.list errs, .atom "true"]) (Term.list lines) (Term.list (rk.map Term.atom))
          (forceOp v) (.atom "true") st (.atom "true") (.atom "true") =
          .ok (.tuple #[T', Term.list B', Term.list errs, boolAtom f']) := by simpa using e1
      rw [e0'] at h; rw [e1']; simp only [Lynx.Except.ok_bind] at h ⊢
      obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
        rcases hb with hb | hb
        · exact ⟨Bool.false, hb⟩
        · exact ⟨Bool.true, hb⟩
      rw [ebd] at h ⊢
      obtain ⟨B'', f'', T'', e2, e3, hT'', sT'', ef''⟩ := named_oldUG ob mz obT mono sub ops inB cv (n := n + 2) (by omega) hv lines hl Bool.false st bd R
        B' f' (.map []) .nil T' (Term.list errs) _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
      have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[.map [], Term.list B', .nil, boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
          (forceOp v) (.atom "false") st (.atom "false") (boolAtom bd) =
          .ok (.tuple #[.map [], Term.list B'', .nil, boolAtom f'']) := by simpa using e2
      have e3' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[T', Term.list B', Term.list errs, boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
          (forceOp v) (.atom "false") st (.atom "true") (boolAtom bd) =
          .ok (.tuple #[T'', Term.list B'', Term.list errs, boolAtom f'']) := by simpa using e3
      rw [e2'] at h; rw [e3']; simp only [Lynx.Except.ok_bind] at h ⊢
      obtain ⟨u, hu, h⟩ := bind_ok h
      rw [hu]; simp only [Lynx.Except.ok_bind]
      have fY : ∀ Y', (Except.ok (Term.tuple #[.map [], Y', .nil, boolAtom f'']) : Except Exception Term) =
          Except.ok (Term.tuple #[.map [], Y, .nil, f]) →
          f = boolAtom f'' := fun Y' e => by simp at e; exact e.2.symm
      refine ⟨T'', Term.list errs, ?_, lvl_le mono (by first | omega | (simp <;> omega)) hT'', fun x => ?_, ?_, fun hk => ?_⟩
      · split at h <;> simp_all
      · rw [sT'', sT', sT₂, sT₁]
        simp only [ob.den_none x, false_or, List.not_mem_nil, false_and, exists_false, or_false]
        constructor
        · rintro ((hy | ⟨a, ma, hh⟩) | ⟨a, ma, hh⟩)
          · exact Or.inl hy
          · exact Or.inr ⟨a, Or.inl ma, hh⟩
          · exact Or.inr ⟨a, Or.inr ma, hh⟩
        · rintro (hy | ⟨a, ma | ma, hh⟩)
          · exact Or.inl (Or.inl hy)
          · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
          · exact Or.inr ⟨a, ma, hh⟩
      · intro hD'; exact absurd hD' hD
      · have : f = boolAtom f'' := by split at h <;> exact fY _ h
        rw [this, ef'', ef']
        cases rk with
        | nil => exact absurd rfl hk
        | cons a rk => simp)

/-- The old values of `map_update_static_dnf/6` on the non-empty lines of a map field are the values `map_get/2`
selects. -/
theorem dnf_old_semUG {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) {b : Term}
    (fb : MField B b) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → fcost lines + Ds.length + rk.length + R.length ≤ M) (st Y f : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false") st =
        .ok (.tuple #[.map [], Y, .nil, f])) :
    ∃ T er, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") st =
        .ok (.tuple #[T, Y, er, f]) ∧ F M T ∧
      (∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧
        w κ = some x) ∧ (Ds = [] → er = .nil) ∧ (rk ≠ [] → f = .atom "true") := by
  obtain ⟨R, rR, hR, swR⟩ := neg_keys_splitU ob fb ok
  have hMR := hM R rR
  obtain ⟨R', rfl⟩ := atoms_of fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩
  have hRk : R' = [] ∨ rk = [] := by
    cases R' with
    | nil => exact Or.inl rfl
    | cons r rs =>
      obtain ⟨s, -, N, eN, -⟩ := hR _ List.mem_cons_self
      exact Or.inr (nr N eN)
  obtain ⟨T, er, run, hT, sT, hE, hF⟩ := dnf_oldUG ob mz obT mono sub fT fN ops inB cv hn hv b lines hl rk neg Ds
    (fun s ms => by obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms') st R' (rR (n + 5))
    hRk (by simpa using hMR) Y f h
  refine ⟨T, er, run, hT, fun x => ?_, hE, hF⟩
  rw [sT, ← pieces_semO ob lines hl sl ok hR swR x]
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

/-- `map_update_static/5` forcing a value of `B` at a split of static keys: asking for the old values gives the same
result as the put, with the values `map_get/2` selects as old values. -/
theorem upd_old_staticUG (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    {res : Term}
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false") (.atom "true") = .ok res)
    (hres : (res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
      ∃ Y f, res = .tuple #[.map [], Y, .nil, f] ∧ ∃ w, denMF B den b w = Bool.true) :
      (res = .atom "badmap" ∧ Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") =
          .ok (.atom "badmap")) ∨
        ∃ Y f, res = .tuple #[.map [], Y, .nil, f] ∧ ∃ T er, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6))
          (.map X) (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") =
          .ok (.tuple #[T, Y, er, f]) ∧ F M T ∧
          (∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧
            w κ = some x) ∧ (Ds = [] → er = .nil) ∧ (rk ≠ [] → f = .atom "true") := by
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
      have unf : ∀ rt, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) rt (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]]) (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (forceOp v) rt (.atom "true") := fun rt => by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      have hc : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤
          sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) *
            (sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) +
              2 ^ sizeOf (Term.tuple #[.integer k, tag, fieldsTerm l]) + 1) + 2 := by
        rw [fcost_cons, lineCost_eq]; simp only [fcost, List.map_nil, List.sum_nil, List.length_nil, Nat.pow_zero]; omega
      rcases hres with ⟨rfl, emp⟩ | ⟨Y, f, rfl, -⟩
      · exact absurd ((sem w₀).mpr h₀) (by rw [emp w₀]; simp)
      · obtain ⟨T, er, r₁, hT, sT, hE, hF⟩ := dnf_old_semUG ob mz obT mono sub fT fN ops inB cv hn hv fb _ hl inB' ok nr
          (fun R hR => by have := hM R hR; omega) _ Y f run
        exact Or.inr ⟨Y, f, rfl, T, er, by rw [unf]; exact r₁, hT, sT, hE, hF⟩
    · rcases hres with ⟨rfl, -⟩ | ⟨Y, f, rfl, ⟨w, hw⟩⟩
      · refine Or.inl ⟨rfl, ?_⟩
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom]
      · obtain ⟨N', mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) ri w ((sem w).mp hw)
        simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
      (m := n + 6) (by omega) wb
    have inB' : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      rcases hres with ⟨rfl, -⟩ | ⟨Y, f, rfl, ⟨w, hw⟩⟩
      · refine Or.inl ⟨rfl, ?_⟩
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      · simpa using (inB' w).mp hw
    | cons L rest =>
      have cost := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6) (by omega) wb
        rl).1
      have unf : ∀ rt, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) rt (.atom "true") =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) rt (.atom "true") := fun rt => by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      rw [unf] at run
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      rcases hres with ⟨rfl, emp⟩ | ⟨Y, f, rfl, -⟩
      · exact absurd ((inB' w₀).mpr ⟨L, List.mem_cons_self, h₀⟩) (by rw [emp w₀]; simp)
      · obtain ⟨T, er, r₁, hT, sT, hE, hF⟩ := dnf_old_semUG ob mz obT mono sub fT fN ops inB cv hn hv fb _ hl inB' ok nr
          (fun R hR => by have := hM R hR; omega) _ Y f run
        exact Or.inr ⟨Y, f, rfl, T, er, by rw [unf]; exact r₁, hT, sT, hE, hF⟩

end

/-! `map_put/3` and `map_update/5` forcing a static value at a static key type, on a static map type of a group. -/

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

/-- `map_put/3` against `map_update/5` forcing a static value at a static key type and returning the old values, on a
static map type of a group: both give `:badmap`, or the put no map and the update an error, or the same maps, with
the values `map_get/2` selects as old values, once the levels cover the size of the field, the atoms of the split,
its kinds and the atoms a negated set adds. -/
theorem g_update_put_oldUG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rk Ds : List String} {neg : Term}
    (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb : ∀ b, mapLookup X (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length ≤ M)
    (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) :
    ∃ r₁ r₂, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v = .ok r₁ ∧
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (.atom "force") (.atom "true") = .ok r₂ ∧
      ((r₁ = .atom "badmap" ∧ r₂ = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        (r₁ = .tuple #[.atom "ok", .map []] ∧ (∃ er, r₂ = .tuple #[.atom "error", er]) ∧ rk = []) ∨
        ∃ Y T er b, r₁ = .tuple #[.atom "ok", Y] ∧ r₂ = .tuple #[T, Y, er] ∧ MOnlyT Nd Tp X ∧
          mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N n) b ∧ F M T ∧
          (∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧
            ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x) ∧ (Ds = [] → er = .nil) ∧
          DPut Ty (TDen Nd Ty) (PutSem (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true)
            (rk.map Term.atom) neg (Ds.map Term.atom) v) Y) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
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
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  have nr' : ∀ N', neg = .map N' → rk.map Term.atom = [] := fun N' e => by rw [nr N' e]; rfl
  -- `map_put/3` and `map_update/5` both run `map_update_unchecked/4`.
  have shared : Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v =
      (do
        let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false")
        match r with
        | .tuple ⟨[_, d, _]⟩ => pure (.tuple #[.atom "ok", d])
        | .tuple ⟨[.atom "error", _]⟩ => pure (.tuple #[.atom "ok", .map []])
        | .atom "badmap" => pure (.atom "badmap")
        | x => .error (.error (.tuple #[.atom "case_clause", x]))) := by
    unfold Elixir.Module.Types.Descr.«map_put/3» Elixir.Module.Types.Descr.«map_put_shared/3»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · simp [hk]
      rfl
    · simp [hk, getMapKeys_single, sZ]
      rfl
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (.atom "force") (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys]
    · simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ]
  rw [shared, upd]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  have unf : ∀ rt, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 10)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) rt = _ := fun rt => by
    rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [unf, Erlang.maps.«take/2», sD]
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 10))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    have nOnly : ¬MOnlyT Nd Tp X := fun ⟨h₁, w, hw⟩ => by
      have hn := h₁ w hw
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
      cases hw
    refine ⟨.atom "badmap", .atom "badmap", ?_, ?_, Or.inl ⟨rfl, rfl, nOnly⟩⟩ <;>
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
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
      have cvb : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
          (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
      obtain ⟨res, run, hres⟩ := dput_update_staticL ob' esem jops jsem (Ty := Ty)
        (P := fun Ms w => PutSem (TDen Nd Ty) Ms (rk.map Term.atom) neg (Ds.map Term.atom) v w) hNa (n := k + 4)
        (by omega) (v := v) hb fb
        (fun lines hl hne hc hneg => dnf_putL ob' mz obT' mono sub fT fN opsA inB subcB cv (n := k + 4) (by omega) b
          lines hl hne hv sv' ok nr' hneg
          (Nat.le_trans (dputLvl_le (fun Ln mL => (hl Ln mL).1) hc _) (by simpa using hMb b hb)))
      rcases hres with ⟨rfl, emp⟩ | ⟨Y, f, rfl, ⟨w₀, hw₀⟩, hf, hY⟩
      · rcases upd_old_staticUG ob' mz obT' mono sub fT fN opsA inB cv esem jops jsem (n := k + 4) (by omega) hv ok nr
          hb fb (fun R hR => hMo b R hb hR) run (Or.inl ⟨rfl, emp⟩) with ⟨-, run'⟩ | ⟨Y, f, e, -⟩
        · have nOnly : ¬MOnlyT Nd Tp X := fun h => by
            obtain ⟨-, w, hw⟩ := only.mp h
            rw [emp w] at hw; cases hw
          refine ⟨.atom "badmap", .atom "badmap", ?_, ?_, Or.inl ⟨rfl, rfl, nOnly⟩⟩
          · simp [key, mo, run, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
          · simp [key, mo, run', Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
        · cases e
      rcases upd_old_staticUG ob' mz obT' mono sub fT fN opsA inB cv esem jops jsem (n := k + 4) (by omega) hv ok nr
          hb fb (fun R hR => hMo b R hb hR) run (Or.inr ⟨Y, f, rfl, w₀, hw₀⟩) with
        ⟨e, -⟩ | ⟨Y', f', e, T, er, run', hT, sT, hE, hF⟩
      · cases e
      obtain ⟨rfl, rfl⟩ : Y = Y' ∧ f = f' := by simp at e; exact ⟨e.1, e.2⟩
      rw [cvb] at hf hY
      have mOnly := only.mpr ⟨restE, w₀, hw₀⟩
      by_cases fe : f = .atom "false" ∨ f = .atom "nil"
      · have rk0 : rk = [] := by
          cases rk with
          | nil => rfl
          | cons a rk => rcases fe with e | e <;> rw [hF (by simp)] at e <;> simp at e
        refine ⟨.tuple #[.atom "ok", .map []], .tuple #[.atom "error", er], ?_, ?_,
          Or.inr (Or.inl ⟨rfl, ⟨_, rfl⟩, rk0⟩)⟩
        · rcases fe with rfl | rfl <;> simp [key, mo, run, Lynx.Except.andAlso, Lynx.Term.isMember]
        · rcases fe with rfl | rfl <;> simp [key, mo, run', Lynx.Except.andAlso, Lynx.Term.isMember]
      · have fe' := not_or.mp fe
        have fm : Lynx.Term.isMember f [.atom "false", .atom "nil"] = .atom "false" := by
          simp [Lynx.Term.isMember, compareExact_eq_atom, fe'.1, fe'.2]
        refine ⟨_, _, ?_, ?_, Or.inr (Or.inr ⟨Y, T, er, b, rfl, rfl, mOnly, rfl, fb, hT, sT, hE, hY⟩)⟩
        · simp [key, mo, run, Lynx.Except.andAlso, fm]
        · simp [key, mo, run', Lynx.Except.andAlso, fm]
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", .atom "badmap", ?_, ?_, Or.inl ⟨rfl, rfl, fun h => restE (only.mp h).1⟩⟩ <;>
      simp [key, mo, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1», boolAtom]

end

/-! The law `map_update_force_put` for every group. -/

/-- The levels of the old values of an update on a map type and a fixed split are bounded. -/
theorem old_boundUG (X : List (Term × Term)) (rk Ds : List String) (neg : Term) :
    ∃ M, ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R.length ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b R h => by cases h⟩
  | some b =>
    by_cases ex : ∃ R, ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
        .ok (Term.list R)
    · obtain ⟨R₀, hR₀⟩ := ex
      refine ⟨2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + rk.length + R₀.length,
        fun b' R h hR => ?_⟩
      obtain rfl := Option.some.inj h
      obtain rfl := list_inj (Except.ok.inj ((hR 0).symm.trans (hR₀ 0)))
      exact Nat.le_refl _
    · exact ⟨0, fun b' R h hR => absurd ⟨R, by obtain rfl := Option.some.inj h; exact hR⟩ ex⟩

/-- `map_put/3` and `map_update/5` forcing a static value at a static key type, on static types with arrows of a
group: unless the put gives `:badmap`, the update gives the maps of the put, or an error when the put gives no map. -/
theorem g_update_force_putUG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ r₁, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok r₁ ∧
      (r₁ = .atom "badmap" ∨ ∃ r₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom "force")
        (.atom "true") = .ok r₂ ∧
        ((r₁ = .tuple #[.atom "ok", .map []] ∧ ∃ er, r₂ = .tuple #[.atom "error", er]) ∨
          ∃ Y T er, r₁ = .tuple #[.atom "ok", Y] ∧ r₂ = .tuple #[T, Y, er])) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, -⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨rk', rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk' = [] := fun N' e => by have := nr N' e; cases rk' <;> simp_all
  obtain ⟨M₁, hM₁⟩ := dput_bound X rk'.length
  obtain ⟨M₂, hM₂⟩ := old_boundUG X rk' Ds' neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r₁, r₂, run₁, run₂, ⟨rfl, -, -⟩ | ⟨rfl, ⟨er, rfl⟩, -⟩ | ⟨Y, T, er, b, rfl, rfl, -⟩⟩ :=
    g_update_put_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD tV svV ok nr' na
      (fun b hb => by have := hM₁ b (by simpa [gMapsOf] using hb); simp at this ⊢; omega)
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) (rk m' (by omega))
  · exact ⟨_, run₁, Or.inl rfl⟩
  · exact ⟨_, run₁, Or.inr ⟨_, run₂, Or.inl ⟨rfl, er, rfl⟩⟩⟩
  · exact ⟨_, run₁, Or.inr ⟨_, run₂, Or.inr ⟨Y, T, er, rfl, rfl⟩⟩⟩

end Elixir.STTDescrProofsTest.Nest
