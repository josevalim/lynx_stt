module

public import Erlang.program
public import RecGroupUpdSemBW
public import RecGroupUpdOldK

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static_dnf/6` for `:keep` and `:reject` of a static value at a split of static keys, on lines over the
element types of a recursive group, over the leveled classes (the phase-1 `upd_domains2`, `named_keep` with its maps,
`named_tail`, `named_tail_neg`, `union_Y`, `box_part`, `widen_part`, `upd_dnf_nil`, `upd_dnf_neg` and `upd_dnf_kr`): the
maps are those `UpdSemKR` gives, as a type over the semantic class. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

/-- `map_update_get_domains/5` asking for the type, over the levels, also giving the domains found: the kinds some
line's tag allows. -/
theorem upd_domains2BW {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (cb : Term) (hcb : ∃ c : Bool, (D (n + 3)).pure cb #[] = .ok (boolAtom c))
    (Ds : List String) {acc : Term} {c : Nat} (ha : F c acc) (hc : lines.length ≤ c) (hM : c + Ds.length ≤ M) :
    ∃ (f : Bool) (val mis : List Term) (T : Term),
      Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 4)) (Term.list lines) (Term.list (Ds.map Term.atom))
        acc (.atom "true") cb = .ok (.tuple #[boolAtom f, Term.list val, Term.list mis, T]) ∧ F (c + Ds.length) T ∧
      (∀ x, den T x ↔ den acc x ∨ ∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∧ (Ds = [] → f = Bool.false) ∧
      (∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s) ∧
      (∀ d, d ∈ val ↔ ∃ s ∈ Ds, d = .atom s ∧ ∃ L ∈ lines, ∃ x, LineTag den L s x) ∧ (val ≠ [] → f = Bool.true) := by
  obtain ⟨c₀, hc₀⟩ := hcb
  obtain ⟨r, ⟨f, val, mis, T, rfl, hT, sT, fD, mD, vD, vf⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_get_domains/5-fun-0-" #[Term.list lines, .atom "true", cb]
    (fun pre a => ∃ (f : Bool) (val mis : List Term) (T : Term), a = .tuple #[boolAtom f, Term.list val, Term.list mis, T] ∧
      F (c + pre.length) T ∧ (∀ x, den T x ↔ den acc x ∨ ∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, LineTag den L s x) ∧
      (pre = [] → f = Bool.false) ∧ (∀ d ∈ mis, d ∈ pre) ∧
      (∀ d, d ∈ val ↔ ∃ s, .atom s ∈ pre ∧ d = .atom s ∧ ∃ L ∈ lines, ∃ x, LineTag den L s x) ∧
      (val ≠ [] → f = Bool.true))
    (Ds.map Term.atom) (fun pre x a ⟨rst, ex⟩ ⟨f, val, mis, T, ea, hT, sT, fD, mD, vD, vf⟩ => by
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
      have heldI : b = Bool.false ↔ ∃ L ∈ lines, ∃ x, LineTag den L s x := by
        constructor
        · intro hb
          subst hb
          obtain ⟨x, hx⟩ : ∃ x, den g x := Classical.byContradiction fun h => by
            have := sb.mpr fun y hy => h ⟨y, hy⟩; cases this
          obtain ⟨L, mL, hL⟩ := (sg x).mp hx
          exact ⟨L, mL, x, hL⟩
        · rintro ⟨L, mL, x, hx⟩
          cases b
          · rfl
          · exact absurd ((sg x).mpr ⟨L, mL, hx⟩) (sb.mp rfl x)
      have vAdd : (∃ L ∈ lines, ∃ x, LineTag den L s x) → ∀ d, d ∈ Term.atom s :: val ↔
          ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ d = .atom s' ∧ ∃ L ∈ lines, ∃ x, LineTag den L s' x := by
        intro hs d
        rw [List.mem_cons, vD]
        constructor
        · rintro (rfl | ⟨s', m', e, h⟩)
          · exact ⟨s, by simp, rfl, hs⟩
          · exact ⟨s', List.mem_append_left _ m', e, h⟩
        · rintro ⟨s', m', rfl, h⟩
          rcases List.mem_append.mp m' with m' | m'
          · exact Or.inr ⟨s', m', rfl, h⟩
          · simp at m'; subst m'; exact Or.inl rfl
      have vKeep : (¬∃ L ∈ lines, ∃ x, LineTag den L s x) → ∀ d, d ∈ val ↔
          ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ d = .atom s' ∧ ∃ L ∈ lines, ∃ x, LineTag den L s' x := by
        intro hs d
        rw [vD]
        constructor
        · rintro ⟨s', m', e, h⟩
          exact ⟨s', List.mem_append_left _ m', e, h⟩
        · rintro ⟨s', m', rfl, h⟩
          rcases List.mem_append.mp m' with m' | m'
          · exact ⟨s', m', rfl, h⟩
          · simp at m'; subst m'; exact absurd h hs
      by_cases sa : s = "atom"
      · subst sa
        cases b
        · refine ⟨_, ⟨Bool.true, .atom "atom" :: val, mis, u, rfl, lu, semU, by simp, fun d md => by simp [mD d md],
            vAdd (heldI.mp rfl), fun _ => rfl⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list]
        · have mis' : ∀ d ∈ Term.atom "atom" :: mis, d ∈ pre ++ [.atom "atom"] := fun d md => by
            rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          cases c₀
          · refine ⟨_, ⟨f, val, .atom "atom" :: mis, T, rfl, lT, semT rfl, by simp, mis',
              vKeep (fun h => by have := heldI.mpr h; cases this), vf⟩, ?_⟩
            simp [boolAtom, Term.list, hc₀, Erlang.erlang.«/=/2»]
          · refine ⟨_, ⟨Bool.true, val, .atom "atom" :: mis, T, rfl, lT, semT rfl, by simp, mis',
              vKeep (fun h => by have := heldI.mpr h; cases this), fun _ => rfl⟩, ?_⟩
            simp [boolAtom, Term.list, hc₀, Erlang.erlang.«/=/2»]
      · have ne : Term.compare (Term.fuel (.atom s) (.atom "atom")) (.atom s) (.atom "atom") ≠ .eq := by
          rw [atoms_cmp]; exact fun e => sa (Std.compare_eq_iff_eq.mp e)
        cases b
        · refine ⟨_, ⟨Bool.true, .atom s :: val, mis, u, rfl, lu, semU, by simp, fun d md => by simp [mD d md],
            vAdd (heldI.mp rfl), fun _ => rfl⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list, ne]
        · refine ⟨_, ⟨f, val, .atom s :: mis, T, rfl, lT, semT rfl, by simp, fun d md => ?_,
            vKeep (fun h => by have := heldI.mpr h; cases this), vf⟩, ?_⟩
          · rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          · simp [boolAtom, Term.list, ne])
    (.tuple #[.atom "false", .nil, .nil, acc])
    ⟨Bool.false, [], [], acc, rfl, by simpa using ha, fun x => by simp, fun _ => rfl, by simp, by simp,
      fun h => absurd rfl h⟩
  refine ⟨f, val, mis, T, ?_, by simpa using hT, fun x => by rw [sT]; simp, fun e => fD (by simp [e]), fun d md => ?_,
    fun d => ?_, vf⟩
  · simpa [Elixir.Module.Types.Descr.«map_update_get_domains/5», boolAtom, Term.list] using run
  · obtain ⟨s, ms, rfl⟩ := List.mem_map.mp (mD d md); exact ⟨s, ms, rfl⟩
  · rw [vD]; simp

/-- The union of the maps of `map_update_static_dnf/6`, over the levels. -/
theorem union_YBW {j nB : Nat} (hj : j + nB ≤ M) {m : Nat} (hm : K + 2 ≤ m) (Bs : List Term) (lB : Bs.length ≤ nB)
    (fB : ∀ b ∈ Bs, MField (F j) b) {S : MW V → Prop} (sB : ∀ w, (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ↔ S w) :
    ∃ r, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r ∧
      ((r = .atom "bdd_bot" ∧ ∀ w, ¬S w) ∨
        (r ≠ .atom "bdd_bot" ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ S w)) := by
  obtain ⟨r, rr, fr, -, sr⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    (mergeOk_true obT) nB j Bs lB hj (fun b mb => ⟨fB b mb, OField.mono (fun _ _ => trivial) (fB b mb)⟩)
  refine ⟨r, rr m hm, ?_⟩
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    exact Or.inl ⟨rfl, fun w h => by have := (sr w).mpr ((sB w).mpr h); simp [denMF_bot] at this⟩
  · exact Or.inr ⟨bot, OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) fr, fun w => (sr w).trans (sB w)⟩

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB cv


/-- `map_update_named_keys/8` for `:keep` and `:reject` of a value of `B`, asking for the old values, over the levels:
the old values united with those at the keys, one level per key, `badkey` for the required keys some map lacks, and
found when some key no map lacks. -/
theorem named_keepMBW {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (keep : Bool) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (req bd : Bool) (lk : String → Bool) (hlk : ∀ a, lk a = Bool.true ↔ Lacking den lines a)
    (hc : 2 * fcost lines ≤ M) (jB : Nat) (hjB : 2 * fcost lines ≤ jB) :
    ∀ (ks : List String) (Bs : List Term) (f : Bool) (T Er : Term) (c : Nat), F c T → fcost lines ≤ c →
      c + ks.length ≤ M →
      ∃ (B' : List Term) (f' : Bool) (T' Er' : Term),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T, Term.list Bs, Er, boolAtom f])
          (Term.list lines) (Term.list (ks.map Term.atom)) (keepOp v keep) (boolAtom req) (.atom "true") (.atom "true")
          (boolAtom bd) = .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧ F (c + ks.length) T' ∧
        (∀ x, den T' x ↔ den T x ∨ ∃ a ∈ ks, ∃ L ∈ lines, LongM den L a (some x)) ∧
        (f' = Bool.true ↔ f = Bool.true ∨ ∃ a ∈ ks, ¬Lacking den lines a) ∧
        (∀ Er₀ : List Term, Er = Term.list Er₀ → Er' = Term.list
          ((if req then (ks.filter lk).reverse.map
            (fun a => Term.tuple #[.atom "badkey", .atom a]) else []) ++ Er₀)) ∧
        (bd = Bool.false → B' = Bs) ∧
        (bd = Bool.true → (∀ b ∈ Bs, MField (F jB) b) → (∀ b ∈ B', MField (F jB) b) ∧
          B'.length ≤ Bs.length + 2 * ks.length ∧ ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔
            (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ∨ ∃ a ∈ ks, KeepSem den v keep lines a w) := by
  classical
  have loop : ∀ (ks : List String) (Bs : List Term) (f : Bool) (T Er : Term) (c : Nat), F c T → fcost lines ≤ c →
      c + ks.length ≤ M →
      ∃ (B' : List Term) (f' : Bool) (T' Er' : Term),
        Erlang.lists.«foldl_1/3» (D (n + 4))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, keepOp v keep, boolAtom req, .atom "true", boolAtom bd, .atom "true", .atom "false"])
          (.tuple #[T, Term.list Bs, Er, boolAtom f]) (Term.list (ks.map Term.atom)) =
          .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧ F (c + ks.length) T' ∧
        (∀ x, den T' x ↔ den T x ∨ ∃ a ∈ ks, ∃ L ∈ lines, LongM den L a (some x)) ∧
        (f' = Bool.true ↔ f = Bool.true ∨ ∃ a ∈ ks, ¬Lacking den lines a) ∧
        (∀ Er₀ : List Term, Er = Term.list Er₀ → Er' = Term.list
          ((if req then (ks.filter lk).reverse.map
            (fun a => Term.tuple #[.atom "badkey", .atom a]) else []) ++ Er₀)) ∧
        (bd = Bool.false → B' = Bs) ∧
        (bd = Bool.true → (∀ b ∈ Bs, MField (F jB) b) → (∀ b ∈ B', MField (F jB) b) ∧
          B'.length ≤ Bs.length + 2 * ks.length ∧ ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔
            (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ∨ ∃ a ∈ ks, KeepSem den v keep lines a w) := by
    intro ks
    induction ks with
    | nil =>
      intro Bs f T Er c hT _ _
      exact ⟨Bs, f, T, Er, by simp [Erlang.lists.«foldl_1/3», Term.list], by simpa using hT, by simp, by simp,
        fun Er₀ e => by subst e; cases req <;> simp, fun _ => rfl, fun _ fB => ⟨fB, by simp, fun w => by simp⟩⟩
    | cons a rest ih =>
      intro Bs f T Er c hT hcl hcM
      have hlen : c + (a :: rest).length = c + 1 + rest.length := by simp; omega
      -- The old field at the key, and the maps of its update.
      obtain ⟨ba, Fo, rb, hF, sF, bF, bT⟩ : ∃ (ba : List Term) (Fo : Term),
          Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a) (keepOp v keep)
            (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧
          (∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) ∧ (bd = Bool.false → ba = []) ∧
          (bd = Bool.true → (∀ b ∈ ba, MField (F jB) b) ∧ ba.length ≤ 2 ∧
            ∀ w, (∃ b ∈ ba, denMF Ty den b w = Bool.true) ↔ KeepSem den v keep lines a w) := by
        cases bd
        · obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB (fun i hi => (ops [] i hi).toU)
            (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a lines hl (by omega)
          exact ⟨[], Fo, by simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember,
            Term.list, rF], hF, sF, fun _ => rfl, fun h => (by cases h)⟩
        · obtain ⟨ba, Fo, rb, lba, fba, hF, sF, sba⟩ := updk_keep_lines ob mz obT mono inB (fun h => sub (inB h)) sub
            (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn a hv vne keep
            lines hl (.atom "true") hc
          exact ⟨ba, Fo, rb, hF, sF, fun h => (by cases h), fun _ => ⟨fun b mb => OField.mono
            (fun _ h => MLit.mono (fun _ h => lvl_le mono hjB h) h) (fba b mb).1, lba, sba⟩⟩
      obtain ⟨t, o, rfl, ht⟩ := hF
      obtain ⟨e, re, se⟩ := (lbF obT sub fT fN (fcost lines)).empty1 (m := n + 3) (by omega) ht
      obtain ⟨u, hu, ru, su⟩ := (ops [] c (by simp at hcM; omega)).opt_union (lvl_le mono hcl ht) hT (m := n + 3)
        (by omega)
      have optE : o = Bool.true ↔ Lacking den lines a := by
        rw [Lacking, ← sF, fieldSem_mk]; simp
      have someE : ∀ x, den t x ↔ ∃ L ∈ lines, LongM den L a (some x) := fun x => by
        rw [← sF, fieldSem_mk]; simp
      -- An empty old type means some map lacks the key.
      have eo : e = Bool.true → o = Bool.true := fun he => by
        obtain ⟨L, mL⟩ := List.exists_mem_of_ne_nil lines hne
        obtain ⟨w, hw⟩ := (hl L mL).2
        cases wa : w (.atom a) with
        | none => exact optE.mpr ⟨L, mL, w, hw, wa⟩
        | some x => exact absurd ((someE x).mpr ⟨L, mL, w, hw, wa⟩) (se.mp he x)
      have lkE : lk a = o := by
        cases h : lk a <;> cases o
        · rfl
        · exact absurd ((hlk a).mpr (optE.mp rfl)) (by simp [h])
        · exact absurd (optE.mpr ((hlk a).mp h)) (by simp)
        · rfl
      obtain ⟨B', f', T', Er', r₁, hT', sT', fT', eT', bF', bT'⟩ := ih (ba ++ Bs) (f || !o) (if e then T else u)
        (if req && o then .cons (.tuple #[.atom "badkey", .atom a]) Er else Er) (c + 1)
        (by cases e <;> simp [mono hT, hu]) (by omega) (by simp at hcM; omega)
      refine ⟨B', f', T', Er', ?_, by rw [hlen]; exact hT', fun x => ?_, ?_, fun Er₀ eE => ?_, fun hb => ?_,
        fun hb fB => ?_⟩
      · rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at r₁ ⊢
        have rb' : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
            (keepOp v keep) (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, .tuple #[t, boolAtom o]]) := rb
        simp only [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»]
        rw [rb']
        cases e
        · cases o <;> cases req <;> cases f <;>
            simp [re, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2», ru, boolAtom, Lynx.Except.andAlso,
              Lynx.Except.orElse, Erlang.erlang.«not/1», append_list] at r₁ ⊢ <;> exact r₁
        · obtain rfl := eo rfl
          cases req <;> cases f <;>
            simp [re, Lynx.Term.isMember, boolAtom, append_list] at r₁ ⊢ <;> exact r₁
      · rw [sT']
        simp only [List.mem_cons]
        have hx : den (if e then T else u) x ↔ den T x ∨ ∃ L ∈ lines, LongM den L a (some x) := by
          cases e
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [su, someE]; exact or_comm
          · simp only [↓reduceIte]
            exact ⟨Or.inl, fun h => h.elim id fun h' => absurd ((someE x).mpr h') (se.mp rfl x)⟩
        rw [hx]
        constructor
        · rintro ((h | h) | ⟨a', ma, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, Or.inl rfl, h⟩
          · exact Or.inr ⟨a', Or.inr ma, h⟩
        · rintro (h | ⟨a', rfl | ma, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨a', ma, h⟩
      · rw [fT']
        simp only [List.mem_cons, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
        constructor
        · rintro ((h | h) | ⟨a', ma, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, Or.inl rfl, fun hl => by rw [← optE] at hl; simp [hl] at h⟩
          · exact Or.inr ⟨a', Or.inr ma, h⟩
        · rintro (h | ⟨a', rfl | ma, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (by cases o <;> first | rfl | exact absurd (optE.mp rfl) h))
          · exact Or.inr ⟨a', ma, h⟩
      · subst eE
        have e₁ : (if req && o then Term.cons (.tuple #[.atom "badkey", .atom a]) (Term.list Er₀) else Term.list Er₀) =
            Term.list ((if req && o then [Term.tuple #[.atom "badkey", .atom a]] else []) ++ Er₀) := by
          cases req <;> cases o <;> rfl
        rw [eT' _ e₁]
        cases req <;> simp [List.filter_cons, lkE] <;> cases o <;> simp
      · rw [bF' hb, bF hb]; rfl
      · obtain ⟨fba, lba, sba⟩ := bT hb
        obtain ⟨fB', lB', sB'⟩ := bT' hb fun b mb => by
          rcases List.mem_append.mp mb with mb | mb
          · exact fba b mb
          · exact fB b mb
        refine ⟨fB', by simp at lB' ⊢; omega, fun w => ?_⟩
        rw [sB']
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (⟨b, mb | mb, hb'⟩ | ⟨a', ma, h⟩)
          · exact Or.inr ⟨a, Or.inl rfl, (sba w).mp ⟨b, mb, hb'⟩⟩
          · exact Or.inl ⟨b, mb, hb'⟩
          · exact Or.inr ⟨a', Or.inr ma, h⟩
        · rintro (⟨b, mb, hb'⟩ | ⟨a', rfl | ma, h⟩)
          · exact Or.inl ⟨b, Or.inr mb, hb'⟩
          · obtain ⟨b, mb, hb'⟩ := (sba w).mpr h; exact Or.inl ⟨b, Or.inl mb, hb'⟩
          · exact Or.inr ⟨a', ma, h⟩
  intro ks Bs f T Er c hT hcl hcM
  obtain ⟨B', f', T', Er', r₁, hT', sT', fT', eT', bF', bT'⟩ := loop ks Bs f T Er c hT hcl hcM
  refine ⟨B', f', T', Er', ?_, hT', sT', fT', eT', bF', bT'⟩
  cases keep
  all_goals
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse, modeT]
    rcases ks with _ | ⟨k, t⟩
    · simp [Term.list, Erlang.lists.«foldl_1/3»] at r₁ ⊢
      exact r₁
    · simp only [Term.list, List.map] at r₁ ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at r₁; simpa using r₁

end

/-- The level of the map fields `map_update_static_dnf/6` unites: the box, the widened kinds, their union and the maps
of the named keys. -/
noncomputable def updMapsLvlBW (lines : List Term) : Nat := boxGLvlBW lines + wlev lines + 1 + 2 * fcost lines

/-- The levels of `map_update_static_dnf/6` for a constant update, with `a` named keys, `d` kinds and `k` keys outside
a negated set. -/
noncomputable def updLvlBW (lines : List Term) (a d k : Nat) : Nat := updMapsLvlBW lines + 2 * a + 2 + d + k

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include ob mz obT mono sub fT fN ops inB cv subcB

omit ob mz inB cv subcB in
/-- The union of the maps of `map_update_static_dnf/6`, over the levels. -/
theorem union_Y2BW {j : Nat} {m : Nat} (hm : K + 2 ≤ m) (Bs : List Term)
    (fB : (∀ b ∈ Bs, MField (F j) b) ∧ j + Bs.length ≤ M) {S : MW V → Prop}
    (sB : ∀ w, (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ↔ S w) :
    ∃ r, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r ∧
      ((r = .atom "bdd_bot" ∧ ∀ w, ¬S w) ∨
        (r ≠ .atom "bdd_bot" ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ S w)) :=
  union_YBW obT mono sub fT fN ops (inB := fun h => h) fB.2 hm Bs (Nat.le_refl _) fB.1 sB

/-- `map_update_box/6` for a constant update, as the maps `BoxSem` gives, over the levels. -/
theorem box_partBW (lines : List Term) (hM : boxGLvlBW lines ≤ M) {n : Nat} (hn : K + 4 ≤ n) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) (fbd : MField B bdd)
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {nt : Term} (hnt : B nt)
    (snt : nt = .atom "term" ∨ ∃ Z, nt = .map Z) (nopt : Bool) {md : String} (hmd : Mode md)
    (S ks AK : List String) (hks : ∀ s ∈ ks, s ∉ S) (hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ S)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ S ∨ s ∈ ks) (Bx : List String) (hBx : ∀ d ∈ Bx, d ∈ domainKinds)
    (hAt : "atom" ∈ Bx ∨ (md = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x))
    (hlen : Bx.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Bx) :
    ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines) (Term.list (ks.map Term.atom))
        (Term.list (Bx.map Term.atom)) (cOp nt nopt md) (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
      MapsDL (F (boxGLvlBW lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) S nt nopt md Bx) := by
  obtain ⟨NK, R, res, run, akNK, lnNK, orNK, hR, X, rfl, mX⟩ := box_runGBW ob mz obT mono sub fT fN ops inB hn lines bdd
    hl fbd sbd hnt snt nopt hmd ks AK Bx hBx hM
  exact ⟨X, run, mX.1, mX.2.1, fun w => (mX.2.2 w).trans (box_sem_iffBW ob hl hne S ks AK NK Bx hBx hks hAK akNK lnNK
    orNK lnKS hAt hlen hR w)⟩

omit mz cv in
/-- `map_update_widen/3` for a constant update at kinds other than atoms, as the maps `WRes` gives, over the levels. -/
theorem widen_partBW (lines : List Term) (hM : wlev lines ≤ M) {n : Nat} (hn : K ≤ n) {nt : Term} (hnt : B nt)
    (nopt : Bool) (hne : nopt = Bool.true ∨ ∃ x, den nt x) {md : String} (hmd : Mode md) (Ws : List String)
    (hA : "atom" ∉ Ws) (hD : ∀ d ∈ Ws, d ∈ domainKinds) (neW : Ws ≠ []) (hl : ∀ L ∈ lines, MLine B L) :
    ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines) (Term.list (Ws.map Term.atom))
        (cOp nt nopt md) = .ok (.map R) ∧
      MapsDL (F (wlev lines)) Ty den R (WRes den (fun u => ∃ L ∈ lines, InMLine den L u) nt md Ws) := by
  obtain ⟨R, rW, mR⟩ := widen_run_genBW obT mono sub fT fN ops inB ob subcB hn hnt nopt hmd Ws hA hD lines hl hM
  exact ⟨R, rW, mR.1, mR.2.1, fun w => (mR.2.2 w).trans (wlg_semBW ob hl nopt hne hmd hA hD neW w)⟩

omit subcB in
/-- The named keys of `map_update_static_dnf/6` for `:keep` and `:reject` of a value, asking for the old values, over
the levels: the required atoms are built, and no optional ones. -/
theorem named_tailBW {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (keep : Bool) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (A : List String) (Bl : List Term) (fBl : ∀ b ∈ Bl, MField (F (updMapsLvlBW lines)) b) (fl : Bool) {T₁ : Term}
    {c : Nat} (hT₁ : F c T₁)
    (hlv : fcost lines ≤ c ∧ c + A.length ≤ M ∧ updMapsLvlBW lines + Bl.length + 2 * A.length ≤ M)
    (errs : List Term) (bd : Term) (hbd : bd = .atom "true" ∨ bd = .atom "false") :
    ∃ (T' Er' : Term) (f' : Bool) (B' : List Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₁, Term.list Bl, Term.list errs, boolAtom fl])
        (Term.list lines) (Term.list (A.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") (.atom "true")
        (.atom "true") = .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T', Term.list B', Er', boolAtom f'])
        (Term.list lines) .nil (keepOp v keep) (.atom "false") (.atom "true") (.atom "true") bd =
        .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧
      ((∀ b ∈ B', MField (F (updMapsLvlBW lines)) b) ∧ updMapsLvlBW lines + B'.length ≤ M) ∧
      ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bl, denMF Ty den b w = Bool.true) ∨
        ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v keep a w := by
  classical
  obtain ⟨hcl, hcM, hBM⟩ := hlv
  have hc : 2 * fcost lines ≤ M := by unfold updMapsLvlBW at hBM; omega
  let lk : String → Bool := fun a => decide (Lacking den lines a)
  have hlk : ∀ a, lk a = Bool.true ↔ Lacking den lines a := fun a => by simp [lk]
  obtain ⟨B', f', T', Er', e0, -, -, -, -, -, bT'⟩ := named_keepMBW ob mz obT mono sub fT fN ops inB cv (n := n + 2)
    (by omega) hv vne keep lines hl hne Bool.true Bool.true lk hlk hc (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega)
    A Bl fl T₁ (Term.list errs) c hT₁ hcl hcM
  obtain ⟨fB', lB', sB'⟩ := bT' rfl fBl
  refine ⟨T', Er', f', B', by simpa using e0, ?_, ⟨fB', by omega⟩, fun w => by rw [sB']; simp only [keepSem_iff]⟩
  rcases hbd with rfl | rfl <;> cases keep <;>
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse, modeT]

omit subcB in
/-- The named keys of `map_update_static_dnf/6` for `:keep` and `:reject` of a value at the atoms outside a negated
set, asking for the old values, over the levels: nothing is built. -/
theorem named_tail_negBW {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (hne : lines ≠ []) (ks : List String) (Bl : List Term) (fBl : ∀ b ∈ Bl, MField (F (updMapsLvlBW lines)) b)
    (fl : Bool) {T₁ : Term} {c : Nat} (hT₁ : F c T₁)
    (hlv : fcost lines ≤ c ∧ c + ks.length ≤ M ∧ updMapsLvlBW lines + Bl.length ≤ M) (errs : List Term) :
    ∃ (T₂ Er₂ T' Er' : Term) (f₂ f' : Bool) (B₂ : List Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₁, Term.list Bl, Term.list errs, boolAtom fl])
        (Term.list lines) (Term.list []) (keepOp v keep) (.atom "true") (.atom "true") (.atom "true")
        (.atom "true") = .ok (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂]) ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂])
        (Term.list lines) (Term.list (ks.map Term.atom)) (keepOp v keep) (.atom "false") (.atom "true") (.atom "true")
        (.atom "false") = .ok (.tuple #[T', Term.list B₂, Er', boolAtom f']) ∧
      ((∀ b ∈ B₂, MField (F (updMapsLvlBW lines)) b) ∧ updMapsLvlBW lines + B₂.length ≤ M) ∧
      ∀ w, (∃ b ∈ B₂, denMF Ty den b w = Bool.true) ↔ ∃ b ∈ Bl, denMF Ty den b w = Bool.true := by
  classical
  obtain ⟨hcl, hcM, hBM⟩ := hlv
  have hc : 2 * fcost lines ≤ M := by unfold updMapsLvlBW at hBM; omega
  let lk : String → Bool := fun a => decide (Lacking den lines a)
  have hlk : ∀ a, lk a = Bool.true ↔ Lacking den lines a := fun a => by simp [lk]
  obtain ⟨B₂, f₂, T₂, Er₂, e0, hT₂, -, -, -, -, bT₂⟩ := named_keepMBW ob mz obT mono sub fT fN ops inB cv (n := n + 2)
    (by omega) hv vne keep lines hl hne Bool.true Bool.true lk hlk hc (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega)
    [] Bl fl T₁ (Term.list errs) c hT₁ hcl (by simp; omega)
  obtain ⟨fB₂, lB₂, sB₂⟩ := bT₂ rfl fBl
  obtain ⟨B', f', T', Er', e1, -, -, -, -, bF', -⟩ := named_keepMBW ob mz obT mono sub fT fN ops inB cv (n := n + 2)
    (by omega) hv vne keep lines hl hne Bool.false Bool.false lk hlk hc (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega)
    ks B₂ f₂ T₂ Er₂ (c + ([] : List String).length) hT₂ (by simp; omega) (by simp; omega)
  obtain rfl := bF' rfl
  exact ⟨T₂, Er₂, T', Er', f₂, f', B', by simpa using e0, by simpa using e1, ⟨fB₂, by simp at lB₂; omega⟩,
    fun w => by rw [sB₂]; simp⟩

/-- `map_update_static_dnf/6` for `:keep` and `:reject` of a value at a finite set of atoms and some kinds, asking
for the old values. -/
theorem upd_dnf_nilBW {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (_sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (keep : Bool) (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) (A : List String)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (hna : "atom" ∉ Ds)
    (hM : updLvlBW lines A.length Ds.length 0 ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") =
        .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsY Ty den Y (UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Dm v keep) := by
  classical
  have m₂ : Erlang.erlang.«++/2» (Term.list (A.map Term.atom)) .nil = .ok (Term.list (A.map Term.atom)) := by
    simpa using append_list (A.map Term.atom) []
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have mm : Erlang.erlang.«--/2» .nil (Term.list (A.map Term.atom)) = .ok .nil := by
    simp [Erlang.erlang.«--/2», Term.properList?, e00, Term.list]
  obtain ⟨c, hc⟩ := any_named_okUG ob mz obT mono sub fT fN ops inB (n := n) (by omega) lines hl (by unfold updLvlBW updMapsLvlBW at hM; omega) (A ++ [])
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, .nil, Term.list (A.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp only [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», m₂, Lynx.Except.ok_bind]
    simpa using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁, vD₁, vf₁⟩ := upd_domains2BW obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) (len_le_fcost (fun L mL => (hl L mL).1)) (by unfold updLvlBW updMapsLvlBW at hM; omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, .nil, Term.list (A.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, .nil, Term.list (A.map Term.atom)]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  have a0 : Erlang.erlang.«++/2» (Term.list ([] : List Term)) .nil = .ok .nil := by
    simp [Erlang.erlang.«++/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  cases keep
  · simp [splitT, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1»,
      mv, modeT, r₁', r₂', rE', Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2»,
      Term.properList?, e00, a0]
    have hA1 : ∀ d ∈ val₁, ∃ s ∈ domainKinds, d = .atom s := fun d md => by
      obtain ⟨s, ms, rfl, -⟩ := (vD₁ d).mp md; exact ⟨s, hDs s ms, rfl⟩
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort val₁ hA1
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ (Bool.false = Bool.true ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by
      rw [mKs, vD₁]
      constructor
      · rintro ⟨s, ms, e, h⟩
        cases e
        exact ⟨ms, Or.inr ((kind_held_neBW ob hl (hDs d ms) (fun e => hna (e ▸ ms))).mpr h)⟩
      · rintro ⟨ms, (h | h)⟩
        · cases h
        · exact ⟨d, ms, rfl, (kind_held_neBW ob hl (hDs d ms) (fun e => hna (e ▸ ms))).mp h⟩
    by_cases v0 : val₁ = []
    · subst v0
      have Ks0 : Ks = [] := by
        cases Ks with
        | nil => rfl
        | cons k _ => exact absurd ((mKs k).mp List.mem_cons_self) (by simp)
      subst Ks0
      simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self]
      obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tailBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl hne A [] (by simp) f₁
        hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs (.atom "true") (Or.inl rfl)
      have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
          ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) ↔
          UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") [] v Bool.false w := by
        intro w; simp [UpdSemKR]
      obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
      simp only [Term.list] at rN1
      rcases hr with ⟨rfl, emp⟩ | ⟨bot, fr, sr⟩
      · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp⟩⟩
        cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inr ⟨r, rfl, fr, sr⟩⟩
        cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr] <;> split <;> simp_all
    · have f1 : f₁ = Bool.true := vf₁ v0
      subst f1
      have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
      obtain ⟨d0, md0⟩ := List.exists_mem_of_ne_nil val₁ v0
      obtain ⟨s0, -, rfl⟩ := hA1 d0 md0
      have KsNe : Ks ≠ [] := fun e => by have := (mKs s0).mpr md0; rw [e] at this; cases this
      have hA' : "atom" ∉ Ks := fun m => hna ((memKs _).mp m).1
      obtain ⟨R, rW, mR⟩ := widen_run_genBW obT mono sub fT fN ops inB ob subcB (n := n + 1) (by omega) hv Bool.false (mode_modeS Bool.false) Ks hA'
        subKs lines hl' (by unfold updLvlBW updMapsLvlBW at hM; omega)
      rw [← keepOp_cOp] at rW
      have sW := wlg_semBW ob hl' Bool.false (Or.inr vne) (mode_modeS Bool.false) hA' subKs KsNe
      have vne' : Term.list val₁ ≠ .nil := by
        cases val₁ with
        | nil => exact absurd rfl v0
        | cons _ _ => simp [Term.list]
      simp [vne', boolAtom, Lynx.Except.orElse, rKs, rW]
      have memKs' : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d := fun d => by
        simpa using memKs d
      rcases mapsD_casesL mR with ⟨rfl, emp⟩ | ⟨c, neR, lc, fc, sc⟩
      · simp only [↓reduceIte]
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tailBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl hne A [] (by simp)
          Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) ↔
            UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks v Bool.false w := by
          intro w
          simp only [UpdSemKR, List.not_mem_nil, false_and, exists_false, false_or, true_and, reduceCtorEq,
            or_false, ← sW]
          exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h'⟩ => absurd h' (emp w)⟩
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
      · simp only [neR, ↓reduceIte, getMapKeys_single, lc, Option.toList]
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tailBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl hne A [c]
          (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ [c], denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) ↔
            UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks v Bool.false w := by
          intro w
          simp only [UpdSemKR, List.mem_singleton, exists_eq_left, sc, sW, reduceCtorEq, false_and, exists_false,
            or_false, true_and, KsNe, ne_eq, not_false_eq_true]
          exact or_comm
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [Term.list] at rN1; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [Term.list] at rN1; simp [rN1, rN2, rr]
  · simp [splitT, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
      modeT, r₁', r₂', rE', Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2»,
      Term.properList?, e00, a0]
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort (Ds.map Term.atom) fun d md => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, hDs s ms, rfl⟩
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds := fun d => by rw [mKs]; simp
    have memKs' : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ (Bool.true = Bool.true ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by simpa using memKs d
    by_cases d0 : Ds = []
    · subst d0
      have Ks0 : Ks = [] := by
        cases Ks with
        | nil => rfl
        | cons k _ => exact absurd ((memKs k).mp List.mem_cons_self) (by simp)
      subst Ks0
      obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tailBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl hne A [] (by simp) f₁
        hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs (.atom "true") (Or.inl rfl)
      have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
          ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.true a w) ↔
          UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") [] v Bool.true w := by
        intro w; simp [UpdSemKR]
      obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
      simp only [Term.list] at rN1
      rcases hr with ⟨rfl, emp⟩ | ⟨bot, fr, sr⟩
      · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp, Or.inl ⟨rfl, emp⟩⟩
        cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
          simp [rN1, rN2, rr]
      · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp,
          Or.inr ⟨r, rfl, fr, sr⟩⟩
        cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
          simp [rN1, rN2, rr]
    · have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
      have KsNe : Ks ≠ [] := fun e => by
        obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil Ds d0
        have := (memKs d).mpr md; rw [e] at this; cases this
      have hA' : "atom" ∉ Ks := fun m => hna ((memKs _).mp m)
      obtain ⟨R, rW, mR⟩ := widen_run_genBW obT mono sub fT fN ops inB ob subcB (n := n + 1) (by omega) hv Bool.false (mode_modeS Bool.true) Ks hA'
        subKs lines hl' (by unfold updLvlBW updMapsLvlBW at hM; omega)
      rw [← keepOp_cOp] at rW
      have sW := wlg_semBW ob hl' Bool.false (Or.inr vne) (mode_modeS Bool.true) hA' subKs KsNe
      have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
        cases Ds with
        | nil => exact absurd rfl d0
        | cons _ _ => simp [Term.list]
      rcases mapsD_casesL mR with ⟨rfl, emp⟩ | ⟨c, neR, lc, fc, sc⟩
      · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tailBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl hne A [] (by simp)
          f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.true a w) ↔
            UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks v Bool.true w := by
          intro w
          simp only [UpdSemKR, List.not_mem_nil, false_and, exists_false, false_or, true_and, reduceCtorEq,
            or_false, ← sW]
          exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h'⟩ => absurd h' (emp w)⟩
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
      · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tailBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl hne A [c]
          (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ [c], denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.true a w) ↔
            UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks v Bool.true w := by
          intro w
          simp only [UpdSemKR, List.mem_singleton, exists_eq_left, sc, sW, reduceCtorEq, false_and, exists_false,
            or_false, true_and, KsNe, ne_eq, not_false_eq_true]
          exact or_comm
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
            getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
            getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]

/-- `map_update_static_dnf/6` for `:keep` and `:reject` of a value at the atoms outside a negated set and some kinds,
asking for the old values. -/
theorem upd_dnf_negBW {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (keep : Bool) (bdd : Term) (fbd : MField B bdd)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) (N : List (Term × Term))
    (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (hat : "atom" ∈ Ds)
    (hM : updLvlBW lines 0 Ds.length ks.length ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT [] (.map N) (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") =
        .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsY Ty den Y (UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Dm v keep) := by
  classical
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  have hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ setStrs N := fun s => by
    have := mR' (.atom s); simp at this; exact this
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  have mk0 : Erlang.erlang.«++/2» (Term.list (ks.map Term.atom)) .nil = .ok (Term.list (ks.map Term.atom)) := by
    simpa using append_list (ks.map Term.atom) []
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have a0 : Erlang.erlang.«++/2» (Term.list ([] : List Term)) .nil = .ok .nil := by
    simp [Erlang.erlang.«++/2»]
  obtain ⟨c, hc⟩ := any_named_okUG ob mz obT mono sub fT fN ops inB (n := n) (by omega) lines hl (by unfold updLvlBW updMapsLvlBW at hM; omega) ([] ++ ks)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (ks.map Term.atom), .nil]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp only [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3»]
    simpa [Erlang.erlang.«++/2»] using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁, vD₁, vf₁⟩ := upd_domains2BW obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) (len_le_fcost (fun L mL => (hl L mL).1)) (by unfold updLvlBW updMapsLvlBW at hM; omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (ks.map Term.atom), .nil]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (ks.map Term.atom), .nil]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  cases keep
  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», mv,
      modeT, r₁', r₂', rE', Erlang.erlang.«--/2», Term.properList?, mk0, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, append_list, rR']
    have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
    have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
      (lnKS L mL s h).imp setStrs_mem.mpr id
    have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
    obtain ⟨-, NK, -, -, -, -, -, lnNK, -⟩ := box_named (E := B) (n + 1) lines hl' AK
    have hA1 : ∀ d ∈ val₁, ∃ s ∈ domainKinds, d = .atom s := fun d md => by
      obtain ⟨s, ms, rfl, -⟩ := (vD₁ d).mp md; exact ⟨s, hDs s ms, rfl⟩
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort val₁ hA1
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d := fun d => by
      rw [mKs, vD₁]
      constructor
      · rintro ⟨s, ms, e, h⟩
        cases e
        exact ⟨ms, (kind_heldBW ob hl hne lnNK (hDs d ms)).mpr h⟩
      · rintro ⟨ms, h⟩
        exact ⟨d, ms, rfl, (kind_heldBW ob hl hne lnNK (hDs d ms)).mp h⟩
    have noAtom : "atom" ∉ Ks → ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x := fun na L mL x hx =>
      na ((memKs _).mpr ⟨hat, (kind_heldBW ob hl hne lnNK (hDs _ hat)).mpr ⟨L, mL, x, hx⟩⟩)
    have rmode : keepOp v Bool.false = cOp v Bool.false "reject" := keepOp_cOp v Bool.false
    by_cases v0 : val₁ = []
    · subst v0
      have Ks0 : Ks = [] := by
        cases Ks with
        | nil => rfl
        | cons k _ => exact absurd ((mKs k).mp List.mem_cons_self) (by simp)
      subst Ks0
      have part := partition_atom (n + 5) []
      simp only [List.map_nil, List.filter_nil] at part
      obtain ⟨X, rX, mX⟩ := box_partBW ob mz obT mono sub fT fN ops inB cv subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd hv sv Bool.false
        (mode_modeS Bool.false) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' [] (by simp)
        (Or.inr ⟨rfl, noAtom (by simp)⟩)
        ⟨fun h => by simp at h, fun h => by simpa using h "atom" (by simp [domainKinds])⟩
      replace rX : Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
          (Term.list (ks.map Term.atom)) .nil (keepOp v Bool.false) (Term.list (AK.map Term.atom)) = .ok (.map X) := by
        rw [rmode]; exact rX
      simp [Term.list, boolAtom, Lynx.Except.orElse,
        Erlang.erlang.«element/2», Erlang.erlang.«length/1», Lynx.Term.compare_integers, part, rX]
      have semB : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false (modeS Bool.false)
          [] w ↔ UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] v Bool.false w := by
        intro w
        have nf : ¬FullK ([] : List String) := fun h => by simpa using h "atom" (by simp [domainKinds])
        simp [UpdSemKR, nf]
      rcases mapsD_casesL mX with ⟨rfl, emp⟩ | ⟨c, neX, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl hne
          ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] v Bool.false) fun w => by
            rw [sB', ← semB]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl hne
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] v Bool.false) fun w => by
            rw [sB', ← semB]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        have mapE : Term.map X ≠ Term.map [] := fun e => neX (by injection e)
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neX, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neX, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
    · have f1 : f₁ = Bool.true := vf₁ v0
      subst f1
      have vne' : Term.list val₁ ≠ .nil := by
        cases val₁ with
        | nil => exact absurd rfl v0
        | cons _ _ => simp [Term.list]
      have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
        simpa using length_list (Ks.map Term.atom)
      have fullI : Ks.length = 12 ↔ FullK Ks := by
        rw [lenKs]
        exact ⟨fun h d md => (mKs d).mpr (h d md), fun h d md => (mKs d).mp (h d md)⟩
      have semAll : ∀ (Bx Ws : List String) (SB SW : MW V → Prop),
          (∀ w, SB w ↔ BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false (modeS Bool.false)
            Bx w) →
          (∀ w, SW w ↔ Ws ≠ [] ∧ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) v (modeS Bool.false) Ws w) →
          ((FullK Ks ∧ Bx = Ks ∧ Ws = []) ∨ (¬FullK Ks ∧ Bx = Ks.filter (· = "atom") ∧ Ws = Ks.filter (· ≠ "atom"))) →
          ∀ w, (SB w ∨ SW w) ↔ UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false w := by
        intro Bx Ws SB SW hB hW hc w
        rw [hB, hW]
        rcases hc with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩
        · simp [UpdSemKR, hf]
        · simp [UpdSemKR, hf]
      -- The descr: the box, and the widened kinds.
      have hBox : ∀ Bx : List String, (∀ d ∈ Bx, d ∈ Ks) → (FullK Ks → Bx = Ks) →
          (¬FullK Ks → Bx = Ks.filter (· = "atom")) →
          ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
            (Term.list (ks.map Term.atom)) (Term.list (Bx.map Term.atom)) (keepOp v Bool.false)
            (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
          MapsDL (F (boxGLvlBW lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false
            (modeS Bool.false) Bx) := by
        intro Bx subX hf hnf
        have hAt : "atom" ∈ Bx ∨ (modeS Bool.false = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x) := by
          by_cases ak : "atom" ∈ Ks
          · left
            by_cases full : FullK Ks
            · rw [hf full]; exact ak
            · rw [hnf full]; simp [ak]
          · exact Or.inr ⟨rfl, noAtom ak⟩
        have hlen : Bx.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Bx := by
          by_cases full : FullK Ks
          · rw [hf full, fullI]; exact Iff.rfl
          · rw [hnf full]
            constructor
            · intro h
              have : (Ks.filter (· = "atom")).length ≤ 1 := by
                have nd := ndKs.filter (fun x => decide (x = "atom"))
                have all : ∀ x ∈ Ks.filter (· = "atom"), x = "atom" := fun x m => by
                  simpa using (List.mem_filter.mp m).2
                generalize Ks.filter (· = "atom") = l at nd all
                match l, nd, all with
                | [], _, _ => simp
                | [_], _, _ => simp
                | x :: y :: t, nd, all =>
                  exfalso
                  have ex := all x List.mem_cons_self
                  have ey := all y (List.mem_cons_of_mem _ List.mem_cons_self)
                  exact (List.nodup_cons.mp nd).1 (by rw [ex, ← ey]; exact List.mem_cons_self)
              omega
            · intro h
              have := h "binary" (by simp [domainKinds])
              simp at this
        obtain ⟨X, rX, mX⟩ := box_partBW ob mz obT mono sub fT fN ops inB cv subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd hv sv Bool.false
          (mode_modeS Bool.false) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' Bx
          (fun d md => subKs d (subX d md)) hAt hlen
        refine ⟨X, ?_, mX⟩
        rw [rmode]; exact rX
      simp [vne', boolAtom, Lynx.Except.orElse, rKs, Erlang.erlang.«element/2», modeT, lenK,
        Lynx.Term.compare_integers]
      by_cases full : FullK Ks
      · have hL' : ((Ks.length : Int) = 12) := by have := fullI.mpr full; omega
        obtain ⟨Z, rZ, MZ⟩ := hBox Ks (fun d m => m) (fun _ => rfl) (fun h => absurd full h)
        have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false
            (modeS Bool.false) Ks w ↔ UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v
            Bool.false w := fun w => by
          have := semAll Ks [] _ (fun _ => False) (fun w => Iff.rfl) (fun w => by simp) (Or.inl ⟨full, rfl, rfl⟩) w
          simpa using this
        simp [hL', rZ, Term.list]
        rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
            hne ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false) fun w => by
              rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
            hne ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false) fun w => by
              rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]

      · have hL' : ¬((Ks.length : Int) = 12) := by intro h; exact full (fullI.mp (by omega))
        have part := partition_atom (n + 5) Ks
        obtain ⟨X, rX, mX⟩ := hBox (Ks.filter (· = "atom")) (fun d m => (List.mem_filter.mp m).1)
          (fun h => absurd h full) (fun _ => rfl)
        have hD' : ∀ d ∈ Ks.filter (· ≠ "atom"), d ∈ domainKinds := fun d m => subKs d (List.mem_filter.mp m).1
        have hA' : "atom" ∉ Ks.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
        simp [hL', part, rX]
        by_cases wn : Ks.filter (· ≠ "atom") = []
        · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by simpa using wn
          simp [wn', Term.list]
          have MZ := mX
          have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false
              (modeS Bool.false) (Ks.filter (· = "atom")) w ↔ UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) []
              (.map N) Ks v Bool.false w := fun w => by
            have := semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ (fun _ => False) (fun w => Iff.rfl)
              (fun w => ⟨False.elim, fun h => absurd wn h.1⟩) (Or.inr ⟨full, rfl, rfl⟩) w
            simpa using this
          rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
              hne ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false) fun w => by
                rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
            simp only [Term.list] at rN1
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
              hne ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false) fun w => by
                rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]


        · obtain ⟨R, rW, mR⟩ := widen_partBW ob obT mono sub fT fN ops inB subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 1) (by omega) hv Bool.false (Or.inr vne) (mode_modeS Bool.false)
            (Ks.filter (· ≠ "atom")) hA' hD' wn hl'
          rw [← keepOp_cOp] at rW
          obtain ⟨Z, rZ, MZ⟩ := mapsD_unionL obT mono sub fT fN ops (j := boxGLvlBW lines + wlev lines) (by unfold updLvlBW updMapsLvlBW at hM; omega) (m := n + 5) (by omega)
            (MapsDL.mono (fun h => lvl_le mono (by omega) h) mX) (MapsDL.mono (fun h => lvl_le mono (by omega) h) mR)
          have wsCmp : ¬(Term.list ((Ks.filter (· ≠ "atom")).map Term.atom) = .nil) := by
            cases h : Ks.filter (· ≠ "atom") with
            | nil => exact absurd h wn
            | cons d ds => simp [Term.list]
          simp at wsCmp rW
          simp [wsCmp, rW, rZ]
          have semZ : ∀ w, (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false
              (modeS Bool.false) (Ks.filter (· = "atom")) w ∨ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) v
              (modeS Bool.false) (Ks.filter (· ≠ "atom")) w) ↔ UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) []
              (.map N) Ks v Bool.false w := fun w =>
            semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ _ (fun w => Iff.rfl)
              (fun w => ⟨fun h => ⟨wn, h⟩, fun h => h.2⟩) (Or.inr ⟨full, rfl, rfl⟩) w
          rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
              hne ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false) fun w => by
                rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
            simp only [Term.list] at rN1
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
              hne ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false) fun w => by
                rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]


  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
      modeT, r₁', r₂', rE', Erlang.erlang.«--/2», Term.properList?, mk0, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, append_list, rR']
    have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
    have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
      (lnKS L mL s h).imp setStrs_mem.mpr id
    have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort (Ds.map Term.atom) fun d md => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, hDs s ms, rfl⟩
    have memK0 : ∀ d, d ∈ Ks ↔ d ∈ Ds := fun d => by rw [mKs]; simp
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ (Bool.true = Bool.true ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by simpa using memK0 d
    have aK : "atom" ∈ Ks := (memK0 _).mpr hat
    have full : ¬(Bool.true = Bool.false ∧ FullK Ks) := fun h => by cases h.1
    have semAll : ∀ (Bx Ws : List String) (SB SW : MW V → Prop),
        (∀ w, SB w ↔ BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false (modeS Bool.true)
          Bx w) →
        (∀ w, SW w ↔ Ws ≠ [] ∧ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) v (modeS Bool.true) Ws w) →
        Bx = Ks.filter (· = "atom") → Ws = Ks.filter (· ≠ "atom") →
        ∀ w, (SB w ∨ SW w) ↔ UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true w := by
      intro Bx Ws SB SW hB hW eB eW w
      subst eB eW
      rw [hB, hW]
      simp [UpdSemKR]
    have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
      cases Ds with
      | nil => simp at hat
      | cons _ _ => simp [Term.list]
    have part := partition_atom (n + 5) Ks
    have rmode : keepOp v Bool.true = cOp v Bool.false "keep" := keepOp_cOp v Bool.true
    obtain ⟨X, rX, mX⟩ : ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
        (Term.list (ks.map Term.atom)) (Term.list ((Ks.filter (· = "atom")).map Term.atom)) (keepOp v Bool.true)
        (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
        MapsDL (F (boxGLvlBW lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false
          (modeS Bool.true) (Ks.filter (· = "atom"))) := by
      have hlen : (Ks.filter (· = "atom")).length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Ks.filter (· = "atom") := by
        constructor
        · intro h
          have : (Ks.filter (· = "atom")).length ≤ 1 := by
            have nd := ndKs.filter (fun x => decide (x = "atom"))
            have all : ∀ x ∈ Ks.filter (· = "atom"), x = "atom" := fun x m => by
              simpa using (List.mem_filter.mp m).2
            generalize Ks.filter (· = "atom") = l at nd all
            match l, nd, all with
            | [], _, _ => simp
            | [_], _, _ => simp
            | x :: y :: t, nd, all =>
              exfalso
              have ex := all x List.mem_cons_self
              have ey := all y (List.mem_cons_of_mem _ List.mem_cons_self)
              exact (List.nodup_cons.mp nd).1 (by rw [ex, ← ey]; exact List.mem_cons_self)
          omega
        · intro h
          have := h "binary" (by simp [domainKinds])
          simp at this
      obtain ⟨X, rX, mX⟩ := box_partBW ob mz obT mono sub fT fN ops inB cv subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd hv sv Bool.false
        (mode_modeS Bool.true) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' (Ks.filter (· = "atom"))
        (fun d m => subKs d (List.mem_filter.mp m).1) (Or.inl (by simp [aK])) hlen
      refine ⟨X, ?_, mX⟩
      rw [rmode]; exact rX
    have hD' : ∀ d ∈ Ks.filter (· ≠ "atom"), d ∈ domainKinds := fun d m => subKs d (List.mem_filter.mp m).1
    have hA' : "atom" ∉ Ks.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
    have o1 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "true")) Bool.true = .ok (.atom "true") := by
      cases f₁ <;> rfl
    have o2 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "false")) Bool.true = .ok (boolAtom f₁) := by
      cases f₁ <;> rfl
    simp [dne', rKs, Erlang.erlang.«element/2», modeT, part, rX, o1, o2]
    by_cases wn : Ks.filter (· ≠ "atom") = []
    · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by simpa using wn
      simp [wn', Term.list]
      have MZ := mX
      have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false
          (modeS Bool.true) (Ks.filter (· = "atom")) w ↔ UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) []
          (.map N) Ks v Bool.true w := fun w => by
        have := semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ (fun _ => False) (fun w => Iff.rfl)
          (fun w => ⟨False.elim, fun h => absurd wn h.1⟩) rfl rfl w
        simpa using this
      rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl
          hne ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true) fun w => by
            rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl
          hne ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true) fun w => by
            rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]


    · obtain ⟨R, rW, mR⟩ := widen_partBW ob obT mono sub fT fN ops inB subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 1) (by omega) hv Bool.false (Or.inr vne) (mode_modeS Bool.true)
        (Ks.filter (· ≠ "atom")) hA' hD' wn hl'
      rw [← keepOp_cOp] at rW
      obtain ⟨Z, rZ, MZ⟩ := mapsD_unionL obT mono sub fT fN ops (j := boxGLvlBW lines + wlev lines) (by unfold updLvlBW updMapsLvlBW at hM; omega) (m := n + 5) (by omega)
            (MapsDL.mono (fun h => lvl_le mono (by omega) h) mX) (MapsDL.mono (fun h => lvl_le mono (by omega) h) mR)
      have wsCmp : ¬(Term.list ((Ks.filter (· ≠ "atom")).map Term.atom) = .nil) := by
        cases h : Ks.filter (· ≠ "atom") with
        | nil => exact absurd h wn
        | cons d ds => simp [Term.list]
      simp at wsCmp rW
      simp [wsCmp, rW, rZ]
      have semZ : ∀ w, (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) v Bool.false
          (modeS Bool.true) (Ks.filter (· = "atom")) w ∨ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) v
          (modeS Bool.true) (Ks.filter (· ≠ "atom")) w) ↔ UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) []
          (.map N) Ks v Bool.true w := fun w =>
        semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ _ (fun w => Iff.rfl)
          (fun w => ⟨fun h => ⟨wn, h⟩, fun h => h.2⟩) rfl rfl w
      rcases mapsD_casesL MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl
          hne ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true) fun w => by
            rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negBW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl
          hne ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := UpdSemKR den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true) fun w => by
            rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]

end

/-- A bound on the levels of `map_update_static_dnf/6` for a constant update, on lines of cost at most `C`. -/
noncomputable def updBoundBW (C a d k : Nat) : Nat :=
  (2 * C + 2) + mapClimb 1 1 + mapClimb (2 + 1) 1 + 2 + (C + supClimb (2 * C + 1) + 3) + 1 + 2 * C + 2 * a + 2 + d + k

theorem updLvlBW_le {E : Term → Prop} {lines : List Term} (hl : ∀ L ∈ lines, MLine E L) {C : Nat}
    (hc : fcost lines ≤ C) (a d k : Nat) : updLvlBW lines a d k ≤ updBoundBW C a d k := by
  have hlen := len_le_fcost hl
  have sc := le_supClimb (x := fcost lines + lines.length + 1) (N := 2 * C + 1) (by omega)
  unfold updLvlBW updMapsLvlBW boxGLvlBW boxLvl wlev updBoundBW
  omega

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include ob mz obT mono sub fT fN ops inB cv subcB

/-- `map_update_static_dnf/6` for `:keep` and `:reject` of a value at a split of keys, over the levels. -/
theorem upd_dnf_krBW {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (keep : Bool) (bdd : Term) (fbd : MField B bdd)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
        .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (hM : ∀ k : Nat, (neg = .atom "nil" → k = 0) → (∀ N, neg = .map N → ∀ R : List Term,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd = .ok (Term.list R) →
        k = R.length) → updLvlBW lines rk.length Ds.length k ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") =
        .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsY Ty den Y (UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) rk neg Dm v keep) := by
  have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  rcases ok.hneg with rfl | ⟨N, rfl⟩
  · have hna : "atom" ∉ Ds := fun m => by
      obtain ⟨N, e⟩ := ok.hatom.mp (List.mem_map_of_mem m); cases e
    exact upd_dnf_nilBW ob mz obT mono sub fT fN ops inB cv subcB hn hv sv vne keep bdd lines hl hne rk Ds hDs hna
      (hM 0 (fun _ => rfl) (fun N e => by cases e))
  · obtain rfl := nr N rfl
    obtain ⟨hNa, ks, hR, hks, lnKS⟩ := hneg N rfl
    have hat : "atom" ∈ Ds := by
      have := ok.hatom.mpr ⟨N, rfl⟩
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    exact upd_dnf_negBW ob mz obT mono sub fT fN ops inB cv subcB hn hv sv vne keep bdd fbd lines hl hne sbd N hNa ks
      hR hks lnKS Ds hDs hat (by
        have := hM ks.length (fun e => by cases e) (fun N' e R hR' => by
          cases e
          have := list_inj (Except.ok.inj (hR'.symm.trans hR))
          rw [this]; simp)
        simpa using this)

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
  (ob : OptBase B V den K) (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
  (jsem : ElemDisjSem B K V den (fun S => S = []))
include ob esem jops jsem

/-- `map_update_static/5` for any constant update at a split of keys, given what `map_update_static_dnf/6` gives on
the lines of the map field: `:badmap` when the field is empty, otherwise that, over the maps of the field. -/
theorem upd_staticGBW {s neg op f₁ f₂ : Term} {Q : (MW V → Prop) → Term → Prop}
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) {n : Nat} (hn : K + 4 ≤ n)
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hP : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → lines ≠ [] →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 →
      (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      (∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) →
      ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines) s op f₁ f₂ =
          .ok (.tuple #[T, Y, er, f]) ∧ Q (fun u => ∃ L ∈ lines, InMLine den L u) Y) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X) s op f₁ f₂ = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ w, denMF B den b w = Bool.true) ∧
          Q (fun u => denMF B den b u = Bool.true) Y) := by
  -- For negated sets, the keys outside the set, and the literals of the field naming only those or the set's.
  have negInfo : ∀ N, neg = .map N → ∃ ks : List String,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
        .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ wb : Bdd (MLit B) b, Bdd (fun t => MLit B t ∧ LitIn (fun s => mapLookup N (.atom s) ≠ none ∨ s ∈ ks) t) b := by
    intro N _
    obtain ⟨R, rR0, hR, -⟩ := neg_keysU ob N fb
    have rR := rR0 (n + 5)
    obtain ⟨ks, rfl⟩ : ∃ ks : List String, R = ks.map Term.atom := by
      clear rR rR0
      induction R with
      | nil => exact ⟨[], rfl⟩
      | cons r rs ih =>
        obtain ⟨s, rfl, -⟩ := hR r List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun x mx => hR x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, rfl⟩
    refine ⟨ks, rR, fun s ms => ?_, fun wb => ?_⟩
    · obtain ⟨s', e, h⟩ := hR _ (List.mem_map_of_mem ms); cases e; exact h
    · obtain ⟨R', rR', -, lits, -⟩ := neg_keys_litsO ob N (n + 5) wb
      have e : R' = ks.map Term.atom := list_inj (Except.ok.inj (rR'.symm.trans rR))
      subst e
      exact lits.mono fun t ⟨lt, it⟩ => ⟨lt, fun k tag l et s ms => (it k tag l et s ms).imp id (by simp)⟩
  -- The semantics over the field.
  have conv : ∀ {lines : List Term}, (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      (fun u => ∃ L ∈ lines, InMLine den L u) = (fun u => denMF B den b u = Bool.true) := fun h =>
    funext fun u => propext (h u).symm
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, run⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have run : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := run (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := run.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inB : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
          Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N)
            (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (Term.list (ks.map Term.atom)) ∧
          (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧ ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], ∀ s,
            LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
        intro N eN
        obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
        have names : ∀ s ∈ keyStrs l, mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
          rcases fb with ⟨k', e'⟩ | wb
          · intro s ms
            obtain ⟨-, -, e₃⟩ := tuple3_inj e'
            have : l = [] := fieldsTerm_inj (l' := []) e₃
            subst this; simp [keyStrs] at ms
          · exact (Bdd.leaf_iff.mp (litsQ wb)).2 k tag l rfl
        refine ⟨hNa N eN, ks, hR, hks, fun L mL s ⟨tag', l', negs', e', h⟩ => ?_⟩
        rw [List.mem_singleton] at mL; subst mL
        obtain ⟨-, e₂, e₃⟩ := tuple3_inj e'
        rw [← fieldsTerm_inj e₂] at h
        rcases h with h | ⟨N', mN', -⟩
        · exact names s h
        · rw [← list_inj e₃] at mN'; simp at mN'
      obtain ⟨T, Y, er, f, rY, hQ⟩ := hP _ hl (by simp)
        (by rw [fcost_cons, lineCost_eq]; simp only [fcost, List.map_nil, List.sum_nil, List.length_nil, Nat.pow_zero]; omega)
        inB hneg
      rw [conv inB] at hQ
      refine ⟨_, ?_, Or.inr ⟨T, Y, er, f, rfl, ⟨w₀, (sem w₀).mpr h₀⟩, hQ⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      simpa [Term.list] using rY
    · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N', mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := n + 6) (by omega) rfl g sl
            (negs := []) (by simp) run w ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
      (m := n + 6) (by omega) wb
    have inB : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
      intro N eN
      obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
      obtain ⟨lines', rl', nl'⟩ := dnf_neg_names (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
        (m := n + 6) (by omega) _ (litsQ wb)
      have e : lines' = lines := list_inj (Except.ok.inj (rl'.symm.trans rl))
      subst e
      exact ⟨hNa N eN, ks, hR, hks, nl'⟩
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      · cases h : denMF B den b w
        · rfl
        · simpa using (inB w).mp h
    | cons L rest =>
      obtain ⟨T, Y, er, f, rY, hQ⟩ := hP (L :: rest) hl (by simp)
        (by have := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6) (by omega) wb rl).1; omega)
        inB hneg
      rw [conv inB] at hQ
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, ?_, Or.inr ⟨T, Y, er, f, rfl, ⟨w₀, (inB w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hQ⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY

end

end Elixir.STTDescrProofsTest.Nest
