module

public import Erlang.program
public import RecGroupUpdSemBW
public import RecGroupUpdOldK

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static_dnf/6` for `:keep` and `:reject` of a static value at a split of static keys, on lines over the
element types of a recursive group, over the leveled classes (the phase-1 `upd_domains2`, `named_keep` with its maps,
`named_tail`, `named_tail_neg`, `union_Y`, `box_part`, `widen_part`, `upd_dnf_nil`, `upd_dnf_neg`, `upd_dnf_negreq` and
`upd_dnf_kr`): the maps are those `UpdSemKR` gives, with the map field of the result at the top level (`MapsYL`). -/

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
/-- The union of the maps of `map_update_static_dnf/6`, over the levels, at the top level. -/
theorem union_Y2BW {j : Nat} {m : Nat} (hm : K + 2 ≤ m) (Bs : List Term)
    (fB : (∀ b ∈ Bs, MField (F j) b) ∧ j + Bs.length ≤ M) {S : MW V → Prop}
    (sB : ∀ w, (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ↔ S w) :
    ∃ r, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r ∧
      ((r = .atom "bdd_bot" ∧ ∀ w, ¬S w) ∨
        (r ≠ .atom "bdd_bot" ∧ MField (F M) r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ S w)) := by
  obtain ⟨r, rr, fr, -, sr⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    (mergeOk_true obT) Bs.length j Bs (Nat.le_refl _) fB.2
    (fun b mb => ⟨fB.1 b mb, OField.mono (fun _ _ => trivial) (fB.1 b mb)⟩)
  refine ⟨r, rr m hm, ?_⟩
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    exact Or.inl ⟨rfl, fun w h => by have := (sr w).mpr ((sB w).mpr h); simp [denMF_bot] at this⟩
  · exact Or.inr ⟨bot, mfield_lvl mono fB.2 fr, fun w => (sr w).trans (sB w)⟩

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
/-- The named keys of `map_update_static_dnf/6` for `:keep` and `:reject` of a value at required atoms inside a
negated set, over the levels: the required atoms updated, and the keys outside the set read. -/
theorem named_tail_negABW {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (keep : Bool) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (hne : lines ≠ []) (A ks : List String) (Bl : List Term) (fBl : ∀ b ∈ Bl, MField (F (updMapsLvlBW lines)) b)
    (fl : Bool) {T₁ : Term} {c : Nat} (hT₁ : F c T₁)
    (hlv : fcost lines ≤ c ∧ c + A.length + ks.length ≤ M ∧ updMapsLvlBW lines + Bl.length + 2 * A.length ≤ M)
    (errs : List Term) :
    ∃ (T₂ Er₂ T' Er' : Term) (f₂ f' : Bool) (B₂ : List Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₁, Term.list Bl, Term.list errs, boolAtom fl])
        (Term.list lines) (Term.list (A.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") (.atom "true")
        (.atom "true") = .ok (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂]) ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂])
        (Term.list lines) (Term.list (ks.map Term.atom)) (keepOp v keep) (.atom "false") (.atom "true") (.atom "true")
        (.atom "false") = .ok (.tuple #[T', Term.list B₂, Er', boolAtom f']) ∧
      ((∀ b ∈ B₂, MField (F (updMapsLvlBW lines)) b) ∧ updMapsLvlBW lines + B₂.length ≤ M) ∧
      ∀ w, (∃ b ∈ B₂, denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bl, denMF Ty den b w = Bool.true) ∨
        ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v keep a w := by
  classical
  obtain ⟨hcl, hcM, hBM⟩ := hlv
  have hc : 2 * fcost lines ≤ M := by unfold updMapsLvlBW at hBM; omega
  let lk : String → Bool := fun a => decide (Lacking den lines a)
  have hlk : ∀ a, lk a = Bool.true ↔ Lacking den lines a := fun a => by simp [lk]
  obtain ⟨B₂, f₂, T₂, Er₂, e0, hT₂, -, -, -, -, bT₂⟩ := named_keepMBW ob mz obT mono sub fT fN ops inB cv (n := n + 2)
    (by omega) hv vne keep lines hl hne Bool.true Bool.true lk hlk hc (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega)
    A Bl fl T₁ (Term.list errs) c hT₁ hcl (by omega)
  obtain ⟨fB₂, lB₂, sB₂⟩ := bT₂ rfl fBl
  obtain ⟨B', f', T', Er', e1, -, -, -, -, bF', -⟩ := named_keepMBW ob mz obT mono sub fT fN ops inB cv (n := n + 2)
    (by omega) hv vne keep lines hl hne Bool.false Bool.false lk hlk hc (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega)
    ks B₂ f₂ T₂ Er₂ (c + A.length) hT₂ (by omega) (by omega)
  obtain rfl := bF' rfl
  exact ⟨T₂, Er₂, T', Er', f₂, f', B', by simpa using e0, by simpa using e1, ⟨fB₂, by omega⟩,
    fun w => by rw [sB₂]; simp only [keepSem_iff]⟩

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
  obtain ⟨T₂, Er₂, T', Er', f₂, f', B₂, e0, e1, fB, sB⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv
    vne keep lines hl hne [] ks Bl fBl fl hT₁ (by simpa using hlv) errs
  exact ⟨T₂, Er₂, T', Er', f₂, f', B₂, e0, e1, fB, fun w => by rw [sB]; simp⟩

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
        MapsYL (F M) Ty den Y (UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Dm v keep) := by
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
        MapsYL (F M) Ty den Y (UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Dm v keep) := by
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

/-- `map_update_static_dnf/6` for `:keep` and `:reject` of a value at required atoms inside a negated set and some
kinds, asking for the old values. -/
theorem upd_dnf_negreqBW {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (keep : Bool) (bdd : Term) (fbd : MField B bdd)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) (N : List (Term × Term))
    (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (A : List String) (hA : ∀ s ∈ A, mapLookup N (.atom s) ≠ none)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (hat : "atom" ∈ Ds)
    (hM : updLvlBW lines A.length Ds.length ks.length ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.map N) (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") =
        .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsYL (F M) Ty den Y (fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Dm v keep w ∨
          ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v keep a w) := by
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
  have minusKA := minus_disj ks A fun s ms ma => hA s ma (hks s ms)
  have minusK0 : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) .nil = .ok (Term.list (ks.map Term.atom)) := by
    simpa using minus_disj ks [] (by simp)
  obtain ⟨c, hc⟩ := any_named_okUG ob mz obT mono sub fT fN ops inB (n := n) (by omega) lines hl (by unfold updLvlBW updMapsLvlBW at hM; omega) (A ++ ks)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (ks.map Term.atom), Term.list (A.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp only [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3»]
    simpa [append_list] using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁, vD₁, vf₁⟩ := upd_domains2BW obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) (len_le_fcost (fun L mL => (hl L mL).1)) (by unfold updLvlBW updMapsLvlBW at hM; omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (ks.map Term.atom), Term.list (A.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (ks.map Term.atom), Term.list (A.map Term.atom)]) =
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
      modeT, r₁', r₂', rE', minusKA, minusK0, mk0, Erlang.sets.«to_list/1»,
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
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl hne
          A ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] v Bool.false w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) fun w => by
            rw [sB']; refine or_congr_left ?_; rw [← semB]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl hne
          A ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] v Bool.false w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) fun w => by
            rw [sB']; refine or_congr_left ?_; rw [← semB]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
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
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
            hne A ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) fun w => by
              rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
            hne A ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) fun w => by
              rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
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
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
              hne A ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) fun w => by
                rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
            simp only [Term.list] at rN1
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
              hne A ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) fun w => by
                rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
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
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
              hne A ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) fun w => by
                rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
            simp only [Term.list] at rN1
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.false lines hl
              hne A ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.false w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.false a w) fun w => by
                rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]


  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
      modeT, r₁', r₂', rE', minusKA, minusK0, mk0, Erlang.sets.«to_list/1»,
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
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl
          hne A ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.true a w) fun w => by
            rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl
          hne A ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.true a w) fun w => by
            rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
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
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl
          hne A ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.true a w) fun w => by
            rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_negABW ob mz obT mono sub fT fN ops inB cv hn hv vne Bool.true lines hl
          hne A ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) errs
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub fT fN ops (m := n + 6) (by omega) B' fB' (S := fun w => UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks v Bool.true w ∨ ∃ a ∈ A, KeepSemM den (fun u => ∃ L ∈ lines, InMLine den L u) v Bool.true a w) fun w => by
            rw [sB']; refine or_congr_left ?_; rw [← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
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
        MapsYL (F M) Ty den Y (UpdSemKR den (fun u => ∃ L ∈ lines, InMLine den L u) rk neg Dm v keep) := by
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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` for `:keep` and `:reject` of a static value at any static key type of a static map type of a
recursive group (`g_update_krBW`, the port of `kr_update`): its maps are those `UpdSemKR` gives; with the maps of
`map_put/3` for `:force`, they are monotone (`upd_mono`, `put_mono`), giving the laws `map_update_within` and
`map_update_subtype` for every group. -/

/-- The levels of the keep and reject updates of a map type at a fixed split are bounded. -/
theorem kr_boundBW (X : List (Term × Term)) (rk Ds : List String) (neg : Term) :
    ∃ M, ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b R h => by cases h⟩
  | some b =>
    by_cases ex : ∃ R, ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
        .ok (Term.list R)
    · obtain ⟨R₀, hR₀⟩ := ex
      refine ⟨updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R₀.length,
        fun b' R h hR => ?_⟩
      obtain rfl := Option.some.inj h
      obtain rfl := list_inj (Except.ok.inj ((hR 0).symm.trans (hR₀ 0)))
      exact Nat.le_refl _
    · exact ⟨0, fun b' R h hR => absurd ⟨R, by obtain rfl := Option.some.inj h; exact hR⟩ ex⟩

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

/-- `map_update/5` for `:keep` and `:reject` of a non-empty static value at a static key type, on a static map type
of a group: `:badmap`, an error, or the maps `UpdSemKR` gives over the maps of the map field. -/
theorem g_update_krBW {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rk Ds : List String} {neg : Term}
    (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) {r : Term}
    (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") = .ok r) :
    r = .atom "badmap" ∨ (∃ er, r = .tuple #[.atom "error", er]) ∨
      ∃ T Y er b, r = .tuple #[T, Y, er] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
        MField (TDA Nd L N n) b ∧ ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨
          KindHeld (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) d)) ∧
        MapsY Ty (TDen Nd Ty) Y (UpdSemKR (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rk neg Dm v
          keep) := by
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
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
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
        obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb ok
        obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem (Q := fun Mx Y => ∃ Dm : List String,
            (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨ KindHeld Mx d)) ∧
            MapsYL (F M) Ty (TDen Nd Ty) Y (UpdSemKR (TDen Nd Ty) Mx rk neg Dm v keep))
            (s := splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (op := keepOp v keep) (f₁ := .atom "true") (f₂ := .atom "true") hNa (n := k + 4)
            (by omega) hb fb (fun lines hl hne hc inB' hneg => upd_dnf_krBW ob' mz obT' mono sub fT fN opsA inB cv subcB
              (n := k + 4) (by omega) hv sv' vne keep b fb lines hl hne (fun w => by rw [← cv fb w]; exact inB' w) ok nr
              hneg (fun kk h0 hR => by
                refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMo b R₀ hb rR₀))
                have : kk = R₀.length := by
                  rcases ok.hneg with e | ⟨N', e⟩
                  · subst e; rw [h0 rfl]
                    have := rR₀ 0
                    simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
                    cases R₀ with
                    | nil => rfl
                    | cons _ _ => simp [Term.list] at this
                  · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
                subst this
                unfold updBoundBW; omega))
        rw [hs] at rs'
        obtain rfl := Except.ok.inj rs'
        have cvF : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
            (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
        rw [cvF] at hres
        rcases hres with ⟨rfl, -⟩ | ⟨T, Y, er, f, rfl, ⟨w₀, hw₀⟩, hQ⟩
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
            exact ⟨T, Y, er, b, run.symm, only.mpr ⟨restE, w₀, by rw [cv fb]; exact hw₀⟩, rfl, fb,
              hQ.imp fun _ h => ⟨h.1, h.2.toMapsY sub⟩⟩
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm


/-- The maps of two successful `map_update/5` of static values at static key types on static map types of a group,
for `:force`, `:keep` or `:reject`: fewer maps, smaller keys and a smaller non-empty value give fewer maps. -/
theorem g_upd_inclBW {XL XR : List (Term × Term)} (hXL : TDA Nd L N (n + 1) (.map XL))
    (sDL : mapLookup XL (.atom "dynamic") = none) (hXR : TDA Nd L N (n + 1) (.map XR))
    (sDR : mapLookup XR (.atom "dynamic") = none) {k₁ k₂ v₁ v₂ : Term} {rk₁ Ds₁ rk₂ Ds₂ : List String}
    {neg₁ neg₂ : Term} (hv₁ : TDA Nd L N n v₁) (hv₂ : TDA Nd L N n v₂)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (sv₂ : v₂ = .atom "term" ∨ ∃ Z, v₂ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (ok₁ : SplitOk (rk₁.map Term.atom) neg₁ (Ds₁.map Term.atom)) (nr₁ : ∀ N', neg₁ = .map N' → rk₁ = [])
    (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb₁ : ∀ b, mapLookup XL (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₁.length ≤ M)
    (hMo₁ : ∀ b R, mapLookup XL (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₁ b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds₁.length + rk₁.length + R.length ≤ M)
    (hMk₁ : ∀ b R, mapLookup XL (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₁ b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₁.length Ds₁.length R.length ≤ M)
    (hMb₂ : ∀ b, mapLookup XR (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length ≤ M)
    (hMo₂ : ∀ b R, mapLookup XR (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds₂.length + rk₂.length + R.length ≤ M)
    (hMk₂ : ∀ b R, mapLookup XR (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length Ds₂.length R.length ≤ M)
    (maps : TSub Nd Tp (.map XL) (.map XR))
    (keys : ∀ κ, SplitKey (rk₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    (vals : ∀ x, TDen Nd Ty v₁ x → TDen Nd Ty v₂ x) (vne : ∃ x, TDen Nd Ty v₁ x) {mode : Term}
    (hmode : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject")
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk₁ : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k₁ =
      .ok (splitT (rk₁.map Term.atom) neg₁ (Ds₁.map Term.atom)))
    (hk₂ : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k₂ =
      .ok (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))) {T₁ Y₁ e₁ T₂ Y₂ e₂ : Term}
    (run₁ : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map XL) k₁ v₁ mode (.atom "true") =
      .ok (.tuple #[T₁, Y₁, e₁]))
    (run₂ : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map XR) k₂ v₂ mode (.atom "true") =
      .ok (.tuple #[T₂, Y₂, e₂])) :
    Tp Y₁ ∧ Tp Y₂ ∧ TSub Nd Tp Y₁ Y₂ := by
  have vne₂ : ∃ x, TDen Nd Ty v₂ x := let ⟨x, hx⟩ := vne; ⟨x, vals x hx⟩
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have fty : ∀ {b}, MField (TDA Nd L N n) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N n)) (fun _ h => MLit.mono (E := TDA Nd L N n) (E' := Ty) (fun _ h => subB h) h) fb
  -- The maps of each update, over the maps of its map field.
  rcases hmode with rfl | rfl | rfl
  · have side : ∀ {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
        (sD : mapLookup X (.atom "dynamic") = none) {k v : Term} {rk Ds : List String} {neg : Term}
        (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
        (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
        (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
        (hMb : ∀ b, mapLookup X (.atom "map") = some b →
          dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length ≤ M)
        (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
          (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
          sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
        (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k =
          .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) {T Y e : Term}
        (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) k v (.atom "force") (.atom "true") =
          .ok (.tuple #[T, Y, e])),
        ∃ b, mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N n) b ∧ DPut Ty (TDen Nd Ty)
          (PutSem (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) (rk.map Term.atom) neg
            (Ds.map Term.atom) v) Y := by
      intro X hX sD k v rk Ds neg hv sv ok nr na hMb hMo hk T Y e run
      obtain ⟨r₁, r₂, -, upd₂, ⟨-, rfl, -⟩ | ⟨-, ⟨er, rfl⟩, -⟩ | ⟨Y', T', er, b, -, rfl, -, hb, fb, -, -, -, pY⟩⟩ :=
        g_update_put_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hX sD hv sv ok nr na hMb hMo hm hk
      · rw [run] at upd₂; cases upd₂
      · rw [run] at upd₂; simp at upd₂
      · rw [run] at upd₂
        obtain ⟨-, rfl, -⟩ := tuple3_inj (Except.ok.inj upd₂)
        exact ⟨b, hb, fb, pY⟩
    obtain ⟨bL, hbL, fbL, pL⟩ := side hXL sDL hv₁ sv₁ ok₁ nr₁ na₁ hMb₁ hMo₁ hk₁ run₁
    obtain ⟨bR, hbR, fbR, pR⟩ := side hXR sDR hv₂ sv₂ ok₂ nr₂ na₂ hMb₂ hMo₂ hk₂ run₂
    refine ⟨dput_tp sp up mapC pL, dput_tp sp up mapC pR, fun w hw => ?_⟩
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pL w hw
    exact dput_mem sp' pR hn hw' (put_mono (fun u hu => mfield_sub_of sp sp' up tr hbL hbR (fty fbL) (fty fbR) maps u hu)
      vals ok₁ ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) keys hp)
  all_goals
    first
    | rw [show Term.atom "keep" = modeT Bool.true from rfl] at run₁ run₂
    | rw [show Term.atom "reject" = modeT Bool.false from rfl] at run₁ run₂
    rcases g_update_krBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hXL sDL hv₁ vne sv₁ _ ok₁ nr₁ na₁ hMk₁ hm
        hk₁ run₁ with e | ⟨er, e⟩ | ⟨T, YL, er, bL, e, -, hbL, fbL, Dm₁, mDm₁, pL⟩
    · cases e
    · simp at e
    obtain ⟨-, rfl, -⟩ := tuple3_inj e
    rcases g_update_krBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hXR sDR hv₂ vne₂ sv₂ _ ok₂ nr₂ na₂ hMk₂ hm
        hk₂ run₂ with e | ⟨er, e⟩ | ⟨T, YR, er, bR, e, -, hbR, fbR, Dm₂, mDm₂, pR⟩
    · cases e
    · simp at e
    obtain ⟨-, rfl, -⟩ := tuple3_inj e
    have pL' : DPut Ty (TDen Nd Ty) _ Y₁ := pL
    have pR' : DPut Ty (TDen Nd Ty) _ Y₂ := pR
    refine ⟨dput_tp sp up mapC pL', dput_tp sp up mapC pR', fun w hw => ?_⟩
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pL' w hw
    exact dput_mem sp' pR' hn hw' (upd_mono (fun u hu => mfield_sub_of sp sp' up tr hbL hbR (fty fbL) (fty fbR) maps u hu)
      vals vne ok₁ ok₂ nr₂ keys mDm₁ mDm₂ hp)

end

/-- Two successful `map_update/5` of static values at static key types, for `:force`, `:keep` or `:reject`, on static
types with arrows of a group: a smaller map type, smaller keys and a smaller non-empty value give a subtype. -/
theorem g_update_subtypeBW {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right sk lk small large : Term} (cl : Canonical left) (cr : Canonical right)
    (csk : Canonical sk) (clk : Canonical lk) (cs : Canonical small) (cg : Canonical large)
    (hl : «arrows_static?/2» left (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hsk : «arrows_static?/2» sk (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hlk : «arrows_static?/2» lk (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hs : «arrows_static?/2» small (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hg : «arrows_static?/2» large (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ mode, (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) sk lk = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) small large = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) small = .ok (.atom "false") → ∀ T₁ Y₁ e₁ T₂ Y₂ e₂,
      Elixir.Module.Types.Descr.«map_update/5» (D m) left sk small mode (.atom "true") = .ok (.tuple #[T₁, Y₁, e₁]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) right lk large mode (.atom "true") = .ok (.tuple #[T₂, Y₂, e₂]) →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) Y₁ Y₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [left, right, sk, lk, small, large]
  obtain ⟨tL, stL⟩ := arrows_static_tda cn mt (n + 1) hl cl (hx _ (by simp))
  obtain ⟨tR, stR⟩ := arrows_static_tda cn mt (n + 1) hr cr (hx _ (by simp))
  obtain ⟨tSK, stSK⟩ := arrows_static_tda cn mt n hsk csk (hx _ (by simp))
  obtain ⟨tLK, stLK⟩ := arrows_static_tda cn mt n hlk clk (hx _ (by simp))
  obtain ⟨tS, svS⟩ := arrows_static_tda cn mt n hs cs (hx _ (by simp))
  obtain ⟨tG, svG⟩ := arrows_static_tda cn mt n hg cg (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs₁, neg₁, ds₁, rk₁, ok₁, nr₁, na₁, sk₁⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tSK) stSK
    (fun Y e => by subst e; exact static_atom_set hsk)
  obtain ⟨rs₂, neg₂, ds₂, rk₂, ok₂, nr₂, na₂, sk₂⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tLK) stLK
    (fun Y e => by subst e; exact static_atom_set hlk)
  obtain ⟨A₁, rfl⟩ := atoms_of ok₁.hrs
  obtain ⟨Ds₁, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok₁.hds d md; ⟨s, e⟩
  obtain ⟨A₂, rfl⟩ := atoms_of ok₂.hrs
  obtain ⟨Ds₂, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok₂.hds d md; ⟨s, e⟩
  have nr₁' : ∀ N', neg₁ = .map N' → A₁ = [] := fun N' e => by have := nr₁ N' e; cases A₁ <;> simp_all
  have nr₂' : ∀ N', neg₂ = .map N' → A₂ = [] := fun N' e => by have := nr₂ N' e; cases A₂ <;> simp_all
  -- Updates of `term()` give no tuple.
  have noTerm : ∀ {k v mode : Term} {rk Ds : List String} {neg : Term},
      (∀ m, K₀ ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) k =
        .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) →
      (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") → ∀ m, K₀ + 1 ≤ m → ∀ T Y e,
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k v mode (.atom "true") ≠
        .ok (.tuple #[T, Y, e]) := by
    intro k v mode rk Ds neg rk' sv hmode m hm T Y e run
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk := rk' m' (by omega)
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases stL with rfl | ⟨XL, rfl, sDL⟩
  · exact ⟨K₀ + 1, fun m hm mode hmode _ _ _ _ T₁ Y₁ e₁ _ _ _ run₁ _ =>
      absurd run₁ (noTerm rk₁ svS hmode m hm T₁ Y₁ e₁)⟩
  rcases stR with rfl | ⟨XR, rfl, sDR⟩
  · exact ⟨K₀ + 1, fun m hm mode hmode _ _ _ _ _ _ _ T₂ Y₂ e₂ _ run₂ =>
      absurd run₂ (noTerm rk₂ svG hmode m hm T₂ Y₂ e₂)⟩
  obtain ⟨M₁, hM₁⟩ := dput_bound XL A₁.length
  obtain ⟨M₂, hM₂⟩ := old_boundUG XL A₁ Ds₁ neg₁
  obtain ⟨M₃, hM₃⟩ := kr_boundBW XL A₁ Ds₁ neg₁
  obtain ⟨M₄, hM₄⟩ := dput_bound XR A₂.length
  obtain ⟨M₅, hM₅⟩ := old_boundUG XR A₂ Ds₂ neg₂
  obtain ⟨M₆, hM₆⟩ := kr_boundBW XR A₂ Ds₂ neg₂
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + M₃ + M₄ + M₅ + M₆)
  have tyS : Ty small := sub (inF (tda_mono (Nat.le_succ _) tS))
  have tyG : Ty large := sub (inF (tda_mono (Nat.le_succ _) tG))
  have tySK : Ty sk := sub (inF (tda_mono (Nat.le_succ _) tSK))
  have tyLK : Ty lk := sub (inF (tda_mono (Nat.le_succ _) tLK))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm mode hmode hLR hKK hSG hne T₁ Y₁ e₁ T₂ Y₂ e₂ run₁ run₂ => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have tyL : Ty (.map XL) := sub (inF tL)
  have tyR : Ty (.map XR) := sub (inF tR)
  rw [sub2_eq, g_sub3T sp' (up tyL) (up tyR) (by omega)] at hLR
  have subM := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hLR))
  rw [sub2_eq, g_sub3T sp tyS tyG (by omega)] at hSG
  have subV := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hSG))
  rw [sub2_eq, g_sub3T sp tySK tyLK (by omega)] at hKK
  have subK := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hKK))
  have keys : ∀ κ, SplitKey (A₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (A₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ := fun κ h =>
    (sk₂ κ).mpr (gkeyD_mono (fun w hw => (lift (tda_mono (Nat.le_succ _) tLK) w).mpr
      (subK w ((lift (tda_mono (Nat.le_succ _) tSK) w).mp hw))) ((sk₁ κ).mp h))
  have vne : ∃ x, TDen Nd Ty small x := by
    rw [g_empty1T sp tyS (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty small w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  obtain ⟨pL, pR, incl⟩ := g_upd_inclBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tL sDL tR sDR tS tG svS svG
    ok₁ nr₁' na₁ ok₂ nr₂' na₂
    (fun b hb => by have := hM₁ b hb; omega) (fun b R hb hR => by have := hM₂ b R hb hR; omega)
    (fun b R hb hR => by have := hM₃ b R hb hR; omega)
    (fun b hb => by have := hM₄ b hb; omega) (fun b R hb hR => by have := hM₅ b R hb hR; omega)
    (fun b R hb hR => by have := hM₆ b R hb hR; omega)
    subM keys subV vne hmode (m := m' + 1) (by omega) (rk₁ m' (by omega)) (rk₂ m' (by omega)) run₁ run₂
  rw [sub2_eq, g_sub3T sp' pL pR (by omega), bp_true.mpr incl]
  rfl

/-- Updating at an atom of a key type gives a subtype of updating at the key type, for `:force`, `:keep` or `:reject`
and a non-empty value, on static types with arrows of a group. -/
theorem g_update_withinBW {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (s : String) :
    ∃ B, ∀ m, B ≤ m → ∀ mode, (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (atomT s) key = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") → ∀ T₁ Y₁ e₁ T₂ Y₂ e₂,
      Elixir.Module.Types.Descr.«map_update/5» (D m) map (atomT s) value mode (.atom "true") =
        .ok (.tuple #[T₁, Y₁, e₁]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value mode (.atom "true") = .ok (.tuple #[T₂, Y₂, e₂]) →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) Y₁ Y₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨A₂, rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds₂, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → A₂ = [] := fun N' e => by have := nr N' e; cases A₂ <;> simp_all
  have ok₁ : SplitOk ([s].map Term.atom) (.atom "nil") (([] : List String).map Term.atom) :=
    ⟨by simp, Or.inl rfl, by simp, by simp⟩
  have rk₁ : ∀ m, Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (atomT s) =
      .ok (splitT ([s].map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) := fun m => by
    rw [split_one]; rfl
  -- Updates of `term()` give no tuple.
  have noTerm : ∀ {k mode : Term} {rk' Ds : List String} {neg' : Term},
      (∀ m, Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) k =
        .ok (splitT (rk'.map Term.atom) neg' (Ds.map Term.atom))) →
      (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") → ∀ m T Y e,
      Elixir.Module.Types.Descr.«map_update/5» (D (m + 1)) (.atom "term") k value mode (.atom "true") ≠
        .ok (.tuple #[T, Y, e]) := by
    intro k mode rk' Ds neg' hk' hmode m T Y e run
    have hk := hk' m
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨1, fun m hm mode hmode _ _ T₁ Y₁ e₁ _ _ _ run₁ _ => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact absurd run₁ (noTerm rk₁ hmode m' T₁ Y₁ e₁)
  obtain ⟨M₁, hM₁⟩ := dput_bound X [s].length
  obtain ⟨M₂, hM₂⟩ := old_boundUG X [s] [] (.atom "nil")
  obtain ⟨M₃, hM₃⟩ := kr_boundBW X [s] [] (.atom "nil")
  obtain ⟨M₄, hM₄⟩ := dput_bound X A₂.length
  obtain ⟨M₅, hM₅⟩ := old_boundUG X A₂ Ds₂ neg
  obtain ⟨M₆, hM₆⟩ := kr_boundBW X A₂ Ds₂ neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + M₃ + M₄ + M₅ + M₆)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  -- The atom type, a type of the group holding the atom.
  have hA : HashD N (· ∈ L) (atomT s) := by
    unfold atomT
    refine .map _ (fun e me => ?_) (fun e me => ?_) (fun e me i hi => ?_)
    · simp at me; subst me; exact .atom _
    · simp at me; subst me
      refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
      simp at mx
      rcases mx with rfl | rfl
      · exact .atom _
      · exact .map _ (fun e me => by simp at me; subst me; exact .atom _)
          (fun e me => by simp at me; subst me; exact .nil) (fun e me i hi => by simp at me; subst me; cases hi)
    · simp at me; subst me; cases hi
  have tA : TDA Nd L N (n + 1 + 1) (atomT s) :=
    single_tdaT (j := n + 1) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, _, rfl, by simp [Lynx.Sets.elements?]⟩, .atom s,
      by simp [amemV, mapLookup]⟩)) (by unfold atomT at hA; cases hA with | map _ h₁ h₂ _ => exact h₂ (.atom "atom", .tuple #[.atom "union", .map [(.atom s, .nil)]]) (by simp))
  have tyA : Ty (atomT s) := sub (inF tA)
  have tyK : Ty key := sub (inF (tda_mono (Nat.le_succ _) tK))
  have inA : TDen Nd Ty (atomT s) ⟨.atm (.atom s), wf_atm _⟩ :=
    (lift tA _).mp ((gden_atmKG pl.pk (.atom s)).mpr (by simp [amemV, mapLookup]))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm mode hmode hsub hne T₁ Y₁ e₁ T₂ Y₂ e₂ run₁ run₂ => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [sub2_eq, g_sub3T sp tyA tyK (by omega)] at hsub
  have subA := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  have keyA : SplitKey (A₂.map Term.atom) neg (Ds₂.map Term.atom) (.atom s) :=
    (sk _).mpr ((lift (tda_mono (Nat.le_succ _) tK) _).mpr (subA _ inA))
  have keys : ∀ κ, SplitKey ([s].map Term.atom) (.atom "nil") (([] : List String).map Term.atom) κ →
      SplitKey (A₂.map Term.atom) neg (Ds₂.map Term.atom) κ := by
    intro κ h
    cases κ with
    | atom s' =>
      rcases h with h | ⟨N', e, -⟩
      · simp at h; subst h; exact keyA
      · cases e
    | dom k i => simp [SplitKey] at h
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty value w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  obtain ⟨pL, pR, incl⟩ := g_upd_inclBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD tM sD tV tV svV svV
    ok₁ (fun N' e => by cases e) (fun N' e => by cases e) ok nr' na
    (fun b hb => by have := hM₁ b hb; omega) (fun b R hb hR => by have := hM₂ b R hb hR; omega)
    (fun b R hb hR => by have := hM₃ b R hb hR; omega)
    (fun b hb => by have := hM₄ b hb; omega) (fun b R hb hR => by have := hM₅ b R hb hR; omega)
    (fun b R hb hR => by have := hM₆ b R hb hR; omega)
    (fun w h => h) keys (fun x h => h) vne hmode (m := m' + 1) (by omega) (rk₁ m') (rk m' (by omega)) run₁ run₂
  rw [sub2_eq, g_sub3T sp' pL pR (by omega), bp_true.mpr incl]
  rfl

end Elixir.STTDescrProofsTest.Nest
