module

public import Erlang.program
public import RecSem

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The semantic classes of a group: its own element types (depth 0), and the types nested over it by depth. Each is
a `GClass`: closed under the plain operations, with checks that run. -/

/-! Monotonicity of fields in their element types. -/

section
variable {E E' : Term → Prop} (h : ∀ e, E e → E' e)
include h

theorem FunA.mono {x : Term} (hx : FunA E x) : FunA E' x :=
  let ⟨pos, R, e, ne, b, nk⟩ := hx
  ⟨pos, R, e, ne, fun q v hv => (b q v hv).mono fun _ ⟨n, eq, k, args, ret, et, len, ha, hr⟩ =>
    ⟨n, eq, k, args, ret, et, len, fun a ma => h _ (ha a ma), h _ hr⟩, nk⟩

theorem DescrC.mono_el {Fn : Term → Prop} {M : List (Term × Term)} (sM : DescrC Fn (TField E) (LF E) (MField E) M) :
    DescrC Fn (TField E') (LF E') (MField E') M :=
  ⟨sM.keys, fun name w hw => (sM.fields name w hw).imp id (Or.imp id (Or.imp id (Or.imp
    (fun ⟨e, l⟩ => ⟨e, l.mono fun _ => LLit.mono h⟩) (Or.imp (fun ⟨e, t⟩ => ⟨e, OField.mono (fun _ => TLit.mono h) t⟩)
      (fun ⟨e, m⟩ => ⟨e, OField.mono (fun _ => MLit.mono h) m⟩)))))⟩

theorem FunClass.mono {Fn : Term → Prop} (fc : FunClass E Fn) : FunClass E' Fn :=
  ⟨fc.ops, fc.top, fun f => FunA.mono h (fc.funA f)⟩

end

theorem DescrC.noList {Fn TF LF MF : Term → Prop} {A : List (Term × Term)} (sA : DescrC Fn TF LF MF A) :
    DescrC Fn TF LF MF (noList A) :=
  ⟨fun q h => sA.keys q (by rw [noList_lookup _ _ h] at h; exact h),
    fun name x h => sA.fields name x (by rw [noList_lookup _ _ (by rw [h]; rfl)] at h; exact h)⟩

/-- Element types restricted to a subclass closed under intersections still run their checks. -/
theorem ElemOk.restrict {C P : Term → Prop} {K : Nat} (ops : ElemOk C K) (sub : ∀ {a}, P a → C a)
    (term : P (.atom "term")) (none : P (.map []))
    (inter : ∀ {a b}, P a → P b → ∃ c, P c ∧ ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) : ElemOk P K :=
  ⟨term, inter, fun ha S _ => ops.empty (sub ha) S, none, ops.pos, fun ha hb S _ => ops.sub (sub ha) (sub hb) S,
    fun ha hb S _ => ops.gsub (sub ha) (sub hb) S⟩

theorem ElemDisj.restrict {C P : Term → Prop} {K : Nat} (jops : ElemDisj C K) (sub : ∀ {a}, P a → C a) :
    ElemDisj P K :=
  ⟨fun ha hb S _ => jops.disj (sub ha) (sub hb) S⟩


theorem tailTerm_top {name : String} (m : name ∈ names) (nl : name ≠ "list") :
    ∃ t, mapLookup tailTerm (.atom name) = some t ∧ TopAt name t := by
  rcases names_mem m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.integer 255, by simp [mapLookup, tailTerm, equalExact_eq_decide], by simp [TopAt]⟩
  · exact ⟨.tuple #[.atom "negation", .map []], by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide],
      by simp [TopAt]⟩
  · exact ⟨.tuple #[.atom "negation", .map []], by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide],
      by simp [TopAt]⟩
  · exact absurd rfl nl
  · exact ⟨.tuple #[.integer 61102469, .atom "open", .nil],
      by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide], by simp [TopAt]⟩
  · exact ⟨.tuple #[.integer 61102469, .atom "open", .nil],
      by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide], by simp [TopAt]⟩

theorem tailTerm_list : mapLookup tailTerm (.atom "list") = Option.none := by
  simp [mapLookup, tailTerm, equalExact_eq_decide]

theorem tailTerm_keys {q : Term} (h : (mapLookup tailTerm q).isSome) : ∃ name ∈ names, q = .atom name := by
  have k : ∀ s, s ∈ names → Term.equalExact (Term.fuel q (.atom s)) q (.atom s) = Bool.true →
      ∃ name ∈ names, q = .atom name := fun s ms e =>
    ⟨s, ms, (compareExact_eq_atom _ _).mp (by simpa [equalExact_eq_decide] using e)⟩
  simp only [mapLookup, List.find?, tailTerm] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (rename_i e; exact k "bitmap" (by simp [names]) e)
    | (rename_i e; exact k "tuple" (by simp [names]) e)
    | (rename_i e; exact k "fun" (by simp [names]) e)
    | (rename_i e; exact k "map" (by simp [names]) e)
    | (rename_i e; exact k "atom" (by simp [names]) e)


/-! The plain operations on types that unfold to maps over the fields of element types `E` give the operands, the
top type, the empty map, or maps over the fields of `E`. -/

/-- Types that unfold, from call depth 3, to maps over the fields of `E`. -/
def UnfC (Fn E : Term → Prop) (x : Term) : Prop :=
  ∃ A, (∀ m, 3 ≤ m → Unf (D m) x A) ∧ DescrC Fn (TField E) (LF E) (MField E) A

/-- The results of the plain operations that are neither an operand nor a basic constant. -/
def MapC (Fn E : Term → Prop) (c : Term) : Prop := ∃ C, c = .map C ∧ DescrC Fn (TField E) (LF E) (MField E) C

section
variable {Fn E : Term → Prop} (et : E (.atom "term"))
  (shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a) (fc : FunCOps 1 Fn True)
  (ftop : Fn funTopT)
include et shape fc ftop

omit fc in
theorem unfC_term : ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧
    DescrC Fn (TField E) (LF E) (MField E) T := by
  obtain ⟨T, term, sT, -⟩ := termC (FV := fun _ _ => True) (shapeOps et shape 0) (Fn := Fn) ftop
  exact ⟨T, term, sT⟩

omit ftop in
theorem closed_inter {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ua : a ≠ .atom "term" → UnfC Fn E a)
    (ub : b ≠ .atom "term" → UnfC Fn E b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) :
    c = a ∨ c = b ∨ MapC Fn E c := by
  by_cases ta : a = .atom "term"
  · subst ta
    have e := (runc K (Nat.le_refl _)).symm.trans (by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl)
    cases e; exact Or.inr (Or.inl rfl)
  by_cases tb : b = .atom "term"
  · subst tb
    have e := (runc K (Nat.le_refl _)).symm.trans (inter_term_right _ _)
    cases e; exact Or.inl rfl
  obtain ⟨A, uA, sA⟩ := ua ta
  obtain ⟨B, uB, sB⟩ := ub tb
  obtain ⟨I, runI, sI, -⟩ := descr_inter (FV := fun _ _ => True) (shapeOps et shape 1) fc (m := K + 2) (by omega) sA sB
  have h1 : Elixir.Module.Types.Descr.«bare_intersection/2» (D (K + 3)) a b = .ok (.map I) := by
    rw [unf_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact runI
  have e := (runc (K + 3) (by omega)).symm.trans h1
  cases e; exact Or.inr (Or.inr ⟨I, rfl, sI⟩)

omit ftop in
theorem closed_union {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ua : a ≠ .atom "term" → UnfC Fn E a)
    (ub : b ≠ .atom "term" → UnfC Fn E b)
    (na : a ≠ .atom "term" → a ≠ .map [] → Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq)
    (nb : b ≠ .atom "term" → b ≠ .map [] → Term.compare (Term.fuel b (.map [])) b (.map []) ≠ .eq)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) :
    c = a ∨ c = b ∨ c = .atom "term" ∨ MapC Fn E c := by
  have same : ∀ {m c'}, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c' → c = c' :=
    fun hm h => by have e := (runc _ hm).symm.trans h; cases e; rfl
  by_cases ta : a = .atom "term"
  · subst ta; exact Or.inr (Or.inr (Or.inl (same (Nat.le_refl _) (union_term_l _ _))))
  by_cases tb : b = .atom "term"
  · subst tb; exact Or.inr (Or.inr (Or.inl (same (Nat.le_refl _) (union_any_term _ _))))
  by_cases ea : a = .map []
  · subst ea; exact Or.inr (Or.inl (same (Nat.le_refl _) (union_none_l _ tb)))
  by_cases eb : b = .map []
  · subst eb; exact Or.inl (same (Nat.le_refl _) (union_none_r _ ta (na ta ea)))
  obtain ⟨A, uA, sA⟩ := ua ta
  obtain ⟨B, uB, sB⟩ := ub tb
  by_cases ne : A ≠ [] ∧ B ≠ []
  · obtain ⟨U, runU, sU, -⟩ := descr_union (FV := fun _ _ => True) (shapeOps et shape 1) fc (m := K + 2) (by omega)
      sA sB
    obtain rfl := same (m := K + 3) (by omega)
      (by rw [unf_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb ea eb ne.1 ne.2]; exact runU)
    exact Or.inr (Or.inr (Or.inr ⟨U, rfl, sU⟩))
  · have eAB : A = [] ∨ B = [] := by
      by_cases hA0 : A = []
      · exact Or.inl hA0
      · exact Or.inr (Classical.byContradiction fun hB0 => ne ⟨hA0, hB0⟩)
    have mrun : (Erlang.maps.«merge_with/3» (D (K + 3)) (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[])
        (.map A) (.map B) : Except Exception Term) = .ok (.map (mergeList (fun _ _ _ => .nil) A B)) :=
      merge_with_eq _ _ _ _ A B _ (fun e me v hv => by
        rcases eAB with h | h
        · subst h; simp [mapLookup] at hv
        · subst h; simp at me)
    obtain rfl := same (m := K + 3) (by omega)
      (by rw [unf_union_merge _ (uA _ (by omega)) (uB _ (by omega)) ta tb ea eb (na ta ea) (nb tb eb) sA.static
        sB.static]; exact mrun)
    refine Or.inr (Or.inr (Or.inr ⟨_, rfl, ?_⟩))
    rcases eAB with h | h
    · subst h; exact DescrC.congr sB (mergeList_nil_lookup _ B)
    · subst h; rw [mergeList_nil_right]; exact sA

theorem closed_diff {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ua : a ≠ .atom "term" → UnfC Fn E a)
    (ub : b ≠ .atom "term" → UnfC Fn E b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) :
    c = a ∨ c = .atom "term" ∨ MapC Fn E c := by
  have same : ∀ {m c'}, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c' → c = c' :=
    fun hm h => by have e := (runc _ hm).symm.trans h; cases e; rfl
  have none : MapC Fn E (.map []) :=
    ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (Nat.le_refl _) (diff_term_right _ _); exact Or.inr (Or.inr none)
  by_cases eb : b = .map []
  · subst eb; exact Or.inl (same (Nat.le_refl _) (diff_none_r _ _))
  obtain ⟨B, uB, sB⟩ := ub tb
  by_cases nB : B = []
  · subst nB
    by_cases ta : a = .atom "term"
    · subst ta; exact Or.inr (Or.inl (same (Nat.le_refl _) (diff_term_empty _ (uB _ hK) tb eb)))
    obtain ⟨A, uA, sA⟩ := ua ta
    obtain rfl := same (Nat.le_refl _) (diff_empty_unf _ (uA _ hK) (uB _ hK) ta tb eb sA.static)
    exact Or.inr (Or.inr ⟨A, rfl, sA⟩)
  have semO : ∀ {A : List (Term × Term)}, DescrC Fn (TField E) (LF E) (MField E) A →
      ∃ O, Elixir.Module.Types.Descr.«bare_difference/2» (D (K + 3)) (.map A) (.map B) = .ok (.map O) ∧
        DescrC Fn (TField E) (LF E) (MField E) O := by
    intro A sA
    obtain ⟨O, runO, sO, -⟩ := descr_diff (FV := fun _ _ => True) (shapeOps et shape 1) fc (m := K + 1) (by omega)
      sA sB
    exact ⟨O, runO, sO⟩
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, sT⟩ := unfC_term et shape ftop
    obtain ⟨O, runO, sO⟩ := semO sT
    obtain rfl := same (m := K + 3) (by omega) (by
      rw [unf_diff_term _ (uB _ (by omega)) tb nB, diff_term_dyn _ term nB sB.static,
        ← diff_maps_dyn _ sT.static sB.static nB]
      exact runO)
    exact Or.inr (Or.inr ⟨O, rfl, sO⟩)
  obtain ⟨A, uA, sA⟩ := ua ta
  obtain ⟨O, runO, sO⟩ := semO sA
  obtain rfl := same (m := K + 3) (by omega) (by rw [unf_diff _ (uA _ (by omega)) (uB _ (by omega)) ta tb eb nB]; exact runO)
  exact Or.inr (Or.inr ⟨O, rfl, sO⟩)

omit fc in
/-- Tails of types that unfold to maps over the fields of `E`: the maps without their lists. -/
theorem closed_tail {e : Term} (ue : e ≠ .atom "term" → UnfC Fn E e) :
    ∃ e', (∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ MapC Fn E e' := by
  by_cases te : e = .atom "term"
  · subst te
    obtain ⟨T, run, look⟩ := tail_term_lookup
    refine ⟨.map T, fun m _ => run _, T, rfl, fun q h => ?_, fun name x h => ?_⟩
    · rw [look] at h; exact tailTerm_keys h
    · rw [look] at h
      obtain ⟨name', m', e'⟩ := tailTerm_keys (by rw [h]; rfl)
      have en : name = name' := by simpa using e'
      subst en
      have nl : name ≠ "list" := fun e => by subst e; rw [tailTerm_list] at h; cases h
      obtain ⟨t, ht, top⟩ := tailTerm_top m' nl
      rw [ht] at h; cases h
      exact (topAt_fieldC (FV := fun _ _ => True) (Fn := Fn) (shapeOps et shape 0) ftop top).1
  obtain ⟨A, uA, sA⟩ := ue te
  refine ⟨.map (noList A), fun m hm => ?_, _, rfl, sA.noList⟩
  rcases uA m hm with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact absurd rfl te
  · exact tail_map _ _
  · rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
    rcases rr with ⟨rfl, ta⟩ | rfl <;>
      simp [*, unfold_map, unfold_term, Erlang.maps.«remove/2», noList]

end

/-! The same closure with map literals over their own element types `Em`: the plain operations only combine the
literals of their operands, so each kind keeps its own literal elements. -/

/-- Types that unfold, from call depth 3, to maps whose tuple and list literals hold elements of `E` and whose map
literals hold elements of `Em`. -/
def UnfC2 (Fn E Em : Term → Prop) (x : Term) : Prop :=
  ∃ A, (∀ m, 3 ≤ m → Unf (D m) x A) ∧ DescrC Fn (TField E) (LF E) (MField Em) A

/-- Maps whose tuple and list literals hold elements of `E` and whose map literals hold elements of `Em`. -/
def MapC2 (Fn E Em : Term → Prop) (c : Term) : Prop :=
  ∃ C, c = .map C ∧ DescrC Fn (TField E) (LF E) (MField Em) C

/-- The plain operations of fields whose map literals hold elements of their own class. -/
theorem shapeOps2 {E : Term → Prop} (Em : Term → Prop) (et : E (.atom "term"))
    (shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a) (K : Nat) :
    KindsOps K (TField E) (LF E) (MField Em) (ValT E (fun (_ : Term) (_ : Unit) => True))
      (ValLN E (fun (_ : Term) (_ : Unit) => True) (fun _ => False)) (ValMN Em (fun (_ : Term) (_ : Unit) => True)) :=
  ⟨(shapeOps et shape K).t, (shapeOps et shape K).l, mapOps K⟩

section
variable {Fn E Em : Term → Prop} (et : E (.atom "term"))
  (shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a) (fc : FunCOps 1 Fn True)
  (ftop : Fn funTopT)
include et shape fc ftop

omit fc in
theorem unfC2_term : ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧
    DescrC Fn (TField E) (LF E) (MField Em) T := by
  obtain ⟨T, term, sT, -⟩ := termC (FV := fun _ _ => True) (shapeOps2 Em et shape 0) (Fn := Fn) ftop
  exact ⟨T, term, sT⟩

omit ftop in
theorem closed_inter2 {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ua : a ≠ .atom "term" → UnfC2 Fn E Em a)
    (ub : b ≠ .atom "term" → UnfC2 Fn E Em b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) :
    c = a ∨ c = b ∨ MapC2 Fn E Em c := by
  by_cases ta : a = .atom "term"
  · subst ta
    have e := (runc K (Nat.le_refl _)).symm.trans (by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl)
    cases e; exact Or.inr (Or.inl rfl)
  by_cases tb : b = .atom "term"
  · subst tb
    have e := (runc K (Nat.le_refl _)).symm.trans (inter_term_right _ _)
    cases e; exact Or.inl rfl
  obtain ⟨A, uA, sA⟩ := ua ta
  obtain ⟨B, uB, sB⟩ := ub tb
  obtain ⟨I, runI, sI, -⟩ := descr_inter (FV := fun _ _ => True) (shapeOps2 Em et shape 1) fc (m := K + 2) (by omega) sA sB
  have h1 : Elixir.Module.Types.Descr.«bare_intersection/2» (D (K + 3)) a b = .ok (.map I) := by
    rw [unf_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact runI
  have e := (runc (K + 3) (by omega)).symm.trans h1
  cases e; exact Or.inr (Or.inr ⟨I, rfl, sI⟩)

omit ftop in
theorem closed_union2 {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ua : a ≠ .atom "term" → UnfC2 Fn E Em a)
    (ub : b ≠ .atom "term" → UnfC2 Fn E Em b)
    (na : a ≠ .atom "term" → a ≠ .map [] → Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq)
    (nb : b ≠ .atom "term" → b ≠ .map [] → Term.compare (Term.fuel b (.map [])) b (.map []) ≠ .eq)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) :
    c = a ∨ c = b ∨ c = .atom "term" ∨ MapC2 Fn E Em c := by
  have same : ∀ {m c'}, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c' → c = c' :=
    fun hm h => by have e := (runc _ hm).symm.trans h; cases e; rfl
  by_cases ta : a = .atom "term"
  · subst ta; exact Or.inr (Or.inr (Or.inl (same (Nat.le_refl _) (union_term_l _ _))))
  by_cases tb : b = .atom "term"
  · subst tb; exact Or.inr (Or.inr (Or.inl (same (Nat.le_refl _) (union_any_term _ _))))
  by_cases ea : a = .map []
  · subst ea; exact Or.inr (Or.inl (same (Nat.le_refl _) (union_none_l _ tb)))
  by_cases eb : b = .map []
  · subst eb; exact Or.inl (same (Nat.le_refl _) (union_none_r _ ta (na ta ea)))
  obtain ⟨A, uA, sA⟩ := ua ta
  obtain ⟨B, uB, sB⟩ := ub tb
  by_cases ne : A ≠ [] ∧ B ≠ []
  · obtain ⟨U, runU, sU, -⟩ := descr_union (FV := fun _ _ => True) (shapeOps2 Em et shape 1) fc (m := K + 2) (by omega)
      sA sB
    obtain rfl := same (m := K + 3) (by omega)
      (by rw [unf_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb ea eb ne.1 ne.2]; exact runU)
    exact Or.inr (Or.inr (Or.inr ⟨U, rfl, sU⟩))
  · have eAB : A = [] ∨ B = [] := by
      by_cases hA0 : A = []
      · exact Or.inl hA0
      · exact Or.inr (Classical.byContradiction fun hB0 => ne ⟨hA0, hB0⟩)
    have mrun : (Erlang.maps.«merge_with/3» (D (K + 3)) (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[])
        (.map A) (.map B) : Except Exception Term) = .ok (.map (mergeList (fun _ _ _ => .nil) A B)) :=
      merge_with_eq _ _ _ _ A B _ (fun e me v hv => by
        rcases eAB with h | h
        · subst h; simp [mapLookup] at hv
        · subst h; simp at me)
    obtain rfl := same (m := K + 3) (by omega)
      (by rw [unf_union_merge _ (uA _ (by omega)) (uB _ (by omega)) ta tb ea eb (na ta ea) (nb tb eb) sA.static
        sB.static]; exact mrun)
    refine Or.inr (Or.inr (Or.inr ⟨_, rfl, ?_⟩))
    rcases eAB with h | h
    · subst h; exact DescrC.congr sB (mergeList_nil_lookup _ B)
    · subst h; rw [mergeList_nil_right]; exact sA

theorem closed_diff2 {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ua : a ≠ .atom "term" → UnfC2 Fn E Em a)
    (ub : b ≠ .atom "term" → UnfC2 Fn E Em b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) :
    c = a ∨ c = .atom "term" ∨ MapC2 Fn E Em c := by
  have same : ∀ {m c'}, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c' → c = c' :=
    fun hm h => by have e := (runc _ hm).symm.trans h; cases e; rfl
  have none : MapC2 Fn E Em (.map []) :=
    ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (Nat.le_refl _) (diff_term_right _ _); exact Or.inr (Or.inr none)
  by_cases eb : b = .map []
  · subst eb; exact Or.inl (same (Nat.le_refl _) (diff_none_r _ _))
  obtain ⟨B, uB, sB⟩ := ub tb
  by_cases nB : B = []
  · subst nB
    by_cases ta : a = .atom "term"
    · subst ta; exact Or.inr (Or.inl (same (Nat.le_refl _) (diff_term_empty _ (uB _ hK) tb eb)))
    obtain ⟨A, uA, sA⟩ := ua ta
    obtain rfl := same (Nat.le_refl _) (diff_empty_unf _ (uA _ hK) (uB _ hK) ta tb eb sA.static)
    exact Or.inr (Or.inr ⟨A, rfl, sA⟩)
  have semO : ∀ {A : List (Term × Term)}, DescrC Fn (TField E) (LF E) (MField Em) A →
      ∃ O, Elixir.Module.Types.Descr.«bare_difference/2» (D (K + 3)) (.map A) (.map B) = .ok (.map O) ∧
        DescrC Fn (TField E) (LF E) (MField Em) O := by
    intro A sA
    obtain ⟨O, runO, sO, -⟩ := descr_diff (FV := fun _ _ => True) (shapeOps2 Em et shape 1) fc (m := K + 1) (by omega)
      sA sB
    exact ⟨O, runO, sO⟩
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, sT⟩ := unfC2_term et shape ftop
    obtain ⟨O, runO, sO⟩ := semO sT
    obtain rfl := same (m := K + 3) (by omega) (by
      rw [unf_diff_term _ (uB _ (by omega)) tb nB, diff_term_dyn _ term nB sB.static,
        ← diff_maps_dyn _ sT.static sB.static nB]
      exact runO)
    exact Or.inr (Or.inr ⟨O, rfl, sO⟩)
  obtain ⟨A, uA, sA⟩ := ua ta
  obtain ⟨O, runO, sO⟩ := semO sA
  obtain rfl := same (m := K + 3) (by omega) (by rw [unf_diff _ (uA _ (by omega)) (uB _ (by omega)) ta tb eb nB]; exact runO)
  exact Or.inr (Or.inr ⟨O, rfl, sO⟩)

omit fc in
/-- Tails of types that unfold to maps over the fields of `E`: the maps without their lists. -/
theorem closed_tail2 {e : Term} (ue : e ≠ .atom "term" → UnfC2 Fn E Em e) :
    ∃ e', (∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ MapC2 Fn E Em e' := by
  by_cases te : e = .atom "term"
  · subst te
    obtain ⟨T, run, look⟩ := tail_term_lookup
    refine ⟨.map T, fun m _ => run _, T, rfl, fun q h => ?_, fun name x h => ?_⟩
    · rw [look] at h; exact tailTerm_keys h
    · rw [look] at h
      obtain ⟨name', m', e'⟩ := tailTerm_keys (by rw [h]; rfl)
      have en : name = name' := by simpa using e'
      subst en
      have nl : name ≠ "list" := fun e => by subst e; rw [tailTerm_list] at h; cases h
      obtain ⟨t, ht, top⟩ := tailTerm_top m' nl
      rw [ht] at h; cases h
      exact (topAt_fieldC (FV := fun _ _ => True) (Fn := Fn) (shapeOps2 Em et shape 0) ftop top).1
  obtain ⟨A, uA, sA⟩ := ue te
  refine ⟨.map (noList A), fun m hm => ?_, _, rfl, sA.noList⟩
  rcases uA m hm with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact absurd rfl te
  · exact tail_map _ _
  · rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
    rcases rr with ⟨rfl, ta⟩ | rfl <;>
      simp [*, unfold_map, unfold_term, Erlang.maps.«remove/2», noList]

end



/-! Depth 0: the group's own semantic element types. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk Fn Nd L N exp)
include g no

omit g in
theorem e0_shape {a : Term} (h : E0 Nd L N a) : a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a := by
  rcases h.2 with (rfl | ⟨X, rfl, -⟩) | mn
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨X, rfl⟩)
  · exact Or.inr (Or.inr (no.shape a mn))

theorem eld0_unfC {a : Term} (ha : ELd Fn Nd L N a) (nt : a ≠ .atom "term") : UnfC Fn (E0 Nd L N) a := by
  obtain ⟨T, term, sT⟩ := unfC_term (e0_term g) (e0_shape no) no.fn.top
  rcases ha.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact absurd rfl nt
  · obtain ⟨he, ne⟩ := no.expd a mn
    have tr : IsTriple a := let ⟨k, x, S, e⟩ := no.shape a mn; ⟨_, _, _, e⟩
    rcases he.2 with h | h | ⟨R, h, sR⟩
    · exact ⟨T, fun m hm => Or.inr (Or.inr ⟨tr, _, no.run a mn m hm, Or.inl ⟨h, term⟩⟩), sT⟩
    · exact absurd h ne
    · exact ⟨R, fun m hm => Or.inr (Or.inr ⟨tr, _, no.run a mn m hm, Or.inr h⟩), sR⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩

omit g in
theorem eld0_ne_none {a : Term} (ha : ELd Fn Nd L N a) (nt : a ≠ .atom "term") (ne : a ≠ .map []) :
    Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := by
  rcases ha.2 with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn; exact triple_ne_none
  · exact map_ne_none fun e => ne (by rw [e])

omit g no in
/-- Results of the plain operations on the group's element types that are maps over the fields of its literal
elements, under the deep invariant, are element types of the group. -/
theorem eld0_mapC {c : Term} (hc : EL Nd L N c) (mc : MapC Fn (E0 Nd L N) c) : ELd Fn Nd L N c :=
  let ⟨C, e, sC⟩ := mc; ⟨hc.1, Or.inr (Or.inr ⟨C, e, sC⟩)⟩

/-- The group's own semantic element types make a semantic class. -/
theorem gclass0 : ∃ K', GClass Fn Nd (ELd Fn Nd L N) exp K' := by
  obtain ⟨ops, jops⟩ := totOk_elemOk (group_totOk g)
  have T := group_totOk g
  generalize K + 14 * ((univ Nd L N).length + 1) = K₁ at ops jops
  have hK := g.hK
  have el := fun {x} (h : ELd Fn Nd L N x) => eld_el no.fn.funA h
  have et := e0_term g
  have sh := fun {a} (h : E0 Nd L N a) => e0_shape no h
  have unf := fun {a} (h : ELd Fn Nd L N a) => eld0_unfC g no h
  have inter : ∀ {a b}, ELd Fn Nd L N a → ELd Fn Nd L N b → ∃ c, ELd Fn Nd L N c ∧ ∀ m, K₁ + K ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
    intro a b ha hb
    obtain ⟨c, hc, run⟩ := el_inter g (el ha) (el hb)
    refine ⟨c, ?_, fun m hm => run m (by omega)⟩
    rcases closed_inter et sh no.fn.ops hK (unf ha) (unf hb) run with rfl | rfl | mc
    · exact ha
    · exact hb
    · exact eld0_mapC hc mc
  refine ⟨K₁ + K, {
    fn := no.fn.mono fun _ h => e0_eld h
    shape := no.shape
    distinct := no.distinct
    expd := no.expd
    run := no.run
    cases := fun {x} h => by
      rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl mn)
      · exact Or.inr (Or.inr ⟨M, rfl, sM.mono_el fun _ h => e0_eld h⟩)
    node := fun n mn => ⟨(g.nodes n mn).2.2.1, Or.inr (Or.inl mn)⟩
    hK := by omega
    inter := inter
    union := fun {a b} ha hb => by
      obtain ⟨c, hc, run⟩ := el_union g (el ha) (el hb)
      refine ⟨c, ?_, fun m hm => run m (by omega)⟩
      rcases closed_union et sh no.fn.ops hK (unf ha) (unf hb) (eld0_ne_none no ha) (eld0_ne_none no hb)
        run with rfl | rfl | rfl | mc
      · exact ha
      · exact hb
      · exact ⟨hc.1, Or.inl rfl⟩
      · exact eld0_mapC hc mc
    diff := fun {a b} ha hb => by
      obtain ⟨c, hc, run⟩ := el_diff g (el ha) (el hb)
      refine ⟨c, ?_, fun m hm => run m (by omega)⟩
      rcases closed_diff et sh no.fn.ops no.fn.top hK (unf ha) (unf hb) run with rfl | rfl | mc
      · exact ha
      · exact ⟨hc.1, Or.inl rfl⟩
      · exact eld0_mapC hc mc
    ops := ElemOk.restrict (ops.mono (by omega)) el ⟨elT g |>.1, Or.inl rfl⟩
      ⟨hashD_map.mpr fun e me => by simp at me,
        Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩)⟩
      inter
    jops := ElemDisj.restrict (jops.mono (by omega)) el
    tail := fun {e} he => by
      obtain ⟨e', run, mc⟩ := closed_tail et sh no.fn.top (unf he)
      obtain ⟨e'', run', he''⟩ := elTail g e (el he)
      have := (run 3 (Nat.le_refl _)).symm.trans (run' 3 (Nat.le_refl _)); cases this
      exact ⟨e', fun m hm => run m (by omega), eld0_mapC he'' mc⟩ }⟩

end


/-! The types nested over a group, by depth: depth `n + 1` adds maps whose literals hold types of depth `n`. -/

def TD (Fn : Term → Prop) (Nd L : List Term) (N : Nat) : Nat → Term → Prop
  | 0 => ELd Fn Nd L N
  | n + 1 => fun x => TD Fn Nd L N n x ∨ MapC Fn (TD Fn Nd L N n) x

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
include g

/-- A semantic class of depth `n`, inside the terminating types of depth `n`, gives one of depth `n + 1`. -/
theorem gclass_succ {n K₀ K₂ : Nat} (gc : GClass Fn Nd (TD Fn Nd L N n) exp K₀)
    (sub : ∀ {x}, TD Fn Nd L N n x → CN Nd L N n x) (cn : ClassOk (CN Nd L N (n + 1)) K₂) :
    GClass Fn Nd (TD Fn Nd L N (n + 1)) exp (K₀ + K₂ + 3) ∧ ∀ {x}, TD Fn Nd L N (n + 1) x → CN Nd L N (n + 1) x := by
  have hK := gc.hK
  have et := gc.ops.term
  have sh := fun {a} (h : TD Fn Nd L N n a) => (tyBase gc).shape h
  have up : ∀ {x}, TD Fn Nd L N n x → TD Fn Nd L N (n + 1) x := fun h => Or.inl h
  have sub' : ∀ {x}, TD Fn Nd L N (n + 1) x → CN Nd L N (n + 1) x := by
    intro x h
    rcases h with h | ⟨M, rfl, sM⟩
    · exact cn_succ g (sub h)
    · exact Or.inr (Or.inr ⟨M, rfl, NestFields.mono (fun _ he => sub he)
        (descr_nestFields (sM.mono_fun fun f => gc.fn.funA f))⟩)
  have unf : ∀ {a}, TD Fn Nd L N (n + 1) a → a ≠ .atom "term" → UnfC Fn (TD Fn Nd L N n) a := by
    intro a h nt
    rcases h with h | ⟨M, rfl, sM⟩
    · obtain ⟨A, uA, sA, -⟩ := eld_unf gc h nt
      exact ⟨A, uA, sA⟩
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩
  have ne : ∀ {a}, TD Fn Nd L N (n + 1) a → a ≠ .atom "term" → a ≠ .map [] →
      Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := by
    intro a h nt ne
    rcases h with h | ⟨M, rfl, -⟩
    · exact eld_ne_none gc h nt ne
    · exact map_ne_none fun e => ne (by rw [e])
  have none : TD Fn Nd L N (n + 1) (.map []) :=
    Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩
  have inter : ∀ {a b}, TD Fn Nd L N (n + 1) a → TD Fn Nd L N (n + 1) b → ∃ c, TD Fn Nd L N (n + 1) c ∧
      ∀ m, K₀ + K₂ + 3 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := by
    intro a b ha hb
    obtain ⟨c, -, run⟩ := cn.ops.inter (sub' ha) (sub' hb)
    refine ⟨c, ?_, fun m hm => run m (by omega)⟩
    rcases closed_inter (K := K₂ + 3) et sh gc.fn.ops (by omega) (unf ha) (unf hb)
      (fun m hm => run m (by omega)) with rfl | rfl | mc
    · exact ha
    · exact hb
    · exact Or.inr mc
  refine ⟨{
    fn := gc.fn.mono fun _ h => up h
    shape := gc.shape
    distinct := gc.distinct
    expd := fun n mn => ⟨up (gc.expd n mn).1, (gc.expd n mn).2⟩
    run := gc.run
    cases := fun {x} h => by
      rcases h with h | ⟨M, rfl, sM⟩
      · rcases gc.cases h with rfl | mn | ⟨M, rfl, sM⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl mn)
        · exact Or.inr (Or.inr ⟨M, rfl, sM.mono_el fun _ h => up h⟩)
      · exact Or.inr (Or.inr ⟨M, rfl, sM.mono_el fun _ h => up h⟩)
    node := fun n mn => up (gc.node n mn)
    hK := by omega
    inter := inter
    union := fun {a b} ha hb => by
      obtain ⟨c, -, run⟩ := cn.fops.union (sub' ha) (sub' hb)
      refine ⟨c, ?_, fun m hm => run m (by omega)⟩
      rcases closed_union (K := K₂ + 3) et sh gc.fn.ops (by omega) (unf ha) (unf hb) (ne ha) (ne hb)
        (fun m hm => run m (by omega)) with rfl | rfl | rfl | mc
      · exact ha
      · exact hb
      · exact up et
      · exact Or.inr mc
    diff := fun {a b} ha hb => by
      obtain ⟨c, -, run⟩ := cn.dops.diff (sub' ha) (sub' hb)
      refine ⟨c, ?_, fun m hm => run m (by omega)⟩
      rcases closed_diff (K := K₂ + 3) et sh gc.fn.ops gc.fn.top (by omega) (unf ha) (unf hb)
        (fun m hm => run m (by omega)) with rfl | rfl | mc
      · exact ha
      · exact up et
      · exact Or.inr mc
    ops := ElemOk.restrict (cn.ops.mono (by omega)) sub' (up et) none inter
    jops := ElemDisj.restrict (cn.jops.mono (by omega)) sub'
    tail := fun {e} he => by
      obtain ⟨e', run, mc⟩ := closed_tail et sh gc.fn.top (unf he)
      exact ⟨e', fun m hm => run m (by omega), Or.inr mc⟩ }, sub'⟩

/-- The types nested over a group make a semantic class at every depth. -/
theorem gclass_depth {exp : Term → Term} (no : NodesOk Fn Nd L N exp) :
    ∀ n, ∃ K', GClass Fn Nd (TD Fn Nd L N n) exp K' ∧ ∀ {x}, TD Fn Nd L N n x → CN Nd L N n x
  | 0 => let ⟨K', gc⟩ := gclass0 g no; ⟨K', gc, fun h => eld_el no.fn.funA h⟩
  | n + 1 =>
    let ⟨_, gc, sub⟩ := gclass_depth no n
    let ⟨_, cn⟩ := cn_classOk g (n + 1)
    ⟨_, gclass_succ g gc sub cn⟩

end

end Elixir.STTDescrProofsTest.Nest
