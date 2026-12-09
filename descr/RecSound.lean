module

public import Erlang.program
public import RecSem

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Emptiness checks of a recursive group are sound: by induction on the size of values, a check that answers true
under a seen set whose keys hold no values below a size finds no values below that size. The walks of the kinds are
instantiated with the values below the size, `GWB s`. -/

/-- The size of a value. -/
noncomputable def sz (w : GW) : Nat := sizeOf w.1

/-- Values below a size. -/
abbrev GWB (s : Nat) : Type := {w : GW // sz w < s}

/-- A value below a size, or a given one otherwise. -/
noncomputable def liftB {s : Nat} (d : GWB s) (w : GW) : GWB s :=
  if hw : sz w < s then ⟨w, hw⟩ else d

theorem liftB_val {s : Nat} (d : GWB s) {w : GW} (hw : sz w < s) : (liftB d w).1 = w := by
  simp [liftB, hw]

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Nd L N exp)
include g no

/-- The checks on the semantic element types of a group run from some call depth. -/
theorem eld_ops : ∃ K', K + 3 ≤ K' ∧ ElemOk (ELd Nd L N) K' ∧ ElemDiff (ELd Nd L N) K' ∧
    ElemDisj (ELd Nd L N) K' := by
  obtain ⟨ops, jops⟩ := totOk_elemOk (group_totOk g)
  generalize K + 14 * ((univ Nd L N).length + 1) = K' at ops jops
  refine ⟨K' + K + 3, by omega, ⟨⟨.atom _, Or.inl rfl⟩, fun ha hb => ?_, fun ha S _ => ?_, ?_, by omega,
    fun ha hb S _ => ?_, fun ha hb S _ => ?_⟩, ⟨fun ha hb => ?_⟩, ⟨fun ha hb S _ => ?_⟩⟩
  · obtain ⟨c, hc, run, -⟩ := eld_inter g no ha hb
    exact ⟨c, hc, fun m hm => run m (by omega)⟩
  · obtain ⟨b, run⟩ := ops.empty (eld_el ha) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · exact ⟨hashD_map.mpr fun e me => by simp at me,
      Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩)⟩
  · obtain ⟨b, run⟩ := ops.sub (eld_el ha) (eld_el hb) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · obtain ⟨b, run⟩ := ops.gsub (eld_el ha) (eld_el hb) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · obtain ⟨c, hc, run, -⟩ := eld_diff g no ha hb
    exact ⟨c, hc, fun m hm => run m (by omega)⟩
  · exact (jops.disj (eld_el ha) (eld_el hb) S).mono (by omega)

/-- The plain operations on the values below a size. -/
theorem semB (s : Nat) {K' : Nat} (hK : K + 3 ≤ K') :
    ElemSemOps (ELd Nd L N) K' (GWB s) (fun a w => gdw (E0 Nd L N) Nd exp a w.1) where
  term := fun w => gden_term (term_notin no) w.1.1
  inter := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_inter g no ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w.1
  diff := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_diff g no ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w.1
  resp := fun he he' c d => gdw_resp no he he' c _ d

end


section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term}

variable (Nd L N exp) in
/-- Keys the walks of the group put: nodes, and kinds with their fields. -/
def GKey (k : Term) : Prop :=
  k ∈ Nd ∨ ∃ (K : String) (x : Term), k = .cons (.atom K) x ∧
    FieldC (FunA (E0 Nd L N)) (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) K x

variable (Nd L N exp) in
/-- The values a key of the group holds. -/
def keyDen (k : Term) (w : GW) : Prop :=
  (k ∈ Nd ∧ gdw (E0 Nd L N) Nd exp k w) ∨
    ∃ (K : String) (x : Term), k = .cons (.atom K) x ∧ (gptW (E0 Nd L N) Nd exp w).1.1 = K ∧
      dn K (some x) (gptW (E0 Nd L N) Nd exp w).1.2 = Bool.true

variable (Nd L N exp) in
/-- Seen sets whose keys hold no values below a size. -/
def GoodB (S : List (Term × Term)) (t : Nat) : Prop :=
  ∀ e ∈ S, ∀ k, GKey Nd L N k → Term.compareExact (Term.fuel k e.1) k e.1 = .eq →
    ∀ w, keyDen Nd L N exp k w → t ≤ sz w

theorem GoodB.mono {S : List (Term × Term)} {t t' : Nat} (h : GoodB Nd L N exp S t) (le : t' ≤ t) :
    GoodB Nd L N exp S t' :=
  fun e me k gk c w hw => Nat.le_trans le (h e me k gk c w hw)

variable (Nd L N exp) in
/-- Emptiness and inclusion checks under seen sets without values below a size find no values below it. -/
def SoundAt (K' s : Nat) : Prop :=
  ∀ S, GoodB Nd L N exp S s →
    (∀ a m, ELd Nd L N a → K' ≤ m →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true") →
      ∀ w, sz w < s → ¬gdw (E0 Nd L N) Nd exp a w) ∧
    (∀ a b m, ELd Nd L N a → ELd Nd L N b → K' ≤ m →
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (.atom "true") →
      ∀ w, sz w < s → gdw (E0 Nd L N) Nd exp a w → gdw (E0 Nd L N) Nd exp b w)

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Nd L N exp)
include g no

/-- Sound checks below a size make sound element types of the values below it. -/
theorem soundB {K' s : Nat} (hK : K + 3 ≤ K') (h : SoundAt Nd L N exp K' s) :
    ElemSoundS (ELd Nd L N) K' (GWB s) (fun a w => gdw (E0 Nd L N) Nd exp a w.1) (fun S => GoodB Nd L N exp S s) where
  toElemSemOps := semB g no s hK
  sound := fun ha hS hm run w => (h _ hS).1 _ _ ha hm run w.1 w.2
  subSound := fun ha hb hS hm run w hw => (h _ hS).2 _ _ _ ha hb hm run w.1 w.2 hw

end


/-- A value of a property of least size. -/
theorem exists_min {P : GW → Prop} {w : GW} (h : P w) :
    ∃ w₁, P w₁ ∧ sz w₁ ≤ sz w ∧ ∀ w', P w' → sz w₁ ≤ sz w' := by
  classical
  suffices H : ∀ n, ∀ w, sz w ≤ n → P w → ∃ w₁, P w₁ ∧ sz w₁ ≤ sz w ∧ ∀ w', P w' → sz w₁ ≤ sz w' from
    H _ w (Nat.le_refl _) h
  intro n
  induction n with
  | zero => exact fun w hw h => ⟨w, h, Nat.le_refl _, fun w' _ => by omega⟩
  | succ n ih =>
    intro w hw h
    by_cases ex : ∃ w', P w' ∧ sz w' < sz w
    · obtain ⟨w', h', lt⟩ := ex
      obtain ⟨w₁, h₁, le₁, min₁⟩ := ih w' (by omega) h'
      exact ⟨w₁, h₁, by omega, min₁⟩
    · exact ⟨w, h, Nat.le_refl _, fun w' h' => Nat.le_of_not_lt fun lt => ex ⟨w', h', lt⟩⟩

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (no : NodesOk Nd L N exp)
include no

/-- Keys of the group equal by exact comparison hold the same values. -/
theorem keyDen_congr {k k' : Term} (gk : GKey Nd L N k) (gk' : GKey Nd L N k')
    (c : Term.compareExact (Term.fuel k k') k k' = .eq) {w : GW} (h : keyDen Nd L N exp k w) :
    keyDen Nd L N exp k' w := by
  have c' := Term.compare_eq_of_compareExact_eq _ _ c
  rcases gk with mk | ⟨K, x, rfl, fx⟩ <;> rcases gk' with mk' | ⟨K', x', rfl, fx'⟩
  · rw [← no.distinct _ mk _ mk' c']; exact h
  · obtain ⟨k₀, y, S, rfl⟩ := no.shape _ mk
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · obtain ⟨k₀, y, S, rfl⟩ := no.shape _ mk'
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · rw [Term.compare_cons, Ordering.then_eq_eq, Term.compare_atoms] at c'
    obtain ⟨cK, cx⟩ := c'
    have eK : K = K' := by simpa using cK
    subst eK
    rcases h with ⟨mk, -⟩ | ⟨K₁, x₁, e, hn, hd⟩
    · obtain ⟨k₀, y, S, e⟩ := no.shape _ mk; cases e
    · simp only [Term.cons.injEq, Term.atom.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine Or.inr ⟨_, x', rfl, hn, ?_⟩
      rw [← fieldC_congr (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (kindsCongr _ _ tlw)
        (fun f => FunA.funF f) fx fx' cx _ (by rw [← hn]; exact (gptW _ _ _ w).2.2)]
      exact hd

/-- Putting a key whose values are no smaller than a size keeps the seen set without values below it. -/
theorem goodB_put {S : List (Term × Term)} {t s : Nat} {k : Term} (gS : GoodB Nd L N exp S t) (le : s ≤ t)
    (gk : GKey Nd L N k) (hk : ∀ w, keyDen Nd L N exp k w → s ≤ sz w) :
    GoodB Nd L N exp (S ++ [(k, .atom "true")]) s := by
  intro e me k' gk' c w hw
  rcases mem_put_seen.mp me with rfl | me
  · exact hk w (keyDen_congr no gk' gk c hw)
  · exact Nat.le_trans le (gS e me k' gk' c w hw)

end


theorem valT_attach {E : Term → Prop} {A B : Type} {den : Term → B → Prop} {den' : Term → A → Prop} (vs : List A)
    (f : {x // x ∈ vs} → B) (h : ∀ x t, den t (f x) ↔ den' t x.1) :
    valT E den (vs.attach.map f) = valT E den' vs := by
  calc valT E den (vs.attach.map f) = valT E (fun a x => den a (f x)) vs.attach := valT_map _ _ _
    _ = valT E (fun a x => den' a x.1) vs.attach := valT_congr fun x _ t => h x t
    _ = valT E den' (vs.attach.map Subtype.val) := (valT_map _ _ _).symm
    _ = valT E den' vs := by rw [List.attach_map_subtype_val]

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term}

theorem point_tuple {w : GW} (h : (gptW (E0 Nd L N) Nd exp w).1.1 = "tuple") :
    ∃ vs, w.1 = .tup vs ∧
      (gptW (E0 Nd L N) Nd exp w).1.2.2.2 = valT (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) vs := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [gptW, gpoint] at h ⊢

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Nd L N exp)
include g no

/-- The components of a tuple value, below its size, evaluate the literals of the group as the tuple does. -/
theorem tuple_lift {w : GW} {vs : List GVal} (hv : w.1 = .tup vs) :
    ∃ v' : List (GWB (sz w)), ∀ t, TupleLit (E0 Nd L N) t →
      valT (ELd Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v' t =
        valT (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) vs t := by
  have wf : ∀ y ∈ vs, GVal.WF y := fun y my => w.2.comp (by rw [hv]; exact my)
  have small : ∀ y ∈ vs, sz (toW y) < sz w := fun y my => by
    simp only [sz, toW_val (wf y my), hv]
    exact GVal.sizeOf_comp (show GVal.Comp y (.tup vs) from my)
  refine ⟨vs.attach.map fun y => ⟨toW y.1, small y.1 y.2⟩, fun t ht => ?_⟩
  have e₁ : valT (ELd Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1)
      (vs.attach.map fun y => (⟨toW y.1, small y.1 y.2⟩ : GWB (sz w))) =
      valT (ELd Nd L N) (gdw (E0 Nd L N) Nd exp) (vs.map toW) := by
    rw [valT_attach (E := ELd Nd L N) (den := fun a (y : GWB (sz w)) => gdw (E0 Nd L N) Nd exp a y.1)
      (den' := fun a y => gdw (E0 Nd L N) Nd exp a (toW y)) vs (fun y => ⟨toW y.1, small y.1 y.2⟩)
      (fun _ _ => Iff.rfl)]
    exact (valT_map _ _ _).symm
  have e₂ : valT (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) vs =
      valT (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (vs.map toW) := by
    rw [valT_map]
    exact valT_congr fun y my a => by rw [gdw, toW_val (wf y my)]
  rw [e₁, e₂]
  have resp : ∀ (e e' : Term) (y : GW), ELd Nd L N e → ELd Nd L N e' → Term.compare (Term.fuel e e') e e' = .eq →
      gdw (E0 Nd L N) Nd exp e' y → gdw (E0 Nd L N) Nd exp e y := fun e e' y he he' c d => gdw_resp no he he' c y d
  have ht' : TupleLit (ELd Nd L N) t := by
    obtain ⟨k, tag, l, rfl, gt, el⟩ := ht
    exact ⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩
  have i₁ := valT_iffR resp ht' (v := vs.map toW)
  have i₂ := valT_iffR (E := E0 Nd L N) (fun e e' y he he' c d => resp e e' y (e0_eld he) (e0_eld he') c d) ht
    (v := vs.map toW)
  cases h₁ : valT (ELd Nd L N) (gdw (E0 Nd L N) Nd exp) (vs.map toW) t <;>
    cases h₂ : valT (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (vs.map toW) t <;> simp_all

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Nd L N exp)
include g no

theorem keyDen_kind {K₀ : String} {x : Term} {w : GW} (h : keyDen Nd L N exp (.cons (.atom K₀) x) w) :
    (gptW (E0 Nd L N) Nd exp w).1.1 = K₀ ∧ dn K₀ (some x) (gptW (E0 Nd L N) Nd exp w).1.2 = Bool.true := by
  rcases h with ⟨mk, -⟩ | ⟨K₁, x₁, e, hn, hd⟩
  · obtain ⟨k, y, S, e⟩ := no.shape _ mk; cases e
  · simp only [Term.cons.injEq, Term.atom.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hn, hd⟩

/-- A tuple walk under a seen set without the key of its field, whose keys hold no values smaller than a tuple of
the field below the sizes the checks are sound for, answers false. -/
theorem tuple_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd Nd L N) K') (dops : ElemDiff (ELd Nd L N) K')
    (IH : ∀ s < n, SoundAt Nd L N exp K' s) {x : Term} (fx : TField (E0 Nd L N) x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") x) e.1)
      (.cons (.atom "tuple") x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB Nd L N exp S t) {w : GW} (hw : keyDen Nd L N exp (.cons (.atom "tuple") x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 1 ≤ m) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (.atom "false") := by
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hw
  rw [tuple_empty_step fresh]
  have gk : GKey Nd L N (.cons (.atom "tuple") x) := Or.inr ⟨"tuple", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, fx⟩))))⟩
  have gS₂ := goodB_put no gS (Nat.le_trans le₁ le) gk fun w' h' => min₁ w' h'
  rcases fx with ⟨k, rfl⟩ | wx
  · exact tuple_walk_top_leaf _ _ _
  obtain ⟨hn, hd⟩ := keyDen_kind g no h₁
  obtain ⟨vs, hv, hρ⟩ := point_tuple hn
  obtain ⟨v', agree⟩ := tuple_lift g no hv
  have sem := soundB g no hK (IH (sz w₁) (by omega))
  have okLit : ∀ t, TLit (E0 Nd L N) t → TupleOk (ELd Nd L N) t := fun t ht => by
    obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
    exact ⟨⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩, nt⟩
  have ev : eval (valT (ELd Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v') x = Bool.true := by
    rw [eval_ext wx (ρ := valT (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) vs)
      fun t ht => agree t ht.1.1, ← hρ, ← denO_bdd tlit_not wx, ← dn_tuple]
    exact hd
  have f := tuple_bdd_false ops dops sem.toElemSound (m := m) (by omega) _ gS₂ wx okLit _ [] ⟨"open", [], rfl,
    Or.inl rfl, by simp⟩ (by simp) v' ⟨"open", [], rfl, InT.open_nil v'⟩ (by simp) ev
  simpa [Term.list] using f

end

end Elixir.STTDescrProofsTest.Nest
