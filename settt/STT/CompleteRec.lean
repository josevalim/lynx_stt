import STT.Complete
import STT.Unfold

/-!
# Completeness for recursive data types

The algorithm is complete for data types with positive guarded recursion (lists, trees,
mutually recursive types): if `A ⊆ B`, then with enough fuel the algorithm says so
(`subAlg_complete_rec`).

Termination comes from finiteness. Every type the algorithm explores is a Boolean combination of
the finitely many closed instances `U.tsub σ` of the subterms `U` of the input, where `σ` closes
the free variables by the enclosing `μ` types (`cl`). With pair components deduplicated, the
explored types come from a finite universe. The proof is then by induction on the number of
types of that universe not yet assumed empty in the memo: the witness argument of the
non-recursive case applies unchanged.
-/

namespace STT
namespace CompleteRec
open Ty Complete

/-! ## The closure -/

/-- The closed `μ` types for a stack of bodies, innermost first. -/
def envS : List Ty → Nat → Ty
  | [], _ => .empty
  | A :: E, 0 => (Ty.mu A).tsub (envS E)
  | _ :: E, X + 1 => envS E X

theorem envS_cons (A : Ty) (E : List Ty) :
    envS (A :: E) = cons ((Ty.mu A).tsub (envS E)) (envS E) := by
  funext X; cases X <;> rfl

theorem envS_drop : ∀ (E : List Ty) (X : Nat), envS E X = envS (E.drop X) 0
  | [], _ => by simp [envS]
  | _ :: _, 0 => rfl
  | _ :: E, X + 1 => envS_drop E X

theorem envS_closed : ∀ (E : List Ty), (∀ A ∈ E, A.rdt = true) → ∀ X, (envS E X).tfree 0 = true
  | [], _, _ => rfl
  | A :: E, h, 0 => by
    simp only [envS, tsub, tfree]
    exact tfree_tupN A (h A List.mem_cons_self) 1 (envS E)
      (envS_closed E fun B hB => h B (List.mem_cons_of_mem _ hB))
  | _ :: E, h, X + 1 => envS_closed E (fun B hB => h B (List.mem_cons_of_mem _ hB)) X

/-- The closed instances of the subterms of `U`, in the environment `E`. -/
def cl : List Ty → Ty → List Ty
  | E, .prod A B => (Ty.prod A B).tsub (envS E) :: (cl E A ++ cl E B)
  | E, .or A B => (Ty.or A B).tsub (envS E) :: (cl E A ++ cl E B)
  | E, .not A => (Ty.not A).tsub (envS E) :: cl E A
  | E, .mu A => (Ty.mu A).tsub (envS E) :: cl (A :: E) A
  | E, U => [U.tsub (envS E)]

theorem head_mem_cl (E : List Ty) (U : Ty) : U.tsub (envS E) ∈ cl E U := by
  cases U <;> simp [cl]

/-- Every frame of the environment is a `μ` whose closure is in `Cl`. -/
def Frames (Cl : List Ty) : List Ty → Prop
  | [] => True
  | A :: E => (Ty.mu A).rdt = true ∧ (Ty.mu A).tfree E.length = true ∧
      (∀ S ∈ cl E (.mu A), S ∈ Cl) ∧ Frames Cl E

theorem Frames.drop {Cl : List Ty} : ∀ {E : List Ty} (X : Nat), Frames Cl E → Frames Cl (E.drop X)
  | [], _, h => by simp [Frames] at *
  | _ :: _, 0, h => h
  | _ :: _, X + 1, h => Frames.drop X h.2.2.2

theorem Frames.bodies {Cl : List Ty} : ∀ {E : List Ty}, Frames Cl E → ∀ A ∈ E, A.rdt = true
  | [], _, _, h => nomatch h
  | B :: E, h, A, hA => by
    rcases List.mem_cons.1 hA with rfl | hA
    · have := h.1; simp only [rdt, Bool.and_eq_true] at this; exact this.1.1
    · exact Frames.bodies h.2.2.2 A hA

/-- A subterm `U` in the environment `E` is reachable from the input. -/
def Reach (Cl : List Ty) (U : Ty) (E : List Ty) : Prop :=
  U.rdt = true ∧ U.tfree E.length = true ∧ Frames Cl E ∧ ∀ S ∈ cl E U, S ∈ Cl

/-! ## The measure of unfolding -/

/-- Boolean height, where a variable counts the unfolding of its `μ` (values `v`). -/
def mh : List Nat → Ty → Nat
  | v, .or A B => max (mh v A) (mh v B) + 1
  | v, .not A => mh v A + 1
  | v, .mu A => mh (0 :: v) A + 1
  | v, .tvar X => v.getD X 0 + 1
  | _, _ => 1

/-- The unfolding measure of each frame. -/
def vals : List Ty → List Nat
  | [] => []
  | A :: E => (mh (0 :: vals E) A + 1) :: vals E

theorem mh_pos (v : List Nat) (U : Ty) : 1 ≤ mh v U := by
  cases U <;> simp [mh]

/-- The measure ignores the value of a guarded variable. -/
theorem mh_congr : ∀ (U : Ty) (k : Nat) (v w : List Nat), (∀ i, i ≠ k → v.getD i 0 = w.getD i 0) →
    U.grd k = true → mh v U = mh w U := by
  intro U
  induction U with
  | tvar X =>
    intro k v w h hg
    simp only [grd, bne_iff_ne, ne_eq] at hg
    simp only [mh]; rw [h X hg]
  | or A B iha ihb =>
    intro k v w h hg
    simp only [grd, Bool.and_eq_true] at hg
    simp [mh, iha k v w h hg.1, ihb k v w h hg.2]
  | not A ih => intro k v w h hg; simp [mh, ih k v w h hg]
  | mu A ih =>
    intro k v w h hg
    simp only [mh]
    rw [ih (k + 1) (0 :: v) (0 :: w) (fun i hi => by
      cases i with
      | zero => rfl
      | succ i => exact h i (by omega)) hg]
  | _ => intros; rfl

theorem vals_drop : ∀ (E : List Ty) (X : Nat) (A : Ty) (E' : List Ty), E.drop X = A :: E' →
    (vals E).getD X 0 = mh (0 :: vals E') A + 1
  | [], _, _, _, h => by simp at h
  | B :: E, 0, A, E', h => by simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | B :: E, X + 1, A, E', h => by
    simp only [List.drop_succ_cons] at h
    simp only [vals, List.getD_cons_succ]
    exact vals_drop E X A E' h

/-! ## Normal forms stay in the closure -/

/-- The literals of a normal form are kinded leaves whose pair components are in `Cl`. -/
def LitsOK (Cl : List Ty) (d : List Clause) : Prop :=
  ∀ c ∈ d, ∀ l ∈ c, l.ty.kleaf = true ∧ ∀ B C, l.ty = .prod B C → B ∈ Cl ∧ C ∈ Cl

theorem LitsOK.append {Cl : List Ty} {a b : List Clause} (ha : LitsOK Cl a) (hb : LitsOK Cl b) :
    LitsOK Cl (a ++ b) := fun c hc =>
  (List.mem_append.1 hc).elim (ha c) (hb c)

theorem LitsOK.cross {Cl : List Ty} {a b : List Clause} (ha : LitsOK Cl a) (hb : LitsOK Cl b) :
    LitsOK Cl (STT.cross a b) := by
  intro c hc l hl
  simp only [STT.cross, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
  rcases List.mem_append.1 hl with hl | hl
  · exact ha c₁ hc₁ l hl
  · exact hb c₂ hc₂ l hl

/-- Unfolding a frame. -/
theorem dnf_mu {n : Nat} {p : Bool} {A : Ty} {E : List Ty} (hA : (Ty.mu A).rdt = true)
    (hE : ∀ B ∈ E, B.rdt = true) :
    dnf (n + 1) p ((Ty.mu A).tsub (envS E)) = dnf n p (A.tsub (envS (A :: E))) := by
  simp only [rdt, Bool.and_eq_true] at hA
  obtain ⟨⟨hr, hp⟩, -⟩ := hA
  have hσ := envS_closed E hE
  have hpol : (A.tsub (tup (envS E))).pol true 0 = true := pol_tupN A hr 0 true (envS E) hσ hp
  have hP : ((Ty.mu A).tsub (envS E)).tfree 0 = true := envS_closed (A :: E)
    (fun B hB => (List.mem_cons.1 hB).elim (fun e => e ▸ hr) (hE B)) 0
  simp only [tsub] at hP ⊢
  simp only [dnf, hpol, ite_true]
  rw [open1_tup hr hσ hP, envS_cons]
  rfl

theorem dnf_reach (Cl : List Ty) : ∀ (n : Nat) (U : Ty) (E : List Ty) (p : Bool), Reach Cl U E →
    mh (vals E) U ≤ n → ∃ d, dnf n p (U.tsub (envS E)) = some d ∧ LitsOK Cl d := by
  intro n
  induction n with
  | zero => intro U E p _ h; have := mh_pos (vals E) U; omega
  | succ n ih =>
    intro U E p ⟨hr, hf, hF, hcl⟩ hm
    have leaf : ∀ (U : Ty), U.kleaf = true → (∀ B C, U = .prod B C → B ∈ Cl ∧ C ∈ Cl) →
        LitsOK Cl [[if p then .pos U else .neg U]] := by
      intro U hk hc c hc' l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      subst hc'
      cases p <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;> subst hl <;> exact ⟨hk, hc⟩
    cases U with
    | or A B =>
      simp only [rdt, tfree, Bool.and_eq_true] at hr hf
      simp only [mh] at hm
      have hA : Reach Cl A E := ⟨hr.1, hf.1, hF, fun S hS => hcl S (by simp [cl, hS])⟩
      have hB : Reach Cl B E := ⟨hr.2, hf.2, hF, fun S hS => hcl S (by simp [cl, hS])⟩
      obtain ⟨a, ha, la⟩ := ih A E p hA (by omega)
      obtain ⟨b, hb, lb⟩ := ih B E p hB (by omega)
      cases p
      · exact ⟨_, by simp [tsub, dnf, ha, hb], la.cross lb⟩
      · exact ⟨_, by simp [tsub, dnf, ha, hb], la.append lb⟩
    | not A =>
      simp only [rdt, tfree] at hr hf
      simp only [mh] at hm
      obtain ⟨a, ha, la⟩ := ih A E (!p) ⟨hr, hf, hF, fun S hS => hcl S (by simp [cl, hS])⟩ (by omega)
      exact ⟨a, by cases p <;> simpa [tsub, dnf] using ha, la⟩
    | empty =>
      cases p
      · exact ⟨_, rfl, fun c hc l hl => by simp at hc; subst hc; cases hl⟩
      · exact ⟨_, rfl, fun c hc => by simp at hc⟩
    | prod A B =>
      refine ⟨_, by cases p <;> rfl, leaf _ rfl fun B' C' e => ?_⟩
      simp only [tsub, Ty.prod.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hcl _ (by simp [cl, head_mem_cl]), hcl _ (by simp [cl, head_mem_cl])⟩
    | arr A B =>
      obtain ⟨rfl, rfl⟩ := rdt_arr hr
      exact ⟨_, by cases p <;> rfl, leaf _ rfl fun _ _ e => by simp [tsub] at e⟩
    | mu A =>
      simp only [mh] at hm
      rw [dnf_mu hr hF.bodies]
      refine ih A (A :: E) p ⟨?_, ?_, ⟨hr, hf, fun S hS => hcl S hS, hF⟩, fun S hS => hcl S (by simp [cl, hS])⟩ ?_
      · simp only [rdt, Bool.and_eq_true] at hr; exact hr.1.1
      · simpa [tfree] using hf
      · have hg : A.grd 0 = true := by simp only [rdt, Bool.and_eq_true] at hr; exact hr.2
        simp only [vals]
        rw [mh_congr A 0 _ (0 :: vals E) (fun i hi => by cases i with | zero => omega | succ i => rfl) hg]
        omega
    | tvar X =>
      simp only [tfree, decide_eq_true_eq] at hf
      obtain ⟨A, E', hd⟩ : ∃ A E', E.drop X = A :: E' := by
        cases h : E.drop X with
        | nil => simp at h; omega
        | cons A E' => exact ⟨A, E', rfl⟩
      have hF' := hF.drop X
      rw [hd] at hF'
      obtain ⟨hmu, hmf, hmcl, hF''⟩ := hF'
      simp only [tsub]
      rw [envS_drop, hd]
      show ∃ d, dnf (n + 1) p ((Ty.mu A).tsub (envS E')) = some d ∧ LitsOK Cl d
      rw [dnf_mu hmu hF''.bodies]
      simp only [mh] at hm
      rw [vals_drop E X A E' hd] at hm
      refine ih A (A :: E') p ⟨?_, ?_, ⟨hmu, hmf, hmcl, hF''⟩, fun S hS => hmcl S (by simp [cl, hS])⟩ ?_
      · simp only [rdt, Bool.and_eq_true] at hmu; exact hmu.1.1
      · simpa [tfree] using hmf
      · have hg : A.grd 0 = true := by simp only [rdt, Bool.and_eq_true] at hmu; exact hmu.2
        simp only [vals]
        rw [mh_congr A 0 _ (0 :: vals E') (fun i hi => by cases i with | zero => omega | succ i => rfl) hg]
        omega
    | big => simp [rdt] at hr
    | sing => simp [rdt] at hr
    | el => simp [rdt] at hr
    | val => simp [rdt] at hr
    | _ => exact ⟨_, by cases p <;> rfl, leaf _ rfl fun _ _ e => by simp [tsub] at e⟩

theorem reach_of_mem {Cl : List Ty} : ∀ (U : Ty) (E : List Ty), Reach Cl U E →
    ∀ S ∈ cl E U, ∃ U' E', S = U'.tsub (envS E') ∧ Reach Cl U' E' := by
  intro U
  induction U with
  | prod A B iha ihb | or A B iha ihb =>
    intro E hR S hS
    obtain ⟨hr, hf, hF, hcl⟩ := hR
    simp only [rdt, tfree, Bool.and_eq_true] at hr hf
    simp only [cl, List.mem_cons, List.mem_append] at hS
    rcases hS with rfl | hS | hS
    · exact ⟨_, E, rfl, ⟨by simp [rdt, hr], by simp [tfree, hf], hF, hcl⟩⟩
    · exact iha E ⟨hr.1, hf.1, hF, fun S hS => hcl S (by simp [cl, hS])⟩ S hS
    · exact ihb E ⟨hr.2, hf.2, hF, fun S hS => hcl S (by simp [cl, hS])⟩ S hS
  | not A ih =>
    intro E hR S hS
    obtain ⟨hr, hf, hF, hcl⟩ := hR
    simp only [cl, List.mem_cons] at hS
    rcases hS with rfl | hS
    · exact ⟨_, E, rfl, ⟨hr, hf, hF, hcl⟩⟩
    · exact ih E ⟨hr, hf, hF, fun S hS => hcl S (by simp [cl, hS])⟩ S hS
  | mu A ih =>
    intro E hR S hS
    obtain ⟨hr, hf, hF, hcl⟩ := hR
    simp only [cl, List.mem_cons] at hS
    rcases hS with rfl | hS
    · exact ⟨_, E, rfl, ⟨hr, hf, hF, hcl⟩⟩
    · refine ih (A :: E) ⟨?_, by simpa [tfree] using hf, ⟨hr, hf, hcl, hF⟩,
        fun S hS => hcl S (by simp [cl, hS])⟩ S hS
      simp only [rdt, Bool.and_eq_true] at hr; exact hr.1.1
  | _ =>
    intro E hR S hS
    simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hS
    exact ⟨_, E, hS, hR⟩

/-! ## The finite universe of goals -/

/-- All lists without duplicates of elements of `l`. -/
def nl (l : List Ty) : List (List Ty) :=
  [] :: l.attach.flatMap fun ⟨a, _⟩ => (nl (l.erase a)).map (a :: ·)
termination_by l.length
decreasing_by
  have := List.length_erase_of_mem ‹a ∈ l›
  have := List.length_pos_of_mem ‹a ∈ l›
  omega

theorem mem_nl : ∀ (L l : List Ty), L.Nodup → (∀ x ∈ L, x ∈ l) → L ∈ nl l := by
  intro L
  induction L with
  | nil => intro l _ _; rw [nl]; exact List.mem_cons_self
  | cons a L ih =>
    intro l hn hs
    rw [List.nodup_cons] at hn
    have ha : a ∈ l := hs a List.mem_cons_self
    have hL : L ∈ nl (l.erase a) := ih _ hn.2 fun x hx =>
      (List.mem_erase_of_ne (fun e => hn.1 (by rw [← e]; exact hx))).2 (hs x (List.mem_cons_of_mem _ hx))
    rw [nl]
    refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_map.2 ⟨L, hL, rfl⟩

theorem nodup_dedupT : ∀ (l : List Ty), (dedupT l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    have ih := nodup_dedupT l
    simp only [dedupT, List.foldr_cons] at ih ⊢
    unfold List.insert
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.2 ⟨by simpa using h, ih⟩

def XT (L₁ L₂ : List Ty) : Ty := .and (bigAnd L₁) (.not (bigOr L₂))

def univ (T : Ty) : List Ty :=
  T :: (nl (cl [] T)).flatMap fun L₁ => (nl (cl [] T)).map fun L₂ => XT L₁ L₂

theorem XT_mem_univ {T : Ty} {L₁ L₂ : List Ty} (h₁ : ∀ x ∈ L₁, x ∈ cl [] T)
    (h₂ : ∀ x ∈ L₂, x ∈ cl [] T) : XT (dedupT L₁) (dedupT L₂) ∈ univ T := by
  refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, mem_nl _ _ (nodup_dedupT L₁)
    (fun x hx => h₁ x (mem_dedupT.1 hx)), List.mem_map.2 ⟨_, mem_nl _ _ (nodup_dedupT L₂)
    (fun x hx => h₂ x (mem_dedupT.1 hx)), rfl⟩⟩)

/-- The goals not yet assumed empty. -/
def unexplored (U M : List Ty) : Nat := (U.filter fun G => !M.contains G).length

theorem filter_le {p q : Ty → Bool} (hpq : ∀ x, q x = true → p x = true) :
    ∀ (l : List Ty), (l.filter q).length ≤ (l.filter p).length
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := filter_le hpq l
    by_cases hqa : q a = true
    · simp only [List.filter_cons, hqa, hpq a hqa, if_true, List.length_cons]; omega
    · by_cases hpa : p a = true
      · simp only [List.filter_cons, hqa, hpa, if_true, List.length_cons]; simp; omega
      · simp only [List.filter_cons, hqa, hpa]; simp; omega

theorem filter_lt {p q : Ty → Bool} (hpq : ∀ x, q x = true → p x = true) :
    ∀ {l : List Ty} {x : Ty}, x ∈ l → p x = true → q x = false →
      (l.filter q).length < (l.filter p).length
  | [], _, h, _, _ => nomatch h
  | a :: l, x, hx, hp, hq => by
    rcases List.mem_cons.1 hx with rfl | hx
    · have := filter_le hpq l
      simp only [List.filter_cons, hp, hq, if_true, List.length_cons]; simp; omega
    · have ih := filter_lt hpq hx hp hq
      by_cases hqa : q a = true
      · simp only [List.filter_cons, hqa, hpq a hqa, if_true, List.length_cons]; omega
      · by_cases hpa : p a = true
        · simp only [List.filter_cons, hqa, hpa, if_true, List.length_cons]; simp; omega
        · simp only [List.filter_cons, hqa, hpa]; simp; omega

theorem unexplored_lt {U M : List Ty} {G : Ty} (hG : G ∈ U) (hM : M.contains G = false) :
    unexplored U (G :: M) < unexplored U M := by
  refine filter_lt (fun x h => ?_) hG (by simpa using hM) (by simp)
  simp only [List.contains_cons, Bool.not_or, Bool.and_eq_true] at h
  exact h.2

/-! ## Normal forms of goals -/

/-- Boolean combinations of members of `Cl`. -/
inductive BO (Cl : List Ty) : Ty → Prop
  | el {S : Ty} : S ∈ Cl → BO Cl S
  | or {A B : Ty} : BO Cl A → BO Cl B → BO Cl (.or A B)
  | not {A : Ty} : BO Cl A → BO Cl (.not A)
  | empty : BO Cl .empty

theorem BO.and {Cl : List Ty} {A B : Ty} (ha : BO Cl A) (hb : BO Cl B) : BO Cl (Ty.and A B) :=
  .not (.or (.not ha) (.not hb))

theorem BO.bigAnd {Cl : List Ty} : ∀ {L : List Ty}, (∀ x ∈ L, x ∈ Cl) → BO Cl (STT.bigAnd L)
  | [], _ => .not .empty
  | [A], h => .el (h A List.mem_cons_self)
  | A :: B :: L, h => BO.and (.el (h A List.mem_cons_self)) (BO.bigAnd fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem BO.bigOr {Cl : List Ty} : ∀ {L : List Ty}, (∀ x ∈ L, x ∈ Cl) → BO Cl (STT.bigOr L)
  | [], _ => .empty
  | [A], h => .el (h A List.mem_cons_self)
  | A :: B :: L, h => .or (.el (h A List.mem_cons_self)) (BO.bigOr fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem dnf_BO {Cl : List Ty} (h : ∀ S ∈ Cl, ∀ p, ∃ f d, dnf f p S = some d ∧ LitsOK Cl d) :
    ∀ {G : Ty}, BO Cl G → ∀ p, ∃ f d, dnf f p G = some d ∧ LitsOK Cl d := by
  intro G hG
  induction hG with
  | el hS => exact h _ hS
  | or _ _ iha ihb =>
    intro p
    obtain ⟨fa, a, ha, la⟩ := iha p
    obtain ⟨fb, b, hb, lb⟩ := ihb p
    have ha' := dnf_mono' ha (Nat.le_max_left fa fb)
    have hb' := dnf_mono' hb (Nat.le_max_right fa fb)
    cases p
    · exact ⟨max fa fb + 1, _, by simp [dnf, ha', hb'], la.cross lb⟩
    · exact ⟨max fa fb + 1, _, by simp [dnf, ha', hb'], la.append lb⟩
  | not _ ih =>
    intro p
    obtain ⟨f, d, hd, ld⟩ := ih (!p)
    exact ⟨f + 1, d, by cases p <;> simpa [dnf] using hd, ld⟩
  | empty =>
    intro p
    cases p
    · exact ⟨1, _, rfl, fun c hc l hl => by simp at hc; subst hc; cases hl⟩
    · exact ⟨1, _, rfl, fun c hc => by simp at hc⟩

theorem dnf_cl {T : Ty} (hT : T.rdt = true) (hT0 : T.tfree 0 = true) :
    ∀ S ∈ cl [] T, ∀ p, ∃ f d, dnf f p S = some d ∧ LitsOK (cl [] T) d := by
  intro S hS p
  obtain ⟨U, E, rfl, hR⟩ := reach_of_mem T [] ⟨hT, hT0, trivial, fun _ h => h⟩ S hS
  obtain ⟨d, hd, ld⟩ := dnf_reach _ _ U E p hR (Nat.le_refl _)
  exact ⟨_, d, hd, ld⟩

theorem self_mem_cl {T : Ty} (hT0 : T.tfree 0 = true) : T ∈ cl [] T := by
  have := head_mem_cl [] T
  rwa [tsub_tfree T 0 _ hT0 (fun _ h => absurd h (Nat.not_lt_zero _))] at this

/-! ## Completeness -/

theorem complete_rec {ρ : Env} {η : TEnv} (hη : ∀ X, Closed (η X)) {T : Ty} (hT : T.rdt = true)
    (hT0 : T.tfree 0 = true) : ∀ (k : Nat) (M : List Ty) (G : Ty), unexplored (univ T) M ≤ k →
      G ∈ univ T → BO (cl [] T) G → (∀ v, ¬den G ρ η v) → ∃ f, emp f M G = true := by
  intro k
  induction k with
  | zero =>
    intro M G hk hG _ _
    by_cases hm : M.contains G = true
    · exact ⟨1, by rw [emp]; simp only [Bool.or_eq_true]; exact .inl hm⟩
    · have := unexplored_lt hG (by simpa using hm); omega
  | succ k ih =>
    intro M G hk hG hBO hE
    by_cases hm : M.contains G = true
    · exact ⟨1, by rw [emp]; simp only [Bool.or_eq_true]; exact .inl hm⟩
    have hk' : unexplored (univ T) (G :: M) ≤ k := by
      have := unexplored_lt hG (by simpa using hm); omega
    obtain ⟨f₀, d, hd, hlits⟩ := dnf_BO (dnf_cl hT hT0) hBO true
    have hcE : ∀ c ∈ d, ∀ v, ¬Clause.den ρ η v c := fun c hc v hv =>
      hE v (by
        have := (dnf_sound _ _ _ _ hd ρ η hη v).1 ⟨c, hc, hv⟩
        simpa [polDen] using this)
    have hc : ∀ c ∈ d, ∃ f, clauseEmpty (emp f (G :: M)) (fun A B => emp f [] (.and A (.not B))) c = true := by
      intro c hcd
      have hl : ∀ l ∈ c, l.ty.kleaf = true := fun l hl => (hlits c hcd l hl).1
      have hE' := hcE c hcd
      have comp : ∀ A B, ((A, B) ∈ prodPos c ∨ (A, B) ∈ prodNeg c) → A ∈ cl [] T ∧ B ∈ cl [] T := by
        intro A B h
        rcases h with h | h
        all_goals
          simp only [prodPos, prodNeg, List.mem_filterMap] at h
          obtain ⟨l, hl', e⟩ := h
          cases l <;> rename_i U <;> cases U <;> simp at e
          obtain ⟨rfl, rfl⟩ := e
          exact (hlits c hcd _ hl').2 _ _ rfl
      have hA : emptyAtom c = true := Classical.byContradiction fun h => by
        obtain ⟨v, hv⟩ := atom_witness (ρ := ρ) (η := η) hl (by simpa using h); exact hE' v hv
      have hI : emptyInt c = true := Classical.byContradiction fun h => by
        obtain ⟨v, hv⟩ := int_witness (ρ := ρ) (η := η) hl (by simpa using h); exact hE' v hv
      have hS : emptySet c = true := Classical.byContradiction fun h => by
        obtain ⟨v, hv⟩ := set_witness (ρ := ρ) (η := η) hl (by simpa using h); exact hE' v hv
      obtain ⟨fp, hp⟩ : ∃ f, emptyProd (emp f (G :: M)) c = true := by
        by_cases hconf : conflict .prod c = true
        · exact ⟨0, by simp [emptyProd, hconf]⟩
        · have hconf' : conflict .prod c = false := by simpa using hconf
          have hsrs : ∀ sr ∈ splits (prodNeg c),
              ∃ f, emp f (G :: M) (X₁ c sr) = true ∨ emp f (G :: M) (X₂ c sr) = true := by
            intro sr hsr
            have hsub := splits_sub hsr
            have m₁ : ∀ x ∈ (prodPos c).map Prod.fst, x ∈ cl [] T := by
              intro x hx; obtain ⟨⟨A, B⟩, hm, rfl⟩ := List.mem_map.1 hx; exact (comp A B (.inl hm)).1
            have m₂ : ∀ x ∈ sr.1.map Prod.fst, x ∈ cl [] T := by
              intro x hx; obtain ⟨⟨A, B⟩, hm, rfl⟩ := List.mem_map.1 hx
              exact (comp A B (.inr (hsub.1 _ hm))).1
            have m₃ : ∀ x ∈ (prodPos c).map Prod.snd, x ∈ cl [] T := by
              intro x hx; obtain ⟨⟨A, B⟩, hm, rfl⟩ := List.mem_map.1 hx; exact (comp A B (.inl hm)).2
            have m₄ : ∀ x ∈ sr.2.map Prod.snd, x ∈ cl [] T := by
              intro x hx; obtain ⟨⟨A, B⟩, hm, rfl⟩ := List.mem_map.1 hx
              exact (comp A B (.inr (hsub.2 _ hm))).2
            have u₁ : X₁ c sr ∈ univ T := XT_mem_univ m₁ m₂
            have u₂ : X₂ c sr ∈ univ T := XT_mem_univ m₃ m₄
            have b₁ : BO (cl [] T) (X₁ c sr) := BO.and (BO.bigAnd fun x hx => m₁ x (mem_dedupT.1 hx))
              (.not (BO.bigOr fun x hx => m₂ x (mem_dedupT.1 hx)))
            have b₂ : BO (cl [] T) (X₂ c sr) := BO.and (BO.bigAnd fun x hx => m₃ x (mem_dedupT.1 hx))
              (.not (BO.bigOr fun x hx => m₄ x (mem_dedupT.1 hx)))
            by_cases e₁ : ∃ a, den (X₁ c sr) ρ η a
            · by_cases e₂ : ∃ b, den (X₂ c sr) ρ η b
              · obtain ⟨a, ha⟩ := e₁; obtain ⟨b, hb⟩ := e₂
                exact (hE' _ (prod_witness hl hconf' hsr ha hb)).elim
              · obtain ⟨f, hf⟩ := ih (G :: M) _ hk' u₂ b₂ fun v hv => e₂ ⟨v, hv⟩
                exact ⟨f, .inr hf⟩
            · obtain ⟨f, hf⟩ := ih (G :: M) _ hk' u₁ b₁ fun v hv => e₁ ⟨v, hv⟩
              exact ⟨f, .inl hf⟩
          obtain ⟨f, hf⟩ := fuel_all
            (P := fun f sr => emp f (G :: M) (X₁ c sr) = true ∨ emp f (G :: M) (X₂ c sr) = true)
            (fun f g sr h hfg => h.elim (fun h => .inl (emp_mono' h hfg)) (fun h => .inr (emp_mono' h hfg)))
            (splits (prodNeg c)) hsrs
          refine ⟨f, ?_⟩
          simp only [emptyProd, Bool.or_eq_true, List.all_eq_true]
          exact .inr fun sr hsr => hf sr hsr
      obtain ⟨ff, hfn⟩ : ∃ f, emptyFun (fun A B => emp f [] (.and A (.not B))) c = true := by
        by_cases hconf : conflict .fn c = true
        · exact ⟨0, by simp [emptyFun, hconf]⟩
        · by_cases hn : arrNeg c = []
          · obtain ⟨v, hv⟩ := fn_witness (ρ := ρ) (η := η) hl (by simpa using hconf) hn
            exact (hE' v hv).elim
          · exact fn_fuel hl hn
      refine ⟨max fp ff, ?_⟩
      simp only [clauseEmpty, Bool.or_eq_true, Bool.and_eq_true]
      exact .inr ⟨⟨⟨⟨hA, hI⟩, emptyProd_mono (fun X h => emp_mono' h (Nat.le_max_left _ _)) hp⟩,
        emptyFun_mono (fun A B h => emp_mono' h (Nat.le_max_right _ _)) hfn⟩, hS⟩
    obtain ⟨F, hF⟩ := fuel_all
      (P := fun f c => clauseEmpty (emp f (G :: M)) (fun A B => emp f [] (.and A (.not B))) c = true)
      (fun f g c h hfg => clauseEmpty_mono (fun X h => emp_mono' h hfg) (fun A B h => emp_mono' h hfg) h)
      d hc
    refine ⟨max F f₀ + 1, ?_⟩
    rw [emp, dnf_mono' hd (Nat.le_max_right _ _)]
    simp only [Bool.or_eq_true, List.all_eq_true]
    exact .inr fun c hcd => clauseEmpty_mono (fun X h => emp_mono' h (Nat.le_max_left _ _))
      (fun A B h => emp_mono' h (Nat.le_max_left _ _)) (hF c hcd)

end CompleteRec

/-- **Completeness for recursive data types.** For closed data types with positive guarded
recursion, if `A ⊆ B` then the algorithm says so, given enough fuel. -/
theorem subAlg_complete_rec {A B : Ty} (hA : A.rdt = true) (hB : B.rdt = true)
    (hA0 : A.tfree 0 = true) (hB0 : B.tfree 0 = true) (ρ : Env)
    (h : ∀ v, den A ρ η₀ v → den B ρ η₀ v) : ∃ n, subAlgF n A B = true := by
  have hT : (Ty.and A (.not B)).rdt = true := by simp [Ty.and, Ty.rdt, hA, hB]
  have hT0 : (Ty.and A (.not B)).tfree 0 = true := by simp [Ty.and, Ty.tfree, hA0, hB0]
  exact CompleteRec.complete_rec η₀_closed hT hT0 _ [] _ (Nat.le_refl _) List.mem_cons_self
    (.el (CompleteRec.self_mem_cl hT0)) fun v hv => by
      rw [den_and] at hv; exact hv.2 (h v hv.1)

end STT
