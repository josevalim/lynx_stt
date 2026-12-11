module

public import Erlang.program
public import MapKind
public import RecNest

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Values of recursive types: finite trees of bitmap points, atoms, tuples, lists, maps, and functions given by
finitely many rows. Types denote sets of values by recursion on the values; nodes denote what their expansions
denote. -/

inductive GVal where
  | bit (i : Nat)
  | atm (a : Term)
  | tup (vs : List GVal)
  | lst (xs : List GVal) (last : GVal)
  | mp (fs : List (MKey × GVal))
  | fn (n : Nat) (g : List (List (Option GVal) × Option GVal))

namespace GVal

/-- The values a value holds directly. -/
def Comp (w v : GVal) : Prop :=
  match v with
  | .bit _ => False
  | .atm _ => False
  | .tup vs => w ∈ vs
  | .lst xs last => w ∈ xs ∨ w = last
  | .mp fs => ∃ k, (k, w) ∈ fs
  | .fn _ g => ∃ r ∈ g, some w ∈ r.1 ∨ r.2 = some w

theorem sizeOf_comp {w v : GVal} (h : Comp w v) : sizeOf w < sizeOf v := by
  cases v with
  | bit _ => exact h.elim
  | atm _ => exact h.elim
  | tup vs => have := List.sizeOf_lt_of_mem (show w ∈ vs from h); simp; omega
  | lst xs last =>
    rcases (show w ∈ xs ∨ w = last from h) with h | rfl
    · have := List.sizeOf_lt_of_mem h; simp; omega
    · simp; omega
  | mp fs =>
    obtain ⟨k, h⟩ := (show ∃ k, (k, w) ∈ fs from h)
    have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega
  | fn n g =>
    obtain ⟨r, mr, h⟩ := (show ∃ r ∈ g, some w ∈ r.1 ∨ r.2 = some w from h)
    have hr := List.sizeOf_lt_of_mem mr
    obtain ⟨as, o⟩ := r
    rcases h with h | h
    · have := List.sizeOf_lt_of_mem h; simp at this hr ⊢; omega
    · simp at h; subst h; simp at hr ⊢; omega

end GVal

open Classical in
/-- The map from keys to values of a map value. -/
noncomputable def gmw (fs : List (MKey × GVal)) : MW GVal := fun k => (fs.find? fun e => decide (e.1 = k)).map Prod.snd

section
variable (E : Term → Prop) (Nd : List Term) (exp : Term → Term)

open Classical in
/-- What types unfold to: nodes of the group to their expansions. -/
noncomputable def gunf (a : Term) : Term := if a ∈ Nd then exp a else a

/-- A type holds a point of the field `name`. -/
def dnPt (a : Term) (name : String) (p : Point) : Prop :=
  gunf Nd exp a = .atom "term" ∨ ∃ X, gunf Nd exp a = .map X ∧ dn name (mapLookup X (.atom name)) p = Bool.true

open Classical in
/-- The point of a value, given what types its components belong to. -/
noncomputable def gpoint (den : Term → GVal → Prop) : GVal → String × Point
  | .bit i => ("bitmap", (i, .nil, fun _ => Bool.false))
  | .atm t => ("atom", (0, t, fun _ => Bool.false))
  | .tup vs => ("tuple", (0, .nil, valT E den vs))
  | .lst xs last => ("list", (0, .nil, valL E den ⟨xs, last⟩))
  | .mp fs => ("map", (0, .nil, valM E den (gmw fs)))
  | .fn n g => ("fun", (0, .integer n, valF E den g))

/-- Types a value belongs to, by recursion on the value: its components belong to types by the same definition. -/
noncomputable def gden (v : GVal) (a : Term) : Prop :=
  dnPt Nd exp a (gpoint E (fun a' w => ∃ _ : GVal.Comp w v, gden w a') v).1
    (gpoint E (fun a' w => ∃ _ : GVal.Comp w v, gden w a') v).2
termination_by sizeOf v
decreasing_by all_goals (rename_i h; exact GVal.sizeOf_comp h)

end


/-! The semantics of literals use the membership of values only for the values they hold. -/

section
variable {V : Type} {E : Term → Prop} {den den' : Term → V → Prop}

theorem inT_congr {c : Bool} : ∀ {l : List Term} {vs : List V}, (∀ w ∈ vs, ∀ t, den t w ↔ den' t w) →
    (InT den c l vs ↔ InT den' c l vs)
  | [], [], _ => Iff.rfl
  | [], _ :: _, _ => Iff.rfl
  | _ :: _, [], _ => Iff.rfl
  | e :: es, x :: xs, h => by
    simp only [InT]
    rw [h x List.mem_cons_self e, inT_congr fun w m => h w (List.mem_cons_of_mem _ m)]

theorem valT_congr {vs : List V} (h : ∀ w ∈ vs, ∀ t, den t w ↔ den' t w) : valT E den vs = valT E den' vs := by
  funext t
  simp only [valT, LitSem]
  congr 1
  apply propext
  constructor <;> rintro ⟨t', c, tl, k, tag, l, e, hin⟩ <;>
    exact ⟨t', c, tl, k, tag, l, e, by first | exact (inT_congr h).mp hin | exact (inT_congr h).mpr hin⟩

theorem valL_congr {v : LV V} (h : ∀ w, (w ∈ v.xs ∨ w = v.last) → ∀ t, den t w ↔ den' t w) :
    valL E den v = valL E den' v := by
  funext t
  simp only [valL, LLitSem]
  congr 1
  apply propext
  constructor <;> rintro ⟨t', c, ll, k, a, b, e, hx, hl⟩
  · exact ⟨t', c, ll, k, a, b, e, fun x m => (h x (Or.inl m) a).mp (hx x m), (h _ (Or.inr rfl) b).mp hl⟩
  · exact ⟨t', c, ll, k, a, b, e, fun x m => (h x (Or.inl m) a).mpr (hx x m), (h _ (Or.inr rfl) b).mpr hl⟩

theorem fieldSem_congr {f : Term} {o : Option V} (h : ∀ x, o = some x → ∀ t, den t x ↔ den' t x) :
    FieldSem den f o ↔ FieldSem den' f o := by
  simp only [FieldSem]
  constructor <;> rintro ⟨t, opt, e, hn | ⟨x, ex, hx⟩⟩
  · exact ⟨t, opt, e, Or.inl hn⟩
  · exact ⟨t, opt, e, Or.inr ⟨x, ex, (h x ex t).mp hx⟩⟩
  · exact ⟨t, opt, e, Or.inl hn⟩
  · exact ⟨t, opt, e, Or.inr ⟨x, ex, (h x ex t).mpr hx⟩⟩

theorem tagSem_congr {tag : Term} {kind : String} {o : Option V} (h : ∀ x, o = some x → ∀ t, den t x ↔ den' t x) :
    TagSem den tag kind o ↔ TagSem den' tag kind o := by
  unfold TagSem
  split
  · exact Iff.rfl
  · exact fieldSem_congr h

theorem fSem_congr {tag : Term} {l : List (Term × Term)} {s : String} {o : Option V}
    (h : ∀ x, o = some x → ∀ t, den t x ↔ den' t x) : FSem den tag l s o ↔ FSem den' tag l s o := by
  unfold FSem
  split
  · exact fieldSem_congr h
  · exact tagSem_congr h

theorem mSem_congr {tag : Term} {l : List (Term × Term)} {w : MW V}
    (h : ∀ k x, w k = some x → ∀ t, den t x ↔ den' t x) : MSem den tag l w ↔ MSem den' tag l w := by
  constructor <;> rintro ⟨ha, hd⟩
  · exact ⟨fun s => (fSem_congr (h _)).mp (ha s), fun k i => (tagSem_congr (h _)).mp (hd k i)⟩
  · exact ⟨fun s => (fSem_congr (h _)).mpr (ha s), fun k i => (tagSem_congr (h _)).mpr (hd k i)⟩

theorem valM_congr {w : MW V} (h : ∀ k x, w k = some x → ∀ t, den t x ↔ den' t x) :
    valM E den w = valM E den' w := by
  funext t
  simp only [valM, NSem]
  congr 1
  apply propext
  constructor <;> rintro ⟨t', c, ml, k, tag, l, e, ms⟩
  · exact ⟨t', c, ml, k, tag, l, e, (mSem_congr h).mp ms⟩
  · exact ⟨t', c, ml, k, tag, l, e, (mSem_congr h).mpr ms⟩

theorem opt_congr {flag : Bool} {a a' : V → Prop} {o : Option V} (h : ∀ x, o = some x → (a x ↔ a' x)) :
    FunSem.Opt flag a o ↔ FunSem.Opt flag a' o := by
  cases o with
  | none => exact Iff.rfl
  | some x => exact h x rfl

theorem inDom_congr : ∀ {ts ts' : List (V → Prop)} {os : List (Option V)}, ts.length = ts'.length →
    (∀ i (hi : i < ts.length) (hi' : i < ts'.length) x, os[i]? = some (some x) → (ts[i] x ↔ ts'[i] x)) →
    (FunSem.InDom ts os ↔ FunSem.InDom ts' os)
  | [], [], [], _, _ => Iff.rfl
  | [], [], _ :: _, _, _ => Iff.rfl
  | _ :: _, _ :: _, [], _, _ => Iff.rfl
  | t :: ts, t' :: ts', o :: os, len, h => by
    simp only [FunSem.InDom]
    rw [opt_congr (fun x e => h 0 (by simp) (by simp) x (by simp [e])),
      inDom_congr (by simpa using len) fun i hi hi' x e => h (i + 1) (by simpa using hi) (by simpa using hi') x (by simpa using e)]

end


section
variable {V : Type} {E : Term → Prop} {den den' : Term → V → Prop}

theorem allows_congr {args : List Term} {ret : Term} {r : FunSem.Row V}
    (h : ∀ x, (some x ∈ r.1 ∨ r.2 = some x) → ∀ t, den t x ↔ den' t x) :
    FunSem.Allows (args.map den, den ret) r ↔ FunSem.Allows (args.map den', den' ret) r := by
  unfold FunSem.Allows
  have dom : FunSem.InDom (args.map den) r.1 ↔ FunSem.InDom (args.map den') r.1 :=
    inDom_congr (by simp) fun i hi hi' x e => by
      simp only [List.getElem_map]
      exact h x (Or.inl (List.mem_of_getElem? e)) _
  rw [dom]
  constructor <;> intro hh d <;> obtain ⟨y, ey, hy⟩ := hh d <;>
    exact ⟨y, ey, by first | exact (h y (Or.inr ey) ret).mp hy | exact (h y (Or.inr ey) ret).mpr hy⟩

theorem valF_congr {g : List (FunSem.Row V)}
    (h : ∀ r ∈ g, ∀ x, (some x ∈ r.1 ∨ r.2 = some x) → ∀ t, den t x ↔ den' t x) :
    valF E den g = valF E den' g := by
  funext t
  simp only [valF]
  congr 1
  apply propext
  constructor <;> rintro ⟨k, args, ret, c, ha, hr, all⟩
  · exact ⟨k, args, ret, c, ha, hr, fun r mr => (allows_congr (h r mr)).mp (all r mr)⟩
  · exact ⟨k, args, ret, c, ha, hr, fun r mr => (allows_congr (h r mr)).mpr (all r mr)⟩

end

theorem gmw_comp {fs : List (MKey × GVal)} {k : MKey} {x : GVal} (h : gmw fs k = some x) : GVal.Comp x (.mp fs) := by
  simp only [gmw, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e.1, by simpa using List.mem_of_find?_eq_some he⟩

section
variable (E : Term → Prop) (Nd : List Term) (exp : Term → Term)

/-- Values belong to types as the points they make with their components do. -/
theorem gden_eq (v : GVal) (a : Term) :
    gden E Nd exp v a ↔ dnPt Nd exp a (gpoint E (fun a' w => gden E Nd exp w a') v).1
      (gpoint E (fun a' w => gden E Nd exp w a') v).2 := by
  rw [gden]
  have same : gpoint E (fun a' w => ∃ _ : GVal.Comp w v, gden E Nd exp w a') v =
      gpoint E (fun a' w => gden E Nd exp w a') v := by
    have ag : ∀ w, GVal.Comp w v → ∀ t, (∃ _ : GVal.Comp w v, gden E Nd exp w t) ↔ gden E Nd exp w t :=
      fun w c t => ⟨fun ⟨_, h⟩ => h, fun h => ⟨c, h⟩⟩
    cases v with
    | bit i => rfl
    | atm t => rfl
    | tup vs => simp only [gpoint]; rw [valT_congr fun w m => ag w m]
    | lst xs last => simp only [gpoint]; rw [valL_congr (v := ⟨xs, last⟩) fun w m => ag w m]
    | mp fs => simp only [gpoint]; rw [valM_congr fun k x e => ag x (gmw_comp e)]
    | fn n g => simp only [gpoint]; rw [valF_congr fun r mr x m => ag x ⟨r, mr, m⟩]
  rw [same]

end


section
variable {E : Term → Prop} {Nd : List Term} {exp : Term → Term}

theorem gunf_node {a : Term} (h : a ∈ Nd) : gunf Nd exp a = exp a := by simp [gunf, h]

theorem gunf_other {a : Term} (h : a ∉ Nd) : gunf Nd exp a = a := by simp [gunf, h]

/-- The top type holds every value, when it is not a node. -/
theorem gden_term (hn : Term.atom "term" ∉ Nd) (v : GVal) : gden E Nd exp v (.atom "term") := by
  rw [gden_eq]; exact Or.inl (gunf_other hn)

/-- Nodes hold what their expansions hold, when expansions are not nodes. -/
theorem gden_node {a : Term} (h : a ∈ Nd) (he : exp a ∉ Nd) (v : GVal) :
    gden E Nd exp v a ↔ gden E Nd exp v (exp a) := by
  rw [gden_eq, gden_eq]
  simp only [dnPt, gunf_node h, gunf_other he]

/-- Maps hold the values whose points their fields hold. -/
theorem gden_map {X : List (Term × Term)} (hn : Term.map X ∉ Nd) (v : GVal) :
    gden E Nd exp v (.map X) ↔ dn (gpoint E (fun a' w => gden E Nd exp w a') v).1
      (mapLookup X (.atom (gpoint E (fun a' w => gden E Nd exp w a') v).1))
      (gpoint E (fun a' w => gden E Nd exp w a') v).2 = Bool.true := by
  rw [gden_eq]
  simp [dnPt, gunf_other hn]

end


/-! Well-formed values: bitmap indices below 8, lists with elements whose last value is not a list, and functions whose
rows have their arity. Such values make points of the next level over their components. -/

namespace GVal

/-- Lists cannot end in a list: the tail of an improper list. -/
def IsList : GVal → Prop
  | .lst _ _ => True
  | _ => False

/-- The conditions of one value. -/
def Local : GVal → Prop
  | .bit i => i < 8
  | .atm _ => True
  | .tup _ => True
  | .lst xs last => xs ≠ [] ∧ ¬IsList last
  | .mp _ => True
  | .fn n g => ∀ r ∈ g, FunSem.ValidRow n r

/-- Components at any depth, the value included. -/
inductive Sub : GVal → GVal → Prop
  | refl (v : GVal) : Sub v v
  | step {u w v : GVal} : Sub u w → Comp w v → Sub u v

theorem Sub.trans {u w v : GVal} (h₁ : Sub u w) (h₂ : Sub w v) : Sub u v := by
  induction h₂ with
  | refl => exact h₁
  | step _ c ih => exact .step ih c

/-- Values whose components, at any depth, satisfy their conditions. -/
def WF (v : GVal) : Prop := ∀ w, Sub w v → Local w

theorem WF.local {v : GVal} (h : WF v) : Local v := h v (.refl v)

theorem WF.comp {w v : GVal} (h : WF v) (c : Comp w v) : WF w :=
  fun u r => h u (.step r c)

end GVal

section
variable (E : Term → Prop) (Nd : List Term) (exp : Term → Term)

/-- The point of a well-formed value, as a point of the next level over the group. -/
noncomputable def gpt (v : GVal) (lv : GVal.Local v) :
    PtD E (fun a w => gden E Nd exp w a) GVal.IsList (FVal E (fun a w => gden E Nd exp w a)) :=
  ⟨gpoint E (fun a w => gden E Nd exp w a) v, by
    cases v with
    | bit i =>
      refine ⟨by simp [gpoint, names], resp_const _, fun _ => lv, ?_, ?_, ?_, ?_⟩ <;> simp [gpoint]
    | atm t =>
      refine ⟨by simp [gpoint, names], resp_const _, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [gpoint]
    | tup vs =>
      refine ⟨by simp [gpoint, names], valT_resp _, ?_, ?_, fun _ => ⟨vs, rfl⟩, ?_, ?_⟩ <;> simp [gpoint]
    | lst xs last =>
      refine ⟨by simp [gpoint, names], valL_resp _, ?_, fun _ => ⟨⟨xs, last⟩, lv, rfl⟩, ?_, ?_, ?_⟩ <;> simp [gpoint]
    | mp fs =>
      refine ⟨by simp [gpoint, names], valM_resp _, ?_, ?_, ?_, fun _ => ⟨gmw fs, rfl⟩, ?_⟩ <;> simp [gpoint]
    | fn n g =>
      refine ⟨by simp [gpoint, names], valF_resp _, ?_, ?_, ?_, ?_, fun _ => ⟨n, g, rfl, lv, rfl⟩⟩ <;> simp [gpoint]⟩

/-- Well-formed values belong to the maps whose fields hold their points, as points of the next level. -/
theorem gden_denD {X : List (Term × Term)} (hn : Term.map X ∉ Nd) (v : GVal) (lv : GVal.Local v) :
    gden E Nd exp v (.map X) ↔ denD (.map X) (gpt E Nd exp v lv) := by
  rw [gden_map hn, denD_map]; rfl

end


/-! Fields equal by comparison hold the same points, for any element types and values. -/

theorem listTop_congr {x x' : Term} (e : Term.compare (Term.fuel x x') x x' = .eq) : isListTop x = isListTop x' := by
  have one : ∀ {a b : Term}, Term.compare (Term.fuel a b) a b = .eq → isListTop a = Bool.true →
      isListTop b = Bool.true := by
    intro a b e h
    obtain ⟨k, rfl⟩ := (listTop_iff a).mp h
    obtain ⟨b₀, b₁, b₂, rfl, -, e₁, e₂⟩ := tuple3_cmp e
    have h₁ := (compare_eq_atom b₁ "term").mp (Lynx.Term.compare_eq_symm e₁)
    have h₂ := (compare_eq_atom b₂ "term").mp (Lynx.Term.compare_eq_symm e₂)
    subst h₁ h₂
    exact (listTop_iff _).mpr ⟨_, rfl⟩
  cases h : isListTop x <;> cases h' : isListTop x'
  · rfl
  · have := one (Lynx.Term.compare_eq_symm e) h'; rw [h] at this; cases this
  · have := one e h; rw [h'] at this; cases this
  · rfl

theorem kindsCongr {V : Type} (E : Term → Prop) (den : Term → V → Prop) (tl : V → Prop) :
    KindsCongr (TField E) (LF E) (MField E) (ValT E den) (ValLN E den tl) (ValMN E den) where
  t := ⟨fun fx fx' e p ⟨v, hv⟩ => by
    rw [dn_tuple, dn_tuple, hv]
    exact denO_congr tlit_not fx fx' e (valT_resp v)⟩
  l := ⟨fun fx fx' e p ⟨v, _, hv⟩ => by
    rw [dn_list, dn_list, hv]
    simp only [denL, listTop_congr e, eval_congr_cmp fx (valL_resp v) e]⟩
  m := ⟨fun fx fx' e p ⟨w, hw⟩ => by
    rw [dn_mapW hw, dn_mapW hw]
    exact denMF_resp fx fx' e w⟩


/-! Types over the fields of the semantic layer are nested types of the termination layer. -/

theorem descr_nestFields {E : Term → Prop} {X : List (Term × Term)}
    (sX : DescrC (FunA E) (TField E) (LF E) (MField E) X) : NestFields E X := by
  refine ⟨fun q hq => ?_, fun name w hw => ?_⟩
  · obtain ⟨name, m, rfl⟩ := sX.keys q hq
    simp [names] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases sX.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
    · exact Or.inl ⟨by simp, by simp, by simp, by simp, Or.inl ⟨rfl, b⟩⟩
    · exact Or.inl ⟨by simp, by simp, by simp, by simp, Or.inr (Or.inl ⟨rfl, a⟩)⟩
    · obtain ⟨pos, R, e, -, bR, -⟩ := f
      exact Or.inr (Or.inl ⟨rfl, pos, R, e, fun q v hv => (bR q v hv).mono fun t ⟨n, eq, lit⟩ => ⟨n, eq, lit⟩⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, l⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      rcases t with top | wb
      · exact Or.inl top
      · exact Or.inr (wb.mono fun _ h => h.1)
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
      rcases m with top | wb
      · exact Or.inl top
      · exact Or.inr (wb.mono fun _ h => mlit_ok h)


/-! Literal valuations along maps of values. -/

section
variable {A B : Type} {E : Term → Prop}

theorem inT_map (den : Term → B → Prop) (f : A → B) {c : Bool} :
    ∀ (l : List Term) (vs : List A), InT den c l (vs.map f) ↔ InT (fun a x => den a (f x)) c l vs
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | e :: es, x :: xs => by simp only [List.map_cons, InT]; rw [inT_map den f es xs]

theorem valT_map (den : Term → B → Prop) (f : A → B) (vs : List A) :
    valT E den (vs.map f) = valT E (fun a x => den a (f x)) vs := by
  funext t
  simp only [valT, LitSem]
  congr 1
  apply propext
  constructor <;> rintro ⟨t', c, tl, k, tag, l, e, hin⟩
  · exact ⟨t', c, tl, k, tag, l, e, (inT_map den f l vs).mp hin⟩
  · exact ⟨t', c, tl, k, tag, l, e, (inT_map den f l vs).mpr hin⟩

theorem valL_map (den : Term → B → Prop) (f : A → B) (xs : List A) (last : A) :
    valL E den ⟨xs.map f, f last⟩ = valL E (fun a x => den a (f x)) ⟨xs, last⟩ := by
  funext t
  simp only [valL, LLitSem]
  congr 1
  apply propext
  constructor <;> rintro ⟨t', c, ll, k, a, b, e, hx, hl⟩
  · exact ⟨t', c, ll, k, a, b, e, fun x m => hx _ (List.mem_map_of_mem m), hl⟩
  · refine ⟨t', c, ll, k, a, b, e, fun x m => ?_, hl⟩
    obtain ⟨y, my, rfl⟩ := List.mem_map.mp m
    exact hx y my

theorem fieldSem_map (den : Term → B → Prop) (f : A → B) (t : Term) (o : Option A) :
    FieldSem den t (o.map f) ↔ FieldSem (fun a x => den a (f x)) t o := by
  simp only [FieldSem]
  constructor <;> rintro ⟨t', opt, e, hn | ⟨x, ex, hx⟩⟩
  · exact ⟨t', opt, e, Or.inl ⟨by cases o <;> simp_all, hn.2⟩⟩
  · cases o with
    | none => simp at ex
    | some y => simp at ex; subst ex; exact ⟨t', opt, e, Or.inr ⟨y, rfl, hx⟩⟩
  · exact ⟨t', opt, e, Or.inl ⟨by simp [hn.1], hn.2⟩⟩
  · subst ex; exact ⟨t', opt, e, Or.inr ⟨_, rfl, hx⟩⟩

theorem tagSem_map (den : Term → B → Prop) (f : A → B) (tag : Term) (kind : String) (o : Option A) :
    TagSem den tag kind (o.map f) ↔ TagSem (fun a x => den a (f x)) tag kind o := by
  unfold TagSem
  split
  · cases o <;> simp
  · exact fieldSem_map den f _ o

theorem mSem_map (den : Term → B → Prop) (f : A → B) (tag : Term) (l : List (Term × Term)) (w : MW A) :
    MSem den tag l (fun k => (w k).map f) ↔ MSem (fun a x => den a (f x)) tag l w := by
  have fs : ∀ s, FSem den tag l s ((w (.atom s)).map f) ↔ FSem (fun a x => den a (f x)) tag l s (w (.atom s)) := by
    intro s; unfold FSem; split
    · exact fieldSem_map den f _ _
    · exact tagSem_map den f _ _ _
  constructor <;> rintro ⟨ha, hd⟩
  · exact ⟨fun s => (fs s).mp (ha s), fun k i => (tagSem_map den f _ _ _).mp (hd k i)⟩
  · exact ⟨fun s => (fs s).mpr (ha s), fun k i => (tagSem_map den f _ _ _).mpr (hd k i)⟩

theorem valM_map (den : Term → B → Prop) (f : A → B) (w : MW A) :
    valM E den (fun k => (w k).map f) = valM E (fun a x => den a (f x)) w := by
  funext t
  simp only [valM, NSem]
  congr 1
  apply propext
  constructor <;> rintro ⟨t', c, ml, k, tag, l, e, ms⟩
  · exact ⟨t', c, ml, k, tag, l, e, (mSem_map den f tag l w).mp ms⟩
  · exact ⟨t', c, ml, k, tag, l, e, (mSem_map den f tag l w).mpr ms⟩

end


section
variable {A B : Type} {E : Term → Prop}

/-- Rows of a function of values mapped by `f`. -/
def rowMap (f : A → B) (r : FunSem.Row A) : FunSem.Row B := (r.1.map (Option.map f), r.2.map f)

theorem inDom_map (f : A → B) : ∀ (ts : List (B → Prop)) (os : List (Option A)),
    FunSem.InDom ts (os.map (Option.map f)) ↔ FunSem.InDom (ts.map fun t x => t (f x)) os
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | t :: ts, o :: os => by
    simp only [List.map_cons, FunSem.InDom]
    rw [inDom_map f ts os]
    cases o <;> simp [FunSem.Opt]

theorem allows_map (den : Term → B → Prop) (f : A → B) (args : List Term) (ret : Term) (r : FunSem.Row A) :
    FunSem.Allows (args.map den, den ret) (rowMap f r) ↔
      FunSem.Allows (args.map fun a x => den a (f x), fun x => den ret (f x)) r := by
  unfold FunSem.Allows rowMap
  simp only
  rw [inDom_map f, List.map_map]
  constructor <;> intro h d
  · obtain ⟨y, ey, hy⟩ := h d
    cases e : r.2 with
    | none => rw [e] at ey; simp at ey
    | some z => rw [e] at ey; simp at ey; subst ey; exact ⟨z, rfl, hy⟩
  · obtain ⟨y, ey, hy⟩ := h d
    exact ⟨f y, by rw [ey]; rfl, hy⟩

theorem valF_map (den : Term → B → Prop) (f : A → B) (g : List (FunSem.Row A)) :
    valF E den (g.map (rowMap f)) = valF E (fun a x => den a (f x)) g := by
  funext t
  simp only [valF]
  congr 1
  apply propext
  constructor <;> rintro ⟨k, args, ret, c, ha, hr, all⟩
  · exact ⟨k, args, ret, c, ha, hr, fun r mr => (allows_map den f args ret r).mp (all _ (List.mem_map_of_mem mr))⟩
  · refine ⟨k, args, ret, c, ha, hr, fun r mr => ?_⟩
    obtain ⟨r', mr', rfl⟩ := List.mem_map.mp mr
    exact (allows_map den f args ret r').mpr (all r' mr')

end


/-! Well-formed values as the values of the group. -/

/-- Well-formed values. -/
abbrev GW : Type := {v : GVal // GVal.WF v}

theorem wf_atm (t : Term) : GVal.WF (.atm t) := by
  intro w h
  cases h with
  | refl => trivial
  | step _ c => exact c.elim

open Classical in
/-- Values as well-formed values, the atom `nil` for the others. -/
noncomputable def toW (x : GVal) : GW := if h : GVal.WF x then ⟨x, h⟩ else ⟨.atm .nil, wf_atm _⟩

theorem toW_val {x : GVal} (h : GVal.WF x) : (toW x).1 = x := by simp [toW, h]

section
variable (E : Term → Prop) (Nd : List Term) (exp : Term → Term)

/-- Types hold well-formed values as they hold values. -/
def gdw (a : Term) (w : GW) : Prop := gden E Nd exp w.1 a

/-- What the tail of an improper list cannot be: a list. -/
def tlw (w : GW) : Prop := GVal.IsList w.1

theorem agree_comp {v : GVal} (hv : GVal.WF v) {x : GVal} (c : GVal.Comp x v) (a : Term) :
    gden E Nd exp x a ↔ gdw E Nd exp a (toW x) := by
  rw [gdw, toW_val (hv.comp c)]

/-- The point of a well-formed value, as a point of the next level over well-formed values. -/
noncomputable def gptW (w : GW) : PtD E (gdw E Nd exp) (tlw) (FVal E (gdw E Nd exp)) :=
  ⟨gpoint E (fun a x => gden E Nd exp x a) w.1, by
    obtain ⟨v, hv⟩ := w
    have lv := hv.local
    have ag := fun {x : GVal} (c : GVal.Comp x v) (a : Term) => agree_comp E Nd exp hv c a
    cases v with
    | bit i =>
      refine ⟨by simp [gpoint, names], resp_const _, fun _ => lv, ?_, ?_, ?_, ?_⟩ <;> simp [gpoint]
    | atm t =>
      refine ⟨by simp [gpoint, names], resp_const _, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [gpoint]
    | tup vs =>
      refine ⟨by simp [gpoint, names], valT_resp _, ?_, ?_, fun _ => ⟨vs.map toW, ?_⟩, ?_, ?_⟩ <;> simp [gpoint]
      rw [valT_map, valT_congr fun x m t => ag m t]
    | lst xs last =>
      refine ⟨by simp [gpoint, names], valL_resp _, ?_, fun _ => ⟨⟨xs.map toW, toW last⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
      all_goals try simp [gpoint]
      · refine ⟨by simpa using lv.1, ?_⟩
        simp only [tlw, toW_val (hv.comp (show GVal.Comp last (.lst xs last) from Or.inr rfl))]
        exact lv.2
      · rw [valL_map, valL_congr (v := ⟨xs, last⟩) fun x m t => ag m t]
    | mp fs =>
      refine ⟨by simp [gpoint, names], valM_resp _, ?_, ?_, ?_, fun _ => ⟨fun k => (gmw fs k).map toW, ?_⟩, ?_⟩ <;>
        simp [gpoint]
      rw [valM_map, valM_congr fun k x e t => ag (gmw_comp e) t]
    | fn n g =>
      refine ⟨by simp [gpoint, names], valF_resp _, fun h => by simp [gpoint] at h, fun h => by simp [gpoint] at h,
        fun h => by simp [gpoint] at h, fun h => by simp [gpoint] at h,
        fun _ => ⟨n, g.map (rowMap toW), rfl, fun r mr => ?_, ?_⟩⟩
      · obtain ⟨r', mr', rfl⟩ := List.mem_map.mp mr
        have := lv r' mr'
        have key : ∀ (l : List (Option GVal)) (k : Nat), l.map (Option.map toW) = List.replicate k none →
            l = List.replicate k none := by
          intro l; induction l with
          | nil => intro k h; cases k <;> simp_all
          | cons o os ih =>
            intro k h; cases k with
            | zero => simp at h
            | succ k => simp [List.replicate_succ] at h ⊢; exact ⟨h.1, ih k h.2⟩
        simp only [FunSem.ValidRow] at this
        simp only [rowMap, FunSem.ValidRow, List.length_map, Option.map_eq_none_iff]
        exact ⟨this.1, fun h => this.2 ⟨key _ _ h.1, h.2⟩⟩
      · simp only [gpoint]
        rw [valF_map, valF_congr fun r mr x m t => ag ⟨r, mr, m⟩ t]⟩

/-- Well-formed values belong to maps as their points do. -/
theorem gdw_denD {X : List (Term × Term)} (hn : Term.map X ∉ Nd) (w : GW) :
    gdw E Nd exp (.map X) w ↔ denD (.map X) (gptW E Nd exp w) := by
  rw [gdw, gden_map hn, denD_map]; rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The semantics of the element types of a recursive group: values are the well-formed values `GW`, and types hold
them by `gdw`, with nodes holding what their expansions hold. -/

/-- Basic types: maps of bitmap and atom fields, over any fields. -/
theorem valid_descrC {Fn TF LF MF : Term → Prop} {X : List (Term × Term)} (v : Valid X) : DescrC Fn TF LF MF X := by
  have b := (Valid.basic v).1
  refine ⟨fun q hq => ?_, fun name w hw => ?_⟩
  · rcases v.keys q hq with rfl | rfl <;> exact ⟨_, by simp [names], rfl⟩
  · rcases v.keys _ (by rw [hw]; rfl) with e | e <;> simp only [Term.atom.injEq] at e <;> subst e
    · exact Or.inl ⟨rfl, v.bitmap w hw⟩
    · obtain ⟨fa, q, hq⟩ := b.atom w hw
      exact Or.inr (Or.inl ⟨rfl, fa, q, by simpa [amem, hw] using hq⟩)


/-! The plain operations of the structural kinds, from what literals need of element types. -/

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {tl : V → Prop}

theorem tupleOps (K : Nat) (b : LitOk E den) : KindOps K "tuple" (TField E) (ValT E den) where
  resp := valT_respT
  wit := ⟨_, [], rfl⟩
  top := fun t ht => by
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ | ⟨h, _⟩ <;> try simp at h
    exact ⟨Or.inl ⟨_, rfl⟩, lh_top_leaf _, fun p _ => by rw [dn_tuple, denO_top]⟩
  congr := fun fx fx' e p ⟨v, hv⟩ => by
    rw [dn_tuple, dn_tuple, hv]
    exact denO_congr tlit_not fx fx' e (valT_resp v)
  union := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := tuple_union_lh (den := den) fx fy
    exact ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_union/3», run], fw,
      fun p ⟨v, hv⟩ => by rw [dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem], le⟩
  inter := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := tuple_inter_lh (den := den) fx fy
    refine ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_intersection/3», run], fun _ => ⟨fw, le⟩,
      fun p ⟨v, hv⟩ => ?_⟩
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  diff := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := tuple_diff_lh b fx fy
    refine ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_difference/3», run], fun k => ⟨fw, le (kept_ne_bot k)⟩,
      fun p ⟨v, hv⟩ => ?_⟩
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]

theorem listOps (K : Nat) (b : ElemBase E den) (wit : ∃ v, ListVal tl v) : KindOps K "list" (LF E) (ValLN E den tl) where
  resp := fun _ ⟨v, _, e⟩ => e ▸ valL_resp v
  wit := let ⟨v, hv⟩ := wit; ⟨_, v, hv, rfl⟩
  top := fun t ht => by
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try simp at h
    exact ⟨Bdd.leaf_iff.mpr ⟨_, _, _, rfl, b.term, b.term⟩, lh_leaf_list,
      fun p _ => by simp [dn_list, denL, isListTop]⟩
  congr := fun fx fx' e p ⟨v, _, hv⟩ => by
    rw [dn_listL b fx hv, dn_listL b fx' hv]
    exact nl_dL_resp fx e v
  union := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := nl_bare_union b fx fy
    exact ⟨w, fun m _ => run _, fw, fun p ⟨v, _, hv⟩ => by
      rw [dn_listL b fw hv, dn_listL b fx hv, dn_listL b fy hv, sem], le⟩
  inter := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := nl_bare_inter b fx fy
    refine ⟨w, fun m _ => run _, fun _ => ⟨fw, le⟩, fun p ⟨v, _, hv⟩ => ?_⟩
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL b fx hv, dn_listL b fy hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL b fw hv, dn_listL b fx hv, dn_listL b fy hv, sem]
  diff := fun {x y} fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := nl_bare_diff b fx fy
    refine ⟨w, fun m _ => run _, fun k => ⟨fw, le (kept_ne_bot k)⟩, fun p ⟨v, _, hv⟩ => ?_⟩
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL b fx hv, dn_listL b fy hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL b fw hv, dn_listL b fx hv, dn_listL b fy hv, sem]

theorem mapOps (K : Nat) : KindOps K "map" (MField E) (ValMN E den) where
  resp := fun _ ⟨w, e⟩ => e ▸ valM_resp w
  wit := ⟨_, fun _ => none, rfl⟩
  top := fun t ht => by
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ <;> try simp at h
    exact ⟨Or.inl ⟨_, rfl⟩, lh_top_leaf _, fun p _ => by rw [dn_map, denO_top]⟩
  congr := fun fx fx' e p ⟨w, hw⟩ => by
    rw [dn_mapW hw, dn_mapW hw]
    exact denMF_resp fx fx' e w
  union := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_union (den := den) fx fy
    exact ⟨r, fun m _ => run _, fr, fun p ⟨w, hw⟩ => by rw [dn_mapW hw, dn_mapW hw, dn_mapW hw, sem], le⟩
  inter := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_inter (den := den) fx fy
    refine ⟨r, fun m _ => run _, fun _ => ⟨fr, le⟩, fun p ⟨w, hw⟩ => ?_⟩
    cases k : kept (.atom "map", r)
    · rw [keptO_false k, dn_none, dn_mapW hw, dn_mapW hw, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fr), denMF_bot]
    · rw [keptO_true k, dn_mapW hw, dn_mapW hw, dn_mapW hw, sem]
  diff := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_diff (den := den) fx fy
    refine ⟨r, fun m _ => run _, fun k => ⟨fr, le (kept_ne_bot k)⟩, fun p ⟨w, hw⟩ => ?_⟩
    cases k : kept (.atom "map", r)
    · rw [keptO_false k, dn_none, dn_mapW hw, dn_mapW hw, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fr), denMF_bot]
    · rw [keptO_true k, dn_mapW hw, dn_mapW hw, dn_mapW hw, sem]

end

theorem DescrC.mono_fun {Fn Fn' TF LF MF : Term → Prop} {X : List (Term × Term)} (sX : DescrC Fn TF LF MF X)
    (h : ∀ {x}, Fn x → Fn' x) : DescrC Fn' TF LF MF X :=
  ⟨sX.keys, fun name w hw => (sX.fields name w hw).imp id fun r => r.imp id fun r => r.imp (fun ⟨e, f⟩ => ⟨e, h f⟩) id⟩

/-- Semantic element types of a group: the top type, its nodes, and maps over the fields of the semantic layer whose
literals hold basic types and nodes, under the deep invariant. -/
def ELd (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (x : Term) : Prop :=
  HashD N (· ∈ L) x ∧ (x = .atom "term" ∨ x ∈ Nd ∨
    ∃ M, x = .map M ∧ DescrC Fn (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) M)

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat}

theorem e0_eld {e : Term} (h : E0 Nd L N e) : ELd Fn Nd L N e := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with (rfl | ⟨X, rfl, v⟩) | mn
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨X, rfl, valid_descrC v⟩)
  · exact Or.inr (Or.inl mn)

/-- Semantic element types are element types of the termination layer. -/
theorem eld_el (hf : ∀ {x}, Fn x → FunA (E0 Nd L N) x) {x : Term} (h : ELd Fn Nd L N x) : EL Nd L N x := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl mn)
  · exact Or.inr (Or.inr ⟨M, rfl, descr_nestFields (sM.mono_fun hf)⟩)

end

/-- What the function fields of the semantic types need: plain operations, the top function type, and being function
types of the literal elements. -/
structure FunClass (E Fn : Term → Prop) : Prop where
  ops : FunCOps 1 Fn True
  top : Fn funTopT
  funA : ∀ {x}, Fn x → FunA E x

/-- What the semantics of a group needs of its nodes: their function fields make a class, they have the shape of
nodes, nodes equal by comparison are equal, and nodes expand to semantic types that are not nodes. -/
structure NodesOk (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (exp : Term → Term) : Prop where
  fn : FunClass (E0 Nd L N) Fn
  shape : ∀ n ∈ Nd, IsNode n
  distinct : ∀ n ∈ Nd, ∀ n' ∈ Nd, Term.compare (Term.fuel n n') n n' = .eq → n = n'
  expd : ∀ n ∈ Nd, ELd Fn Nd L N (exp n) ∧ exp n ∉ Nd
  run : ∀ n ∈ Nd, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) n = .ok (exp n)

/-- A semantic class of types over a group: the top type, the group's nodes, and maps whose literals hold types of the
class, closed under the plain operations, whose checks run from call depth `K`. Nodes have the shape of nodes, are
equal when equal by comparison, and expand to types of the class that are not nodes. -/
structure GClass (Fn : Term → Prop) (Nd : List Term) (Ty : Term → Prop) (exp : Term → Term) (K : Nat) : Prop where
  fn : FunClass Ty Fn
  shape : ∀ n ∈ Nd, IsNode n
  distinct : ∀ n ∈ Nd, ∀ n' ∈ Nd, Term.compare (Term.fuel n n') n n' = .eq → n = n'
  expd : ∀ n ∈ Nd, Ty (exp n) ∧ exp n ∉ Nd
  run : ∀ n ∈ Nd, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) n = .ok (exp n)
  cases : ∀ {x}, Ty x → x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M ∧ DescrC Fn (TField Ty) (LF Ty) (MField Ty) M
  node : ∀ n ∈ Nd, Ty n
  hK : 3 ≤ K
  inter : ∀ {a b}, Ty a → Ty b → ∃ c, Ty c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c
  union : ∀ {a b}, Ty a → Ty b → ∃ c, Ty c ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c
  diff : ∀ {a b}, Ty a → Ty b → ∃ c, Ty c ∧ ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c
  ops : ElemOk Ty K
  jops : ElemDisj Ty K
  tail : ∀ {e}, Ty e → ∃ e', (∀ m, K ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ Ty e'

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include gc

theorem term_notin : Term.atom "term" ∉ Nd := fun m => by
  obtain ⟨k, x, S, e⟩ := gc.shape _ m; cases e

theorem map_notin (X : List (Term × Term)) : Term.map X ∉ Nd := fun m => by
  obtain ⟨k, x, S, e⟩ := gc.shape _ m; cases e

/-- Types equal by comparison hold the same well-formed values. -/
theorem gdw_resp {e e' : Term} (he : Ty e) (he' : Ty e')
    (c : Term.compare (Term.fuel e e') e e' = .eq) (w : GW) (d : gdw Ty Nd exp e' w) :
    gdw Ty Nd exp e w := by
  rcases gc.cases he with rfl | mn | ⟨A, rfl, sA⟩
  · exact gden_term (term_notin gc) w.1
  · obtain ⟨k, x, S, rfl⟩ := gc.shape e mn
    obtain ⟨b₀, b₁, b₂, rfl, -, -, -⟩ := tuple3_cmp c
    have mn' : Term.tuple #[b₀, b₁, b₂] ∈ Nd := by
      rcases gc.cases he' with h | h | ⟨B, h, -⟩
      · cases h
      · exact h
      · cases h
    rw [gc.distinct _ mn _ mn' c]; exact d
  · rcases gc.cases he' with rfl | mn' | ⟨B, rfl, sB⟩
    · rw [Term.compare_step] at c; simp [Compare.compareStep] at c
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn'
      rw [Term.compare_step] at c; simp [Compare.compareStep] at c
    · rw [gdw_denD _ _ _ (map_notin gc A), denD_map]
      rw [gdw_denD _ _ _ (map_notin gc B), denD_map] at d
      rw [descr_congr (FV := FVal Ty (gdw Ty Nd exp)) (kindsCongr _ _ tlw) (fun f => gc.fn.ops.funF f) sA sB c
        _ _ (gptW _ _ _ w).2.2]
      exact d

/-- The types of the class satisfy what the semantics of literals need of their elements. -/
theorem tyBase : ElemBase Ty (gdw Ty Nd exp) where
  term := gc.ops.term
  den_term := fun w => gden_term (term_notin gc) w.1
  resp := fun _ _ w he he' c d => gdw_resp gc he he' c w d
  shape := fun {a} ha => by
    rcases gc.cases ha with rfl | mn | ⟨X, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (gc.shape a mn))
    · exact Or.inr (Or.inl ⟨X, rfl⟩)

end


/-- The plain operations of function fields over any element types. -/
theorem funOps {E : Term → Prop} (K : Nat) : FunCOps (K + 1) (FunA E) True where
  funF := FunA.funF
  union := fun {x y} hx hy m w hm run => by
    obtain ⟨w', run', fw, le⟩ := funA_union hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨fw, fun _ => le⟩
  inter := fun {x y} hx hy m w hm run kw => by
    obtain ⟨w', run', k⟩ := funA_inter hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨(k kw).1, fun _ => (k kw).2⟩
  diff := fun {x y} hx hy m w hm run kw => by
    obtain ⟨w', run', k⟩ := funA_diff hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨(k kw).1, fun _ => (k kw).2⟩

/-- The function fields of any element types. -/
theorem funA_class {E : Term → Prop} : FunClass E (FunA E) := ⟨funOps 0, funA_top, id⟩

/-- The plain operations of fields over element types of any shape, with any values: what closure under the plain
operations needs. -/
theorem shapeOps {E : Term → Prop} (et : E (.atom "term"))
    (shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a) (K : Nat) :
    KindsOps K (TField E) (LF E) (MField E) (ValT E (fun (_ : Term) (_ : Unit) => True))
      (ValLN E (fun (_ : Term) (_ : Unit) => True) (fun _ => False)) (ValMN E (fun (_ : Term) (_ : Unit) => True)) :=
  ⟨tupleOps K ⟨et, fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩,
    listOps K { term := et, den_term := fun _ => trivial, resp := fun _ _ _ _ _ _ _ => trivial, shape := shape }
      ⟨⟨[()], ()⟩, by simp, fun h => h⟩,
    mapOps K⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include gc

/-- The plain operations of the fields of the class. -/
theorem groupOps (K' : Nat) : KindsOps K' (TField Ty) (LF Ty) (MField Ty)
    (ValT Ty (gdw Ty Nd exp)) (ValLN Ty (gdw Ty Nd exp) tlw) (ValMN Ty (gdw Ty Nd exp)) :=
  ⟨tupleOps K' (tyBase gc).toLitOk,
    listOps K' (tyBase gc) ⟨⟨[⟨.atm .nil, wf_atm _⟩], ⟨.atm .nil, wf_atm _⟩⟩, by simp, by simp [tlw, GVal.IsList]⟩,
    mapOps K'⟩

/-- The unfolded top type holds every well-formed value. -/
theorem gdw_unfolded_term {T : List (Term × Term)} (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T))
    (w : GW) : gdw Ty Nd exp (.map T) w ∧ DescrC Fn (TField Ty) (LF Ty) (MField Ty) T := by
  obtain ⟨T', term', sT, -, -, all⟩ := termC (FV := FVal Ty (gdw Ty Nd exp)) (groupOps gc 0)
    (Fn := Fn) gc.fn.top
  rw [term] at term'; cases term'
  refine ⟨?_, sT⟩
  rw [gdw_denD _ _ _ (map_notin gc T), denD_map]
  exact all _ (gptW _ _ _ w).2.1 _ (gptW _ _ _ w).2.2

/-- Types of the class other than the top type unfold to maps over the fields of the class holding the same values. -/
theorem eld_unf {a : Term} (ha : Ty a) (nt : a ≠ .atom "term") :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Ty) (LF Ty) (MField Ty) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  rcases gc.cases ha with rfl | mn | ⟨M, rfl, sM⟩
  · exact absurd rfl nt
  · obtain ⟨he, ne⟩ := gc.expd a mn
    have tr : IsTriple a := let ⟨k, x, S, e⟩ := gc.shape a mn; ⟨_, _, _, e⟩
    rcases gc.cases he with h | h | ⟨R, h, sR⟩
    · refine ⟨T, fun m hm => Or.inr (Or.inr ⟨tr, _, gc.run a mn m hm, Or.inl ⟨h, term⟩⟩),
        (gdw_unfolded_term gc term (⟨GVal.atm .nil, wf_atm _⟩)).2, fun w => ?_⟩
      rw [gdw, gden_node mn ne, h]
      exact ⟨fun _ => (gdw_unfolded_term gc term w).1, fun _ => gden_term (term_notin gc) w.1⟩
    · exact absurd h ne
    · refine ⟨R, fun m hm => Or.inr (Or.inr ⟨tr, _, gc.run a mn m hm, Or.inr h⟩), sR, fun w => ?_⟩
      rw [gdw, gden_node mn ne, h]; rfl
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM, fun w => Iff.rfl⟩

theorem gdw_map_iff {X : List (Term × Term)} (w : GW) :
    gdw Ty Nd exp (.map X) w ↔
      dn (gptW Ty Nd exp w).1.1 (mapLookup X (.atom (gptW Ty Nd exp w).1.1)) (gptW Ty Nd exp w).1.2 = Bool.true := by
  rw [gdw_denD _ _ _ (map_notin gc X), denD_map]

/-- Intersections of types of the class are types of the class holding the values of both. -/
theorem eld_inter {a b : Term} (ha : Ty a) (hb : Ty b) :
    ∃ c, Ty c ∧ (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  have hK := gc.hK
  obtain ⟨c, hc, runc⟩ := gc.inter ha hb
  refine ⟨c, hc, fun m hm => runc m (by omega), ?_⟩
  by_cases ta : a = .atom "term"
  · subst ta
    have e := (runc K (Nat.le_refl _)).symm.trans (by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl)
    cases e
    exact fun w => ⟨fun h => ⟨gden_term (term_notin gc) w.1, h⟩, fun h => h.2⟩
  by_cases tb : b = .atom "term"
  · subst tb
    have e := (runc K (Nat.le_refl _)).symm.trans (inter_term_right _ _)
    cases e
    exact fun w => ⟨fun h => ⟨h, gden_term (term_notin gc) w.1⟩, fun h => h.1⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
  obtain ⟨B, uB, sB, eB⟩ := eld_unf gc hb tb
  obtain ⟨I, runI, -, semI, -⟩ := descr_inter (FV := FVal Ty (gdw Ty Nd exp))
    (groupOps gc 1) gc.fn.ops (m := K + 2) (by omega) sA sB
  have e₁ : Elixir.Module.Types.Descr.«bare_intersection/2» (D (K + 3)) a b = .ok (.map I) := by
    rw [unf_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact runI
  have e₂ := runc (K + 3) (by omega)
  rw [e₁] at e₂; cases e₂
  intro w
  rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

end


theorem DescrC.congr {Fn TF LF MF : Term → Prop} {X Y : List (Term × Term)} (sY : DescrC Fn TF LF MF Y)
    (h : ∀ q, mapLookup X q = mapLookup Y q) : DescrC Fn TF LF MF X :=
  ⟨fun q hq => sY.keys q (by rw [← h]; exact hq), fun name w hw => sY.fields name w (by rw [← h]; exact hw)⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include gc

theorem gdw_none (w : GW) : ¬gdw Ty Nd exp (.map []) w := by
  rw [gdw_map_iff gc]; simp [mapLookup, dn_none]

theorem gdw_lookup_congr {X Y : List (Term × Term)} (h : ∀ q, mapLookup X q = mapLookup Y q) (w : GW) :
    gdw Ty Nd exp (.map X) w ↔ gdw Ty Nd exp (.map Y) w := by
  rw [gdw_map_iff gc, gdw_map_iff gc, h]

theorem eld_ne_none {a : Term} (ha : Ty a) (nt : a ≠ .atom "term") (ne : a ≠ .map []) :
    Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq := by
  rcases gc.cases ha with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn; exact triple_ne_none
  · exact map_ne_none fun e => ne (by rw [e])

/-- Unions of types of the class are types of the class holding the values of either. -/
theorem eld_union {a b : Term} (ha : Ty a) (hb : Ty b) :
    ∃ c, Ty c ∧ (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun w => gden_term (E := Ty) (exp := exp) (term_notin gc) w
  obtain ⟨c, hc, runc⟩ := gc.union ha hb
  refine ⟨c, hc, fun m hm => runc m (by omega), ?_⟩
  have same : ∀ {c'}, Elixir.Module.Types.Descr.«bare_union/2» (D K) a b = .ok c' → c = c' := fun h => by
    have e := (runc K (Nat.le_refl _)).symm.trans h; cases e; rfl
  by_cases ta : a = .atom "term"
  · subst ta; obtain rfl := same (union_term_l _ _)
    exact fun w => ⟨fun _ => Or.inl (tt w.1), fun _ => tt w.1⟩
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (union_any_term _ _)
    exact fun w => ⟨fun _ => Or.inr (tt w.1), fun _ => tt w.1⟩
  by_cases ea : a = .map []
  · subst ea; obtain rfl := same (union_none_l _ tb)
    exact fun w => ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩
  by_cases eb : b = .map []
  · subst eb; obtain rfl := same (union_none_r _ ta (eld_ne_none gc ha ta ea))
    exact fun w => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
  obtain ⟨B, uB, sB, eB⟩ := eld_unf gc hb tb
  by_cases ne : A ≠ [] ∧ B ≠ []
  · obtain ⟨U, runU, -, semU, -⟩ := descr_union (FV := FVal Ty (gdw Ty Nd exp))
      (groupOps gc 1) gc.fn.ops (m := K + 2) (by omega) sA sB
    have e₁ : Elixir.Module.Types.Descr.«bare_union/2» (D (K + 3)) a b = .ok (.map U) := by
      rw [unf_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb ea eb ne.1 ne.2]; exact runU
    have e₂ := runc (K + 3) (by omega)
    rw [e₁] at e₂; cases e₂
    intro w
    rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]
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
    have e₁ : Elixir.Module.Types.Descr.«bare_union/2» (D (K + 3)) a b =
        .ok (.map (mergeList (fun _ _ _ => .nil) A B)) := by
      rw [unf_union_merge _ (uA _ (by omega)) (uB _ (by omega)) ta tb ea eb (eld_ne_none gc ha ta ea)
        (eld_ne_none gc hb tb eb) sA.static sB.static]
      exact mrun
    have e₂ := runc (K + 3) (by omega)
    rw [e₁] at e₂; cases e₂
    intro w
    rw [eA, eB]
    rcases eAB with h | h
    · subst h
      rw [gdw_lookup_congr gc (mergeList_nil_lookup _ B)]
      exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩
    · subst h
      rw [mergeList_nil_right]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩

end


/-- Differences of static maps, when the right one is not empty, are their dynamic differences. -/
theorem diff_maps_dyn (d : Dispatcher) {A B : List (Term × Term)} (sA : mapLookup A (.atom "dynamic") = Option.none)
    (sB : mapLookup B (.atom "dynamic") = Option.none) (nB : B ≠ []) :
    Elixir.Module.Types.Descr.«bare_difference/2» d (.map A) (.map B) =
      Elixir.Module.Types.Descr.«dynamic_difference/3» d (.map A) (.map B)
        (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[]) := by
  unfold Elixir.Module.Types.Descr.«bare_difference/2»
  simp [Erlang.erlang.«==/2», unfold_map, static_map sA, static_map sB, map_ne_none nB,
    Lynx.Except.orElse, isMember]

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include gc

/-- Differences of types of the class are types of the class holding the values of the first and not the second. -/
theorem eld_diff {a b : Term} (ha : Ty a) (hb : Ty b) :
    ∃ c, Ty c ∧ (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun w => gden_term (E := Ty) (exp := exp) (term_notin gc) w
  obtain ⟨c, hc, runc⟩ := gc.diff ha hb
  refine ⟨c, hc, fun m hm => runc m (by omega), ?_⟩
  have same : ∀ {c'}, Elixir.Module.Types.Descr.«bare_difference/2» (D (K + 3)) a b = .ok c' → c = c' := fun h => by
    have e := (runc (K + 3) (by omega)).symm.trans h; cases e; rfl
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (diff_term_right _ _)
    exact fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w.1) h.2⟩
  by_cases eb : b = .map []
  · subst eb; obtain rfl := same (diff_none_r _ _)
    exact fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩
  obtain ⟨B, uB, sB, eB⟩ := eld_unf gc hb tb
  by_cases nB : B = []
  · subst nB
    have nb : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    by_cases ta : a = .atom "term"
    · subst ta; obtain rfl := same (diff_term_empty _ (uB _ (by omega)) tb eb)
      exact fun w => ⟨fun _ => ⟨tt w.1, nb w⟩, fun _ => tt w.1⟩
    obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
    obtain rfl := same (diff_empty_unf _ (uA _ (by omega)) (uB _ (by omega)) ta tb eb sA.static)
    exact fun w => ⟨fun h => ⟨(eA w).mpr h, nb w⟩, fun h => (eA w).mp h.1⟩
  have semO : ∀ {A : List (Term × Term)}, DescrC Fn (TField Ty) (LF Ty) (MField Ty) A →
      ∃ O, Elixir.Module.Types.Descr.«bare_difference/2» (D (K + 3)) (.map A) (.map B) = .ok (.map O) ∧
        ∀ w, gdw Ty Nd exp (.map O) w ↔ gdw Ty Nd exp (.map A) w ∧ ¬gdw Ty Nd exp (.map B) w := by
    intro A sA
    obtain ⟨O, runO, -, semO, -⟩ := descr_diff (FV := FVal Ty (gdw Ty Nd exp))
      (groupOps gc 1) gc.fn.ops (m := K + 1) (by omega) sA sB
    refine ⟨O, runO, fun w => ?_⟩
    rw [gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨O, runO, sem⟩ := semO (gdw_unfolded_term gc term ⟨GVal.atm .nil, wf_atm _⟩).2
    obtain rfl := same (by
      rw [unf_diff_term _ (uB _ (by omega)) tb nB, diff_term_dyn _ term nB sB.static,
        ← diff_maps_dyn _ (gdw_unfolded_term gc term ⟨GVal.atm .nil, wf_atm _⟩).2.static sB.static nB]
      exact runO)
    intro w
    rw [sem, eB]
    exact ⟨fun h => ⟨tt w.1, h.2⟩, fun h => ⟨(gdw_unfolded_term gc term w).1, h.2⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf gc ha ta
  obtain ⟨O, runO, sem⟩ := semO sA
  obtain rfl := same (by rw [unf_diff _ (uA _ (by omega)) (uB _ (by omega)) ta tb eb nB]; exact runO)
  intro w
  rw [sem, eA, eB]

end

end Elixir.STTDescrProofsTest.Nest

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

omit g in
theorem eld0_unfC {a : Term} (ha : ELd Fn Nd L N a) (nt : a ≠ .atom "term") : UnfC Fn (E0 Nd L N) a := by
  obtain ⟨T, term, sT⟩ := unfC_term e0_term (e0_shape no) no.fn.top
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
  have et : E0 Nd L N (.atom "term") := e0_term
  have sh := fun {a} (h : E0 Nd L N a) => e0_shape no h
  have unf := fun {a} (h : ELd Fn Nd L N a) => eld0_unfC no h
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
    ops := ElemOk.restrict (ops.mono (by omega)) el ⟨(elT (Nd := Nd)).1, Or.inl rfl⟩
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

omit g in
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
    · exact cn_succ (sub h)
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
    ⟨_, gclass_succ gc sub cn⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Emptiness checks of a recursive group are sound: by induction on the size of values, a check that answers true
under a seen set whose keys hold no values below a size finds no values below that size. The walks of the kinds are
instantiated with the values below the size, `GWB s`. -/


/-- The function fields of groups without function constructors: the top function type. -/
theorem funTop_class {E : Term → Prop} : FunClass E FunTop where
  ops := {
    funF := fun {x} hx => by subst hx; exact FunA.funF (funA_top (E := E))
    union := fun {x y} hx hy m w hm run => by
      subst hx; subst hy
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [show funTopT = .tuple #[.atom "negation", .map []] from rfl, fun_top_union n] at run; cases run
      exact ⟨rfl, fun _ => by simp [funTopT]⟩
    inter := fun {x y} hx hy m w hm run _ => by
      subst hx; subst hy
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [fun_top_inter n] at run; cases run
      exact ⟨rfl, fun _ => by simp⟩
    diff := fun {x y} hx hy m w hm run kw => by
      subst hx; subst hy
      rw [fun_top_diff m] at run; cases run
      simp [kept] at kw }
  top := rfl
  funA := fun {x} hx => by subst hx; exact funA_top


/-- Walking the lines of a BDD, continuing each into `next`, answers true only when no point of the walked positives,
outside the negations, satisfies both, when intersecting positives with literals is exact and the walk of `next` is
sound. -/
theorem walk_sound_next {W : Type} (dsp : Dispatcher) (kind S next : Term) (Inv L : Term → Prop) (Good : W → Prop)
    (InP LitS : Term → W → Prop) (val : W → Term → Bool) (hval : ∀ w t, L t → (val w t = Bool.true ↔ LitS t w))
    (inter : ∀ p t, Inv p → L t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» dsp kind p t S = .ok (.atom "empty") ∧
          ∀ w, Good w → InP p w → ¬LitS t w) ∨
        ∃ p', Inv p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» dsp kind p t S = .ok p' ∧
          ∀ w, Good w → (InP p' w ↔ InP p w ∧ LitS t w))
    (hnext : ∀ pos negs, Inv pos → (∀ N ∈ negs, L N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» dsp kind pos (Term.list negs) (.atom "bdd_top") next S =
        .ok (boolAtom b) ∧
      (b = Bool.true → ∀ w, Good w → InP pos w → (∀ N ∈ negs, ¬LitS N w) → eval (val w) next = Bool.false)) :
    ∀ (ok : Term → Prop) (x : Term), Bdd ok x → (∀ t, ok t → L t) → ∀ pos negs, Inv pos → (∀ N ∈ negs, L N) →
      ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» dsp kind pos (Term.list negs) x next S =
          .ok (boolAtom b) ∧
        (b = Bool.true → ∀ w, Good w → InP pos w → (∀ N ∈ negs, ¬LitS N w) →
          (eval (val w) x && eval (val w) next) = Bool.false) := by
  refine Bdd.induction (P := fun ok x => (∀ t, ok t → L t) → ∀ pos negs, Inv pos → (∀ N ∈ negs, L N) →
      ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» dsp kind pos (Term.list negs) x next S =
          .ok (boolAtom b) ∧
        (b = Bool.true → ∀ w, Good w → InP pos w → (∀ N ∈ negs, ¬LitS N w) →
          (eval (val w) x && eval (val w) next) = Bool.false)) ?_ ?_ ?_ ?_
  · intro ok _ pos negs hp hn
    obtain ⟨b, run, sem⟩ := hnext pos negs hp hn
    exact ⟨b, run, fun hb w g hw hneg => by simpa using sem hb w g hw hneg⟩
  · intro ok _ pos negs _ _
    exact ⟨Bool.true, lines_bot _ _ _ _ _ _, fun _ w _ _ _ => by simp⟩
  · intro ok k x y okl lits pos negs hp hn
    have hl := lits _ okl
    rcases inter pos _ hp hl with ⟨empty, none⟩ | ⟨p', hp', ⟨a, b, rfl⟩, run, sem'⟩
    · refine ⟨Bool.true, lines_leaf_next_empty _ _ _ _ _ _ _ _ _ empty, fun _ w g hw _ => ?_⟩
      rw [eval_leaf]
      cases e : val w (.tuple #[.integer k, x, y])
      · rfl
      · exact absurd ((hval w _ hl).mp e) (none w g hw)
    · obtain ⟨b, run', sem⟩ := hnext _ negs hp' hn
      refine ⟨b, by rw [lines_leaf_next_pos _ _ _ _ _ _ _ _ _ _ _ run]; exact run', fun hb w g hw hneg => ?_⟩
      rw [eval_leaf]
      cases e : val w (.tuple #[.integer k, x, y])
      · rfl
      · rw [sem hb w g ((sem' w g).mpr ⟨hw, (hval w _ hl).mp e⟩) hneg]; rfl
  · intro ok h lit c u d isl okl hc hu hd ic iu idd lits pos negs hp hn
    have hl := lits _ okl
    have lits' : ∀ t, Above ok lit t → L t := fun t ht => lits t ht.1
    have hn' : ∀ N ∈ lit :: negs, L N := fun N m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact hl
      · exact hn N m
    obtain ⟨bd, rd, sd⟩ := idd lits' pos (lit :: negs) hp hn'
    obtain ⟨bu, ru, su⟩ := iu lits' pos negs hp hn
    rw [list_cons] at rd
    have dPart : bd = Bool.true → ∀ w, Good w → InP pos w → (∀ N ∈ negs, ¬LitS N w) → val w lit = Bool.false →
        (eval (val w) d && eval (val w) next) = Bool.false := fun hb w g hw hneg nl =>
      sd hb w g hw fun N m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact fun h => by rw [(hval w _ hl).mpr h] at nl; cases nl
        · exact hneg N m
    have fin : ∀ w, (val w lit = Bool.false → (eval (val w) d && eval (val w) next) = Bool.false) →
        (val w lit = Bool.true → (eval (val w) c && eval (val w) next) = Bool.false) →
        (eval (val w) u && eval (val w) next) = Bool.false →
        (eval (val w) (.tuple #[.integer h, lit, c, u, d]) && eval (val w) next) = Bool.false := by
      intro w a₁ a₂ a₃
      rw [eval_node]
      cases e : val w lit
      · have a := a₁ e
        revert a a₃
        generalize eval (val w) c = C; generalize eval (val w) u = U; generalize eval (val w) d = Dd
        generalize eval (val w) next = Nx
        cases C <;> cases U <;> cases Dd <;> cases Nx <;> simp
      · have a := a₂ e
        revert a a₃
        generalize eval (val w) c = C; generalize eval (val w) u = U; generalize eval (val w) d = Dd
        generalize eval (val w) next = Nx
        cases C <;> cases U <;> cases Dd <;> cases Nx <;> simp
    rcases inter pos lit hp hl with ⟨empty, none⟩ | ⟨p2, hp2, ⟨a, b, rfl⟩, run, sem2⟩
    · refine ⟨bd && bu, ?_, fun hb w g hw hneg => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
        cases bd <;> cases bu <;> simp [empty, rd, ru, Lynx.Except.andAlso, boolAtom]
      · simp only [Bool.and_eq_true] at hb
        exact fin w (dPart hb.1 w g hw hneg) (fun e => absurd ((hval w _ hl).mp e) (none w g hw))
          (su hb.2 w g hw hneg)
    · obtain ⟨bc, rc, sc⟩ := ic lits' _ negs hp2 hn
      refine ⟨bd && bc && bu, ?_, fun hb w g hw hneg => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
        cases bd <;> cases bc <;> cases bu <;> simp [run, rd, rc, ru, Lynx.Except.andAlso, boolAtom]
      · simp only [Bool.and_eq_true] at hb
        exact fin w (dPart hb.1.1 w g hw hneg)
          (fun e => sc hb.1.2 w g ((sem2 w g).mpr ⟨hw, (hval w _ hl).mp e⟩) hneg) (su hb.2 w g hw hneg)


section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- Walking two tuple BDDs answers true only when no tuple satisfies both, under sound element checks. -/
theorem tuple_walk_sound (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSound E K V den Safe)
    {S : List (Term × Term)} (hS : Safe S) {m : Nat} (hm : K + 1 ≤ m) {x y : Term} {okx oky : Term → Prop}
    (wx : Bdd okx x) (lx : ∀ t, okx t → TupleLit E t) (wy : Bdd oky y) (ly : ∀ t, oky t → TupleLit E t) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") (.tuple #[.atom "open", .nil])
        .nil x y (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : List V, (eval (valT E den v) x && eval (valT E den v) y) = Bool.false) := by
  have inter : ∀ p t, TuplePos E p → TupleLit E t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "tuple") p t (.map S) = .ok (.atom "empty") ∧
          ∀ v : List V, True → InPos den p v → ¬LitSem den t v) ∨
        ∃ p', TuplePos E p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "tuple") p t (.map S) = .ok p' ∧
          ∀ v : List V, True → (InPos den p' v ↔ InPos den p v ∧ LitSem den t v) := by
    intro p t hp ht
    rw [line_inter_tuple]
    rcases inter_sem ops sem.toElemSemOps hm hp ht (.map S) with ⟨run, none⟩ | ⟨p', run, hp', sem'⟩
    · exact Or.inl ⟨run, fun v _ => none v⟩
    · refine Or.inr ⟨p', hp', ?_, run, fun v _ => sem' v⟩
      obtain ⟨tag, l, rfl, -⟩ := hp'
      exact ⟨_, _, rfl⟩
  have hval : ∀ (v : List V) t, TupleLit E t → (valT E den v t = Bool.true ↔ LitSem den t v) :=
    fun v t ht => valT_iff sem.toElemSemOps ht
  have line : ∀ pos negs, TuplePos E pos → (∀ N ∈ negs, TupleLit E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") pos (Term.list negs) (.atom "bdd_top")
        (.atom "bdd_top") (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : List V, True → InPos den pos v → (∀ N ∈ negs, ¬LitSem den N v) →
        eval (valT E den v) (.atom "bdd_top") = Bool.false) := by
    intro pos negs hp hn
    obtain ⟨tag, l, rfl, g, el⟩ := hp
    rw [lines_top, line_empty_tuple]
    obtain ⟨b, hb⟩ := line_seen_total (tag := tag) ops dops S el hn
    refine ⟨b, hb m hm, fun e v _ hv hneg => ?_⟩
    have f := line_seen_false ops dops sem hm S hS g el hn v (inPos_iff.mp hv) hneg
    have r := hb m hm
    dsimp only at r
    rw [r, e] at f
    simp [boolAtom] at f
  have next : ∀ pos negs, TuplePos E pos → (∀ N ∈ negs, TupleLit E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") pos (Term.list negs) (.atom "bdd_top") y
        (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : List V, True → InPos den pos v → (∀ N ∈ negs, ¬LitSem den N v) →
        eval (valT E den v) y = Bool.false) := by
    intro pos negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt; exact line pos negs hp hn
    · obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "tuple") (.map S) (.atom "bdd_top") (TuplePos E)
        (TupleLit E) (fun _ : List V => True) (InPos den) (LitSem den) (valT E den) hval inter line oky y wy ly
        pos negs hp hn
      refine ⟨b, by rw [lines_top_next _ _ _ _ _ _ yt]; exact run, fun hb v g hv hneg => ?_⟩
      have := ex hb v g hv hneg
      simpa using this
  obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "tuple") (.map S) y (TuplePos E) (TupleLit E)
    (fun _ : List V => True) (InPos den) (LitSem den) (valT E den) hval inter next okx x wx lx
    (.tuple #[.atom "open", .nil]) [] ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp)
  exact ⟨b, by simpa [Term.list] using run, fun hb v => ex hb v trivial ⟨"open", [], rfl, InT.open_nil v⟩ (by simp)⟩

end


section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}
  {tl : V → Prop}

/-- Walking two list BDDs answers true only when no list satisfies both, under sound element checks. -/
theorem nl_walk_sound (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSoundS E K V den Safe)
    (tsem : TailSem E den tl) {S : List (Term × Term)} (hS : Safe S) {m : Nat} (hm : K + 2 ≤ m) {x y : Term}
    {okx oky : Term → Prop} (wx : Bdd okx x) (lx : ∀ t, okx t → LLit E t) (wy : Bdd oky y)
    (ly : ∀ t, oky t → LLit E t) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "list") (.tuple #[.atom "term", .atom "term"])
        .nil x y (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : LV V, v.xs ≠ [] → ¬tl v.last →
        (eval (valL E den v) x && eval (valL E den v) y) = Bool.false) := by
  have inter : ∀ p t, ListPos E p → LLit E t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "list") p t (.map S) = .ok (.atom "empty") ∧
          ∀ v : LV V, (v.xs ≠ [] ∧ ¬tl v.last) → InPosL den p v → ¬LLitSem den t v) ∨
        ∃ p', ListPos E p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "list") p t (.map S) = .ok p' ∧
          ∀ v : LV V, (v.xs ≠ [] ∧ ¬tl v.last) → (InPosL den p' v ↔ InPosL den p v ∧ LLitSem den t v) := by
    intro p t hp ht
    rcases list_inter_val ops sem.toElemSound (show K ≤ m by omega) S hS hp ht with ⟨run, none⟩ |
      ⟨a, b, ha, hb, run, sem'⟩
    · exact Or.inl ⟨run, fun v g => none v g.1⟩
    · exact Or.inr ⟨_, ⟨a, b, rfl, ha, hb⟩, ⟨a, b, rfl⟩, run, fun v _ => sem' v⟩
  have hval : ∀ (v : LV V) t, LLit E t → (valL E den v t = Bool.true ↔ LLitSem den t v) :=
    fun v t ht => valL_iff sem.toElemSemOps ht
  have line : ∀ pos negs, ListPos E pos → (∀ N ∈ negs, LLit E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "list") pos (Term.list negs) (.atom "bdd_top")
        (.atom "bdd_top") (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : LV V, (v.xs ≠ [] ∧ ¬tl v.last) → InPosL den pos v → (∀ N ∈ negs, ¬LLitSem den N v) →
        eval (valL E den v) (.atom "bdd_top") = Bool.false) := by
    intro pos negs hp hn
    obtain ⟨a, b, rfl, ha, hb⟩ := hp
    obtain ⟨r, hr⟩ := line_list_total ops dops tsem.ok S ha hb hn
    have run := hr m hm
    dsimp only at run
    refine ⟨r, by rw [lines_top, line_empty_list]; exact run, fun e v g hv hneg => ?_⟩
    subst e
    obtain ⟨hxs, hl⟩ := inPosL_iff.mp hv
    obtain ⟨N, mN, hN⟩ := nl_line_sound ops dops sem tsem S hS ha hb hn hm run v.xs g.1 hxs v.last hl g.2
    exact absurd hN (hneg N mN)
  have next : ∀ pos negs, ListPos E pos → (∀ N ∈ negs, LLit E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "list") pos (Term.list negs) (.atom "bdd_top") y
        (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : LV V, (v.xs ≠ [] ∧ ¬tl v.last) → InPosL den pos v → (∀ N ∈ negs, ¬LLitSem den N v) →
        eval (valL E den v) y = Bool.false) := by
    intro pos negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt; exact line pos negs hp hn
    · obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "list") (.map S) (.atom "bdd_top") (ListPos E) (LLit E)
        (fun v : LV V => v.xs ≠ [] ∧ ¬tl v.last) (InPosL den) (LLitSem den) (valL E den) hval inter line oky y wy ly
        pos negs hp hn
      refine ⟨b, by rw [lines_top_next _ _ _ _ _ _ yt]; exact run, fun hb v g hv hneg => ?_⟩
      have := ex hb v g hv hneg
      simpa using this
  obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "list") (.map S) y (ListPos E) (LLit E)
    (fun v : LV V => v.xs ≠ [] ∧ ¬tl v.last) (InPosL den) (LLitSem den) (valL E den) hval inter next okx x wx lx
    (.tuple #[.atom "term", .atom "term"]) [] ⟨_, _, rfl, ops.term, ops.term⟩ (by simp)
  exact ⟨b, by simpa [Term.list] using run, fun hb v ne nl =>
    ex hb v ⟨ne, nl⟩ (inPosL_iff.mpr ⟨fun x _ => sem.term x, sem.term _⟩) (by simp)⟩

end


section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- Walking two map BDDs answers true only when no map satisfies both, under sound element checks. -/
theorem map_walk_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSoundS E K V den Safe)
    (jops : ElemDisj E K) {S : List (Term × Term)} (hS : Safe S) {m : Nat} (hm : K + 4 ≤ m) {x y : Term}
    {okx oky : Term → Prop} (wx : Bdd okx x) (lx : ∀ t, okx t → MapLitV E t) (wy : Bdd oky y)
    (ly : ∀ t, oky t → MapLitV E t) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") (.tuple #[.atom "open", .nil])
        .nil x y (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ w : MW V, (eval (valM E den w) x && eval (valM E den w) y) = Bool.false) := by
  have inter : ∀ p t, MapPosV E p → MapLitV E t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "map") p t (.map S) = .ok (.atom "empty") ∧
          ∀ w : MW V, True → InPosM den p w → ¬NSem den t w) ∨
        ∃ p', MapPosV E p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "map") p t (.map S) = .ok p' ∧
          ∀ w : MW V, True → (InPosM den p' w ↔ InPosM den p w ∧ NSem den t w) := by
    intro p t hp ht
    rw [line_inter_map]
    rcases (inter_val ops dops esem.toElemSound hS hp ht).imp (And.imp_left fun e => e m (by omega)) (Exists.imp fun _ => And.imp_left fun r => r m (by omega)) with ⟨run, none⟩ | ⟨p', run, hp', sem'⟩
    · exact Or.inl ⟨run, fun w _ => none w⟩
    · refine Or.inr ⟨p', hp', ?_, run, fun w _ => sem' w⟩
      obtain ⟨tag, l, rfl, -⟩ := hp'
      exact ⟨_, _, rfl⟩
  have hval : ∀ (w : MW V) t, MapLitV E t → (valM E den w t = Bool.true ↔ NSem den t w) :=
    fun w t ht => ⟨valM_lit ops dops esem.toElemSound ht, valM_true ht⟩
  have line : ∀ pos negs, MapPosV E pos → (∀ N ∈ negs, MapLitV E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) (.atom "bdd_top")
        (.atom "bdd_top") (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ w : MW V, True → InPosM den pos w → (∀ N ∈ negs, ¬NSem den N w) →
        eval (valM E den w) (.atom "bdd_top") = Bool.false) := by
    intro pos negs hp hn
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp
    rw [lines_top, line_empty_map]
    obtain ⟨b, hb⟩ := init_total ops dops jops S gt.plain (fun e me => (sl.1 e me).2) (fun t m => (hn t m).plain)
    have run := hb m (by omega)
    dsimp only at run
    refine ⟨b, run, fun e w _ hw hneg => ?_⟩
    subst e
    obtain ⟨N, mN, hN⟩ := init_sound ops dops esem jops hm hS gt sl hn (by simpa [boolAtom] using run) w
      (inPosM_iff.mp hw)
    exact absurd hN (hneg N mN)
  have next : ∀ pos negs, MapPosV E pos → (∀ N ∈ negs, MapLitV E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) (.atom "bdd_top") y
        (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ w : MW V, True → InPosM den pos w → (∀ N ∈ negs, ¬NSem den N w) →
        eval (valM E den w) y = Bool.false) := by
    intro pos negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt; exact line pos negs hp hn
    · obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "map") (.map S) (.atom "bdd_top") (MapPosV E)
        (MapLitV E) (fun _ : MW V => True) (InPosM den) (NSem den) (valM E den) hval inter line oky y wy ly
        pos negs hp hn
      refine ⟨b, by rw [lines_top_next _ _ _ _ _ _ yt]; exact run, fun hb w g hw hneg => ?_⟩
      have := ex hb w g hw hneg
      simpa using this
  obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "map") (.map S) y (MapPosV E) (MapLitV E)
    (fun _ : MW V => True) (InPosM den) (NSem den) (valM E den) hval inter next okx x wx lx
    (.tuple #[.atom "open", .nil]) [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
  exact ⟨b, by simpa [Term.list] using run, fun hb w =>
    ex hb w trivial (inPosM_iff.mpr (msem_open_top w)) (by simp)⟩

end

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
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

/-- The checks on the semantic element types of a group run from some call depth. -/
theorem eld_ops : ∃ K', K + 3 ≤ K' ∧ ElemOk Ty K' ∧ ElemDiff Ty K' ∧ ElemDisj Ty K' :=
  ⟨K + 3, Nat.le_refl _, gc.ops.mono (by omega),
    (⟨gc.diff⟩ : ElemDiff Ty K).mono (by omega), gc.jops.mono (by omega)⟩

/-- The plain operations on the values below a size. -/
theorem semB (s : Nat) {K' : Nat} (hK : K + 3 ≤ K') :
    ElemSemOps Ty K' (GWB s) (fun a w => gdw Ty Nd exp a w.1) where
  term := fun w => gden_term (term_notin gc) w.1.1
  inter := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_inter gc ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w.1
  diff := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_diff gc ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w.1
  resp := fun he he' c d => gdw_resp gc he he' c _ d

end


section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term}

variable (Fn Nd Ty exp) in
/-- Keys the walks of the group put: nodes, and kinds with their fields. -/
def GrpKey (k : Term) : Prop :=
  k ∈ Nd ∨ (∃ (K : String) (x : Term), k = .cons (.atom K) x ∧
    FieldC Fn (TField Ty) (LF Ty) (MField Ty) K x) ∨
    ∃ (K : String) (x y : Term), k = disjKey K x y ∧
      FieldC Fn (TField Ty) (LF Ty) (MField Ty) K x ∧
      FieldC Fn (TField Ty) (LF Ty) (MField Ty) K y

variable (Fn Nd Ty exp) in
/-- The values a key of the group holds. -/
def keyDen (k : Term) (w : GW) : Prop :=
  (k ∈ Nd ∧ gdw Ty Nd exp k w) ∨
    (∃ (K : String) (x : Term), k = .cons (.atom K) x ∧ (gptW Ty Nd exp w).1.1 = K ∧
      dn K (some x) (gptW Ty Nd exp w).1.2 = Bool.true) ∨
    ∃ (K : String) (x y : Term), k = disjKey K x y ∧ (gptW Ty Nd exp w).1.1 = K ∧
      dn K (some x) (gptW Ty Nd exp w).1.2 = Bool.true ∧
      dn K (some y) (gptW Ty Nd exp w).1.2 = Bool.true

variable (Fn Nd Ty exp) in
/-- Seen sets whose keys hold no values below a size. -/
def GoodB (S : List (Term × Term)) (t : Nat) : Prop :=
  ∀ e ∈ S, ∀ k, GrpKey Fn Nd Ty k → Term.compareExact (Term.fuel k e.1) k e.1 = .eq →
    ∀ w, keyDen Nd Ty exp k w → t ≤ sz w

theorem GoodB.mono {S : List (Term × Term)} {t t' : Nat} (h : GoodB Fn Nd Ty exp S t) (le : t' ≤ t) :
    GoodB Fn Nd Ty exp S t' :=
  fun e me k gk c w hw => Nat.le_trans le (h e me k gk c w hw)

variable (Fn Nd Ty exp) in
/-- Emptiness and inclusion checks under seen sets without values below a size find no values below it. -/
def SoundAt (K' s : Nat) : Prop :=
  ∀ S, GoodB Fn Nd Ty exp S s →
    (∀ a m, Ty a → K' ≤ m →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true") →
      ∀ w, sz w < s → ¬gdw Ty Nd exp a w) ∧
    (∀ a b m, Ty a → Ty b → K' ≤ m →
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (.atom "true") →
      ∀ w, sz w < s → gdw Ty Nd exp a w → gdw Ty Nd exp b w)

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

/-- Sound checks below a size make sound element types of the values below it. -/
theorem soundB {K' s : Nat} (hK : K + 3 ≤ K') (h : SoundAt Fn Nd Ty exp K' s) :
    ElemSoundS Ty K' (GWB s) (fun a w => gdw Ty Nd exp a w.1) (fun S => GoodB Fn Nd Ty exp S s) where
  toElemSemOps := semB gc s hK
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
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

/-- Keys of the group equal by exact comparison hold the same values. -/
theorem keyDen_congr {k k' : Term} (gk : GrpKey Fn Nd Ty k) (gk' : GrpKey Fn Nd Ty k')
    (c : Term.compareExact (Term.fuel k k') k k' = .eq) {w : GW} (h : keyDen Nd Ty exp k w) :
    keyDen Nd Ty exp k' w := by
  have c' := Term.compare_eq_of_compareExact_eq _ _ c
  have cg : ∀ {K : String} {x x' : Term},
      FieldC Fn (TField Ty) (LF Ty) (MField Ty) K x →
      FieldC Fn (TField Ty) (LF Ty) (MField Ty) K x' →
      Term.compare (Term.fuel x x') x x' = .eq → (gptW Ty Nd exp w).1.1 = K →
      dn K (some x) (gptW Ty Nd exp w).1.2 = dn K (some x') (gptW Ty Nd exp w).1.2 := by
    intro K x x' fx fx' cx hn
    subst hn
    exact fieldC_congr (FV := FVal Ty (gdw Ty Nd exp)) (kindsCongr _ _ tlw)
      (fun f => gc.fn.ops.funF f) fx fx' cx _ (gptW _ _ _ w).2.2
  rcases gk with mk | ⟨K, x, rfl, fx⟩ | ⟨K, x, y, rfl, fx, fy⟩ <;>
    rcases gk' with mk' | ⟨K', x', rfl, fx'⟩ | ⟨K', x', y', rfl, fx', fy'⟩
  · rw [← gc.distinct _ mk _ mk' c']; exact h
  · obtain ⟨k₀, z, S, rfl⟩ := gc.shape _ mk
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · obtain ⟨k₀, z, S, rfl⟩ := gc.shape _ mk
    rw [Term.compare_step] at c'; simp [Compare.compareStep, disjKey] at c'
  · obtain ⟨k₀, z, S, rfl⟩ := gc.shape _ mk'
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · rw [Term.compare_cons, Ordering.then_eq_eq, Term.compare_atoms] at c'
    obtain ⟨cK, cx⟩ := c'
    have eK : K = K' := by simpa using cK
    subst eK
    rcases h with ⟨mk, -⟩ | ⟨K₁, x₁, e, hn, hd⟩ | ⟨K₁, x₁, y₁, e, -⟩
    · obtain ⟨k₀, y, S, e⟩ := gc.shape _ mk; cases e
    · simp only [Term.cons.injEq, Term.atom.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inr (Or.inl ⟨_, x', rfl, hn, by rw [← cg fx fx' cx hn]; exact hd⟩)
    · simp [disjKey] at e
  · rw [disjKey, Term.compare_cons, Ordering.then_eq_eq] at c'
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · obtain ⟨k₀, z, S, rfl⟩ := gc.shape _ mk'
    rw [Term.compare_step] at c'; simp [Compare.compareStep, disjKey] at c'
  · rw [disjKey, Term.compare_cons, Ordering.then_eq_eq] at c'
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · rw [disjKey, disjKey, Term.compare_cons, Ordering.then_eq_eq, Term.compare_cons, Ordering.then_eq_eq] at c'
    obtain ⟨cK, cx, cy⟩ := c'
    rw [Term.compare_tuple] at cK
    simp only [List.compareLex_cons_cons, Ordering.then_eq_eq, Term.compare_atoms, List.compareLex_nil_nil] at cK
    have eK : K = K' := by simpa using cK.2
    subst eK
    rcases h with ⟨mk, -⟩ | ⟨K₁, x₁, e, -⟩ | ⟨K₁, x₁, y₁, e, hn, hx, hy⟩
    · obtain ⟨k₀, y, S, e⟩ := gc.shape _ mk; simp [disjKey] at e
    · simp [disjKey] at e
    · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
        and_true, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact Or.inr (Or.inr ⟨_, x', y', rfl, hn, by rw [← cg fx fx' cx hn]; exact hx,
        by rw [← cg fy fy' cy hn]; exact hy⟩)

/-- Putting a key whose values are no smaller than a size keeps the seen set without values below it. -/
theorem goodB_put {S : List (Term × Term)} {t s : Nat} {k : Term} (gS : GoodB Fn Nd Ty exp S t) (le : s ≤ t)
    (gk : GrpKey Fn Nd Ty k) (hk : ∀ w, keyDen Nd Ty exp k w → s ≤ sz w) :
    GoodB Fn Nd Ty exp (S ++ [(k, .atom "true")]) s := by
  intro e me k' gk' c w hw
  rcases mem_put_seen.mp me with rfl | me
  · exact hk w (keyDen_congr gc gk' gk c hw)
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
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term}

theorem point_tuple {w : GW} (h : (gptW Ty Nd exp w).1.1 = "tuple") :
    ∃ vs, w.1 = .tup vs ∧
      (gptW Ty Nd exp w).1.2.2.2 = valT Ty (fun a y => gden Ty Nd exp y a) vs := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [gptW, gpoint] at h ⊢

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

omit gc in
/-- The components of a tuple value, below its size, evaluate the literals of the group as the tuple does. -/
theorem tuple_lift {w : GW} {vs : List GVal} (hv : w.1 = .tup vs) :
    ∃ v' : List (GWB (sz w)), ∀ t, TupleLit Ty t →
      valT Ty (fun a y => gdw Ty Nd exp a y.1) v' t =
        valT Ty (fun a y => gden Ty Nd exp y a) vs t := by
  have wf : ∀ y ∈ vs, GVal.WF y := fun y my => w.2.comp (by rw [hv]; exact my)
  have small : ∀ y ∈ vs, sz (toW y) < sz w := fun y my => by
    simp only [sz, toW_val (wf y my), hv]
    exact GVal.sizeOf_comp (show GVal.Comp y (.tup vs) from my)
  refine ⟨vs.attach.map fun y => ⟨toW y.1, small y.1 y.2⟩, fun t ht => ?_⟩
  have e₁ : valT Ty (fun a y => gdw Ty Nd exp a y.1)
      (vs.attach.map fun y => (⟨toW y.1, small y.1 y.2⟩ : GWB (sz w))) =
      valT Ty (gdw Ty Nd exp) (vs.map toW) := by
    rw [valT_attach (E := Ty) (den := fun a (y : GWB (sz w)) => gdw Ty Nd exp a y.1)
      (den' := fun a y => gdw Ty Nd exp a (toW y)) vs (fun y => ⟨toW y.1, small y.1 y.2⟩)
      (fun _ _ => Iff.rfl)]
    exact (valT_map _ _ _).symm
  have e₂ : valT Ty (fun a y => gden Ty Nd exp y a) vs =
      valT Ty (gdw Ty Nd exp) (vs.map toW) := by
    rw [valT_map]
    exact valT_congr fun y my a => by rw [gdw, toW_val (wf y my)]
  rw [e₁, e₂]

end


section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

theorem keyDen_kind {K₀ : String} {x : Term} {w : GW} (h : keyDen Nd Ty exp (.cons (.atom K₀) x) w) :
    (gptW Ty Nd exp w).1.1 = K₀ ∧ dn K₀ (some x) (gptW Ty Nd exp w).1.2 = Bool.true := by
  rcases h with ⟨mk, -⟩ | ⟨K₁, x₁, e, hn, hd⟩ | ⟨K₁, x₁, y₁, e, -⟩
  · obtain ⟨k, y, S, e⟩ := gc.shape _ mk; cases e
  · simp only [Term.cons.injEq, Term.atom.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hn, hd⟩
  · simp [disjKey] at e

/-- A tuple walk under a seen set without the key of its field, whose keys hold no values smaller than a tuple of
the field below the sizes the checks are sound for, answers false. -/
theorem tuple_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K') (dops : ElemDiff Ty K')
    (IH : ∀ s < n, SoundAt Fn Nd Ty exp K' s) {x : Term} (fx : TField Ty x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") x) e.1)
      (.cons (.atom "tuple") x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB Fn Nd Ty exp S t) {w : GW} (hw : keyDen Nd Ty exp (.cons (.atom "tuple") x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 1 ≤ m) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (.atom "false") := by
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hw
  rw [tuple_empty_step fresh]
  have gk : GrpKey Fn Nd Ty (.cons (.atom "tuple") x) := Or.inr (Or.inl ⟨"tuple", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, fx⟩))))⟩)
  have gS₂ := goodB_put gc gS (Nat.le_trans le₁ le) gk fun w' h' => min₁ w' h'
  rcases fx with ⟨k, rfl⟩ | wx
  · exact tuple_walk_top_leaf _ _ _
  obtain ⟨hn, hd⟩ := keyDen_kind gc h₁
  obtain ⟨vs, hv, hρ⟩ := point_tuple hn
  obtain ⟨v', agree⟩ := tuple_lift hv
  have sem := soundB gc hK (IH (sz w₁) (by omega))
  have okLit : ∀ t, TLit Ty t → TupleOk Ty t := fun t ht => by
    obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
    exact ⟨⟨k, tag, l, rfl, gt, fun e me => id (el e me)⟩, nt⟩
  have ev : eval (valT Ty (fun a y => gdw Ty Nd exp a y.1) v') x = Bool.true := by
    rw [eval_ext wx (ρ := valT Ty (fun a y => gden Ty Nd exp y a) vs)
      fun t ht => agree t ht.1.1, ← hρ, ← denO_bdd tlit_not wx, ← dn_tuple]
    exact hd
  have f := tuple_bdd_false ops dops sem.toElemSound (m := m) (by omega) _ gS₂ wx okLit _ [] ⟨"open", [], rfl,
    Or.inl rfl, by simp⟩ (by simp) v' ⟨"open", [], rfl, InT.open_nil v'⟩ (by simp) ev
  simpa [Term.list] using f

end


theorem lookup_noList (M : List (Term × Term)) (name : String) :
    mapLookup (noList M) (.atom name) = if name = "list" then Option.none else mapLookup M (.atom name) := by
  simp only [noList, mapLookup_remove]
  by_cases h : name = "list"
  · subst h; simp
  · have : Term.compareExact (Term.fuel (.atom name) (.atom "list")) (.atom name) (.atom "list") ≠ .eq := by
      intro c; exact h (by simpa using (compareExact_eq_atom _ _).mp c)
    simp [h]



theorem unf_det {d : Dispatcher} {a : Term} {A B : List (Term × Term)} (hA : Unf d a A) (hB : Unf d a B) : A = B := by
  rcases hA with ⟨rfl, tA⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · rcases hB with ⟨-, tB⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
    · rw [tA] at tB; cases tB; rfl
    · cases h
    · cases h
  · rcases hB with ⟨h, -⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
    · cases h
    · cases h; rfl
    · cases h
  · rcases hB with ⟨h, -⟩ | h | ⟨-, r', rb, rr'⟩
    · cases h
    · cases h
    · rw [ra] at rb; cases rb
      rcases rr with ⟨rfl, tA⟩ | rfl <;> rcases rr' with ⟨h, tB⟩ | h
      · rw [tA] at tB; cases tB; rfl
      · cases h
      · cases h
      · cases h; rfl

theorem tlw_iff {E : Term → Prop} {Nd : List Term} {exp : Term → Term} (w : GW) :
    tlw w ↔ (gptW E Nd exp w).1.1 = "list" := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [tlw, GVal.IsList, gptW, gpoint]

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

/-- The tails of the semantic types of a group: the semantic types holding their values that are not lists. -/
theorem eld_tail {e : Term} (he : Ty e) :
    ∃ e', (∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ Ty e' ∧
      ∀ w, gdw Ty Nd exp e' w ↔ gdw Ty Nd exp e w ∧ ¬tlw w := by
  obtain ⟨e₀, run₀, he₀⟩ := gc.tail he
  have ty : ∀ {e'}, (∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') → Ty e' :=
    fun {e'} run => by
      have := (run₀ K (Nat.le_refl _)).symm.trans (run K gc.hK); cases this; exact he₀
  by_cases te : e = .atom "term"
  · subst te
    obtain ⟨T, run, look⟩ := tail_term_lookup
    have tops : ∀ name x, mapLookup T (.atom name) = some x → name ∈ names ∧ name ≠ "list" ∧ TopAt name x := by
      intro name x h
      rw [look] at h
      obtain ⟨name', m', e'⟩ := tailTerm_keys (by rw [h]; rfl)
      have en : name = name' := by simpa using e'
      subst en
      have nl : name ≠ "list" := fun e => by subst e; rw [tailTerm_list] at h; cases h
      obtain ⟨t, ht, top⟩ := tailTerm_top m' nl
      rw [ht] at h; cases h
      exact ⟨m', nl, top⟩
    refine ⟨.map T, fun m _ => run _, ty fun m _ => run _, fun w => ?_⟩
    · rw [gdw_map_iff gc, tlw_iff (E := Ty) (Nd := Nd) (exp := exp)]
      have tt := gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
      have pt := (gptW Ty Nd exp w).2
      by_cases nl : (gptW Ty Nd exp w).1.1 = "list"
      · rw [nl, look, tailTerm_list, dn_none]
        simp
      · obtain ⟨t, ht, top⟩ := tailTerm_top pt.1 nl
        rw [look, ht, (topAt_fieldC (FV := FVal Ty (gdw Ty Nd exp)) (Fn := Fn) (groupOps gc 0) gc.fn.top
          top).2.2 _ pt.2]
        exact ⟨fun _ => ⟨tt, nl⟩, fun _ => rfl⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf gc he te
  have runT : ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok (.map (noList A)) := by
    intro m hm
    rcases uA m hm with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
    · exact absurd rfl te
    · exact tail_map _ _
    · rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
      rcases rr with ⟨rfl, ta⟩ | rfl <;>
        simp [*, unfold_map, unfold_term, Erlang.maps.«remove/2», noList]
  refine ⟨.map (noList A), runT, ty runT, fun w => ?_⟩
  rw [eA, gdw_map_iff gc, gdw_map_iff gc, tlw_iff (E := Ty) (Nd := Nd) (exp := exp), lookup_noList]
  by_cases nl : (gptW Ty Nd exp w).1.1 = "list"
  · rw [ite_eq_left nl, dn_none]; simp [nl]
  · rw [ite_eq_right nl]; simp [nl]

end


theorem point_list {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {w : GW}
    (h : (gptW Ty Nd exp w).1.1 = "list") :
    ∃ xs last, w.1 = .lst xs last ∧
      (gptW Ty Nd exp w).1.2.2.2 = valL Ty (fun a y => gden Ty Nd exp y a) ⟨xs, last⟩ := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [gptW, gpoint] at h ⊢
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

/-- The tails of the semantic types of a group over the values below a size. -/
theorem tailB (s : Nat) :
    TailSem Ty (fun a (w : GWB s) => gdw Ty Nd exp a w.1) (fun w => tlw w.1) :=
  ⟨fun he => let ⟨e', run, he', sem⟩ := eld_tail gc he; ⟨e', run, he', fun w => sem w.1⟩⟩

omit gc in
/-- The components of a list value, below its size, evaluate the literals of the group as the list does. -/
theorem list_lift {w : GW} {xs : List GVal} {last : GVal} (hv : w.1 = .lst xs last) :
    ∃ v' : LV (GWB (sz w)), v'.xs ≠ [] ∧ ¬tlw v'.last.1 ∧
      valL Ty (fun a y => gden Ty Nd exp y a) ⟨xs, last⟩ =
        valL Ty (gdw Ty Nd exp) ⟨xs.map toW, toW last⟩ ∧ ∀ t, LLit Ty t →
      valL Ty (fun a y => gdw Ty Nd exp a y.1) v' t =
        valL Ty (gdw Ty Nd exp) ⟨xs.map toW, toW last⟩ t := by
  have lv := w.2.local
  rw [hv] at lv
  have comp : ∀ y, (y ∈ xs ∨ y = last) → GVal.Comp y (.lst xs last) := fun y h => h
  have wf : ∀ y, (y ∈ xs ∨ y = last) → GVal.WF y := fun y h => w.2.comp (by rw [hv]; exact comp y h)
  have small : ∀ y, (y ∈ xs ∨ y = last) → sz (toW y) < sz w := fun y h => by
    simp only [sz, toW_val (wf y h), hv]
    exact GVal.sizeOf_comp (comp y h)
  let v' : LV (GWB (sz w)) := ⟨xs.attach.map fun y => ⟨toW y.1, small y.1 (Or.inl y.2)⟩,
    ⟨toW last, small last (Or.inr rfl)⟩⟩
  have e₂ : valL Ty (fun a y => gden Ty Nd exp y a) ⟨xs, last⟩ =
      valL Ty (gdw Ty Nd exp) ⟨xs.map toW, toW last⟩ := by
    rw [valL_map]
    exact valL_congr fun y my a => by rw [gdw, toW_val (wf y my)]
  refine ⟨v', by simpa [v'] using lv.1, by simpa [v', tlw, toW_val (wf last (Or.inr rfl))] using lv.2, e₂,
    fun t ht => ?_⟩
  have e₁ : valL Ty (fun a y => gdw Ty Nd exp a y.1) v' =
      valL Ty (gdw Ty Nd exp) ⟨xs.map toW, toW last⟩ := by
    have h := valL_map (E := Ty) (gdw Ty Nd exp) Subtype.val v'.xs v'.last
    have ex : v'.xs.map Subtype.val = xs.map toW := by
      simp [v', List.map_map]
    rw [ex] at h
    exact h.symm
  rw [e₁]

end


section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

/-- A list walk under a seen set without the key of its field, whose keys hold no values smaller than a list of the
field below the sizes the checks are sound for, answers false. -/
theorem list_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K') (dops : ElemDiff Ty K')
    (IH : ∀ s < n, SoundAt Fn Nd Ty exp K' s) {x : Term} (fx : LF Ty x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "list") x) e.1)
      (.cons (.atom "list") x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB Fn Nd Ty exp S t) {w : GW} (hw : keyDen Nd Ty exp (.cons (.atom "list") x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 2 ≤ m) :
    Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) = .ok (.atom "false") := by
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hw
  have gk : GrpKey Fn Nd Ty (.cons (.atom "list") x) := Or.inr (Or.inl ⟨"list", x, rfl, Or.inr (Or.inr (Or.inr (Or.inl
    ⟨rfl, fx⟩)))⟩)
  have gS₂ := goodB_put gc gS (Nat.le_trans le₁ le) gk fun w' h' => min₁ w' h'
  obtain ⟨hn, hd⟩ := keyDen_kind gc h₁
  obtain ⟨xs, last, hv, hρ⟩ := point_list hn
  obtain ⟨v', ne, ntl, e₂, agree⟩ := list_lift hv
  have wx : Bdd (LLit Ty) x := fx.mono fun t ht => by
    obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
    exact ⟨k, a, b, rfl, id ha, id hb⟩
  have sem := soundB gc hK (IH (sz w₁) (by omega))
  have tail := tailB gc (sz w₁)
  obtain ⟨b, run⟩ := list_total ops dops tail.ok S wx
  cases b
  · exact run m hm
  · exfalso
    have f := nl_list_sound ops dops sem tail (m := m) hm wx S fresh gS₂ (run m hm) v' ne ntl
    rw [dn_listL (tyBase gc) fx (hρ.trans e₂), dL, eval_ext fx (ρ := valL Ty
      (fun a y => gdw Ty Nd exp a y.1) v') fun t ht => (agree t ht).symm, f] at hd
    cases hd

end


theorem mapLitV_mono {E E' : Term → Prop} (h : ∀ e, E e → E' e) {t : Term} (ht : MapLitV E t) : MapLitV E' t := by
  obtain ⟨k, tag, l, rfl, g, sl⟩ := ht
  refine ⟨k, tag, l, rfl, ?_, fun e me => ⟨(sl.1 e me).1, ?_⟩, sl.2⟩
  · rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨dl, rfl, fun e me => ⟨(dv.1 e me).1, h _ (dv.1 e me).2⟩, dv.2⟩)
  · obtain ⟨u, o, he, hu⟩ := (sl.1 e me).2
    exact ⟨u, o, he, h _ hu⟩

theorem point_map {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {w : GW}
    (h : (gptW Ty Nd exp w).1.1 = "map") :
    ∃ fs, w.1 = .mp fs ∧
      (gptW Ty Nd exp w).1.2.2.2 = valM Ty (fun a y => gden Ty Nd exp y a) (gmw fs) := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [gptW, gpoint] at h ⊢

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

/-- The plain operations on well-formed values, with emptiness sound under no seen set. -/
theorem semGW {K' : Nat} (hK : K + 3 ≤ K') :
    ElemSound Ty K' GW (gdw Ty Nd exp) (fun _ => False) where
  term := fun w => gden_term (term_notin gc) w.1
  inter := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_inter gc ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w
  diff := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_diff gc ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w
  resp := fun he he' c d => gdw_resp gc he he' c _ d
  sound := fun _ h => h.elim

omit gc in
/-- The components of a map value, below its size, evaluate the literals of the group as the map does. -/
theorem map_lift {w : GW} {fs : List (MKey × GVal)} (hv : w.1 = .mp fs) :
    ∃ v' : MW (GWB (sz w)),
      valM Ty (fun a y => gden Ty Nd exp y a) (gmw fs) =
        valM Ty (gdw Ty Nd exp) (fun k => (gmw fs k).map toW) ∧ ∀ t, MapLitV Ty t →
      valM Ty (fun a y => gdw Ty Nd exp a y.1) v' t =
        valM Ty (gdw Ty Nd exp) (fun k => (gmw fs k).map toW) t := by
  have comp : ∀ k y, y ∈ gmw fs k → GVal.Comp y (.mp fs) := fun k y h => gmw_comp h
  have wf : ∀ k y, y ∈ gmw fs k → GVal.WF y := fun k y h => w.2.comp (by rw [hv]; exact comp k y h)
  have small : ∀ k y, y ∈ gmw fs k → sz (toW y) < sz w := fun k y h => by
    simp only [sz, toW_val (wf k y h), hv]
    exact GVal.sizeOf_comp (comp k y h)
  let v' : MW (GWB (sz w)) := fun k => (gmw fs k).attach.map fun y => ⟨toW y.1, small k y.1 y.2⟩
  have e₂ : valM Ty (fun a y => gden Ty Nd exp y a) (gmw fs) =
      valM Ty (gdw Ty Nd exp) (fun k => (gmw fs k).map toW) := by
    rw [valM_map]
    exact valM_congr fun k y e a => by rw [gdw, toW_val (wf k y e)]
  refine ⟨v', e₂, fun t ht => ?_⟩
  have e₁ : valM Ty (fun a y => gdw Ty Nd exp a y.1) v' =
      valM Ty (gdw Ty Nd exp) (fun k => (gmw fs k).map toW) := by
    have h := valM_map (E := Ty) (gdw Ty Nd exp) Subtype.val v'
    have ex : (fun k => (v' k).map Subtype.val) = fun k => (gmw fs k).map toW := by
      funext k
      simp only [v', Option.map_map]
      have : ∀ (o : Option GVal) (f : {y // y ∈ o} → GWB (sz w)), (∀ y, (f y).1 = toW y.1) →
          Option.map (Subtype.val ∘ f) o.attach = Option.map toW o := by
        intro o f hf
        cases o <;> simp [hf]
      exact this (gmw fs k) _ fun y => rfl
    rw [ex] at h
    exact h.symm
  rw [e₁]

end


theorem map_walk_top_leaf (m : Nat) (k : Int) (S : Term) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 1)) (.atom "map") (.tuple #[.atom "open", .nil]) .nil
      (.tuple #[.integer k, .atom "open", .nil]) (.atom "bdd_top") S = .ok (.atom "false") := by
  have merge : ∀ (mod name : String) (caps : Array Term),
      Erlang.orddict.«merge/3» (D (m + 1)) (.function false mod name 3 caps) .nil .nil = .ok .nil := by
    intro mod name caps; rw [Erlang.orddict.«merge/3».eq_def]; simp [Erlang.erlang.«is_function/2»]
  simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_empty?/4»,
    Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«map_line_intersection/3»,
    Elixir.Module.Types.Descr.«map_literal_intersection/6», merge, init_open_nil]

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass Fn Nd Ty exp K)
include gc

/-- A map walk under a seen set without the key of its field, whose keys hold no values smaller than a map of the
field below the sizes the checks are sound for, answers false. -/
theorem map_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K') (dops : ElemDiff Ty K')
    (jops : ElemDisj Ty K')
    (IH : ∀ s < n, SoundAt Fn Nd Ty exp K' s) {x : Term} (fx : MField Ty x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "map") x) e.1)
      (.cons (.atom "map") x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB Fn Nd Ty exp S t) {w : GW} (hw : keyDen Nd Ty exp (.cons (.atom "map") x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) = .ok (.atom "false") := by
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hw
  have gk : GrpKey Fn Nd Ty (.cons (.atom "map") x) := Or.inr (Or.inl ⟨"map", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨rfl, fx⟩))))⟩)
  have gS₂ := goodB_put gc gS (Nat.le_trans le₁ le) gk fun w' h' => min₁ w' h'
  have lift : ∀ t, MLit Ty t → MapLitV Ty t := fun t ht =>
    mapLitV_mono (fun e he => id he) ht.1
  have field : MapField Ty x := fx.imp id fun wx => wx.mono fun t ht => mlit_ok ⟨lift t ht, ht.2⟩
  obtain ⟨b, run⟩ := map_total ops dops jops S field
  cases b
  · exact run m (by omega)
  exfalso
  have r := run m (by omega)
  dsimp only at r
  rw [map_empty_step fresh] at r
  obtain ⟨hn, hd⟩ := keyDen_kind gc h₁
  obtain ⟨fs, hv, hρ⟩ := point_map hn
  rcases fx with ⟨k, rfl⟩ | wx
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [map_walk_top_leaf] at r; simp [boolAtom] at r
  obtain ⟨v', e₂, agree⟩ := map_lift hv
  have sem := soundB gc hK (IH (sz w₁) (by omega))
  have unsat := map_bdd_sound ops dops sem jops (m := m) hm _ gS₂ wx lift _ []
    ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp) (by simpa [boolAtom, Term.list, fieldsTerm] using r) v'
    (inPosM_iff.mpr ⟨fun s => fsem_nil.mpr (Or.inl rfl), fun k i => Or.inl rfl⟩) (by simp)
  rw [dn_map, hρ, e₂, denO_bdd mlit_not wx, eval_ext wx (ρ := valM Ty
    (fun a y => gdw Ty Nd exp a y.1) v') fun t ht => (agree t ht.1).symm, unsat] at hd
  cases hd

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

/-- Kind keys of a seen set hold only values larger than a size. -/
def KindsAbove (Nd : List Term) (Ty : Term → Prop) (exp : Term → Term) (S : List (Term × Term)) (s : Nat) : Prop :=
  ∀ e ∈ S, ∀ (K₀ : String) (x : Term), GrpKey FunTop Nd Ty (.cons (.atom K₀) x) →
    Term.compareExact (Term.fuel (.cons (.atom K₀) x) e.1) (.cons (.atom K₀) x) e.1 = .eq →
    ∀ w, keyDen Nd Ty exp (.cons (.atom K₀) x) w → s < sz w

omit gc in
theorem fresh_of_above {S : List (Term × Term)} {w : GW} (hS : KindsAbove Nd Ty exp S (sz w)) {K₀ : String}
    {x : Term} (gk : GrpKey FunTop Nd Ty (.cons (.atom K₀) x)) (hw : keyDen Nd Ty exp (.cons (.atom K₀) x) w) :
    S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom K₀) x) e.1) (.cons (.atom K₀) x) e.1 = .eq)) =
      Bool.false := by
  cases h : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom K₀) x) e.1)
    (.cons (.atom K₀) x) e.1 = .eq))
  · rfl
  · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
    have := hS e me K₀ x gk (of_decide_eq_true c) w hw
    omega

/-- The emptiness check of a map type of the group, under a seen set whose keys hold no values smaller than one of its
values, and whose kind keys hold only larger ones, answers false. -/
theorem descr_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K')
    (IH : ∀ s < n, SoundAt FunTop Nd Ty exp K' s) {M : List (Term × Term)}
    (sM : DescrC FunTop (TField Ty) (LF Ty) (MField Ty) M) {S : List (Term × Term)}
    {t : Nat} (gS : GoodB FunTop Nd Ty exp S t) {w : GW} (above : KindsAbove Nd Ty exp S (sz w))
    (hw : gdw Ty Nd exp (.map M) w) (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (.atom "false") := by
  rw [gdw_map_iff gc] at hw
  have pt := (gptW Ty Nd exp w).2
  generalize hq : (gptW Ty Nd exp w).1 = q at hw pt
  obtain ⟨name, p⟩ := q
  simp only at hw pt
  have hq₁ : (gptW Ty Nd exp w).1.1 = name := by rw [hq]
  have hq₂ : (gptW Ty Nd exp w).1.2 = p := by rw [hq]
  have kd : ∀ x, mapLookup M (.atom name) = some x → keyDen Nd Ty exp (.cons (.atom name) x) w := fun x h =>
    Or.inr (Or.inl ⟨name, x, rfl, hq₁, by rw [hq₂, ← h]; exact hw⟩)
  have gk : ∀ x, mapLookup M (.atom name) = some x → GrpKey FunTop Nd Ty (.cons (.atom name) x) := fun x h =>
    Or.inr (Or.inl ⟨name, x, rfl, sM.fields name x h⟩)
  have ne : M ≠ [] := by rintro rfl; simp [mapLookup, dn_none] at hw
  have lit : ∀ t, TLit Ty t → TupleOk Ty t := fun t ht => by
    obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
    exact ⟨⟨k, tag, l, rfl, gt, fun e me => id (el e me)⟩, nt⟩
  -- the kinds other than the value's run to booleans, the value's to false
  have tup : ∃ b, (∀ x, mapLookup M (.atom "tuple") = some x →
      Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (name = "tuple" → b = Bool.false) := by
    cases hx : mapLookup M (.atom "tuple") with
    | none =>
      refine ⟨Bool.true, fun _ h => by simp at h, fun e => ?_⟩
      subst e; rw [hx, dn_none] at hw; cases hw
    | some x =>
      have fx : TField Ty x := fieldC_tuple (sM.fields _ x hx)
      obtain ⟨b, run⟩ := tuple_total ops dops S (w := x) (fx.imp id fun wx => wx.mono fun t ht => lit t ht)
      refine ⟨b, fun x' h => by cases h; exact run m (by omega), fun e => ?_⟩
      have r := run m (by omega)
      dsimp only at r
      subst e
      have := tuple_step gc hK ops dops IH fx (fresh_of_above above (gk x hx) (kd x hx)) gS (kd x hx) le lt
        (m := m) (by omega)
      rw [r] at this
      cases b <;> simp_all [boolAtom]
  have lst : ∃ b, (∀ x, mapLookup M (.atom "list") = some x →
      Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (name = "list" → b = Bool.false) := by
    cases hx : mapLookup M (.atom "list") with
    | none =>
      refine ⟨Bool.true, fun _ h => by simp at h, fun e => ?_⟩
      subst e; rw [hx, dn_none] at hw; cases hw
    | some x =>
      have fx : LF Ty x := fieldC_list (sM.fields _ x hx)
      have wx : Bdd (LLit Ty) x := fx.mono fun t ht => by
        obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
        exact ⟨k, a, b, rfl, id ha, id hb⟩
      obtain ⟨b, run⟩ := list_total ops dops (tailB gc 0).ok S wx
      refine ⟨b, fun x' h => by cases h; exact run m (by omega), fun e => ?_⟩
      have r := run m (by omega)
      dsimp only at r
      subst e
      have := list_step gc hK ops dops IH fx (fresh_of_above above (gk x hx) (kd x hx)) gS (kd x hx) le lt
        (m := m) (by omega)
      rw [r] at this
      cases b <;> simp_all [boolAtom]
  have mp : ∃ b, (∀ x, mapLookup M (.atom "map") = some x →
      Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (name = "map" → b = Bool.false) := by
    cases hx : mapLookup M (.atom "map") with
    | none =>
      refine ⟨Bool.true, fun _ h => by simp at h, fun e => ?_⟩
      subst e; rw [hx, dn_none] at hw; cases hw
    | some x =>
      have fx : MField Ty x := fieldC_map (sM.fields _ x hx)
      have field : MapField Ty x := fx.imp id fun wx => wx.mono fun t ht =>
        mlit_ok ⟨mapLitV_mono (fun e he => id he) ht.1, ht.2⟩
      obtain ⟨b, run⟩ := map_total ops dops jops S field
      refine ⟨b, fun x' h => by cases h; exact run m (by omega), fun e => ?_⟩
      have r := run m (by omega)
      dsimp only at r
      subst e
      have := map_step gc hK ops dops jops IH fx (fresh_of_above above (gk x hx) (kd x hx)) gS (kd x hx) le
        lt (m := m) hm
      rw [r] at this
      cases b <;> simp_all [boolAtom]
  have fn : ∃ b, (∀ x, mapLookup M (.atom "fun") = some x →
      Elixir.Module.Types.Descr.«fun_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (name = "fun" → b = Bool.false) := by
    cases hx : mapLookup M (.atom "fun") with
    | none =>
      refine ⟨Bool.true, fun _ h => by simp at h, fun e => ?_⟩
      subst e; rw [hx, dn_none] at hw; cases hw
    | some x =>
      have fx : FunTop x := fieldC_fun (sM.fields _ x hx)
      subst fx
      refine ⟨Bool.false, fun x' h => ?_, fun _ => rfl⟩
      simp only [Option.some.injEq] at h
      subst h
      simp [funTopT, Elixir.Module.Types.Descr.«fun_empty?/2», boolAtom]
  obtain ⟨bt, rt, nt⟩ := tup
  obtain ⟨bl, rl, nl⟩ := lst
  obtain ⟨bm, rm, nm⟩ := mp
  obtain ⟨bf, rf, nf⟩ := fn
  rw [descr_empty_run (D m) sM.static ne rt rm rl rf]
  obtain ⟨x, hx⟩ : ∃ x, mapLookup M (.atom name) = some x := by
    cases h : mapLookup M (.atom name)
    · rw [h, dn_none] at hw; cases hw
    · exact ⟨_, rfl⟩
  rcases names_mem pt.1 with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hx, boolAtom]
  · simp [hx, boolAtom]
  · simp [hx, nf rfl, boolAtom]
  · simp [hx, nl rfl, boolAtom]
  · simp [hx, nt rfl, boolAtom]
  · simp [hx, nm rfl, boolAtom]

end

/-- Semantic types unfold, the top type included, to map types holding the same values. -/
theorem eld_unfT {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
    (gc : GClass Fn Nd Ty exp K) {a : Term} (ha : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC Fn (TField Ty) (LF Ty) (MField Ty) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨-, sT⟩ := gdw_unfolded_term gc term ⟨GVal.atm .nil, wf_atm _⟩
    exact ⟨T, fun m _ => Or.inl ⟨rfl, term⟩, sT, fun w =>
      ⟨fun _ => (gdw_unfolded_term gc term w).1, fun _ => gden_term (term_notin gc) w.1⟩⟩
  · exact eld_unf gc ha ta

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

/-- A kind check of a field holding a value, under a seen set without its key whose keys hold no values smaller than
the value, answers false. -/
theorem kind_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K')
    (IH : ∀ s < n, SoundAt FunTop Nd Ty exp K' s) {name : String} {x : Term}
    (fx : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom name) x) e.1)
      (.cons (.atom name) x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB FunTop Nd Ty exp S t) {w : GW} (hw : keyDen Nd Ty exp (.cons (.atom name) x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (.atom "false") := by
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Elixir.Module.Types.Descr.«empty_key?/3»]
  · simp [Elixir.Module.Types.Descr.«empty_key?/3»]
  · have := fieldC_fun fx
    subst this
    exact fun_top_ne _ _
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      list_step gc hK ops dops IH (fieldC_list fx) fresh gS hw le lt (m := m) (by omega)
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      tuple_step gc hK ops dops IH (fieldC_tuple fx) fresh gS hw le lt (m := m) (by omega)
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      map_step gc hK ops dops jops IH (fieldC_map fx) fresh gS hw le lt (m := m) hm

/-- The inclusion check of semantic types, under a seen set whose keys hold no values below a size, answers true only
when the values below the size of the first are in the second. -/
theorem edsub_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K')
    (IH : ∀ s < n, SoundAt FunTop Nd Ty exp K' s) {a b : Term} (ha : Ty a)
    (hb : Ty b) {S : List (Term × Term)} (gS : GoodB FunTop Nd Ty exp S n) {m : Nat}
    (hm : K' + 4 ≤ m)
    (run : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (.atom "true"))
    (w : GW) (lt : sz w < n) (hw : gdw Ty Nd exp a w) : gdw Ty Nd exp b w := by
  by_cases tb : b = .atom "term"
  · subst tb; exact gden_term (term_notin gc) w.1
  obtain ⟨A, uA, sA, eA⟩ := eld_unfT gc ha
  obtain ⟨B, uB, sB, eB⟩ := eld_unfT gc hb
  rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) tb sA.static sB.static, edsub_walk _ A B _ sA.static] at run
  have walk := iterator_soundS (D m) B (.map S) (mapEntries A) run
  rw [eA, gdw_map_iff gc] at hw
  rw [eB, gdw_map_iff gc]
  have pt := (gptW Ty Nd exp w).2
  generalize hq : (gptW Ty Nd exp w).1 = q at hw pt ⊢
  obtain ⟨name, p⟩ := q
  simp only at hw pt ⊢
  have hq₁ : (gptW Ty Nd exp w).1.1 = name := by rw [hq]
  have hq₂ : (gptW Ty Nd exp w).1.2 = p := by rw [hq]
  cases hA : mapLookup A (.atom name) with
  | none => rw [hA, dn_none] at hw; cases hw
  | some x =>
  rw [hA] at hw
  refine Classical.byContradiction fun nb => ?_
  have nb' : dn name (mapLookup B (.atom name)) p = Bool.false := by simpa using nb
  obtain ⟨e, me, qe, ex'⟩ := lookup_entry hA
  have e1 : e.1 = .atom name := by simpa using Lynx.Term.compareExact_eq_symm qe
  have key := walk e me
  rw [e1, ex'] at key
  have fresh : ∀ y, FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name y →
      dn name (some y) p = Bool.true →
      S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom name) y) e.1)
        (.cons (.atom name) y) e.1 = .eq)) = Bool.false := fun y fy hy => by
    cases h : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom name) y) e.1)
      (.cons (.atom name) y) e.1 = .eq))
    · rfl
    · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
      have := gS e me _ (Or.inr (Or.inl ⟨name, y, rfl, fy⟩)) (of_decide_eq_true c) w
        (Or.inr (Or.inl ⟨name, y, rfl, hq₁, by rw [hq₂]; exact hy⟩))
      omega
  have step := fun y fy hy => kind_step gc hK ops dops jops IH (name := name) (x := y) fy (fresh y fy hy) gS
    (w := w) (Or.inr (Or.inl ⟨name, y, rfl, hq₁, by rw [hq₂]; exact hy⟩)) (Nat.le_of_lt lt) lt (m := m) hm
  have fx := sA.fields name x hA
  rcases key with ⟨y, w', hy, rd, e⟩ | ⟨hy, e⟩
  · obtain ⟨w'', rd', k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := m) (by omega) fx (sB.fields name y hy)
    rw [rd] at rd'; cases rd'
    have hd := sem p pt.2
    rw [hy] at nb'
    rw [hw, nb'] at hd
    cases kw : kept (.atom name, w')
    · rw [keptO_false kw, dn_none] at hd; cases hd
    · rw [keptO_true kw] at hd
      rcases e with rfl | rfl | e
      · simp [kept] at kw
      · simp [kept] at kw
      · rw [step w' (k kw).1 (by simpa using hd)] at e; simp at e
  · rw [step x fx hw] at e; simp at e

end


theorem empty_term_seen (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d (.atom "term") S = .ok (.atom "false") := by
  unfold Elixir.Module.Types.Descr.«empty_seen?/2»; rfl

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

/-- The emptiness check of a semantic type, under a seen set whose keys hold no values below a size, answers true only
when the type holds no values below it. -/
theorem empty_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K')
    (IH : ∀ s < n, SoundAt FunTop Nd Ty exp K' s) {a : Term} (ha : Ty a) {S : List (Term × Term)}
    (gS : GoodB FunTop Nd Ty exp S n) {m : Nat} (hm : K' + 4 ≤ m)
    (run : Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true"))
    (w : GW) (lt : sz w < n) : ¬gdw Ty Nd exp a w := by
  intro hw
  have aboveOf : ∀ {S : List (Term × Term)} {t : Nat}, GoodB FunTop Nd Ty exp S t → ∀ s, s < t →
      KindsAbove Nd Ty exp S s := fun gS' s st e me K₀ x gk c w' hk =>
    Nat.lt_of_lt_of_le st (gS' e me _ gk c w' hk)
  rcases gc.cases ha with rfl | mn | ⟨M, rfl, sM⟩
  · rw [empty_term_seen] at run; simp at run
  · obtain ⟨w₀, h₀, le₀, min₀⟩ := exists_min hw
    have tr : IsTriple a := let ⟨k, x, S, e⟩ := gc.shape a mn; ⟨_, _, _, e⟩
    have fresh : seenK S a = Bool.false := by
      cases h : seenK S a
      · rfl
      · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
        have := gS e me a (Or.inl mn) (of_decide_eq_true c) w₀ (Or.inl ⟨mn, h₀⟩)
        omega
    have put : Erlang.maps.«put/3» a (.atom "true") (.map S) = .ok (.map (S ++ [(a, .atom "true")])) := by
      simp [Erlang.maps.«put/3», mapPut_fresh fresh]
    obtain ⟨he, ne⟩ := gc.expd a mn
    rw [empty_node_fresh (D m) tr fresh put (gc.run a mn m (by omega))] at run
    have h₀' : gdw Ty Nd exp (exp a) w₀ := by
      have := h₀; rw [gdw, gden_node mn ne] at this; exact this
    have gS₁ : GoodB FunTop Nd Ty exp (S ++ [(a, .atom "true")]) (sz w₀) :=
      goodB_put gc gS (by omega) (Or.inl mn) fun w' h' => by
        rcases h' with ⟨-, h'⟩ | ⟨K₀, x, e, -⟩ | ⟨K₀, x, y, e, -⟩
        · exact min₀ w' h'
        · obtain ⟨k, y, S', e'⟩ := gc.shape a mn; rw [e'] at e; cases e
        · obtain ⟨k, y', S', e'⟩ := gc.shape a mn; rw [e'] at e; simp [disjKey] at e
    have above : KindsAbove Nd Ty exp (S ++ [(a, .atom "true")]) (sz w₀) := by
      intro e me K₀ x gk c w' hk
      rcases mem_put_seen.mp me with rfl | me
      · have c' := Term.compare_eq_of_compareExact_eq _ _ c
        obtain ⟨k, y, S', e'⟩ := gc.shape a mn
        rw [e', Term.compare_step] at c'; simp [Compare.compareStep] at c'
      · have := gS e me _ gk c w' hk; omega
    rcases gc.cases he with ht | mn' | ⟨M, hM, sM⟩
    · rw [ht, empty_term_seen] at run; simp at run
    · exact ne mn'
    · rw [hM] at run h₀'
      rw [descr_step gc hK ops dops jops IH sM gS₁ above h₀' (Nat.le_refl _) (by omega) (m := m) hm] at run
      simp at run
  · rw [descr_step gc hK ops dops jops IH sM gS (aboveOf gS _ lt) hw (Nat.le_of_lt lt) lt (m := m) hm] at run
    simp at run

/-- Emptiness and inclusion checks of the semantic types of a group are sound below every size. -/
theorem sound_all {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') (n : Nat) :
    SoundAt FunTop Nd Ty exp K' n := by
  suffices h : ∀ n, ∀ s ≤ n, SoundAt FunTop Nd Ty exp K' s from h n n (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro s hs S _
    exact ⟨fun _ _ _ _ _ w lt => absurd lt (by omega), fun _ _ _ _ _ _ _ w lt => absurd lt (by omega)⟩
  | succ n ih =>
    intro s hs
    by_cases le : s ≤ n
    · exact ih s le
    have IH : ∀ s' < s, SoundAt FunTop Nd Ty exp K' s' := fun s' lt => ih s' (by omega)
    intro S gS
    refine ⟨fun a m ha hm run w lt => ?_, fun a b m ha hb hm run w lt hw => ?_⟩
    · obtain ⟨b, rb⟩ := ops.empty ha S
      have e := (rb m hm).symm.trans run
      have run' := rb (m + 4) (by omega)
      rw [show b = Bool.true by cases b <;> simp_all [boolAtom]] at run'
      exact empty_step gc hK ops dops jops IH ha gS (m := m + 4) (by omega) run' w lt
    · obtain ⟨c, rc⟩ := ops.sub ha hb S
      have e := (rc m hm).symm.trans run
      have run' := rc (m + 4) (by omega)
      rw [show c = Bool.true by cases c <;> simp_all [boolAtom]] at run'
      exact edsub_step gc hK ops dops jops IH ha hb gS (m := m + 4) (by omega) run' w lt hw

/-- Emptiness checks of the semantic types of a group answer true, with no seen set, only for empty types. -/
theorem group_sound {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {a : Term}
    (ha : Ty a) {m : Nat} (hm : K' ≤ m)
    (run : Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (.atom "true")) (w : GW) :
    ¬gdw Ty Nd exp a w :=
  (sound_all gc hK ops dops jops (sz w + 1) [] (fun e me => by simp at me)).1 a m ha hm run w (by omega)

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

/-- The disjointness check of the fields of a kind that share a value, under a seen set whose keys hold no values
below a larger size, answers false, given that walking both fields under the put disjointness key answers false when
the key's least value bounds the seen set. -/
theorem disj_frame {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {kind : String}
    {x y top : Term} (fx : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) kind x)
    (fy : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) kind y)
    (htop : Elixir.Module.Types.Descr.«bdd_line_top/1» (.atom kind) = .ok top)
    (xb : x ≠ .atom "bdd_bot") (yb : y ≠ .atom "bdd_bot") {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd Ty exp S n) {w : GW} (hx : keyDen Nd Ty exp (.cons (.atom kind) x) w)
    (hy : keyDen Nd Ty exp (.cons (.atom kind) y) w) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m)
    (walk : ∀ w₁, keyDen Nd Ty exp (disjKey kind x y) w₁ →
      GoodB FunTop Nd Ty exp (S ++ [(disjKey kind x y, .atom "true")]) (sz w₁) →
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom kind) top .nil x y
        (.map (S ++ [(disjKey kind x y, .atom "true")])) = .ok (.atom "false")) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom kind) x y (.map S) = .ok (.atom "false") := by
  obtain ⟨hn, hdx⟩ := keyDen_kind gc hx
  obtain ⟨-, hdy⟩ := keyDen_kind gc hy
  have hxy : keyDen Nd Ty exp (disjKey kind x y) w := Or.inr (Or.inr ⟨kind, x, y, rfl, hn, hdx, hdy⟩)
  have gk : GrpKey FunTop Nd Ty (disjKey kind x y) := Or.inr (Or.inr ⟨kind, x, y, rfl, fx, fy⟩)
  by_cases same : Term.compareExact (Term.fuel y x) y x = .eq
  · rw [disjoint_same _ _ _ _ _ same xb yb]
    have fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom kind) x) e.1)
        (.cons (.atom kind) x) e.1 = .eq)) = Bool.false := by
      cases h : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom kind) x) e.1)
        (.cons (.atom kind) x) e.1 = .eq))
      · rfl
      · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
        have := gS e me _ (Or.inr (Or.inl ⟨kind, x, rfl, fx⟩)) (of_decide_eq_true c) w hx
        omega
    exact kind_step gc hK ops dops jops (fun s _ => sound_all gc hK ops dops jops s) fx fresh gS hx
      (Nat.le_of_lt lt) lt hm
  have fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (disjKey kind x y) e.1) (disjKey kind x y) e.1 =
      .eq)) = Bool.false := by
    cases h : S.any (fun e => decide (Term.compareExact (Term.fuel (disjKey kind x y) e.1) (disjKey kind x y) e.1 =
      .eq))
    · rfl
    · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
      have := gS e me _ gk (of_decide_eq_true c) w hxy
      omega
  rw [disj_step htop xb yb same fresh]
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hxy
  exact walk w₁ h₁ (goodB_put gc gS (by omega) gk fun w' h' => min₁ w' h')

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

omit gc in
/-- The components of a tuple value below its size evaluate tuple fields as the value's point does. -/
theorem tuple_eval_lift {w : GW} (hn : (gptW Ty Nd exp w).1.1 = "tuple") :
    ∃ v' : List (GWB (sz w)), ∀ x, TField Ty x →
      eval (valT Ty (fun a y => gdw Ty Nd exp a y.1) v') x =
        dn "tuple" (some x) (gptW Ty Nd exp w).1.2 := by
  obtain ⟨vs, hv, hρ⟩ := point_tuple hn
  obtain ⟨v', agree⟩ := tuple_lift hv
  refine ⟨v', fun x fx => ?_⟩
  rw [dn_tuple, hρ]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [eval_leaf, vT_top, denO_top]
  · rw [denO_bdd tlit_not wx, eval_ext wx fun t ht => (agree t ht.1.1).symm]

theorem tuple_disj_step {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {x y : Term}
    (fx : TField Ty x) (fy : TField Ty y) {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd Ty exp S n) {w : GW} (hx : keyDen Nd Ty exp (.cons (.atom "tuple") x) w)
    (hy : keyDen Nd Ty exp (.cons (.atom "tuple") y) w) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "tuple") x y (.map S) = .ok (.atom "false") := by
  have nb : ∀ {z}, keyDen Nd Ty exp (.cons (.atom "tuple") z) w → z ≠ .atom "bdd_bot" := fun h e => by
    subst e
    have := (keyDen_kind gc h).2
    simp [dn, denO, isOpenTop] at this
  have fC : ∀ {z}, TField Ty z →
      FieldC FunTop (TField Ty) (LF Ty) (MField Ty) "tuple" z := fun f =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))))
  have wl : ∀ {z}, TField Ty z → Bdd (TupleLit Ty) z := fun {z} f => by
    rcases f with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
    · exact wz.mono fun t ht => by
        obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, -⟩, -⟩ := ht
        exact ⟨k, tag, l, rfl, gt, fun e me => id (el e me)⟩
  refine disj_frame gc hK ops dops jops (fC fx) (fC fy) rfl (nb hx) (nb hy) gS hx hy lt hm fun w₁ h₁ gS₂ => ?_
  have sem := soundB gc hK (sound_all gc hK ops dops jops (sz w₁))
  obtain ⟨b, run, ex⟩ := tuple_walk_sound ops dops sem.toElemSound gS₂ (m := m) (by omega) (wl fx) (fun _ h => h)
    (wl fy) (fun _ h => h)
  cases b
  · exact run
  · exfalso
    rcases h₁ with ⟨mk, -⟩ | ⟨K₁, z, e, -⟩ | ⟨K₁, x₁, y₁, e, hn, hdx, hdy⟩
    · obtain ⟨k, z, S', e⟩ := gc.shape _ mk; simp [disjKey] at e
    · simp [disjKey] at e
    · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
        and_true, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨v', ev⟩ := tuple_eval_lift hn
      have := ex rfl v'
      rw [ev x fx, ev y fy, hdx, hdy] at this
      cases this

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

/-- The components of a list value below its size evaluate list fields as the value's point does. -/
theorem list_eval_lift {w : GW} (hn : (gptW Ty Nd exp w).1.1 = "list") :
    ∃ v' : LV (GWB (sz w)), v'.xs ≠ [] ∧ ¬tlw v'.last.1 ∧ ∀ x, LF Ty x →
      eval (valL Ty (fun a y => gdw Ty Nd exp a y.1) v') x =
        dn "list" (some x) (gptW Ty Nd exp w).1.2 := by
  obtain ⟨xs, last, hv, hρ⟩ := point_list hn
  obtain ⟨v', ne, ntl, e₂, agree⟩ := list_lift hv
  refine ⟨v', ne, ntl, fun x fx => ?_⟩
  rw [dn_listL (tyBase gc) fx (hρ.trans e₂), dL, eval_ext fx fun t ht => (agree t ht).symm]

theorem list_disj_step {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {x y : Term}
    (fx : LF Ty x) (fy : LF Ty y) {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd Ty exp S n) {w : GW} (hx : keyDen Nd Ty exp (.cons (.atom "list") x) w)
    (hy : keyDen Nd Ty exp (.cons (.atom "list") y) w) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "list") x y (.map S) = .ok (.atom "false") := by
  have nb : ∀ {z}, keyDen Nd Ty exp (.cons (.atom "list") z) w → z ≠ .atom "bdd_bot" := fun h e => by
    subst e
    have := (keyDen_kind gc h).2
    simp [dn, denL] at this
    obtain ⟨k, e⟩ := (listTop_iff _).mp this
    cases e
  have fC : ∀ {z}, LF Ty z →
      FieldC FunTop (TField Ty) (LF Ty) (MField Ty) "list" z := fun f =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩)))
  have wl : ∀ {z}, LF Ty z → Bdd (LLit Ty) z := fun f => f.mono fun t ht => by
    obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
    exact ⟨k, a, b, rfl, id ha, id hb⟩
  refine disj_frame gc hK ops dops jops (fC fx) (fC fy) rfl (nb hx) (nb hy) gS hx hy lt hm fun w₁ h₁ gS₂ => ?_
  have sem := soundB gc hK (sound_all gc hK ops dops jops (sz w₁))
  obtain ⟨b, run, ex⟩ := nl_walk_sound ops dops sem (tailB gc (sz w₁)) gS₂ (m := m) (by omega) (wl fx)
    (fun _ h => h) (wl fy) (fun _ h => h)
  cases b
  · exact run
  · exfalso
    rcases h₁ with ⟨mk, -⟩ | ⟨K₁, z, e, -⟩ | ⟨K₁, x₁, y₁, e, hn, hdx, hdy⟩
    · obtain ⟨k, z, S', e⟩ := gc.shape _ mk; simp [disjKey] at e
    · simp [disjKey] at e
    · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
        and_true, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨v', ne, ntl, ev⟩ := list_eval_lift gc hn
      have := ex rfl v' ne ntl
      rw [ev x fx, ev y fy, hdx, hdy] at this
      cases this

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

omit gc in
/-- The components of a map value below its size evaluate map fields as the value's point does. -/
theorem map_eval_lift {K' : Nat} (_hK : K + 3 ≤ K') (_ops : ElemOk Ty K')
    (_dops : ElemDiff Ty K') {w : GW} (hn : (gptW Ty Nd exp w).1.1 = "map") :
    ∃ v' : MW (GWB (sz w)), ∀ x, MField Ty x →
      eval (valM Ty (fun a y => gdw Ty Nd exp a y.1) v') x =
        dn "map" (some x) (gptW Ty Nd exp w).1.2 := by
  obtain ⟨fs, hv, hρ⟩ := point_map hn
  obtain ⟨v', e₂, agree⟩ := map_lift hv
  refine ⟨v', fun x fx => ?_⟩
  rw [dn_map, hρ, e₂]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [eval_leaf, denO_top]
    exact valM_true ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      (by rw [show (Term.nil) = fieldsTerm [] by simp [fieldsTerm, Term.list], nsem_lit]; exact msem_open_top v')
  · rw [denO_bdd mlit_not wx, eval_ext wx fun t ht => (agree t ht.1).symm]

theorem map_disj_step {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {x y : Term}
    (fx : MField Ty x) (fy : MField Ty y) {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd Ty exp S n) {w : GW} (hx : keyDen Nd Ty exp (.cons (.atom "map") x) w)
    (hy : keyDen Nd Ty exp (.cons (.atom "map") y) w) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "map") x y (.map S) = .ok (.atom "false") := by
  have nb : ∀ {z}, keyDen Nd Ty exp (.cons (.atom "map") z) w → z ≠ .atom "bdd_bot" := fun h e => by
    subst e
    have := (keyDen_kind gc h).2
    simp [dn, denO, isOpenTop] at this
  have fC : ∀ {z}, MField Ty z →
      FieldC FunTop (TField Ty) (LF Ty) (MField Ty) "map" z := fun f =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, f⟩))))
  have wl : ∀ {z}, MField Ty z → Bdd (MapLitV Ty) z := fun {z} f => by
    rcases f with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
    · exact wz.mono fun t ht => mapLitV_mono (fun e he => id he) ht.1
  refine disj_frame gc hK ops dops jops (fC fx) (fC fy) rfl (nb hx) (nb hy) gS hx hy lt hm fun w₁ h₁ gS₂ => ?_
  have sem := soundB gc hK (sound_all gc hK ops dops jops (sz w₁))
  obtain ⟨b, run, ex⟩ := map_walk_sound ops dops sem jops gS₂ (m := m) hm (wl fx) (fun _ h => h) (wl fy)
    (fun _ h => h)
  cases b
  · exact run
  · exfalso
    rcases h₁ with ⟨mk, -⟩ | ⟨K₁, z, e, -⟩ | ⟨K₁, x₁, y₁, e, hn, hdx, hdy⟩
    · obtain ⟨k, z, S', e⟩ := gc.shape _ mk; simp [disjKey] at e
    · simp [disjKey] at e
    · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
        and_true, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨v', ev⟩ := map_eval_lift hK ops dops hn
      have := ex rfl v'
      rw [ev x fx, ev y fy, hdx, hdy] at this
      cases this

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

/-- The disjointness checks of lazily checked fields of the group give Booleans at every seen set. -/
theorem lazy_disj_total {K' : Nat} (ops : ElemOk Ty K') (dops : ElemDiff Ty K')
    (jops : ElemDisj Ty K') {name : String} {x y : Term}
    (fx : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x)
    (fy : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name y)
    (lz : LazyKey (.atom name)) (S : List (Term × Term)) :
    BoolAt (K' + 5) (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S)) := by
  have tail := (tailB gc 0).ok
  rcases lz with h | h | h <;> simp only [Term.atom.injEq] at h <;> subst h
  · have mf : ∀ {z}, MField Ty z → OField (MapOk Ty) z := fun f =>
      f.imp id fun wz => wz.mono fun t ht => mlit_ok ⟨mapLitV_mono (fun e he => id he) ht.1, ht.2⟩
    have wl : ∀ {w}, OField (MapOk Ty) w → Bdd (MapLit Ty) w := fun {w} f => by
      rcases f with ⟨k, rfl⟩ | wx
      · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, MapTag.atom_open, by simp⟩
      · exact wx.mono fun _ h => h.1
    obtain ⟨b, run⟩ := map_total ops dops jops S (mf (fieldC_map fx))
    refine bdd_disjoint_total (.atom "map") (.tuple #[.atom "open", .nil]) (K' + 5) (MapPos Ty)
      (MapLit Ty) rfl ⟨.atom "open", [], rfl, MapTag.atom_open, by simp⟩ S
      (fun _ S' _ p t hp ht => ?_) (fun _ S' _ p negs hp hn => ?_) (wl (mf (fieldC_map fx))) (fun _ h => h)
      (wl (mf (fieldC_map fy))) (fun _ h => h)
      ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩
    · simp only [line_inter_map]
      rcases map_line_ok ops S' hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m (by omega)
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m (by omega)⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · obtain ⟨tag, l, rfl, gt, hl⟩ := hp
      obtain ⟨b, hb⟩ := init_total ops dops jops S' gt hl hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_map]; exact hb m (by omega)⟩
  · have tf : ∀ {z}, TField Ty z → Bdd (TupleLit Ty) z := fun {z} f => by
      rcases f with ⟨k, rfl⟩ | wz
      · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
      · exact wz.mono fun t ht => by
          obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, -⟩, -⟩ := ht
          exact ⟨k, tag, l, rfl, gt, fun e me => id (el e me)⟩
    have field : TupleField Ty x := (fieldC_tuple fx).imp id fun wz => wz.mono fun t ht => by
      obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
      exact ⟨⟨k, tag, l, rfl, gt, fun e me => id (el e me)⟩, nt⟩
    obtain ⟨b, run⟩ := tuple_total ops dops S field
    refine bdd_disjoint_total (.atom "tuple") (.tuple #[.atom "open", .nil]) (K' + 5) (TuplePos Ty)
      (TupleLit Ty) rfl ⟨"open", [], rfl, Or.inl rfl, by simp⟩ S (fun _ S' _ p t hp ht => ?_)
      (fun _ S' _ p negs hp hn => ?_) (tf (fieldC_tuple fx)) (fun _ h => h) (tf (fieldC_tuple fy)) (fun _ h => h)
      ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩
    · simp only [line_inter_tuple]
      rcases line_ok ops hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m _ (by omega)
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m _ (by omega)⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · obtain ⟨tag, l, rfl, -, el⟩ := hp
      obtain ⟨b, hb⟩ := line_seen_total (tag := tag) ops dops S' el hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_tuple]; exact hb m (by omega)⟩
  · have lf : ∀ {z}, LF Ty z → Bdd (LLit Ty) z := fun f => f.mono fun t ht => by
      obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
      exact ⟨k, a, b, rfl, id ha, id hb⟩
    obtain ⟨b, run⟩ := list_total ops dops tail S (lf (fieldC_list fx))
    refine bdd_disjoint_total (.atom "list") (.tuple #[.atom "term", .atom "term"]) (K' + 5)
      (ListPos Ty) (LLit Ty) rfl ⟨_, _, rfl, ops.term, ops.term⟩ S
      (fun _ S' _ p t hp ht => ?_) (fun _ S' _ p negs hp hn => ?_) (lf (fieldC_list fx)) (fun _ h => h)
      (lf (fieldC_list fy)) (fun _ h => h)
      ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩
    · simp only [line_inter_list]
      obtain ⟨q, hq, run⟩ := list_line_ok ops hp ht S'
      rcases hq with rfl | hq
      · exact Or.inl fun m hm => run m (by omega)
      · refine Or.inr ⟨q, hq, ?_, fun m hm => run m (by omega)⟩
        obtain ⟨a, b, rfl, -⟩ := hq
        exact ⟨a, b, rfl⟩
    · obtain ⟨a, b, rfl, ha, hb⟩ := hp
      obtain ⟨bl, hbl⟩ := line_list_total ops dops tail S' ha hb hn
      exact ⟨bl, fun m hm => by dsimp only; rw [line_empty_list]; exact hbl m (by omega)⟩

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
include gc

/-- The disjointness check of semantic types, under a seen set whose keys hold no values below a size, answers true
only when they share no value below it. -/
theorem disj_sound {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {a b : Term}
    (ha : Ty a) (hb : Ty b) {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd Ty exp S n) {m : Nat} (hm : K' + 11 ≤ m)
    (run : Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (.atom "true"))
    (w : GW) (lt : sz w < n) (hwa : gdw Ty Nd exp a w) (hwb : gdw Ty Nd exp b w) : False := by
  -- Types other than two maps are checked through the emptiness of their intersection.
  have viaInter : (Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b).bind
      (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c (.map S)) = .ok (.atom "true") → False := by
    intro h
    obtain ⟨c, hc, runc, semc⟩ := eld_inter gc ha hb
    rw [runc m (by omega)] at h
    exact (sound_all gc hK ops dops jops n S gS).1 c m hc (by omega) h w lt ((semc w).mpr ⟨hwa, hwb⟩)
  rcases gc.cases ha with rfl | mn | ⟨A, rfl, sA⟩
  · exact viaInter (by rw [← disj_seen_nonmap_l _ _ _ (fun X h => by cases h)]; exact run)
  · obtain ⟨k, x, S', e⟩ := gc.shape _ mn
    exact viaInter (by rw [← disj_seen_nonmap_l _ _ _ (fun X h => by rw [e] at h; cases h)]; exact run)
  rcases gc.cases hb with rfl | mn | ⟨B, rfl, sB⟩
  · exact viaInter (by rw [← disj_seen_nonmap_r _ _ _ (fun X h => by cases h)]; exact run)
  · obtain ⟨k, x, S', e⟩ := gc.shape _ mn
    exact viaInter (by rw [← disj_seen_nonmap_r _ _ _ (fun X h => by rw [e] at h; cases h)]; exact run)
  -- Two maps: the walk over their common fields.
  rw [gdw_map_iff gc] at hwa hwb
  have pt := (gptW Ty Nd exp w).2
  generalize hq : (gptW Ty Nd exp w).1 = q at hwa hwb pt
  obtain ⟨name, p⟩ := q
  simp only at hwa hwb pt
  have hq₁ : (gptW Ty Nd exp w).1.1 = name := by rw [hq]
  have hq₂ : (gptW Ty Nd exp w).1.2 = p := by rw [hq]
  have kd : ∀ {X : List (Term × Term)} {x}, mapLookup X (.atom name) = some x →
      dn name (mapLookup X (.atom name)) p = Bool.true → keyDen Nd Ty exp (.cons (.atom name) x) w :=
    fun {X x} h d => Or.inr (Or.inl ⟨name, x, rfl, hq₁, by rw [hq₂, ← h]; exact d⟩)
  have calls : ∀ {X Y : List (Term × Term)}, DescrC FunTop (TField Ty) (LF Ty)
      (MField Ty) X → DescrC FunTop (TField Ty) (LF Ty) (MField Ty) Y →
      ∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y → DisjTot (K' + 5) (.map S) e.1 e.2 y := by
    intro X Y sX sY e me y hy
    have hx := mapLookup_of_mem_mapEntries me
    obtain ⟨nm, -, key⟩ := sX.keys e.1 (by simp [hx])
    rw [key] at hx hy ⊢
    refine ⟨fun lz => lazy_disj_total gc ops dops jops (sX.fields nm e.2 hx) (sY.fields nm y hy) lz S,
      fun lz d' hd => ?_⟩
    obtain ⟨w', run', k, -⟩ := fieldC_inter (FV := FVal Ty (gdw Ty Nd exp)) (groupOps gc 1)
      gc.fn.ops (m := d') (by omega) (sX.fields nm e.2 hx) (sY.fields nm y hy)
    refine ⟨w', run', fun kw => ?_⟩
    rcases fieldC_cases (k kw).1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Bool.false, by simp [Elixir.Module.Types.Descr.«empty_key?/3», boolAtom]⟩
    · exact ⟨Bool.false, by simp [Elixir.Module.Types.Descr.«empty_key?/3», boolAtom]⟩
    · have := fieldC_fun (k kw).1
      subst this
      exact ⟨Bool.false, fun_top_ne _ _⟩
    all_goals exact absurd (by simp [LazyKey]) lz
  -- The common field of the value, whichever map the walk iterates.
  have out : ∀ {X Y : List (Term × Term)}, DescrC FunTop (TField Ty) (LF Ty)
      (MField Ty) X → DescrC FunTop (TField Ty) (LF Ty) (MField Ty) Y →
      dn name (mapLookup X (.atom name)) p = Bool.true → dn name (mapLookup Y (.atom name)) p = Bool.true →
      (∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y → DisjOut (K' + 5) (.map S) e.1 e.2 y) → False := by
    intro X Y sX sY dX dY walk
    cases hx : mapLookup X (.atom name) with
    | none => rw [hx, dn_none] at dX; cases dX
    | some x =>
    cases hy : mapLookup Y (.atom name) with
    | none => rw [hy, dn_none] at dY; cases dY
    | some y =>
    obtain ⟨e, me, qe, ex⟩ := lookup_entry hx
    have e1 : e.1 = .atom name := by simpa using Lynx.Term.compareExact_eq_symm qe
    have o := walk e me y (by rw [e1]; exact hy)
    rw [e1, ex] at o
    have fx := sX.fields name x hx
    have fy := sY.fields name y hy
    have kx := kd hx dX
    have ky := kd hy dY
    by_cases lz : LazyKey (.atom name)
    · obtain ⟨d', hd', r⟩ := o.1 lz
      have f : Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D d') (.atom name) x y (.map S) =
          .ok (.atom "false") := by
        rcases lz with h | h | h <;> simp only [Term.atom.injEq] at h <;> subst h
        · exact map_disj_step gc hK ops dops jops (fieldC_map fx) (fieldC_map fy) gS kx ky lt (by omega)
        · exact tuple_disj_step gc hK ops dops jops (fieldC_tuple fx) (fieldC_tuple fy) gS kx ky lt (by omega)
        · exact list_disj_step gc hK ops dops jops (fieldC_list fx) (fieldC_list fy) gS kx ky lt (by omega)
      rw [f] at r; simp at r
    · obtain ⟨d', hd', w', r, o'⟩ := o.2 lz
      obtain ⟨w'', r', k, sem⟩ := fieldC_inter (FV := FVal Ty (gdw Ty Nd exp)) (groupOps gc 1)
        gc.fn.ops (m := d') (by omega) fx fy
      rw [r] at r'; cases r'
      have hd := sem p pt.2
      rw [hx] at dX; rw [hy] at dY
      rw [dX, dY] at hd
      cases kw : kept (.atom name, w')
      · rw [keptO_false kw, dn_none] at hd; cases hd
      · rcases o' with o' | o'
        · rw [kw] at o'; cases o'
        · rcases fieldC_cases (k kw).1 with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [Elixir.Module.Types.Descr.«empty_key?/3»] at o'
          · simp [Elixir.Module.Types.Descr.«empty_key?/3»] at o'
          · have := fieldC_fun (k kw).1
            subst this
            rw [fun_top_ne] at o'; simp at o'
          all_goals exact lz (by simp [LazyKey])
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  rw [disj_seen_maps _ _ _ _ sA.static sB.static] at run
  have h' := not_true run
  rw [Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def] at h'
  by_cases gt : sa > sb
  · simp [hsa, hsb, gt, Erlang.maps.«iterator/1»] at h'
    have walk := iter_disj_gen (K' + 5) A (.map S) (mapEntries B) (descrC_keys sB) (calls sB sA) m
      (by have := descrC_six sB; omega) h'
    exact out sB sA hwb hwa walk
  · simp [hsa, hsb, gt, Erlang.maps.«iterator/1»] at h'
    have walk := iter_disj_gen (K' + 5) B (.map S) (mapEntries A) (descrC_keys sA) (calls sA sB) m
      (by have := descrC_six sA; omega) h'
    exact out sA sB hwa hwb walk

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Emptiness checks of a recursive group are complete at seen sets whose keys hold no values: the walk of an empty
type only puts keys of empty types, under which elements are exact. Valuations of the walks become values of the
group; map valuations first keep only finitely many keys. -/

/-- BDDs read finitely many of their literals. -/
theorem bdd_finite {ok : Term → Prop} {x : Term} (wx : Bdd ok x) :
    ∃ Ts : List Term, (∀ t ∈ Ts, ok t) ∧ ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → eval ρ x = eval ρ' x := by
  refine Bdd.induction (P := fun ok x => ∃ Ts : List Term, (∀ t ∈ Ts, ok t) ∧
    ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → eval ρ x = eval ρ' x) ?_ ?_ ?_ ?_ ok x wx
  · intro ok; exact ⟨[], by simp, fun _ _ _ => rfl⟩
  · intro ok; exact ⟨[], by simp, fun _ _ _ => rfl⟩
  · intro ok k x y okl
    exact ⟨[.tuple #[.integer k, x, y]], by simpa using okl, fun ρ ρ' h => by simp [eval_leaf, h]⟩
  · intro ok h lit c u d isl okl hc hu hd ic iu idd
    obtain ⟨Tc, oc, ec⟩ := ic
    obtain ⟨Tu, ou, eu⟩ := iu
    obtain ⟨Td, od, ed⟩ := idd
    refine ⟨lit :: Tc ++ Tu ++ Td, fun t mt => ?_, fun ρ ρ' e => ?_⟩
    · simp only [List.mem_append, List.mem_cons] at mt
      rcases mt with ((rfl | m) | m) | m
      · exact okl
      · exact (oc t m).1
      · exact (ou t m).1
      · exact (od t m).1
    · rw [eval_node, eval_node, e lit (by simp), ec ρ ρ' fun t m => e t (by simp [m]),
        eu ρ ρ' fun t m => e t (by simp [m]), ed ρ ρ' fun t m => e t (by simp [m])]

section
variable {V : Type} {den : Term → V → Prop}

/-- A map valuation keeping only the given keys. -/
def restrictMW (w : MW V) (Q : List MKey) : MW V := fun q => if q ∈ Q then w q else Option.none

/-- Map literals hold, of a map, what they hold of its restriction to finitely many keys: the keys of their fields and
one key where each literal it misses fails. -/
theorem finite_nsem {E : Term → Prop} (Ts : List Term) (hT : ∀ t ∈ Ts, MapLitV E t) (w : MW V) :
    ∃ Q : List MKey, ∀ t ∈ Ts, NSem den t (restrictMW w Q) ↔ NSem den t w := by
  classical
  have keyOf : ∀ t ∈ Ts, ∃ Qt : List MKey, ∀ (k : Int) (tag : Term) (l : List (Term × Term)),
      t = .tuple #[.integer k, tag, fieldsTerm l] →
      (∀ s, (mapLookup l (.atom s)).isSome → MKey.atom s ∈ Qt) ∧
      (¬MSem den tag l w → ∃ q ∈ Qt, ¬KeyAllow den tag l q (w q)) := by
    intro t mt
    obtain ⟨k, tag, l, rfl, -, sl⟩ := hT t mt
    have keys : ∃ Ql : List MKey, ∀ s, (mapLookup l (.atom s)).isSome → MKey.atom s ∈ Ql := by
      refine ⟨l.filterMap fun e => match e.1 with | .atom s => some (MKey.atom s) | _ => Option.none, fun s h => ?_⟩
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨e, me, ek, -⟩ := lookup_mem_key hf
      have es : e.1 = .atom s := (atom_compareExact_eq s e.1).mp ek
      exact List.mem_filterMap.mpr ⟨e, me, by rw [es]⟩
    obtain ⟨Ql, hQl⟩ := keys
    by_cases ms : MSem den tag l w
    · refine ⟨Ql, fun k' tag' l' e => ?_⟩
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at e
      obtain ⟨rfl, rfl, el⟩ := e
      obtain rfl := fieldsTerm_inj el
      exact ⟨hQl, fun h => absurd ms h⟩
    · obtain ⟨q, hq⟩ : ∃ q, ¬KeyAllow den tag l q (w q) := by
        refine Classical.byContradiction fun h => ms (msem_keys.mpr fun q => ?_)
        exact Classical.byContradiction fun h' => h ⟨q, h'⟩
      refine ⟨q :: Ql, fun k' tag' l' e => ?_⟩
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at e
      obtain ⟨rfl, rfl, el⟩ := e
      obtain rfl := fieldsTerm_inj el
      exact ⟨fun s h => List.mem_cons_of_mem _ (hQl s h), fun _ => ⟨q, List.mem_cons_self, hq⟩⟩
  let Q : List MKey := Ts.attach.flatMap fun t => Classical.choose (keyOf t.1 t.2)
  have sub : ∀ t (mt : t ∈ Ts), ∀ q ∈ Classical.choose (keyOf t mt), q ∈ Q := fun t mt q mq =>
    List.mem_flatMap.mpr ⟨⟨t, mt⟩, List.mem_attach _ _, mq⟩
  refine ⟨Q, fun t mt => ?_⟩
  obtain ⟨k, tag, l, rfl, -, -⟩ := hT t mt
  obtain ⟨fields, miss⟩ := Classical.choose_spec (keyOf _ mt) k tag l rfl
  rw [nsem_lit, nsem_lit, msem_keys, msem_keys]
  constructor
  · intro h
    refine msem_keys.mp (Classical.byContradiction fun ms => ?_)
    obtain ⟨q, mq, nq⟩ := miss ms
    have := h q
    simp only [restrictMW, sub _ mt q mq, ite_true] at this
    exact nq this
  · intro h q
    by_cases mq : q ∈ Q
    · simp only [restrictMW, mq, ite_true]; exact h q
    · simp only [restrictMW, mq, ite_false]
      cases q with
      | atom s =>
        cases hl : mapLookup l (.atom s) with
        | none => simp only [KeyAllow, FSem, hl]; exact tagSem_none _ _
        | some f => exact absurd (sub _ mt _ (fields s (by rw [hl]; rfl))) mq
      | dom k i => exact tagSem_none _ _

end


theorem GVal.wf_of {v : GVal} (hl : GVal.Local v) (hc : ∀ c, GVal.Comp c v → GVal.WF c) : GVal.WF v := by
  intro u r
  cases r with
  | refl => exact hl
  | step r c => exact hc _ c u r

theorem toW_sub (w : GW) : toW w.1 = w := by
  obtain ⟨v, hv⟩ := w
  simp [toW, hv]

theorem map_toW_val : ∀ vs : List GW, (vs.map Subtype.val).map toW = vs
  | [] => rfl
  | w :: ws => by rw [List.map_cons, List.map_cons, toW_sub, map_toW_val ws]

/-- The tuple of well-formed values. -/
def gwTup (vs : List GW) : GW :=
  ⟨.tup (vs.map Subtype.val), GVal.wf_of trivial fun c hc => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp (show c ∈ vs.map Subtype.val from hc); exact w.2⟩

/-- The non-empty list of well-formed values ending in a well-formed value that is not a list. -/
def gwLst (xs : List GW) (last : GW) (ne : xs ≠ []) (nl : ¬tlw last) : GW :=
  ⟨.lst (xs.map Subtype.val) last.1, GVal.wf_of ⟨fun h => ne (List.map_eq_nil_iff.mp h), nl⟩ fun c hc => by
    rcases (show c ∈ xs.map Subtype.val ∨ c = last.1 from hc) with hc | rfl
    · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hc; exact w.2
    · exact last.2⟩

/-- The map of well-formed values at finitely many keys. -/
def gwMp (fs : List (MKey × GW)) : GW :=
  ⟨.mp (fs.map fun e => (e.1, e.2.1)), GVal.wf_of trivial fun c hc => by
    obtain ⟨k, hk⟩ := (show ∃ k, (k, c) ∈ fs.map fun e => (e.1, e.2.1) from hc)
    obtain ⟨e, -, he⟩ := List.mem_map.mp hk
    simp only [Prod.mk.injEq] at he
    rw [← he.2]; exact e.2.2⟩

/-- The function of no arguments and no rows. -/
def gwFn : GW := ⟨.fn 0 [], GVal.wf_of (by simp [GVal.Local]) fun _ hc => by
  obtain ⟨r, mr, -⟩ := (show ∃ r ∈ ([] : List (List (Option GVal) × Option GVal)), _ from hc); simp at mr⟩

def gwBit (i : Nat) (h : i < 8) : GW := ⟨.bit i, GVal.wf_of h fun _ hc => hc.elim⟩

section
variable {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term}

theorem gptW_tup (vs : List GW) :
    (gptW Ty Nd exp (gwTup vs)).1 = ("tuple", (0, .nil, valT Ty (gdw Ty Nd exp) vs)) := by
  simp only [gptW, gwTup, gpoint]
  congr 3
  conv => rhs; rw [← map_toW_val vs, valT_map]
  exact valT_congr fun x mx a => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp mx
    rw [gdw, toW_sub]

theorem gptW_lst (xs : List GW) (last : GW) (ne : xs ≠ []) (nl : ¬tlw last) :
    (gptW Ty Nd exp (gwLst xs last ne nl)).1 =
      ("list", (0, .nil, valL Ty (gdw Ty Nd exp) ⟨xs, last⟩)) := by
  simp only [gptW, gwLst, gpoint]
  congr 3
  conv => rhs; rw [← map_toW_val xs, ← toW_sub last, valL_map]
  exact valL_congr fun x mx a => by
    rcases mx with mx | rfl
    · obtain ⟨w, -, rfl⟩ := List.mem_map.mp mx
      rw [gdw, toW_sub]
    · rw [gdw, toW_sub]

theorem gptW_fn : (gptW Ty Nd exp gwFn).1.1 = "fun" := rfl

theorem gptW_atm (q : Term) : (gptW Ty Nd exp ⟨.atm q, wf_atm q⟩).1 = ("atom", (0, q, fun _ => Bool.false)) :=
  rfl

theorem gptW_bit (i : Nat) (h : i < 8) :
    (gptW Ty Nd exp (gwBit i h)).1 = ("bitmap", (i, .nil, fun _ => Bool.false)) := rfl

end


/-- Map valuations of finitely many keys. -/
def gmwW (fs : List (MKey × GW)) : MW GW := fun q => (fs.find? fun e => decide (e.1 = q)).map Prod.snd

/-- The keys of a valuation kept by a finite list. -/
def keepMW (w : MW GW) (Q : List MKey) : List (MKey × GW) := Q.filterMap fun q => (w q).map fun v => (q, v)

theorem gmwW_keep (w : MW GW) : ∀ Q : List MKey, gmwW (keepMW w Q) = restrictMW w Q
  | [] => by funext q; simp [gmwW, keepMW, restrictMW]
  | q₀ :: Q => by
    funext q
    have ih := congrFun (gmwW_keep w Q) q
    simp only [gmwW, keepMW, restrictMW] at ih ⊢
    cases hq₀ : w q₀ with
    | none =>
      simp only [List.filterMap_cons, hq₀, Option.map_none]
      rw [ih]
      by_cases e : q = q₀
      · subst e; simp [hq₀]
      · simp [e]
    | some v =>
      simp only [List.filterMap_cons, hq₀, Option.map_some, List.find?_cons]
      by_cases e : q₀ = q
      · subst e; simp [hq₀]
      · simp only [e, decide_false]
        rw [ih]
        simp [Ne.symm e]

theorem gmw_gwMp (fs : List (MKey × GW)) (q : MKey) :
    gmw (fs.map fun e => (e.1, e.2.1)) q = (gmwW fs q).map Subtype.val := by
  simp only [gmw, gmwW, List.find?_map, Option.map_map]
  rfl

section
variable {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term}

theorem gptW_mp (fs : List (MKey × GW)) :
    (gptW Ty Nd exp (gwMp fs)).1 =
      ("map", (0, .nil, valM Ty (gdw Ty Nd exp) (gmwW fs))) := by
  simp only [gptW, gwMp, gpoint]
  congr 3
  have e : gmwW fs = fun q => ((gmwW fs q).map Subtype.val).map toW := by
    funext q; cases gmwW fs q <;> simp [toW_sub]
  rw [e, valM_map]
  have e' : (fun q => (gmwW fs q).map Subtype.val) = gmw (fs.map fun e => (e.1, e.2.1)) := by
    funext q; rw [gmw_gwMp]
  rw [e']
  exact valM_congr fun k x hx a => by
    rw [gmw_gwMp] at hx
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [gdw, toW_sub]

end


/-- A finite universe `U` for the seen keys that the checks of a semantic class put, through a predicate `H` on
fields: nodes are in it, lazily checked fields satisfying `H` give keys in it, `H` is kept by the kept fields of
intersections and differences, and holds of the fields of the unfoldings of the types of the class. The unfolded top
type is also a type of the class. This is what completeness needs beyond the class: a measure on seen sets. -/
structure GUniv (Nd : List Term) (Ty : Term → Prop) (U : List Term) (H : Term → Prop) : Prop where
  node : ∀ n ∈ Nd, n ∈ U
  kind : ∀ {name : String} {x : Term}, FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x →
    (name = "tuple" ∨ name = "map" ∨ name = "list") → H x → .cons (.atom name) x ∈ U
  disj : ∀ {name : String} {x y : Term}, FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x →
    FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name y → (name = "tuple" ∨ name = "map" ∨ name = "list") →
    H x → H y → disjKey name x y ∈ U
  inter : ∀ {name : String} {x y w : Term} {M : Nat}, FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x →
    FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name y → H x → H y → 1 ≤ M →
    Elixir.Module.Types.Descr.«bare_intersection/3» (D M) (.atom name) x y = .ok w →
    kept (.atom name, w) = Bool.true → H w
  diff : ∀ {name : String} {x y w : Term} {M : Nat}, FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x →
    FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name y → H x → H y → 1 ≤ M →
    Elixir.Module.Types.Descr.«bare_difference/3» (D M) (.atom name) x y = .ok w →
    kept (.atom name, w) = Bool.true → H w
  unf : ∀ {a : Term} {A : List (Term × Term)}, Ty a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    ∀ {name : String} {x : Term}, mapLookup A (.atom name) = some x → H x
  top : ∀ {T : List (Term × Term)}, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

variable (Nd Ty exp) in
/-- Seen sets whose keys hold no values. -/
def AllEmpty (S : List (Term × Term)) : Prop := ∀ n, GoodB FunTop Nd Ty exp S n

omit gc gu in
theorem allEmpty_nil : AllEmpty Nd Ty exp [] := fun _ e me => by simp at me

omit gu in
theorem allEmpty_put {S : List (Term × Term)} (hS : AllEmpty Nd Ty exp S) {k : Term} (gk : GrpKey FunTop Nd Ty k)
    (hk : ∀ w, ¬keyDen Nd Ty exp k w) : AllEmpty Nd Ty exp (S ++ [(k, .atom "true")]) :=
  fun n => goodB_put gc (hS n) (Nat.le_refl _) gk fun w h => absurd h (hk w)

variable (Nd Ty exp) in
/-- The checks of the group at a seen set answer true on empty types, inclusions, and disjoint types. -/
def CompAt (K' : Nat) (S : List (Term × Term)) : Prop :=
  (∀ a m, Ty a → K' ≤ m → (∀ w, ¬gdw Ty Nd exp a w) →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true")) ∧
  (∀ a b m, Ty a → Ty b → K' ≤ m →
    (∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w) →
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (.atom "true")) ∧
  (∀ a b m, Ty a → Ty b → K' ≤ m →
    (∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w → False) →
    Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (.atom "true"))

omit gu in
/-- At a seen set whose keys hold no values and whose checks are complete, the element checks are exact. -/
theorem exactAt {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S) (hc : CompAt Nd Ty exp (K' + 12) S) :
    ElemSemS Ty (K' + 12) GW (gdw Ty Nd exp) (· = S) ∧
      ElemDisjSem Ty (K' + 12) GW (gdw Ty Nd exp) (· = S) := by
  have gw := semGW gc hK
  refine ⟨⟨⟨⟨gw.term, fun ha hb hm run v => gw.inter ha hb (by omega) run v,
      fun ha hb hm run v => gw.diff ha hb (by omega) run v, gw.resp⟩, ?_, ⟨⟨.atm .nil, wf_atm _⟩⟩⟩, ?_⟩, ?_⟩
  · intro a S' m b ha e hm run
    subst e
    constructor
    · intro hb w hw
      subst hb
      exact (sound_all gc hK ops dops jops (sz w + 1) S' (hS _)).1 a m ha (by omega) run w (by omega) hw
    · intro none
      rw [hc.1 a m ha hm none] at run
      cases b <;> simp_all [boolAtom]
  · intro a b S' m s ha hb e hm run
    subst e
    constructor
    · intro hs w hw
      subst hs
      exact (sound_all gc hK ops dops jops (sz w + 1) S' (hS _)).2 a b m ha hb (by omega) run w (by omega) hw
    · intro incl
      rw [hc.2.1 a b m ha hb hm incl] at run
      cases s <;> simp_all [boolAtom]
  · refine ⟨fun {a b S' m s} ha hb e hm run => ?_⟩
    subst e
    constructor
    · intro hs w hwa hwb
      subst hs
      obtain ⟨s', rs⟩ := jops.disj ha hb S'
      have e := (rs m (by omega)).symm.trans run
      have run' := rs (m + 11) (by omega)
      rw [show s' = Bool.true by cases s' <;> simp_all [boolAtom]] at run'
      exact disj_sound gc hK ops dops jops ha hb (hS (sz w + 1)) (m := m + 11) (by omega) run' w (by omega) hwa hwb
    · intro disj
      rw [hc.2.2 a b m ha hb hm disj] at run
      cases s <;> simp_all [boolAtom]

end


theorem tuple_empty_seen {d : Dispatcher} {x : Term} {S : List (Term × Term)}
    (seen : seenK S (.cons (.atom "tuple") x) = Bool.true) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» d x (.map S) = .ok (.atom "true") := by
  simp only [seenK] at seen
  unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», seen, Term.true]

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

omit gu in
/-- A tuple field without values is found empty, when the checks below the seen set are complete. -/
theorem tuple_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S)
    (IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
      CompAt Nd Ty exp (K' + 12) S')
    {x : Term} (fx : TField Ty x) (hU : .cons (.atom "tuple") x ∈ U)
    (none : ∀ w, ¬keyDen Nd Ty exp (.cons (.atom "tuple") x) w) {m : Nat} (hm : K' + 13 ≤ m) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (.atom "true") := by
  cases seen : seenK S (.cons (.atom "tuple") x)
  case true => exact tuple_empty_seen seen
  have gk : GrpKey FunTop Nd Ty (.cons (.atom "tuple") x) :=
    Or.inr (Or.inl ⟨"tuple", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fx⟩))))⟩)
  have put : Erlang.maps.«put/3» (.cons (.atom "tuple") x) (.atom "true") (.map S) =
      .ok (.map (S ++ [(.cons (.atom "tuple") x, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh seen]
  have hS₂ := allEmpty_put gc hS gk none
  obtain ⟨semS, -⟩ := exactAt gc hK ops dops jops hS₂ (IH _ hS₂ (put_left hU seen put))
  rw [tuple_empty_step seen]
  have nv : ∀ v : List GW, eval (valT Ty (gdw Ty Nd exp) v) x = Bool.false := by
    intro v
    cases e : eval (valT Ty (gdw Ty Nd exp) v) x
    · rfl
    · exfalso
      refine none (gwTup v) (Or.inr (Or.inl ⟨"tuple", x, rfl, by rw [gptW_tup], ?_⟩))
      rw [gptW_tup, dn_tuple]
      rcases fx with ⟨k, rfl⟩ | wx
      · exact denO_top _ _
      · rw [denO_bdd tlit_not wx]
        rw [← e]
  rcases fx with ⟨k, rfl⟩ | wx
  · exfalso
    have := nv []
    rw [eval_leaf, vT_top] at this; cases this
  have okLit : ∀ t, TLit Ty t → TupleOk Ty t := fun t ht => by
    obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
    exact ⟨⟨k, tag, l, rfl, gt, fun e me => id (el e me)⟩, nt⟩
  have := tuple_bdd_val (ops.mono (by omega)) (dops.mono (by omega)) semS.toElemSem (m := m) (by omega) _ rfl wx okLit
    _ [] ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp) fun v _ _ => nv v
  simpa [Term.list] using this

end


theorem list_empty_seen {d : Dispatcher} {x : Term} {S : List (Term × Term)}
    (nt : x ≠ .tuple #[.integer 46675407, .atom "term", .atom "term"])
    (seen : seenK S (.cons (.atom "list") x) = Bool.true) :
    Elixir.Module.Types.Descr.«list_empty?/2» d x (.map S) = .ok (.atom "true") := by
  simp only [seenK] at seen
  unfold Elixir.Module.Types.Descr.«list_empty?/2»
  split
  · exact absurd rfl nt
  · unfold Elixir.Module.Types.Descr.«bdd_empty?/3»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», seen, Term.true]

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

omit gu in
/-- A list field without values is found empty, when the checks below the seen set are complete. -/
theorem list_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S)
    (IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
      CompAt Nd Ty exp (K' + 12) S')
    {x : Term} (fx : LF Ty x) (hU : .cons (.atom "list") x ∈ U)
    (none : ∀ w, ¬keyDen Nd Ty exp (.cons (.atom "list") x) w) {m : Nat} (hm : K' + 14 ≤ m) :
    Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) = .ok (.atom "true") := by
  have nt : x ≠ .tuple #[.integer 46675407, .atom "term", .atom "term"] := by
    rintro rfl
    refine none (gwLst [⟨.atm .nil, wf_atm _⟩] ⟨.atm .nil, wf_atm _⟩ (by simp) (by simp [tlw, GVal.IsList]))
      (Or.inr (Or.inl ⟨"list", _, rfl, by simp [gptW, gwLst, gpoint], ?_⟩))
    simp [gptW, gwLst, gpoint, dn, denL, isListTop]
  cases seen : seenK S (.cons (.atom "list") x)
  case true => exact list_empty_seen nt seen
  have gk : GrpKey FunTop Nd Ty (.cons (.atom "list") x) :=
    Or.inr (Or.inl ⟨"list", x, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fx⟩)))⟩)
  have put : Erlang.maps.«put/3» (.cons (.atom "list") x) (.atom "true") (.map S) =
      .ok (.map (S ++ [(.cons (.atom "list") x, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh seen]
  have hS₂ := allEmpty_put gc hS gk none
  obtain ⟨semS, -⟩ := exactAt gc hK ops dops jops hS₂ (IH _ hS₂ (put_left hU seen put))
  have wx : Bdd (LLit Ty) x := fx.mono fun t ht => by
    obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
    exact ⟨k, a, b, rfl, id ha, id hb⟩
  have tsem : TailSem Ty (gdw Ty Nd exp) tlw :=
    ⟨fun he => eld_tail gc he⟩
  refine list_empty_val (ops.mono (by omega)) (dops.mono (by omega)) semS tsem
    ⟨⟨.atm .nil, wf_atm _⟩, by simp [tlw, GVal.IsList]⟩ (m := m) (by omega) wx S
    (fun S' put' => by rw [put] at put'; cases put'; rfl) fun v ne nl => ?_
  cases e : eval (valL Ty (gdw Ty Nd exp) v) x
  · rfl
  · exfalso
    obtain ⟨xs, last⟩ := v
    refine none (gwLst xs last ne nl) (Or.inr (Or.inl ⟨"list", x, rfl, by rw [gptW_lst], ?_⟩))
    rw [gptW_lst, dn_listL (tyBase gc) fx rfl, dL, ← e]

end


theorem map_empty_seen {d : Dispatcher} {x : Term} {S : List (Term × Term)}
    (seen : seenK S (.cons (.atom "map") x) = Bool.true) :
    Elixir.Module.Types.Descr.«map_empty?/2» d x (.map S) = .ok (.atom "true") := by
  simp only [seenK] at seen
  unfold Elixir.Module.Types.Descr.«map_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», seen, Term.true]

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

omit gu in
/-- A map field without values is found empty, when the checks below the seen set are complete. -/
theorem map_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S)
    (IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
      CompAt Nd Ty exp (K' + 12) S')
    {x : Term} (fx : MField Ty x) (hU : .cons (.atom "map") x ∈ U)
    (none : ∀ w, ¬keyDen Nd Ty exp (.cons (.atom "map") x) w) {m : Nat} (hm : K' + 16 ≤ m) :
    Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) = .ok (.atom "true") := by
  cases seen : seenK S (.cons (.atom "map") x)
  case true => exact map_empty_seen seen
  have gk : GrpKey FunTop Nd Ty (.cons (.atom "map") x) :=
    Or.inr (Or.inl ⟨"map", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fx⟩))))⟩)
  have put : Erlang.maps.«put/3» (.cons (.atom "map") x) (.atom "true") (.map S) =
      .ok (.map (S ++ [(.cons (.atom "map") x, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh seen]
  have hS₂ := allEmpty_put gc hS gk none
  obtain ⟨semS, jsem⟩ := exactAt gc hK ops dops jops hS₂ (IH _ hS₂ (put_left hU seen put))
  rw [map_empty_step seen]
  -- the field holds no map of values
  have nv : ∀ w : MW GW, eval (valM Ty (gdw Ty Nd exp) w) x = Bool.false := by
    intro w
    cases e : eval (valM Ty (gdw Ty Nd exp) w) x
    · rfl
    · exfalso
      rcases fx with ⟨k, rfl⟩ | wx
      · refine none (gwMp []) (Or.inr (Or.inl ⟨"map", _, rfl, by rw [gptW_mp], ?_⟩))
        rw [gptW_mp, dn_map]; exact denO_top _ _
      obtain ⟨Ts, oT, eT⟩ := bdd_finite wx
      obtain ⟨Q, hQ⟩ := finite_nsem (den := gdw Ty Nd exp) Ts (fun t mt => (oT t mt).1) w
      have agree : ∀ t ∈ Ts, valM Ty (gdw Ty Nd exp) (restrictMW w Q) t =
          valM Ty (gdw Ty Nd exp) w t := fun t mt => by
        have i := hQ t mt
        cases h₁ : valM Ty (gdw Ty Nd exp) (restrictMW w Q) t <;>
          cases h₂ : valM Ty (gdw Ty Nd exp) w t <;> try rfl
        · exfalso
          have := valM_lit (ops.mono (by omega)) (dops.mono (by omega)) (semGW gc hK)
            (mapLitV_mono (fun e he => id he) (oT t mt).1)
            h₂
          rw [valM_true (oT t mt).1 (i.mpr this)] at h₁; cases h₁
        · exfalso
          have := valM_lit (ops.mono (by omega)) (dops.mono (by omega)) (semGW gc hK)
            (mapLitV_mono (fun e he => id he) (oT t mt).1)
            h₁
          rw [valM_true (oT t mt).1 (i.mp this)] at h₂; cases h₂
      refine none (gwMp (keepMW w Q)) (Or.inr (Or.inl ⟨"map", x, rfl, by rw [gptW_mp], ?_⟩))
      rw [gptW_mp, dn_map]
      dsimp only
      rw [gmwW_keep, denO_bdd mlit_not wx, ← e]
      refine eT _ _ fun t mt => ?_
      exact agree t mt
  rcases fx with ⟨k, rfl⟩ | wx
  · exfalso
    have := nv fun _ => Option.none
    rw [eval_leaf] at this
    have h := valM_true (E := Ty) (den := gdw Ty Nd exp) (w := fun _ => Option.none)
      (t := .tuple #[.integer k, .atom "open", .nil]) ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      (by rw [show (Term.nil) = fieldsTerm [] by simp [fieldsTerm, Term.list], nsem_lit]; exact msem_open_top _)
    rw [h] at this; cases this
  have okLit : ∀ t, MLit Ty t → MapLitV Ty t := fun t ht =>
    mapLitV_mono (fun e he => id he) ht.1
  have := map_bdd_val (ops.mono (by omega)) (dops.mono (by omega)) semS (jops.mono (by omega)) jsem (m := m)
    (by omega) _ rfl wx okLit _ [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
    fun w _ _ => nv w
  simpa [Term.list, fieldsTerm] using this

end


section
variable {Nd : List Term} {Ty : Term → Prop}

/-- Lazily checked fields are BDDs. -/
theorem lazy_bdd {name : String} {x : Term}
    (fx : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") : ∃ ok : Term → Prop, Bdd ok x := by
  have oleaf : ∀ {ok : Term → Prop} {w : Term}, OField ok w → ∃ ok' : Term → Prop, Bdd ok' w := by
    intro ok w f
    rcases f with ⟨k, rfl⟩ | wb
    · exact ⟨fun _ => True, Bdd.leaf_iff.mpr trivial⟩
    · exact ⟨ok, wb⟩
  rcases lz with rfl | rfl | rfl
  · exact oleaf (fieldC_tuple fx)
  · exact oleaf (fieldC_map fx)
  · exact ⟨_, fieldC_list fx⟩

end

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

/-- A field without values is found empty, when the checks below the seen set are complete. -/
theorem kind_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S)
    (IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
      CompAt Nd Ty exp (K' + 12) S')
    {name : String} {x : Term}
    (fx : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x)
    (hx : H x) (none : ∀ w, ¬keyDen Nd Ty exp (.cons (.atom name) x) w) {m : Nat}
    (hm : K' + 16 ≤ m) :
    Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (.atom "true") := by
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    obtain ⟨i, lt, hi⟩ := bit_point (fieldC_bitmap fx)
    exact none (gwBit i lt) (Or.inr (Or.inl ⟨"bitmap", x, rfl, by rw [gptW_bit], by rw [gptW_bit, dn_bitmap]; exact hi⟩))
  · exfalso
    obtain ⟨⟨p₀, S₀, -, -⟩, q, hq⟩ := fieldC_atom fx
    exact none ⟨.atm q, wf_atm q⟩ (Or.inr (Or.inl ⟨"atom", x, rfl, by rw [gptW_atm], by
      rw [gptW_atm, dn_atom]; simpa using hq⟩))
  · exfalso
    have := fieldC_fun fx
    subst this
    exact none gwFn (Or.inr (Or.inl ⟨"fun", funTopT, rfl, gptW_fn, by
      simp [gptW, gwFn, gpoint, dn, arityOf, funTopT, mapLookup]⟩))
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      list_comp gc hK ops dops jops hS IH (fieldC_list fx) (gu.kind fx (by simp) hx) none (m := m) (by omega)
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      tuple_comp gc hK ops dops jops hS IH (fieldC_tuple fx) (gu.kind fx (by simp) hx) none (m := m) (by omega)
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      map_comp gc hK ops dops jops hS IH (fieldC_map fx) (gu.kind fx (by simp) hx) none (m := m) hm

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
  (gc : GClass Fn Nd Ty exp K)
include gc

/-- Map fields hold some finite map of values exactly when their walks' valuation satisfies them. -/
theorem map_point_eval (w : MW GW) (xs : List Term) (hxs : ∀ x ∈ xs, MField Ty x) :
    ∃ fs, ∀ x ∈ xs, dn "map" (some x) (gptW Ty Nd exp (gwMp fs)).1.2 =
      eval (valM Ty (gdw Ty Nd exp) w) x := by
  classical
  have fin : ∀ x ∈ xs, ∃ Ts : List Term, (∀ t ∈ Ts, MapLitV Ty t) ∧
      ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → denO x ρ = denO x ρ' := by
    intro x mx
    rcases hxs x mx with ⟨k, rfl⟩ | wx
    · exact ⟨[], by simp, fun ρ ρ' _ => by rw [denO_top, denO_top]⟩
    · obtain ⟨Ts, oT, eT⟩ := bdd_finite wx
      exact ⟨Ts, fun t mt => (oT t mt).1, fun ρ ρ' h => by rw [denO_bdd mlit_not wx, denO_bdd mlit_not wx]; exact eT ρ ρ' h⟩
  let Ts : List Term := xs.attach.flatMap fun x => Classical.choose (fin x.1 x.2)
  have sub : ∀ x (mx : x ∈ xs), ∀ t ∈ Classical.choose (fin x mx), t ∈ Ts := fun x mx t mt =>
    List.mem_flatMap.mpr ⟨⟨x, mx⟩, List.mem_attach _ _, mt⟩
  have oT : ∀ t ∈ Ts, MapLitV Ty t := fun t mt => by
    obtain ⟨⟨x, mx⟩, -, mt⟩ := List.mem_flatMap.mp mt
    exact (Classical.choose_spec (fin x mx)).1 t mt
  obtain ⟨Q, hQ⟩ := finite_nsem (den := gdw Ty Nd exp) Ts oT w
  refine ⟨keepMW w Q, fun x mx => ?_⟩
  rw [gptW_mp, dn_map]
  dsimp only
  rw [gmwW_keep]
  have agree : ∀ t ∈ Ts, valM Ty (gdw Ty Nd exp) (restrictMW w Q) t =
      valM Ty (gdw Ty Nd exp) w t := fun t mt => by
    have i := hQ t mt
    have sGW := semGW gc (Nat.le_refl _)
    have v₁ : ∀ w' : MW GW, valM Ty (gdw Ty Nd exp) w' t = Bool.true →
        NSem (gdw Ty Nd exp) t w' := fun w' h =>
      valM_lit (gc.ops.mono (by omega)) ((⟨gc.diff⟩ : ElemDiff Ty K).mono (by omega)) sGW
        (mapLitV_mono (fun e he => id he) (oT t mt)) h
    cases h₁ : valM Ty (gdw Ty Nd exp) (restrictMW w Q) t <;>
      cases h₂ : valM Ty (gdw Ty Nd exp) w t <;> try rfl
    · rw [valM_true (oT t mt) (i.mpr (v₁ _ h₂))] at h₁; cases h₁
    · rw [valM_true (oT t mt) (i.mp (v₁ _ h₁))] at h₂; cases h₂
  rw [(Classical.choose_spec (fin x mx)).2 _ _ fun t mt => agree t (sub x mx t mt)]
  rcases hxs x mx with ⟨k, rfl⟩ | wx
  · rw [denO_top, eval_leaf]
    exact (valM_true (E := Ty) ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      (by rw [nsem_lit]; exact msem_open_top _)).symm
  · rw [denO_bdd mlit_not wx]

end

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

omit gu gc in
/-- Tuple fields hold the tuple of values that their walks' valuation satisfies. -/
theorem tuple_point_eval (v : List GW) {x : Term} (fx : TField Ty x) :
    dn "tuple" (some x) (gptW Ty Nd exp (gwTup v)).1.2 =
      eval (valT Ty (gdw Ty Nd exp) v) x := by
  rw [gptW_tup, dn_tuple]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [denO_top, eval_leaf, vT_top]
  · rw [denO_bdd tlit_not wx]

omit gu in
/-- List fields hold the list of values that their walks' valuation satisfies. -/
theorem list_point_eval (xs : List GW) (last : GW) (ne : xs ≠ []) (nl : ¬tlw last) {x : Term}
    (fx : LF Ty x) :
    dn "list" (some x) (gptW Ty Nd exp (gwLst xs last ne nl)).1.2 =
      eval (valL Ty (gdw Ty Nd exp) ⟨xs, last⟩) x := by
  rw [gptW_lst, dn_listL (tyBase gc) fx rfl, dL]

end


theorem disj_seen_true {d : Dispatcher} {kind : String} {x y : Term} {S : List (Term × Term)}
    (xb : x ≠ .atom "bdd_bot") (yb : y ≠ .atom "bdd_bot") (ne : Term.compareExact (Term.fuel y x) y x ≠ .eq)
    (seen : seenK S (disjKey kind x y) = Bool.true) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» d (.atom kind) x y (.map S) = .ok (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»
  split
  · exact absurd rfl xb
  · exact absurd rfl yb
  · simp only [seenK, disjKey] at seen
    have seen' : (S.any fun entry => Term.equalExact (Term.fuel ((Term.tuple #[.atom "disjoint", .atom kind]).cons
        (x.cons y)) entry.fst) ((Term.tuple #[.atom "disjoint", .atom kind]).cons (x.cons y)) entry.fst) = Bool.true := by
      obtain ⟨e, me, he⟩ := List.any_eq_true.mp seen
      exact List.any_eq_true.mpr ⟨e, me, by simpa [Term.equalExact_eq_decide] using of_decide_eq_true he⟩
    simp [Erlang.erlang.«=:=/2», ne, Term.false, Erlang.erlang.«is_map_key/2»]
    rw [ite_eq_left_of_eq_true (c := _ = _) _ _ (eq_true seen')]
    rfl

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

/-- Lazily checked fields sharing no value are found disjoint, when the checks below the seen set are complete. -/
theorem lazy_disj_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S)
    (IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
      CompAt Nd Ty exp (K' + 12) S')
    {name : String} {x y : Term}
    (fx : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x)
    (fy : FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name y)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") (hx : H x) (hy : H y)
    (none : ∀ w, ¬keyDen Nd Ty exp (disjKey name x y) w) {m : Nat} (hm : K' + 16 ≤ m) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (.atom "true") := by
  by_cases xb : x = .atom "bdd_bot"
  · subst xb; unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; rfl
  by_cases yb : y = .atom "bdd_bot"
  · subst yb; unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; split <;> simp_all
  have both : ∀ w, keyDen Nd Ty exp (.cons (.atom name) x) w → keyDen Nd Ty exp (.cons (.atom name) y) w → False :=
    fun w hwx hwy => by
      obtain ⟨hn, dx⟩ := keyDen_kind gc hwx
      obtain ⟨-, dy⟩ := keyDen_kind gc hwy
      exact none w (Or.inr (Or.inr ⟨name, x, y, rfl, hn, dx, dy⟩))
  by_cases same : Term.compareExact (Term.fuel y x) y x = .eq
  · rw [disjoint_same _ _ _ _ _ same xb yb]
    refine kind_comp gc gu hK ops dops jops hS IH fx hx (fun w hw => both w hw ?_) hm
    have c : Term.compareExact (Term.fuel (.cons (.atom name) x) (.cons (.atom name) y)) (.cons (.atom name) x)
        (.cons (.atom name) y) = .eq := by
      rw [Term.compareExact_cons, Lynx.Term.compareExact_eq_symm same]; simp [Term.compareExact_self]
    exact keyDen_congr gc (Or.inr (Or.inl ⟨name, x, rfl, fx⟩)) (Or.inr (Or.inl ⟨name, y, rfl, fy⟩)) c hw
  cases seen : seenK S (disjKey name x y)
  case true => exact disj_seen_true xb yb same seen
  have gk : GrpKey FunTop Nd Ty (disjKey name x y) := Or.inr (Or.inr ⟨name, x, y, rfl, fx, fy⟩)
  have put : Erlang.maps.«put/3» (disjKey name x y) (.atom "true") (.map S) =
      .ok (.map (S ++ [(disjKey name x y, .atom "true")])) := by
    simp [Erlang.maps.«put/3», mapPut_fresh seen]
  have hS₂ := allEmpty_put gc hS gk none
  obtain ⟨semS, jsem⟩ := exactAt gc hK ops dops jops hS₂ (IH _ hS₂ (put_left (gu.disj fx fy lz hx hy) seen put))
  have ops' := ops.mono (show K' ≤ K' + 12 by omega)
  have dops' := dops.mono (show K' ≤ K' + 12 by omega)
  rcases lz with rfl | rfl | rfl
  · rw [disj_step rfl xb yb same seen]
    have tf : ∀ {z}, TField Ty z → Bdd (TupleLit Ty) z := fun {z} f => by
      rcases f with ⟨k, rfl⟩ | wz
      · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
      · exact wz.mono fun t ht => by
          obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, -⟩, -⟩ := ht
          exact ⟨k, tag, l, rfl, gt, fun e me => id (el e me)⟩
    obtain ⟨b, run, ex⟩ := tuple_walk_exact ops' dops' semS.toElemSem rfl (m := m) (by omega)
      (tf (fieldC_tuple fx)) (fun _ h => h) (tf (fieldC_tuple fy)) (fun _ h => h)
    have : b = Bool.true := ex.mpr fun v => by
      cases ex₁ : eval (valT Ty (gdw Ty Nd exp) v) x <;>
        cases ex₂ : eval (valT Ty (gdw Ty Nd exp) v) y <;> try rfl
      exfalso
      refine both (gwTup v) (Or.inr (Or.inl ⟨"tuple", x, rfl, by rw [gptW_tup], ?_⟩))
        (Or.inr (Or.inl ⟨"tuple", y, rfl, by rw [gptW_tup], ?_⟩))
      · rw [tuple_point_eval v (fieldC_tuple fx)]; exact ex₁
      · rw [tuple_point_eval v (fieldC_tuple fy)]; exact ex₂
    subst this; simpa using run
  · rw [disj_step rfl xb yb same seen]
    have mf : ∀ {z}, MField Ty z → Bdd (MapLitV Ty) z := fun {z} f => by
      rcases f with ⟨k, rfl⟩ | wz
      · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      · exact wz.mono fun t ht => mapLitV_mono (fun e he => id he) ht.1
    obtain ⟨b, run, ex⟩ := map_walk_exact ops' dops' semS (jops.mono (by omega)) jsem rfl (m := m) (by omega)
      (mf (fieldC_map fx)) (fun _ h => h) (mf (fieldC_map fy)) (fun _ h => h)
    have : b = Bool.true := ex.mpr fun w => by
      cases ex₁ : eval (valM Ty (gdw Ty Nd exp) w) x <;>
        cases ex₂ : eval (valM Ty (gdw Ty Nd exp) w) y <;> try rfl
      exfalso
      obtain ⟨fs, hfs⟩ := map_point_eval gc w [x, y] (by simp [fieldC_map fx, fieldC_map fy])
      refine both (gwMp fs) (Or.inr (Or.inl ⟨"map", x, rfl, by rw [gptW_mp], ?_⟩))
        (Or.inr (Or.inl ⟨"map", y, rfl, by rw [gptW_mp], ?_⟩))
      · rw [hfs x (by simp)]; exact ex₁
      · rw [hfs y (by simp)]; exact ex₂
    subst this; simpa using run
  · rw [disj_step rfl xb yb same seen]
    have lf : ∀ {z}, LF Ty z → Bdd (LLit Ty) z := fun f => f.mono fun t ht => by
      obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
      exact ⟨k, a, b, rfl, id ha, id hb⟩
    have tsem : TailSem Ty (gdw Ty Nd exp) tlw := ⟨fun he => eld_tail gc he⟩
    obtain ⟨b, run, ex⟩ := nl_walk_exact ops' dops' semS tsem rfl (m := m) (by omega)
      (lf (fieldC_list fx)) (fun _ h => h) (lf (fieldC_list fy)) (fun _ h => h)
    have : b = Bool.true := ex.mpr fun v ne nl => by
      cases ex₁ : eval (valL Ty (gdw Ty Nd exp) v) x <;>
        cases ex₂ : eval (valL Ty (gdw Ty Nd exp) v) y <;> try rfl
      exfalso
      obtain ⟨xs, last⟩ := v
      refine both (gwLst xs last ne nl) (Or.inr (Or.inl ⟨"list", x, rfl, by rw [gptW_lst], ?_⟩))
        (Or.inr (Or.inl ⟨"list", y, rfl, by rw [gptW_lst], ?_⟩))
      · rw [list_point_eval gc xs last ne nl (fieldC_list fx)]; exact ex₁
      · rw [list_point_eval gc xs last ne nl (fieldC_list fy)]; exact ex₂
    subst this; simpa using run

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

omit gu in
/-- Field keys of map types hold values of the map types. -/
theorem keyDen_map {A : List (Term × Term)} {name : String} {x : Term} (hx : mapLookup A (.atom name) = some x)
    {w : GW} (h : keyDen Nd Ty exp (.cons (.atom name) x) w) : gdw Ty Nd exp (.map A) w := by
  obtain ⟨hn, hd⟩ := keyDen_kind gc h
  rw [gdw_map_iff gc, hn, hx]
  exact hd

omit gc gu in
/-- The runs of the checks after a given depth from their totality. -/
theorem empty_transfer {K' : Nat} (ops : ElemOk Ty K') {a : Term} (ha : Ty a)
    (S : List (Term × Term)) {M : Nat} (hM : K' ≤ M)
    (big : Elixir.Module.Types.Descr.«empty_seen?/2» (D M) a (.map S) = .ok (.atom "true")) {m : Nat} (hm : K' ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true") := by
  obtain ⟨b, rb⟩ := ops.empty ha S
  have e := (rb M hM).symm.trans big
  rw [rb m hm]
  cases b <;> simp_all [boolAtom]

/-- Emptiness checks answer true on the empty semantic types, when the checks below the seen set are complete. -/
theorem empty_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S)
    (IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
      CompAt Nd Ty exp (K' + 12) S')
    {a : Term} (ha : Ty a) {M : Nat} (hM : K' + 16 ≤ M) (none : ∀ w, ¬gdw Ty Nd exp a w) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D M) a (.map S) = .ok (.atom "true") := by
  rcases gc.cases ha with rfl | mn | ⟨A, rfl, sA⟩
  · exact absurd (gden_term (term_notin gc) (GVal.atm .nil)) (none ⟨.atm .nil, wf_atm _⟩)
  · have tr : IsTriple a := let ⟨k, x, S, e⟩ := gc.shape a mn; ⟨_, _, _, e⟩
    cases seen : seenK S a
    case true => exact empty_node_seen (D M) tr seen
    have put : Erlang.maps.«put/3» a (.atom "true") (.map S) = .ok (.map (S ++ [(a, .atom "true")])) := by
      simp [Erlang.maps.«put/3», mapPut_fresh seen]
    obtain ⟨he, ne⟩ := gc.expd a mn
    have hS₁ := allEmpty_put gc hS (Or.inl mn) fun w h => by
      rcases h with ⟨-, h⟩ | ⟨K₀, x, e, -⟩ | ⟨K₀, x, y, e, -⟩
      · exact none w h
      · obtain ⟨k, y, S', e'⟩ := gc.shape a mn; rw [e'] at e; cases e
      · obtain ⟨k, y', S', e'⟩ := gc.shape a mn; rw [e'] at e; simp [disjKey] at e
    rw [empty_node_fresh (D M) tr seen put (gc.run a mn M (by omega))]
    exact (IH _ hS₁ (put_left (gu.node _ mn) seen put)).1 (exp a) M he (by omega) fun w h =>
      none w (by rw [gdw, gden_node mn ne]; exact h)
  · by_cases e : A = []
    · subst e; exact empty_none_seen _ _
    have nf : ∀ name x, mapLookup A (.atom name) = some x → ∀ w, ¬keyDen Nd Ty exp (.cons (.atom name) x) w :=
      fun name x hx w h => none w (keyDen_map gc hx h)
    have kc : ∀ name x, mapLookup A (.atom name) = some x →
        Elixir.Module.Types.Descr.«empty_key?/3» (D M) (.atom name) x (.map S) = .ok (.atom "true") :=
      fun name x hx => kind_comp gc gu hK ops dops jops hS IH (sA.fields name x hx)
        (gu.unf ha (fun m _ => Or.inr (Or.inl rfl)) hx)
        (nf name x hx) hM
    have noA : mapLookup A (.atom "atom") = Option.none := by
      cases hx : mapLookup A (.atom "atom") with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨⟨p₀, S₀, -, -⟩, q, hq⟩ := fieldC_atom (sA.fields "atom" x hx)
        exact nf "atom" x hx ⟨.atm q, wf_atm q⟩ (Or.inr (Or.inl ⟨"atom", x, rfl, by rw [gptW_atm], by
          rw [gptW_atm, dn_atom]; simpa using hq⟩))
    have noB : mapLookup A (.atom "bitmap") = Option.none := by
      cases hx : mapLookup A (.atom "bitmap") with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨i, lt, hi⟩ := bit_point (fieldC_bitmap (sA.fields "bitmap" x hx))
        exact nf "bitmap" x hx (gwBit i lt) (Or.inr (Or.inl ⟨"bitmap", x, rfl, by rw [gptW_bit], by
          rw [gptW_bit, dn_bitmap]; exact hi⟩))
    rw [descr_empty_run (D M) sA.static e (bt := Bool.true) (bm := Bool.true) (bl := Bool.true) (bf := Bool.true)
      (fun x hx => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using kc "tuple" x hx)
      (fun x hx => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using kc "map" x hx)
      (fun x hx => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using kc "list" x hx)
      (fun x hx => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using kc "fun" x hx)]
    simp [noA, noB, boolAtom]

end


theorem edsub_node_term (d : Dispatcher) {k x y : Term} (Sm : Term) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d (.tuple #[k, x, y]) (.atom "term") Sm =
      .ok (.atom "true") := by
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  simp [getMapKeys]

section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

/-- Inclusion checks answer true on included semantic types, when the checks below the seen set are complete. -/
theorem edsub_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S)
    (IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
      CompAt Nd Ty exp (K' + 12) S')
    {a b : Term} (ha : Ty a) (hb : Ty b) {M : Nat} (hM : K' + 16 ≤ M)
    (incl : ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D M) a b (.map S) = .ok (.atom "true") := by
  by_cases tb : b = .atom "term"
  · subst tb
    rcases gc.cases ha with rfl | mn | ⟨A, rfl, sA⟩
    · exact edsub_term_right _ _ (Or.inl rfl)
    · obtain ⟨k, x, S', e⟩ := gc.shape a mn; rw [e]; exact edsub_node_term _ _
    · exact edsub_term_right _ _ (Or.inr ⟨A, rfl, sA.static⟩)
  obtain ⟨A, uA, sA, eA⟩ := eld_unfT gc ha
  obtain ⟨B, uB, sB, eB⟩ := eld_unfT gc hb
  rw [unf_edsub _ (uA M (by omega)) (uB M (by omega)) tb sA.static sB.static, edsub_walk _ A B _ sA.static]
  refine iterator_subS (D M) B (.map S) (mapEntries A) fun e me => ?_
  have hx := mapLookup_of_mem_mapEntries me
  obtain ⟨name, -, key⟩ := sA.keys e.1 (by simp [hx])
  rw [key] at hx ⊢
  have fx := sA.fields name e.2 hx
  have hxH := gu.unf ha uA hx
  cases hy : mapLookup B (.atom name) with
  | none =>
    refine Or.inr ⟨hy, kind_comp gc gu hK ops dops jops hS IH fx hxH (fun w h => ?_) hM⟩
    have := (eB w).mp (incl w ((eA w).mpr (keyDen_map gc hx h)))
    rw [gdw_map_iff gc, (keyDen_kind gc h).1, hy, dn_none] at this
    cases this
  | some y =>
    have fy := sB.fields name y hy
    have hyH := gu.unf hb uB hy
    obtain ⟨w', run, k, sem⟩ := fieldC_diff (FV := FVal Ty (gdw Ty Nd exp)) (groupOps gc 1)
      gc.fn.ops (m := M) (by omega) fx fy
    refine Or.inl ⟨y, w', hy, run, ?_⟩
    cases kw : kept (.atom name, w')
    · rcases kept_of_ne kw with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (kind_comp gc gu hK ops dops jops hS IH (k kw).1
        (gu.diff fx fy hxH hyH (by omega) run kw) (fun v h => ?_) hM))
      obtain ⟨hn, hd⟩ := keyDen_kind gc h
      have hs := sem (gptW Ty Nd exp v).1.2 (by rw [← hn]; exact (gptW Ty Nd exp v).2.2)
      rw [keptO_true kw, hd] at hs
      have dx : dn name (some e.2) (gptW Ty Nd exp v).1.2 = Bool.true := by
        cases h₁ : dn name (some e.2) (gptW Ty Nd exp v).1.2
        · rw [h₁] at hs; simp at hs
        · rfl
      have inA : gdw Ty Nd exp a v := (eA v).mpr (by rw [gdw_map_iff gc, hn, hx]; exact dx)
      have := (eB v).mp (incl v inA)
      rw [gdw_map_iff gc, hn, hy] at this
      rw [this] at hs
      simp at hs

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

/-- Disjointness checks answer true on disjoint semantic types, when the checks below the seen set are complete. -/
theorem disj_comp {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') {S : List (Term × Term)}
    (hS : AllEmpty Nd Ty exp S)
    (IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
      CompAt Nd Ty exp (K' + 12) S')
    {a b : Term} (ha : Ty a) (hb : Ty b) {M : Nat} (hM : K' + 22 ≤ M)
    (disj : ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w → False) :
    Elixir.Module.Types.Descr.«disjoint_seen?/3» (D M) a b (.map S) = .ok (.atom "true") := by
  have viaInter : (Elixir.Module.Types.Descr.«bare_intersection/2» (D M) a b).bind
      (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D M) c (.map S)) = .ok (.atom "true") := by
    obtain ⟨c, hc, runc, semc⟩ := eld_inter gc ha hb
    rw [runc M (by omega)]
    exact empty_comp gc gu hK ops dops jops hS IH hc (by omega) fun w h => disj w ((semc w).mp h).1 ((semc w).mp h).2
  rcases gc.cases ha with rfl | mn | ⟨A, rfl, sA⟩
  · rw [disj_seen_nonmap_l _ _ _ (fun X h => by cases h)]; exact viaInter
  · obtain ⟨k, x, S', e⟩ := gc.shape _ mn
    rw [disj_seen_nonmap_l _ _ _ (fun X h => by rw [e] at h; cases h)]; exact viaInter
  rcases gc.cases hb with rfl | mn | ⟨B, rfl, sB⟩
  · rw [disj_seen_nonmap_r _ _ _ (fun X h => by cases h)]; exact viaInter
  · obtain ⟨k, x, S', e⟩ := gc.shape _ mn
    rw [disj_seen_nonmap_r _ _ _ (fun X h => by rw [e] at h; cases h)]; exact viaInter
  have hA : ∀ {name x}, mapLookup A (.atom name) = some x → H x := gu.unf ha fun m _ => Or.inr (Or.inl rfl)
  have hB : ∀ {name x}, mapLookup B (.atom name) = some x → H x := gu.unf hb fun m _ => Or.inr (Or.inl rfl)
  have calls : ∀ {X Y : List (Term × Term)}, DescrC FunTop (TField Ty) (LF Ty)
      (MField Ty) X → DescrC FunTop (TField Ty) (LF Ty) (MField Ty) Y →
      (∀ {name x}, mapLookup X (.atom name) = some x → H x) →
      (∀ {name x}, mapLookup Y (.atom name) = some x → H x) →
      (∀ w, gdw Ty Nd exp (.map X) w → gdw Ty Nd exp (.map Y) w → False) →
      ∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y → ∀ d', K' + 16 ≤ d' → DisjAll d' (.map S) e.1 e.2 y := by
    intro X Y sX sY hX hY dXY e me y hy d' hd
    have hx := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, key⟩ := sX.keys e.1 (by simp [hx])
    rw [key] at hx hy ⊢
    have fx := sX.fields name e.2 hx
    have fy := sY.fields name y hy
    have hxH := hX hx
    have hyH := hY hy
    refine ⟨fun lz => ?_, fun lz => ?_⟩
    · refine lazy_disj_comp gc gu hK ops dops jops hS IH fx fy (by rcases lz with h | h | h <;>
        simp only [Term.atom.injEq] at h <;> simp [h]) hxH hyH (fun v h => ?_) hd
      rcases h with ⟨mk, -⟩ | ⟨K₁, z, e', -⟩ | ⟨K₁, x₁, y₁, e', hn, dx, dy⟩
      · obtain ⟨k, z, S', e''⟩ := gc.shape _ mk; simp [disjKey] at e''
      · simp [disjKey] at e'
      · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
          and_true, true_and] at e'
        obtain ⟨rfl, rfl, rfl⟩ := e'
        exact dXY v (keyDen_map gc hx (Or.inr (Or.inl ⟨_, _, rfl, hn, dx⟩)))
          (keyDen_map gc hy (Or.inr (Or.inl ⟨_, _, rfl, hn, dy⟩)))
    · obtain ⟨w', run, k, sem⟩ := fieldC_inter (FV := FVal Ty (gdw Ty Nd exp)) (groupOps gc 1)
        gc.fn.ops (m := d') (by omega) fx fy
      refine ⟨w', run, ?_⟩
      cases kw : kept (.atom name, w')
      · exact Or.inl rfl
      · refine Or.inr (kind_comp gc gu hK ops dops jops hS IH (k kw).1
          (gu.inter fx fy hxH hyH (by omega) run kw) (fun v h => ?_) (by omega))
        obtain ⟨hn, hd⟩ := keyDen_kind gc h
        have hs := sem (gptW Ty Nd exp v).1.2 (by rw [← hn]; exact (gptW Ty Nd exp v).2.2)
        rw [keptO_true kw, hd] at hs
        have dx : dn name (some e.2) (gptW Ty Nd exp v).1.2 = Bool.true := by
          cases h₁ : dn name (some e.2) (gptW Ty Nd exp v).1.2
          · rw [h₁] at hs; simp at hs
          · rfl
        have dy : dn name (some y) (gptW Ty Nd exp v).1.2 = Bool.true := by
          cases h₁ : dn name (some y) (gptW Ty Nd exp v).1.2
          · rw [h₁] at hs; simp at hs
          · rfl
        exact dXY v (by rw [gdw_map_iff gc, hn, hx]; exact dx) (by rw [gdw_map_iff gc, hn, hy]; exact dy)
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  rw [disj_seen_maps _ _ _ _ sA.static sB.static, Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def]
  by_cases gt : sa > sb
  · have walk := iter_disj_false_seen (K' + 16) A (.map S) (mapEntries B) (descrC_keys sB)
      (calls sB sA hB hA fun w h₁ h₂ => disj w h₂ h₁) M (by have := descrC_six sB; omega)
    simp [hsa, hsb, gt, Erlang.maps.«iterator/1»]
    rw [walk]
    rfl
  · have walk := iter_disj_false_seen (K' + 16) B (.map S) (mapEntries A) (descrC_keys sA) (calls sA sB hA hB disj) M
      (by have := descrC_six sA; omega)
    simp [hsa, hsb, gt, Erlang.maps.«iterator/1»]
    rw [walk]
    rfl

/-- The checks of the semantic types of a group are complete at seen sets whose keys hold no values. -/
theorem comp_all {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk Ty K')
    (dops : ElemDiff Ty K') (jops : ElemDisj Ty K') :
    ∀ S, AllEmpty Nd Ty exp S → CompAt Nd Ty exp (K' + 12) S := by
  suffices h : ∀ n S, left U S ≤ n → AllEmpty Nd Ty exp S → CompAt Nd Ty exp (K' + 12) S from
    fun S hS => h _ S (Nat.le_refl _) hS
  intro n
  induction n with
  | zero =>
    intro S hl hS
    have IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
        CompAt Nd Ty exp (K' + 12) S' := fun S' _ lt => absurd lt (by omega)
    exact ⟨fun a m ha hm none => empty_transfer ops ha S (M := m + 22) (by omega)
        (empty_comp gc gu hK ops dops jops hS IH ha (by omega) none) (by omega),
      fun a b m ha hb hm incl => by
        obtain ⟨s, rs⟩ := ops.sub ha hb S
        have e := (rs (m + 22) (by omega)).symm.trans (edsub_comp gc gu hK ops dops jops hS IH ha hb (by omega) incl)
        rw [rs m (by omega)]; cases s <;> simp_all [boolAtom],
      fun a b m ha hb hm d => by
        obtain ⟨s, rs⟩ := jops.disj ha hb S
        have e := (rs (m + 22) (by omega)).symm.trans (disj_comp gc gu hK ops dops jops hS IH ha hb (by omega) d)
        have r := rs m (by omega)
        dsimp only at r
        rw [r]; cases s <;> simp_all [boolAtom]⟩
  | succ n ih =>
    intro S hl hS
    have IH : ∀ S', AllEmpty Nd Ty exp S' → left U S' < left U S →
        CompAt Nd Ty exp (K' + 12) S' := fun S' hS' lt => ih S' (by omega) hS'
    exact ⟨fun a m ha hm none => empty_transfer ops ha S (M := m + 22) (by omega)
        (empty_comp gc gu hK ops dops jops hS IH ha (by omega) none) (by omega),
      fun a b m ha hb hm incl => by
        obtain ⟨s, rs⟩ := ops.sub ha hb S
        have e := (rs (m + 22) (by omega)).symm.trans (edsub_comp gc gu hK ops dops jops hS IH ha hb (by omega) incl)
        rw [rs m (by omega)]; cases s <;> simp_all [boolAtom],
      fun a b m ha hb hm d => by
        obtain ⟨s, rs⟩ := jops.disj ha hb S
        have e := (rs (m + 22) (by omega)).symm.trans (disj_comp gc gu hK ops dops jops hS IH ha hb (by omega) d)
        have r := rs m (by omega)
        dsimp only at r
        rw [r]; cases s <;> simp_all [boolAtom]⟩

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

/-- The emptiness, inclusion, and disjointness checks of the semantic types of a group are exact at every seen set
whose keys hold no values, the empty one included: the element types of a group are exact element types. -/
theorem group_exact {S : List (Term × Term)} (hS : AllEmpty Nd Ty exp S) :
    ElemSemS Ty (K + 15) GW (gdw Ty Nd exp) (· = S) ∧ ElemDisjSem Ty (K + 15) GW (gdw Ty Nd exp) (· = S) :=
  have ops := gc.ops.mono (show K ≤ K + 3 by omega)
  have dops := (⟨gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + 3 by omega)
  have jops := gc.jops.mono (show K ≤ K + 3 by omega)
  exactAt gc (Nat.le_refl _) ops dops jops hS (comp_all gc gu (Nat.le_refl _) ops dops jops S hS)

/-- With no seen set, the checks of the semantic types of a group are exact. -/
theorem group_exact_nil :
    ElemSemS Ty (K + 15) GW (gdw Ty Nd exp) (· = []) ∧ ElemDisjSem Ty (K + 15) GW (gdw Ty Nd exp) (· = []) :=
  group_exact gc gu allEmpty_nil

end


section
variable {Nd : List Term} {Ty : Term → Prop} {K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd Ty exp K)
  {U : List Term} {H : Term → Prop} (gu : GUniv Nd Ty U H)
include gc gu

/-- The unfoldings of the types of the class are types of the class. -/
theorem unf_ty {a : Term} {A : List (Term × Term)} (ha : Ty a) (uA : ∀ m, 3 ≤ m → Unf (D m) a A) : Ty (.map A) := by
  rcases uA 3 (Nat.le_refl _) with ⟨-, t⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact gu.top t
  · exact ha
  · rcases rr with ⟨-, t⟩ | rfl
    · exact gu.top t
    · rcases gc.cases ha with h | mn | ⟨M, h, -⟩
      · cases h
      · rw [gc.run _ mn 3 (Nat.le_refl _)] at ra
        rw [← Except.ok.inj ra]
        exact (gc.expd _ mn).1
      · cases h

/-- `subtype?/3` decides inclusion of the semantic types of a group at seen sets whose keys hold no values. -/
theorem gsub_exact {S : List (Term × Term)} (hS : AllEmpty Nd Ty exp S) {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat}
    (hm : K + 15 ≤ m) {s : Bool}
    (run : Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ w, gdw Ty Nd exp a w → gdw Ty Nd exp b w := by
  have hK := gc.hK
  obtain ⟨A, uA, sA, eA⟩ := eld_unfT gc ha
  obtain ⟨B, uB, sB, eB⟩ := eld_unfT gc hb
  rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) sA.static sB.static] at run
  have semS := (group_exact gc gu hS).1
  rw [semS.static_sub (a := .map A) (b := .map B) (unf_ty gc gu ha uA) (unf_ty gc gu hb uB) rfl hm run]
  exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩

end


/-! The group's own semantic element types have a finite universe of seen keys: the keys of fields with bounded node
hashes. -/

/-- Fields of the semantic types are fields of nested types. -/
theorem nfield_of {Nd L : List Term} {N : Nat} {name : String} {x : Term}
    (fx : FieldC FunTop (TField (ELd FunTop Nd L N)) (LF (ELd FunTop Nd L N)) (MField (ELd FunTop Nd L N)) name x) :
    NField (EL Nd L N) name x := by
  have h : NField (ELd FunTop Nd L N) name x := by
    rcases fx with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
    · exact Or.inl ⟨by simp, by simp, by simp, by simp, Or.inl ⟨rfl, b⟩⟩
    · exact Or.inl ⟨by simp, by simp, by simp, by simp, Or.inr (Or.inl ⟨rfl, a⟩)⟩
    · obtain ⟨pos, R, e, -, bR, -⟩ := funTop_class.funA f
      exact Or.inr (Or.inl ⟨rfl, pos, R, e, fun q v hv => (bR q v hv).mono fun t ⟨n, eq, lit⟩ => ⟨n, eq, lit⟩⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, l⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      rcases t with top | wb
      · exact Or.inl top
      · exact Or.inr (wb.mono fun _ h => h.1)
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
      rcases m with top | wb
      · exact Or.inl top
      · exact Or.inr (wb.mono fun _ h => mlit_ok h)
  exact NField.mono (fun e he => eld_el (fun f => funTop_class.funA f) he) h

/-- Fields of the semantic types are fields over the universe of the group. -/
theorem fu_of {Nd L : List Term} {N : Nat} {name : String} {x : Term}
    (fx : FieldC FunTop (TField (ELd FunTop Nd L N)) (LF (ELd FunTop Nd L N)) (MField (ELd FunTop Nd L N)) name x)
    (hx : HashD N (· ∈ L) x) : FU (EL Nd L N) (univ Nd L N) (fun _ w => HashD N (· ∈ L) w) name x :=
  ⟨nfield_of fx, fieldKeys_of (nfield_of fx) hx, hx⟩

theorem lazy_univ {Nd L : List Term} {N : Nat} {E : Term → Prop} {name : String} {x : Term}
    (fx : FieldC FunTop (TField E) (LF E) (MField E) name x)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") (hx : HashD N (· ∈ L) x) :
    .cons (.atom name) x ∈ univ Nd L N :=
  let ⟨_, wb⟩ := lazy_bdd fx lz
  univ_kind lz (mem_bdds_of_hashD wb hx)

theorem lazy_disj_univ {Nd L : List Term} {N : Nat} {E : Term → Prop} {name : String} {x y : Term}
    (fx : FieldC FunTop (TField E) (LF E) (MField E) name x)
    (fy : FieldC FunTop (TField E) (LF E) (MField E) name y)
    (lz : name = "tuple" ∨ name = "map" ∨ name = "list") (hx : HashD N (· ∈ L) x) (hy : HashD N (· ∈ L) y) :
    disjKey name x y ∈ univ Nd L N :=
  let ⟨_, wx⟩ := lazy_bdd fx lz
  let ⟨_, wy⟩ := lazy_bdd fy lz
  univ_disj (by rcases lz with h | h | h <;> simp [h]) (mem_bdds_of_hashD wx hx) (mem_bdds_of_hashD wy hy)

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
include g

/-- The field of a difference keeps node hashes. -/
theorem diff_hash {name : String} {x y w : Term}
    (fx : FieldC FunTop (TField (ELd FunTop Nd L N)) (LF (ELd FunTop Nd L N)) (MField (ELd FunTop Nd L N)) name x)
    (fy : FieldC FunTop (TField (ELd FunTop Nd L N)) (LF (ELd FunTop Nd L N)) (MField (ELd FunTop Nd L N)) name y)
    (hx : HashD N (· ∈ L) x) (hy : HashD N (· ∈ L) y) {M : Nat} (hM : 1 ≤ M)
    (run : Elixir.Module.Types.Descr.«bare_difference/3» (D M) (.atom name) x y = .ok w)
    (kw : kept (.atom name, w) = Bool.true) : HashD N (· ∈ L) w := by
  obtain ⟨r, rr, kr⟩ := (group_totOk g).fdiff name x y (fu_of fx hx) (fu_of fy hy)
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [rr n] at run; cases run
  exact (kr kw).2.2

/-- The field of an intersection keeps node hashes. -/
theorem inter_hash {name : String} {x y w : Term}
    (fx : FieldC FunTop (TField (ELd FunTop Nd L N)) (LF (ELd FunTop Nd L N)) (MField (ELd FunTop Nd L N)) name x)
    (fy : FieldC FunTop (TField (ELd FunTop Nd L N)) (LF (ELd FunTop Nd L N)) (MField (ELd FunTop Nd L N)) name y)
    (hx : HashD N (· ∈ L) x) (hy : HashD N (· ∈ L) y) {M : Nat} (hM : 1 ≤ M)
    (run : Elixir.Module.Types.Descr.«bare_intersection/3» (D M) (.atom name) x y = .ok w)
    (kw : kept (.atom name, w) = Bool.true) : HashD N (· ∈ L) w := by
  obtain ⟨r, rr, kr⟩ := (group_totOk g).finter name x y (fu_of fx hx) (fu_of fy hy)
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [rr n] at run; cases run
  exact (kr kw).2.2

/-- The group's own semantic element types have the keys of fields with bounded node hashes as finite universe. -/
theorem group_univ (no : NodesOk FunTop Nd L N exp) :
    GUniv Nd (ELd FunTop Nd L N) (univ Nd L N) (HashD N (· ∈ L)) where
  node := fun _ mn => univ_node mn
  kind := fun fx lz hx => lazy_univ fx lz hx
  disj := fun fx fy lz hx hy => lazy_disj_univ fx fy lz hx hy
  inter := fun fx fy hx hy hM run kw => inter_hash g fx fy hx hy hM run kw
  diff := fun fx fy hx hy hM run kw => diff_hash g fx fy hx hy hM run kw
  unf := fun {a A} ha uA {name x} hx => by
    by_cases ta : a = .atom "term"
    · subst ta
      rcases uA 3 (Nat.le_refl _) with ⟨-, t⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
      · exact hashD_mapLookup (hashD_map.mp (g.term A t)) hx
      · cases h
      · cases h
    obtain ⟨A', uA', -, hA⟩ := unfEL g (eld_el (fun f => funTop_class.funA f) ha) ta
    obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA' 3 (Nat.le_refl _))
    exact hashD_mapLookup (hashD_map.mp hA) hx
  top := fun {T} t => by
    obtain ⟨T', t', sT⟩ := unfC_term (Fn := FunTop) e0_term (e0_shape no) rfl
    rw [t] at t'; cases t'
    exact ⟨g.term T t, Or.inr (Or.inr ⟨T, rfl, sT⟩)⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The nodes of contractive equations without function constructors satisfy what the semantics of groups needs
(`NodesOk FunTop`): they expand to semantic types, whose function fields are the top function type. -/

/-- Map fields without literals beyond the top map type: equations have no map constructors. -/
abbrev MFTop : Term → Prop := MField (fun _ => False)

/-- What equations without function constructors evaluate to: the top type, or maps whose function and map fields
are top types and whose tuple and list literals hold `E`. -/
def ExpC (E : Term → Prop) (r : Term) : Prop :=
  r = .atom "term" ∨ ∃ X, r = .map X ∧ DescrC FunTop (TField E) (LF E) MFTop X

/-! Maps of one or two fields. -/

section
variable {Fn TF LF MF : Term → Prop}

theorem descrC_one {name : String} {w : Term} (hn : name ∈ names) (h : FieldC Fn TF LF MF name w) :
    DescrC Fn TF LF MF [(.atom name, w)] := by
  refine ⟨fun q hq => ?_, fun name' w' h' => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
    exact ⟨name, hn, (lookup_one hv).1⟩
  · obtain ⟨e, rfl⟩ := lookup_one h'
    simp only [Term.atom.injEq] at e
    subst e
    exact h

theorem descrC_two {n₁ n₂ : String} {w₁ w₂ : Term} (hn₁ : n₁ ∈ names) (hn₂ : n₂ ∈ names)
    (h₁ : FieldC Fn TF LF MF n₁ w₁) (h₂ : FieldC Fn TF LF MF n₂ w₂) :
    DescrC Fn TF LF MF [(.atom n₁, w₁), (.atom n₂, w₂)] := by
  refine ⟨fun q hq => ?_, fun name' w' h' => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
    rcases lookup_two hv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨n₁, hn₁, rfl⟩
    · exact ⟨n₂, hn₂, rfl⟩
  · rcases lookup_two h' with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp only [Term.atom.injEq] at e <;> subst e
    · exact h₁
    · exact h₂

theorem fieldC_llit {E : Term → Prop} {k : Int} {h t : Term} (hh : E h) (ht : E t) :
    FieldC Fn TF (fun x => Bdd (LLit E) x) MF "list" (.tuple #[.integer k, h, t]) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Bdd.leaf_iff.mpr ⟨k, h, t, rfl, hh, ht⟩⟩)))

end

/-- Tuple literals keyed as Descr keys them are tuple fields. -/
theorem tfield_lit {E : Term → Prop} {k : Int} {t : String} (g : t = "open" ∨ t = "closed") {l : List Term}
    (hl : ∀ e ∈ l, E e) (key : KeyOk (.tuple #[.integer k, .atom t, Term.list l])) :
    TField E (.tuple #[.integer k, .atom t, Term.list l]) := by
  by_cases top : t = "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    exact Or.inl ⟨k, rfl⟩
  · refine Or.inr (Bdd.leaf_iff.mpr ⟨⟨⟨k, t, l, rfl, g, hl⟩, fun ⟨k', e⟩ => top ?_⟩, key⟩)
    obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
    simp only [Term.atom.injEq] at e₂
    exact ⟨e₂, list_inj e₃⟩


/-! The operations keep `ExpC`: they only need the shape of fields. -/

section
variable {E : Term → Prop} (et : E (.atom "term"))
  (shape : ∀ {a}, E a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a)
include et shape

theorem expOps : KindsOps 1 (TField E) (LF E) MFTop (ValT E (fun (_ : Term) (_ : Unit) => True))
    (ValLN E (fun (_ : Term) (_ : Unit) => True) (fun _ => False))
    (ValMN (fun _ => False) (fun (_ : Term) (_ : Unit) => True)) :=
  ⟨tupleOps 1 ⟨et, fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩,
    listOps 1 { term := et, den_term := fun _ => trivial, resp := fun _ _ _ _ _ _ _ => trivial, shape := shape }
      ⟨⟨[()], ()⟩, by simp, fun h => h⟩,
    mapOps 1⟩

theorem expC_union {a b c : Term} (ha : ExpC E a) (hb : ExpC E b)
    (run : Elixir.Module.Types.Descr.«bare_union/2» (D 3) a b = .ok c) : ExpC E c := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · have : Elixir.Module.Types.Descr.«bare_union/2» (D 3) (.atom "term") b = .ok (.atom "term") := by
      unfold Elixir.Module.Types.Descr.«bare_union/2»; rfl
    rw [this] at run; cases run; exact Or.inl rfl
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [union_any_term] at run; cases run; exact Or.inl rfl
  obtain ⟨U, runU, sU, -, -⟩ := descr_union (FV := fun _ _ => True) (expOps et shape) (funTop_class (E := E)).ops
    (m := 2) (by omega) sA sB
  rw [show (3 : Nat) = 2 + 1 from rfl, runU] at run; cases run
  exact Or.inr ⟨U, rfl, sU⟩

theorem expC_inter {a b c : Term} (ha : ExpC E a) (hb : ExpC E b)
    (run : Elixir.Module.Types.Descr.«bare_intersection/2» (D 3) a b = .ok c) : ExpC E c := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · have : Elixir.Module.Types.Descr.«bare_intersection/2» (D 3) (.atom "term") b = .ok b := by
      unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
    rw [this] at run; cases run; exact hb
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [inter_term_right] at run; cases run; exact Or.inr ⟨A, rfl, sA⟩
  obtain ⟨I, runI, sI, -, -⟩ := descr_inter (FV := fun _ _ => True) (expOps et shape) (funTop_class (E := E)).ops
    (m := 2) (by omega) sA sB
  rw [show (3 : Nat) = 2 + 1 from rfl, runI] at run; cases run
  exact Or.inr ⟨I, rfl, sI⟩

theorem expC_diff {a b c : Term} (ha : ExpC E a) (hb : ExpC E b)
    (run : Elixir.Module.Types.Descr.«bare_difference/2» (D 5) a b = .ok c) : ExpC E c := by
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [diff_term_right] at run; cases run
    exact Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩
  by_cases nB : B = []
  · subst nB; rw [diff_none_r] at run; cases run; exact ha
  have diffC : ∀ {A}, DescrC FunTop (TField E) (LF E) MFTop A →
      Elixir.Module.Types.Descr.«bare_difference/2» (D 5) (.map A) (.map B) = .ok c → ExpC E c := by
    intro A sA run
    obtain ⟨O, runO, sO, -, -⟩ := descr_diff (FV := fun _ _ => True) (expOps et shape) (funTop_class (E := E)).ops
      (m := 3) (by omega) sA sB
    rw [show (5 : Nat) = 3 + 2 from rfl, runO] at run; cases run
    exact Or.inr ⟨O, rfl, sO⟩
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨T', term', sT, -⟩ := termC (FV := fun _ _ => True) (expOps et shape) (Fn := FunTop) (funTop_class (E := E)).top
    rw [term] at term'; cases term'
    rw [diff_term_dyn _ term nB sB.static, ← diff_maps_dyn _ sT.static sB.static nB] at run
    exact diffC sT run
  · exact diffC sA run

end


/-! Equations without function constructors evaluate to `ExpC` types over their basic types and nodes. -/

section
variable {k : Int} {S : List (Term × Term)} {A : List Term}

theorem rel_shape {a : Term} (h : REl k S A a) : a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a := by
  rcases h with (rfl | ⟨X, rfl, -⟩) | ⟨b, -, -, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨X, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, b, S, rfl⟩)

theorem expC_union_rel {a b c : Term} (ha : ExpC (REl k S A) a) (hb : ExpC (REl k S A) b)
    (run : Elixir.Module.Types.Descr.«bare_union/2» (D 3) a b = .ok c) : ExpC (REl k S A) c :=
  expC_union (el_term k S) rel_shape ha hb run

theorem expC_inter_rel {a b c : Term} (ha : ExpC (REl k S A) a) (hb : ExpC (REl k S A) b)
    (run : Elixir.Module.Types.Descr.«bare_intersection/2» (D 3) a b = .ok c) : ExpC (REl k S A) c :=
  expC_inter (el_term k S) rel_shape ha hb run

theorem expC_diff_rel {a b c : Term} (ha : ExpC (REl k S A) a) (hb : ExpC (REl k S A) b)
    (run : Elixir.Module.Types.Descr.«bare_difference/2» (D 5) a b = .ok c) : ExpC (REl k S A) c :=
  expC_diff (el_term k S) rel_shape ha hb run

theorem elemTerm_expC {x : Term} (h : ElemTerm x) : ExpC (REl k S A) x := by
  rcases h with rfl | ⟨X, rfl, v⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨X, rfl, valid_descrC v⟩

end

/-- Equations without function constructors evaluate to nested types that are `ExpC` types, when their variables
outside constructors have a lower rank than `r`. -/
theorem rec_eval_expC (k : Int) (S : List (Term × Term))
    (env : ∀ n v, mapLookup S n = some v → Syn (VarOf S) A False Bool.false v) (rank : Term → Nat)
    (hc : Contractive S rank) (r : Nat) :
    ∀ {arg : Bool} {x : Term}, Syn (VarOf S) A False arg x → (∀ m, Ung x m → rank m < r) →
      ∃ res, NestC (REl k S A) res ∧ ExpC (REl k S A) res ∧ ∀ m, 3 ≤ m →
        Elixir.Module.Types.Descr.«rec_eval/3» (D m) x (.integer k) (.map S) = .ok res := by
  induction r using Nat.strongRecOn with
  | ind r IH =>
  intro arg x h
  induction h with
  | leaf _ e => intro _; exact ⟨_, elemTerm_nest e, elemTerm_expC e, fun m _ => rec_eval_leaf e _ _ _⟩
  | @var n _ hn =>
    intro bound
    obtain ⟨v, look⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨res, nres, cres, run⟩ := IH (rank n) (bound n (Ung.var n)) (env n v look) fun m hm => hc n v m look hm
    exact ⟨res, nres, cres, fun m hm => by rw [rec_eval_var, map_get_lookup look]; exact run m hm⟩
  | or _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ca, ra⟩ := ihl fun m h => bound m (Ung.orl h)
    obtain ⟨b, nb, cb, rb⟩ := ihr fun m h => bound m (Ung.orr h)
    obtain ⟨c, nc, rc⟩ := union_nest na nb
    exact ⟨c, nc, expC_union_rel ca cb (rc 3 (by omega)),
      fun m hm => by rw [rec_eval_or, ra m hm, rb m hm]; exact rc m (by omega)⟩
  | and _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ca, ra⟩ := ihl fun m h => bound m (Ung.andl h)
    obtain ⟨b, nb, cb, rb⟩ := ihr fun m h => bound m (Ung.andr h)
    obtain ⟨c, nc, rc⟩ := inter_nest na nb
    exact ⟨c, nc, expC_inter_rel ca cb (rc 3 (by omega)),
      fun m hm => by rw [rec_eval_and, ra m hm, rb m hm]; exact rc m (by omega)⟩
  | diff _ hl hr ihl ihr =>
    intro bound
    obtain ⟨a, na, ca, ra⟩ := ihl fun m h => bound m (Ung.diffl h)
    obtain ⟨b, nb, cb, rb⟩ := ihr fun m h => bound m (Ung.diffr h)
    obtain ⟨c, nc, rc⟩ := diff_nest na nb
    exact ⟨c, nc, expC_diff_rel ca cb (rc 5 (by omega)),
      fun m hm => by rw [rec_eval_diff, ra m hm, rb m hm]; exact rc m hm⟩
  | not _ hx ih =>
    intro bound
    obtain ⟨a, na, ca, ra⟩ := ih fun m h => bound m (Ung.not h)
    obtain ⟨c, nc, rc⟩ := diff_nest (Or.inl rfl) na
    exact ⟨c, nc, expC_diff_rel (Or.inl rfl) ca (rc 5 (by omega)),
      fun m hm => by rw [rec_eval_not, ra m hm]; exact rc m hm⟩
  | list _ mx hx _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨k', run⟩ := list_descr_run _ _ el.static emptyList_tail (ElemTerm.static emptyList_elem) Bool.true
    refine ⟨_, Or.inr ⟨_, rfl, nest_list_bitmap (nfield_list (k := k') el (Or.inl emptyList_elem))⟩,
      Or.inr ⟨_, rfl, descrC_two (by decide) (by decide) (fieldC_llit el (Or.inl emptyList_elem))
        (Or.inl ⟨rfl, 4, rfl, by decide, by decide⟩)⟩, fun m hm => ?_⟩
    rw [rec_eval_list, rr]
    simpa [Elixir.Module.Types.Descr.«list/1», boolAtom] using run m
  | nel _ mx hx _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨k', run⟩ := list_descr_run _ _ el.static emptyList_tail (ElemTerm.static emptyList_elem) Bool.false
    refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := k') el (Or.inl emptyList_elem))⟩,
      Or.inr ⟨_, rfl, descrC_one (by decide) (fieldC_llit el (Or.inl emptyList_elem))⟩, fun m hm => ?_⟩
    rw [rec_eval_nel, rr]
    simpa [Elixir.Module.Types.Descr.«non_empty_list/1», Elixir.Module.Types.Descr.«non_empty_list/2», boolAtom]
      using run m
  | nelt _ mx my hx hy _ _ =>
    intro _
    obtain ⟨rr, el⟩ := rn_run (k := k) hx mx
    obtain ⟨rt, et⟩ := rn_run (k := k) hy my
    rcases el_tail et with top | tail
    · refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := 46675407) (el_term k S) (el_term k S))⟩,
        Or.inr ⟨_, rfl, descrC_one (by decide) (fieldC_llit (el_term k S) (el_term k S))⟩, fun m hm => ?_⟩
      rw [rec_eval_nelt, rr, rt]
      simp only [Lynx.Except.ok_bind, top, Elixir.Module.Types.Descr.«non_empty_list/2»]
      exact list_descr_term m _ el.static
    · obtain ⟨k', run⟩ := list_descr_run _ _ el.static tail et.static Bool.false
      refine ⟨_, Or.inr ⟨_, rfl, nest_one (by simp) (nfield_list (k := k') el et)⟩,
        Or.inr ⟨_, rfl, descrC_one (by decide) (fieldC_llit el et)⟩, fun m hm => ?_⟩
      rw [rec_eval_nelt, rr, rt]
      simpa [Elixir.Module.Types.Descr.«non_empty_list/2», boolAtom] using run m
  | tuple _ ml hl _ =>
    intro _
    have mp := rn_map (k := k) (S := S) "-rec_eval/3-fun-0-" (fun x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure]; rfl) (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure, Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-0-/1».pure]) ml hl
    obtain ⟨k', run, key⟩ := rtuple_run "closed" (Or.inr rfl) _ fun e me => ((mp 0).2 e me).static
    refine ⟨_, nest_tuple_map (k' := k') (Or.inr rfl) (mp 0).2,
      Or.inr ⟨_, rfl, descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, tfield_lit (Or.inr rfl) (mp 0).2 key⟩)))))⟩, fun m hm => ?_⟩
    rw [rec_eval_tuple, (mp m).1]
    simpa [Elixir.Module.Types.Descr.«tuple/1»] using run
  | otuple _ ml hl _ =>
    intro _
    have mp := rn_map (k := k) (S := S) "-rec_eval/3-fun-1-" (fun x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure]; rfl) (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure, Erlang.program.«Elixir.Module.Types.Descr:-rec_eval/3-fun-1-/1».pure]) ml hl
    obtain ⟨k', run, key⟩ := rtuple_run "open" (Or.inl rfl) _ fun e me => ((mp 0).2 e me).static
    refine ⟨_, nest_tuple_map (k' := k') (Or.inl rfl) (mp 0).2,
      Or.inr ⟨_, rfl, descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, tfield_lit (Or.inl rfl) (mp 0).2 key⟩)))))⟩, fun m hm => ?_⟩
    rw [rec_eval_otuple, (mp m).1]
    simpa [Elixir.Module.Types.Descr.«open_tuple/1», Elixir.Module.Types.Descr.«open_tuple/2»] using run
  | fn _ f _ _ _ _ _ _ => exact f.elim

/-- Nodes of arguments of contractive equations without function constructors expand to `ExpC` types. -/
theorem rexpand_node_expC {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {a : Term}
    {arg : Bool} (ha : Syn (VarOf S) A False arg a) :
    ∃ r, ExpC (REl k S A) r ∧ ∀ m, 3 ≤ m →
      Elixir.Module.Types.Descr.«expand_node/1» (D m) (.tuple #[.integer k, a, .map S]) = .ok r := by
  have unf : ∀ m, Elixir.Module.Types.Descr.«expand_node/1» (D m) (.tuple #[.integer k, a, .map S]) =
      Elixir.Module.Types.Descr.«rec_eval/3» (D m) a (.integer k) (.map S) := by
    intro m
    unfold Elixir.Module.Types.Descr.«expand_node/1»
    simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1», Lynx.Except.andAlso]
  obtain ⟨eqs, -, rank, R, hc, hR⟩ := env
  obtain ⟨r, -, cr, run⟩ := rec_eval_expC k S eqs rank hc R ha fun m h => hR m (ung_var h ha)
  exact ⟨r, cr, fun m hm => by rw [unf]; exact run m hm⟩


/-! From `ExpC` types over the arguments to semantic types of the group. -/


theorem nfield_list_bdd {E : Term → Prop} {w : Term} (h : NField E "list" w) : Bdd (LLit E) w := by
  rcases h with ⟨-, -, n, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, b⟩
  · exact absurd rfl n
  all_goals first | exact b | simp at e

theorem nfield_tuple_of {E : Term → Prop} {w : Term} (h : NField E "tuple" w) : OField (TupleOk E) w := by
  rcases h with ⟨n, -⟩ | ⟨e, -⟩ | ⟨-, f⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact absurd rfl n
  all_goals first | exact f | simp at e

/-- `ExpC` maps whose literal elements are also nested over `E'` are semantic maps over `E'`. -/
theorem descrC_of_expC {E E' : Term → Prop} {R : List (Term × Term)} (sR : DescrC FunTop (TField E) (LF E) MFTop R)
    (nR : NestFields E' R) : DescrC FunTop (TField E') (LF E') (MField E') R := by
  refine ⟨sR.keys, fun name w hw => ?_⟩
  rcases sR.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, -⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nfield_list_bdd (nR.fields _ _ hw)⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
    rcases t with top | bt
    · exact Or.inl top
    rcases nfield_tuple_of (nR.fields _ _ hw) with top | bt'
    · exact Or.inl top
    · exact Or.inr ((Bdd.and bt' bt).mono fun _ ⟨o, l⟩ => ⟨o, l.2⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
      OField.mono (fun _ ⟨v, nt, key⟩ => ⟨MapLitV.mono (fun _ f => f.elim) v, nt, key⟩) m⟩))))


/-! The nodes of a group satisfy what its semantics needs. -/

/-- The arguments of a group that compare equal are equal: true of canonical arguments without floats. -/
def ArgsDistinct (A : List Term) (n : Term) : Prop :=
  ∀ a ∈ groupArgs A n, ∀ a' ∈ groupArgs A n, Term.compare (Term.fuel a a') a a' = .eq → a = a'

open Classical in
/-- What a node expands to at every call depth from 3. -/
noncomputable def nodeExp (nd : Term) : Term :=
  if h : ∃ r, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) nd = .ok r then Classical.choose h
  else .nil

theorem nodeExp_spec {nd r : Term} (h : ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) nd = .ok r) :
    nodeExp nd = r := by
  have ex : ∃ r, ∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«expand_node/1» (D m) nd = .ok r := ⟨r, h⟩
  simp only [nodeExp, ex, ↓reduceDIte]
  have e := (Classical.choose_spec ex 3 (Nat.le_refl _)).symm.trans (h 3 (Nat.le_refl _))
  cases e; rfl

/-- Contractive equations without function constructors, whose arguments compare equal only when equal, give a
group whose nodes satisfy what its semantics needs. -/
theorem nodesOk_of {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) {L : List Term} {N : Nat} (g : GroupOk (groupNodes k S A n) L N 3) :
    NodesOk FunTop (groupNodes k S A n) L N nodeExp := by
  have syn : ∀ a ∈ groupArgs A n, Syn (VarOf S) A False Bool.true a := by
    intro a ma
    rcases List.mem_cons.mp ma with rfl | ma
    · exact .var _ hn
    · exact env.2.1 a (List.mem_filter.mp ma).1
  refine ⟨funTop_class, fun nd mnd => ?_, fun nd mnd nd' mnd' c => ?_, fun nd mnd => ?_,
    fun nd mnd m hm => ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp mnd
    exact ⟨k, a, S, rfl⟩
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mnd
    obtain ⟨a', ma', rfl⟩ := List.mem_map.mp mnd'
    obtain ⟨b₀, b₁, b₂, e, -, c₁, -⟩ := tuple3_cmp c
    obtain ⟨-, rfl, -⟩ := tuple3_inj e
    rw [dis a ma a' ma' c₁]
  · obtain ⟨-, -, -, r, run, hr, nr⟩ := g.nodes nd mnd
    rw [nodeExp_spec run]
    obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mnd
    obtain ⟨r', cr, run'⟩ := rexpand_node_expC (k := k) env (syn a ma)
    have e := (run 3 (Nat.le_refl _)).symm.trans (run' 3 (Nat.le_refl _))
    cases e
    refine ⟨⟨hr, ?_⟩, fun mr => ?_⟩
    · rcases cr with rfl | ⟨R, rfl, sR⟩
      · exact Or.inl rfl
      · rcases nr with h | ⟨R', h, nR⟩
        · cases h
        · cases h
          exact Or.inr (Or.inr ⟨R, rfl, descrC_of_expC sR nR⟩)
    · obtain ⟨b, -, e⟩ := List.mem_map.mp mr
      rcases cr with h | ⟨R, h, -⟩ <;> rw [h] at e <;> cases e
  · obtain ⟨-, -, -, r, run, -, -⟩ := g.nodes nd mnd
    rw [nodeExp_spec run]
    exact run m hm


theorem group_nodesOk {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) :
    ∃ L N, GroupOk (groupNodes k S A n) L N 3 ∧ NodesOk FunTop (groupNodes k S A n) L N nodeExp :=
  let ⟨L, N, g⟩ := group_ok (k := k) env hn
  ⟨L, N, g, nodesOk_of env hn dis g⟩

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: from some
call depth, at the empty seen set, emptiness, subtyping and disjointness checks on the types over the group (the root
node among them) decide what values they hold. -/
theorem equations_exact {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) :
    ∃ L N K, ELd FunTop (groupNodes k S A n) L N (.tuple #[.integer k, .tuple #[.atom "var", n], .map S]) ∧
      ElemSemS (ELd FunTop (groupNodes k S A n) L N) K GW
        (gdw (ELd FunTop (groupNodes k S A n) L N) (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (ELd FunTop (groupNodes k S A n) L N) K GW
        (gdw (ELd FunTop (groupNodes k S A n) L N) (groupNodes k S A n) nodeExp) (· = []) := by
  obtain ⟨L, N, g, no⟩ := group_nodesOk (k := k) env hn dis
  obtain ⟨K', gc⟩ := gclass0 g no
  exact ⟨L, N, K' + 15, gc.node _ root_mem, group_exact_nil gc (group_univ g no)⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The checks on types nested over a group are exact at every depth: the nested types under the deep invariant of
literals that cover both the group and the given types make semantic classes with finitely many seen keys. -/

/-- Contractive equations give a group that terminates its checks, under a deep invariant that also covers the given
terms. -/
theorem group_ok_ext {k : Int} {S : List (Term × Term)} {A : List Term} {F : Prop} (env : EnvOk F S A) {n : Term}
    (hn : VarOf S n) (extra : List Term) :
    ∃ L N, GroupOk (groupNodes k S A n) L N 3 ∧ ∀ t ∈ extra, HashD N (· ∈ L) t := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  obtain ⟨T', tail, -⟩ := tail_term
  obtain ⟨h₀, leaf⟩ := leaf_new_term
  let Ts : List Term := groupNodes k S A n ++ (groupArgs A n).map (expOf k S A) ++
    [.map T, .map T', .tuple #[.integer h₀, .atom "open", Term.list [.atom "term"]]] ++ extra
  obtain ⟨L, N₀, hTs, hL⟩ := closed_list id Ts fun t _ => exists_closed t
  let N := max N₀ (2 ^ 32)
  have up : ∀ {t}, HashD N₀ (· ∈ L) t → HashD N (· ∈ L) t := fun h => closed_mono (fun _ m => m) (Nat.le_max_left _ _) h
  have inTs : ∀ t ∈ Ts, HashD N (· ∈ L) t := fun t m => up (hTs t m)
  refine ⟨L, N, ⟨Nat.le_max_right _ _, Nat.le_refl _, fun t m => up (hL t m), fun v hv => ?_, fun T₁ h₁ => ?_,
    fun T₁ h₁ => ?_, fun nd mnd => ?_⟩, fun t mt => inTs t (by simp [Ts, mt])⟩
  · rw [leaf] at hv; cases hv
    exact (hashD_tuple3.mp (inTs _ (by simp [Ts]))).2.2.2 h₀ rfl
  · rw [term] at h₁; cases h₁; exact inTs _ (by simp [Ts])
  · have := (h₁ (D 0)).symm.trans (tail (D 0)); cases this; exact inTs _ (by simp [Ts])
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mnd
    have spec := expOf_spec (k := k) env hn ma
    have mT : ∀ t, t ∈ groupNodes k S A n ++ (groupArgs A n).map (expOf k S A) → t ∈ Ts := fun t m => by
      simp only [Ts, List.mem_append]; exact Or.inl (Or.inl (by simpa using m))
    have hr := inTs (expOf k S A a) (mT _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ma, rfl⟩)))
    refine ⟨⟨_, _, _, rfl⟩, Or.inr (Or.inr ⟨k, a, S, rfl⟩), inTs _ (mT _ (List.mem_append_left _ mnd)),
      expOf k S A a, spec.2, hr, ?_⟩
    rcases spec.1 with e | ⟨R, e, nR⟩
    · exact Or.inl e
    · refine Or.inr ⟨R, e, ?_⟩
      rw [e] at hr
      refine NestFields.mono (fun x ⟨hx, hd⟩ => ⟨hd, ?_⟩) (nest_hashD nR hr)
      rcases hx with hx | ⟨b, mb, -, nb, rfl⟩
      · exact Or.inl hx
      · exact Or.inr (List.mem_map.mpr ⟨b, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mb, by simpa using nb⟩), rfl⟩)


/-! The plain operations keep the deep invariant of operands whose unfoldings keep it. -/

/-- Operands under the deep invariant whose unfoldings (other than the top type's) are maps under it. -/
def HU (N : Nat) (L : List Term) (a : Term) : Prop :=
  HashD N (· ∈ L) a ∧ (a ≠ .atom "term" → ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ HashD N (· ∈ L) (.map A) ∧
    mapLookup A (.atom "dynamic") = Option.none ∧
    (a ≠ .map [] → Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq))

theorem hashD_none {N : Nat} {L : List Term} : HashD N (· ∈ L) (.map []) := hashD_map.mpr fun e me => by simp at me

section
variable {N : Nat} {L : List Term} (hN : 2 ^ 32 ≤ N)
  (hLeaf : ∀ v, Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.atom "term"]) = .ok v → v ∈ L)
  (hT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → HashD N (· ∈ L) (.map T))
include hN hLeaf hT

omit hT in
theorem hu_inter {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ha : HU N L a) (hb : HU N L b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) : HashD N (· ∈ L) c := by
  by_cases ta : a = .atom "term"
  · subst ta
    have e := (runc K (Nat.le_refl _)).symm.trans (by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl)
    cases e; exact hb.1
  by_cases tb : b = .atom "term"
  · subst tb
    have e := (runc K (Nat.le_refl _)).symm.trans (inter_term_right _ _)
    cases e; exact ha.1
  obtain ⟨A, uA, hA, -, -⟩ := ha.2 ta
  obtain ⟨B, uB, hB, -, -⟩ := hb.2 tb
  have run := runc K (Nat.le_refl _)
  rw [unf_inter _ (uA K hK) (uB K hK) ta tb] at run
  exact retD_iff.mp (bare_maps_hashD hN (fun v h => hLeaf v h) K hA hB).2.1 _ run

omit hT in
theorem hu_union {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ha : HU N L a) (hb : HU N L b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) : HashD N (· ∈ L) c := by
  have same : ∀ {c'}, Elixir.Module.Types.Descr.«bare_union/2» (D K) a b = .ok c' → c = c' := fun h => by
    have e := (runc K (Nat.le_refl _)).symm.trans h; cases e; rfl
  by_cases ta : a = .atom "term"
  · subst ta; obtain rfl := same (union_term_l _ _); exact .atom _
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (union_any_term _ _); exact .atom _
  by_cases ea : a = .map []
  · subst ea; obtain rfl := same (union_none_l _ tb); exact hb.1
  obtain ⟨A, uA, hA, sA, na⟩ := ha.2 ta
  by_cases eb : b = .map []
  · subst eb; obtain rfl := same (union_none_r _ ta (na ea)); exact ha.1
  obtain ⟨B, uB, hB, sB, nb⟩ := hb.2 tb
  by_cases ne : A ≠ [] ∧ B ≠ []
  · have run := runc K (Nat.le_refl _)
    rw [unf_union _ (uA K hK) (uB K hK) ta tb ea eb ne.1 ne.2] at run
    exact retD_iff.mp (bare_maps_hashD hN (fun v h => hLeaf v h) K hA hB).1 _ run
  · have run := runc K (Nat.le_refl _)
    rw [unf_union_merge _ (uA K hK) (uB K hK) ta tb ea eb (na ea) (nb eb) sA sB] at run
    exact retD_iff.mp (RetD.mergeWith (cb_union hN (fun v h => hLeaf v h) K) hA hB) _ run

theorem hu_diff {K : Nat} (hK : 3 ≤ K) {a b c : Term} (ha : HU N L a) (hb : HU N L b)
    (runc : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) : HashD N (· ∈ L) c := by
  have same : ∀ {c'}, Elixir.Module.Types.Descr.«bare_difference/2» (D K) a b = .ok c' → c = c' := fun h => by
    have e := (runc K (Nat.le_refl _)).symm.trans h; cases e; rfl
  by_cases tb : b = .atom "term"
  · subst tb; obtain rfl := same (diff_term_right _ _); exact hashD_none
  by_cases eb : b = .map []
  · subst eb; obtain rfl := same (diff_none_r _ _); exact ha.1
  obtain ⟨B, uB, hB, sB, -⟩ := hb.2 tb
  by_cases nB : B = []
  · subst nB
    by_cases ta : a = .atom "term"
    · subst ta; obtain rfl := same (diff_term_empty _ (uB K hK) tb eb); exact .atom _
    obtain ⟨A, uA, hA, sA, -⟩ := ha.2 ta
    obtain rfl := same (diff_empty_unf _ (uA K hK) (uB K hK) ta tb eb sA); exact hA
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    have run := runc K (Nat.le_refl _)
    rw [unf_diff_term _ (uB K hK) tb nB, diff_term_dyn _ term nB sB] at run
    exact retD_iff.mp (bare_maps_hashD hN (fun v h => hLeaf v h) K (hT T term) hB).2.2 _ run
  obtain ⟨A, uA, hA, sA, -⟩ := ha.2 ta
  have run := runc K (Nat.le_refl _)
  rw [unf_diff _ (uA K hK) (uB K hK) ta tb eb nB] at run
  exact retD_iff.mp (bare_diff_maps_hashD hN (fun v h => hLeaf v h) K sA sB hA hB) _ run

end


/-! The deep invariant reaches the literal elements of maps over the fields of element types. -/

section
variable {N : Nat} {Lf : Term → Prop} {E : Term → Prop}

theorem mlit_hashD {t : Term} (h : MLit E t) (ht : HashD N Lf t) : MLit (fun e => E e ∧ HashD N Lf e) t := by
  obtain ⟨⟨k, tag, l, rfl, tv, fv⟩, nt, key⟩ := h
  obtain ⟨-, htag, hf, -⟩ := hashD_tuple3.mp ht
  have hf' := hashD_fields_mem hf
  refine ⟨⟨k, tag, l, rfl, ?_, ⟨fun e me => ⟨(fv.1 e me).1, ?_⟩, fv.2⟩⟩, nt, key⟩
  · rcases tv with e | e | ⟨dl, rfl, hd⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨dl, rfl, ⟨fun e me => ⟨(hd.1 e me).1, (hd.1 e me).2, hashD_fields_mem htag e me⟩, hd.2⟩⟩)
  · obtain ⟨t', o, et, he⟩ := (fv.1 e me).2
    have := hf' e me
    rw [et] at this
    exact ⟨t', o, et, he, (hashD_tuple2.mp this).1⟩

theorem descrC_hashD {Fn : Term → Prop} {M : List (Term × Term)} (sM : DescrC Fn (TField E) (LF E) (MField E) M)
    (hM : HashD N Lf (.map M)) :
    DescrC Fn (TField (fun e => E e ∧ HashD N Lf e)) (LF (fun e => E e ∧ HashD N Lf e))
      (MField (fun e => E e ∧ HashD N Lf e)) M := by
  refine ⟨sM.keys, fun name w hw => ?_⟩
  have hw' := hashD_mapLookup (hashD_map.mp hM) hw
  rcases sM.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (bdd_hashD l hw').mono fun t ⟨⟨k, a, b, et, ha, hb⟩, ht⟩ => ?_⟩)))
    subst et
    obtain ⟨-, h1, h2, -⟩ := hashD_tuple3.mp ht
    exact ⟨k, a, b, rfl, ⟨ha, h1⟩, ⟨hb, h2⟩⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
    rcases t with top | wb
    · exact Or.inl top
    · exact Or.inr ((bdd_hashD wb hw').mono fun t ⟨⟨to, key⟩, ht⟩ => ⟨tupleOk_hashD to ht, key⟩)
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))))
    rcases m with top | wb
    · exact Or.inl top
    · exact Or.inr ((bdd_hashD wb hw').mono fun t ⟨ml, ht⟩ => mlit_hashD ml ht)

end

theorem tail_unf_run {m : Nat} {e : Term} {A : List (Term × Term)} (u : Unf (D m) e A) (te : e ≠ .atom "term") :
    Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok (.map (noList A)) := by
  rcases u with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact absurd rfl te
  · exact tail_map _ _
  · rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
    rcases rr with ⟨rfl, ta⟩ | rfl <;>
      simp [*, unfold_map, unfold_term, Erlang.maps.«remove/2», noList]

theorem td_le {Fn : Term → Prop} {Nd L : List Term} {N n : Nat} {x : Term} :
    ∀ k, TD Fn Nd L N n x → TD Fn Nd L N (n + k) x
  | 0, h => h
  | k + 1, h => Or.inl (td_le k h)


/-! The types nested over a group by depth, under the deep invariant. -/

def TDH (Nd L : List Term) (N n : Nat) (x : Term) : Prop := TD FunTop Nd L N n x ∧ HashD N (· ∈ L) x

/-! Checks with no seen set are exact on every semantic class of a group whose nodes and top type are under the deep
invariant of some literals covering any given terms: the types of the class under that invariant make a semantic
class with finitely many seen keys, exact by completeness, and hold the same values as in the whole class. -/

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} {Ty : Term → Prop} {K' : Nat}
  (g : GroupOk Nd L N K) (gc : GClass FunTop Nd Ty exp K')
include g gc

theorem exp_hashG {nd : Term} (mn : nd ∈ Nd) : HashD N (· ∈ L) (exp nd) := by
  obtain ⟨-, -, -, r, run, hr, -⟩ := g.nodes nd mn
  have := (run 3 (Nat.le_refl _)).symm.trans (gc.run nd mn 3 (Nat.le_refl _)); cases this; exact hr

theorem tyh_hu {x : Term} (h : Ty x ∧ HashD N (· ∈ L) x) : HU N L x := by
  refine ⟨h.2, fun nt => ?_⟩
  obtain ⟨A, uA, sA, -⟩ := eld_unf gc h.1 nt
  refine ⟨A, uA, ?_, sA.static, fun ne => eld_ne_none gc h.1 nt ne⟩
  rcases uA 3 (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x', y, z, e⟩, r, ra, rr⟩
  · exact absurd e nt
  · subst e; exact h.2
  · have mn : x ∈ Nd := by
      rcases gc.cases h.1 with h' | h' | ⟨M, h', -⟩
      · rw [e] at h'; cases h'
      · exact h'
      · rw [e] at h'; cases h'
    have er := ra.symm.trans (gc.run x mn 3 (Nat.le_refl _)); cases er
    rcases rr with ⟨-, ta⟩ | rr
    · exact g.term A ta
    · rw [← rr]; exact exp_hashG g gc mn

/-- The types of a semantic class under the deep invariant of the literals of a group make a semantic class. -/
theorem gclassHG : GClass FunTop Nd (fun x => Ty x ∧ HashD N (· ∈ L) x) exp K' := by
  have hK := gc.hK
  have inter : ∀ {a b}, (Ty a ∧ HashD N (· ∈ L) a) → (Ty b ∧ HashD N (· ∈ L) b) →
      ∃ c, (Ty c ∧ HashD N (· ∈ L) c) ∧ ∀ m, K' ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := fun ha hb =>
    let ⟨c, hc, run⟩ := gc.inter ha.1 hb.1
    ⟨c, ⟨hc, hu_inter g.hN g.leaf hK (tyh_hu g gc ha) (tyh_hu g gc hb) run⟩, run⟩
  exact {
    fn := funTop_class
    shape := gc.shape
    distinct := gc.distinct
    expd := fun nd mn => ⟨⟨(gc.expd nd mn).1, exp_hashG g gc mn⟩, (gc.expd nd mn).2⟩
    run := gc.run
    cases := fun {x} h => by
      rcases gc.cases h.1 with h' | h' | ⟨M, rfl, sM⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨M, rfl, descrC_hashD sM h.2⟩)
    node := fun nd mn => ⟨gc.node nd mn, (g.nodes nd mn).2.2.1⟩
    hK := hK
    inter := inter
    union := fun ha hb =>
      let ⟨c, hc, run⟩ := gc.union ha.1 hb.1
      ⟨c, ⟨hc, hu_union g.hN g.leaf hK (tyh_hu g gc ha) (tyh_hu g gc hb) run⟩, run⟩
    diff := fun ha hb =>
      let ⟨c, hc, run⟩ := gc.diff ha.1 hb.1
      ⟨c, ⟨hc, hu_diff g.hN g.leaf g.term hK (tyh_hu g gc ha) (tyh_hu g gc hb) run⟩, run⟩
    ops := ElemOk.restrict gc.ops (fun h => h.1) ⟨gc.ops.term, .atom _⟩ ⟨gc.ops.none, hashD_none⟩ inter
    jops := ElemDisj.restrict gc.jops (fun h => h.1)
    tail := fun {e} he => by
      obtain ⟨e', run, he'⟩ := gc.tail he.1
      refine ⟨e', run, he', ?_⟩
      by_cases te : e = .atom "term"
      · subst te
        obtain ⟨T, rT, -⟩ := tail_term
        have := (run K' (Nat.le_refl _)).symm.trans (rT _); cases this
        exact g.tail T rT
      · obtain ⟨A, uA, hA, -, -⟩ := (tyh_hu g gc he).2 te
        have := (run K' (Nat.le_refl _)).symm.trans (tail_unf_run (uA K' hK) te); cases this
        exact hashD_map.mpr ((hashD_map.mp hA).sub fun _ me => (List.mem_filter.mp me).1) }

/-- The seen keys of the checks on the types of a semantic class under the deep invariant of the literals of a group
are finitely many. -/
theorem univHG (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)) :
    GUniv Nd (fun x => Ty x ∧ HashD N (· ∈ L) x) (univ Nd L N) (HashD N (· ∈ L)) where
  node := fun _ mn => univ_node mn
  kind := fun fx lz hx => lazy_univ fx lz hx
  disj := fun fx fy lz hx hy => lazy_disj_univ fx fy lz hx hy
  inter := fun {_ _ _ _ M} _ _ hx hy _ run _ =>
    (kind3_hashD g.hN (fun v h => g.leaf v h) M).2.1 _ _ _ _ run (.atom _) hx hy
  diff := fun {_ _ _ _ M} _ _ hx hy _ run _ =>
    (kind3_hashD g.hN (fun v h => g.leaf v h) M).2.2 _ _ _ _ run (.atom _) hx hy
  unf := fun {a A} ha uA {name x} hx => by
    by_cases ta : a = .atom "term"
    · subst ta
      rcases uA 3 (Nat.le_refl _) with ⟨-, t⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
      · exact hashD_mapLookup (hashD_map.mp (g.term A t)) hx
      · cases h
      · cases h
    obtain ⟨A', uA', hA', -⟩ := (tyh_hu g gc ha).2 ta
    obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA' 3 (Nat.le_refl _))
    exact hashD_mapLookup (hashD_map.mp hA') hx
  top := fun {T} t => ⟨tyT T t, g.term T t⟩

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

theorem exp_hashD {nd : Term} (mn : nd ∈ Nd) : HashD N (· ∈ L) (exp nd) := by
  obtain ⟨-, -, -, r, run, hr, -⟩ := g.nodes nd mn
  have := (run 3 (Nat.le_refl _)).symm.trans (no.run nd mn 3 (Nat.le_refl _)); cases this; exact hr

omit no in
/-- The types nested over a group to some depth, under the deep invariant, make a semantic class. -/
theorem gclassH {n K' : Nat} (gc : GClass FunTop Nd (TD FunTop Nd L N n) exp K') :
    GClass FunTop Nd (TDH Nd L N n) exp K' :=
  gclassHG g gc

/-- The seen keys of the checks on the types nested over a group, under the deep invariant, are finitely many. -/
theorem univH {n K' : Nat} (gc : GClass FunTop Nd (TD FunTop Nd L N n) exp K') :
    GUniv Nd (TDH Nd L N n) (univ Nd L N) (HashD N (· ∈ L)) :=
  univHG g gc fun T t => by
    obtain ⟨T', t', sT⟩ := unfC_term (Fn := FunTop) e0_term (e0_shape no) rfl
    rw [t] at t'; cases t'
    have h0 : TD FunTop Nd L N 0 (.map T) := ⟨g.term T t, Or.inr (Or.inr ⟨T, rfl, sT⟩)⟩
    simpa using td_le n h0

end

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them such that, at every nesting depth, from some call
depth, at the empty seen set, emptiness, subtyping and disjointness checks on the types nested over the group under
the invariant decide what values they hold. -/
theorem depth_exact {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d, ∃ K,
      ElemSemS (TDH (groupNodes k S A n) L N d) K GW
        (gdw (TDH (groupNodes k S A n) L N d) (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (TDH (groupNodes k S A n) L N d) K GW
        (gdw (TDH (groupNodes k S A n) L N d) (groupNodes k S A n) nodeExp) (· = []) := by
  obtain ⟨L, N, g, hx⟩ := group_ok_ext (k := k) env hn extra
  have no := nodesOk_of env hn dis g
  refine ⟨L, N, hx, fun d => ?_⟩
  obtain ⟨K', gc, -⟩ := gclass_depth g no d
  exact ⟨_, group_exact_nil (gclassH g gc) (univH g no gc)⟩

end Elixir.STTDescrProofsTest.Nest
