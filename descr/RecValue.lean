module

public import Erlang.program
public import MapKind
public import RecGroup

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
