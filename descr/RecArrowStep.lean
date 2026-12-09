module

public import Erlang.program
public import RecArrowDeep

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Exactness of the types with arrows of every depth, by induction on the depth. The walks of a type of depth `n`
put keys of the structural fields and BDDs of arrows of depth below `n` only, and look them up only while checking
types of the same depths; so their checks are exact under seen sets whose pure keys hold no values, and whose other
keys of the fields and arrows of depths below `n` are not there, unless pure. A field of a type of depth `n + 1` is
pure (and decided as a pure type), or of a least depth `j ≤ n`: its key is fresh, and putting it keeps the invariant
of depth `j` (exact equality keeps the depth and purity of fields), where the types of depth `j` are exact. -/

/-- Kind and disjointness keys of the fields over the types with arrows of depth `j`. -/
def KeyK (Nd L : List Term) (N j : Nat) (k : Term) : Prop :=
  (∃ (name : String) (x : Term), k = .cons (.atom name) x ∧ FieldT Nd L N j name x) ∨
    ∃ (name : String) (x y : Term), k = disjKey name x y ∧ FieldT Nd L N j name x ∧ FieldT Nd L N j name y

/-- Arity keys of the BDDs of arrows between types with arrows of depth `j`. -/
def KeyA (Nd L : List Term) (N j : Nat) (k : Term) : Prop :=
  ∃ (i : Nat) (b : Term), k = .cons (.integer i) b ∧ Bdd (FunArityN (TDA Nd L N j) (.integer i)) b

/-- Seen sets whose entries are exactly equal to kind and disjointness keys of depth `j` only when they are pure. -/
def FreshK (Nd L : List Term) (N D j : Nat) (S : List (Term × Term)) : Prop :=
  ∀ e ∈ S, ∀ k, KeyK Nd L N j k → ExEq k e.1 → GrpKey FunTop Nd (TDH Nd L N D) k

/-- Seen sets without entries exactly equal to arity keys of depth `j`. -/
def FreshA (Nd L : List Term) (N j : Nat) (S : List (Term × Term)) : Prop :=
  ∀ e ∈ S, ∀ k, KeyA Nd L N j k → ¬ExEq k e.1

/-- The invariant of the checks of the types with arrows of depth `n`. -/
def InvA (Nd L : List Term) (N D : Nat) (exp : Term → Term) (n : Nat) (S : List (Term × Term)) : Prop :=
  AllEmpty Nd (TDH Nd L N D) exp S ∧ ∀ j, j < n → FreshK Nd L N D j S ∧ FreshA Nd L N j S

/-- Exact checks of the types with arrows of depth `n` under a seen set. -/
def ExactA (Nd L : List Term) (N d' : Nat) (exp : Term → Term) (n K' : Nat) (S : List (Term × Term)) : Prop :=
  ElemSemS (TDA Nd L N n) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
    ElemDisjSem (TDA Nd L N n) K' GW (gdw (TDA Nd L N d') Nd exp) (· = S) ∧
    ∀ {a b : Term} {m : Nat} {s : Bool}, TDA Nd L N n a → TDA Nd L N n b → K' ≤ m →
      Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s) →
      (s = Bool.true ↔ ∀ w, gdw (TDA Nd L N d') Nd exp a w → gdw (TDA Nd L N d') Nd exp b w)

/-- The types with arrows of depth `n` are exact under the seen sets of their invariant. -/
def ClaimA (Nd L : List Term) (N d' : Nat) (exp : Term → Term) (n : Nat) : Prop :=
  ∃ K', ∀ S, InvA Nd L N d' exp n S → ExactA Nd L N d' exp n K' S

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} {d' : Nat}

theorem ExactA.mono {n K' K'' : Nat} {S : List (Term × Term)} (h : ExactA Nd L N d' exp n K' S) (le : K' ≤ K'') :
    ExactA Nd L N d' exp n K'' S :=
  ⟨h.1.mono le, h.2.1.mono le, fun ha hb hm run => h.2.2 ha hb (by omega) run⟩

theorem invA_mono {n j : Nat} {S : List (Term × Term)} (h : InvA Nd L N d' exp n S) (le : j ≤ n) :
    InvA Nd L N d' exp j S :=
  ⟨h.1, fun i hi => h.2 i (by omega)⟩

theorem invA_nil (n : Nat) : InvA Nd L N d' exp n [] :=
  ⟨allEmpty_nil, fun _ _ => ⟨fun e me => by simp at me, fun e me => by simp at me⟩⟩

theorem claims_uniform : ∀ (m : Nat), (∀ j, j ≤ m → ClaimA Nd L N d' exp j) →
    ∃ K', ∀ j, j ≤ m → ∀ S, InvA Nd L N d' exp j S → ExactA Nd L N d' exp j K' S
  | 0, h => let ⟨K', hK⟩ := h 0 (Nat.le_refl _); ⟨K', fun j hj S hS => by
      obtain rfl : j = 0 := by omega
      exact hK S hS⟩
  | m + 1, h =>
    let ⟨K₁, h₁⟩ := claims_uniform m fun j hj => h j (by omega)
    let ⟨K₂, h₂⟩ := h (m + 1) (Nat.le_refl _)
    ⟨K₁ + K₂, fun j hj S hS => by
      by_cases e : j = m + 1
      · subst e; exact (h₂ S hS).mono (by omega)
      · exact (h₁ j (by omega) S hS).mono (by omega)⟩

end

theorem GClass.monoK {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K K' : Nat}
    (gc : GClass Fn Nd Ty exp K) (le : K ≤ K') : GClass Fn Nd Ty exp K' :=
  { gc with
    hK := by have := gc.hK; omega
    inter := fun ha hb => let ⟨c, hc, run⟩ := gc.inter ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
    union := fun ha hb => let ⟨c, hc, run⟩ := gc.union ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
    diff := fun ha hb => let ⟨c, hc, run⟩ := gc.diff ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
    ops := gc.ops.mono le
    jops := gc.jops.mono le
    tail := fun he => let ⟨e', run, he'⟩ := gc.tail he; ⟨e', fun m hm => run m (by omega), he'⟩ }

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

theorem gclassA_uniform (m : Nat) : ∃ K', ∀ j, j ≤ m → GClass (FunA (TDA Nd L N j)) Nd (TDA Nd L N j) exp K' := by
  induction m with
  | zero =>
    obtain ⟨K', gc, -⟩ := gclassA g no 0
    refine ⟨K', fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact gc
  | succ m ih =>
    obtain ⟨K₁, h₁⟩ := ih
    obtain ⟨K₂, gc, -⟩ := gclassA g no (m + 1)
    refine ⟨K₁ + K₂, fun j hj => ?_⟩
    by_cases e : j = m + 1
    · subst e; exact gc.monoK (by omega)
    · exact (h₁ j (by omega)).monoK (by omega)

end

/-! Exactly equal fields and arrows keep their least depth, and their purity. -/

section
variable {Nd L : List Term} {N : Nat} (shape : ∀ n ∈ Nd, IsNode n)
include shape

/-- Pure fields of depth `j`. -/
abbrev FieldP (Nd L : List Term) (N j : Nat) (name : String) (x : Term) : Prop :=
  FieldC FunTop (TField (TDH Nd L N j)) (LF (TDH Nd L N j)) (MField (TDH Nd L N j)) name x

theorem fieldP_of {m D : Nat} {name : String} {x x' : Term} (fx : FieldT Nd L N m name x)
    (fx' : FieldP Nd L N D name x') (e : ExEq x x') : FieldP Nd L N m name x :=
  fieldC_exEq (fun a a' ha ha' ea => tdh_le (Nat.min_le_left _ _) (tda_tdh_exEq shape m ha ha'.1 ea)) fx fx' e
    fun _ hf' => funTop_exEq hf' e

theorem fieldT_low {m j : Nat} {name : String} {x y : Term} (fx : FieldT Nd L N m name x)
    (fy : FieldT Nd L N j name y) (e : ExEq x y) : FieldT Nd L N (min m j) name x :=
  fieldC_exEq (fun a a' ha ha' ea => tda_exEq shape m ha ha' ea) fx fy e
    fun hf hf' => funA_exEq (fun a a' ha ha' ea => tda_exEq shape m ha ha' ea) hf hf' e

theorem bddA_low {m j : Nat} {q b b' : Term} (hb : Bdd (FunArityN (TDA Nd L N m) q) b)
    (hb' : Bdd (FunArityN (TDA Nd L N j) q) b') (e : ExEq b b') : Bdd (FunArityN (TDA Nd L N (min m j)) q) b :=
  bdd_exEq hb hb' e fun l l' h h' el => funArityN_exEq (fun a a' ha ha' ea => tda_exEq shape m ha ha' ea) h h' el

end

theorem exEq_cons {h t h' t' : Term} (e : ExEq (.cons h t) (.cons h' t')) : ExEq h h' ∧ ExEq t t' := by
  obtain ⟨y, ys, ey, e₁, e₂⟩ := cons_exact e
  cases ey
  exact ⟨e₁, e₂⟩

theorem exEq_atom_int {s : String} {i : Int} (e : ExEq (.atom s) (.integer i)) : False := by
  have := (atom_exact e).mp rfl; cases this

theorem exEq_int_atom {s : String} {i : Int} (e : ExEq (.integer i) (.atom s)) : False := by
  have := (int_exact e).mp rfl; cases this

theorem exEq_atom_tuple {s : String} {xs : Array Term} (e : ExEq (.atom s) (.tuple xs)) : False := by
  have := (atom_exact e).mp rfl; cases this

theorem exEq_tuple_atom' {s : String} {xs : Array Term} (e : ExEq (.tuple xs) (.atom s)) : False :=
  exEq_tuple_atom e

theorem exEq_int_tuple {i : Int} {xs : Array Term} (e : ExEq (.integer i) (.tuple xs)) : False := by
  have := (int_exact e).mp rfl; cases this

theorem exEq_tuple_int {i : Int} {xs : Array Term} (e : ExEq (.tuple xs) (.integer i)) : False :=
  exEq_int_tuple e.symm

/-! Putting keys of fields and arrows of a least depth keeps the invariant of that depth. -/

section
variable {Nd L : List Term} {N D : Nat} {exp : Term → Term} (shape : ∀ n ∈ Nd, IsNode n)
include shape

theorem node_not_cons {k h t : Term} (mk : k ∈ Nd) (e : ExEq k (.cons h t)) : False := by
  obtain ⟨a, b, c, rfl⟩ := shape k mk
  obtain ⟨ys, ey, -⟩ := tuple_exact e
  cases ey

/-- A kind key of a field that is not pure is not exactly equal to a pure key. -/
theorem grpKey_kind {j : Nat} {name : String} {x : Term} (fx : FieldT Nd L N j name x)
    (np : ¬FieldP Nd L N j name x) {k : Term} (gk : GrpKey FunTop Nd (TDH Nd L N D) k)
    (e : ExEq k (.cons (.atom name) x)) : False := by
  rcases gk with mk | ⟨K₀, x', rfl, fx'⟩ | ⟨K₀, x', y', rfl, -, -⟩
  · exact node_not_cons shape mk e
  · obtain ⟨e₁, e₂⟩ := exEq_cons e
    obtain rfl : K₀ = name := by
      have h := (atom_compareExact_eq _ _).mp e₁; simp only [Term.atom.injEq] at h; exact h.symm
    exact np (fieldP_of shape fx fx' e₂.symm)
  · obtain ⟨e₁, -⟩ := exEq_cons e
    exact exEq_tuple_atom e₁

/-- A disjointness key of fields not both pure is not exactly equal to a pure key. -/
theorem grpKey_disj {j : Nat} {name : String} {x y : Term} (fx : FieldT Nd L N j name x)
    (fy : FieldT Nd L N j name y) (np : ¬(FieldP Nd L N j name x ∧ FieldP Nd L N j name y)) {k : Term}
    (gk : GrpKey FunTop Nd (TDH Nd L N D) k) (e : ExEq k (disjKey name x y)) : False := by
  rcases gk with mk | ⟨K₀, x', rfl, -⟩ | ⟨K₀, x', y', rfl, fx', fy'⟩
  · exact node_not_cons shape mk e
  · obtain ⟨e₁, -⟩ := exEq_cons e
    exact exEq_atom_tuple e₁
  · obtain ⟨e₁, e₂⟩ := exEq_cons e
    obtain ⟨-, e₁'⟩ := exEq_tuple2 e₁
    obtain rfl : K₀ = name := by
      have h := (atom_compareExact_eq _ _).mp e₁'; simp only [Term.atom.injEq] at h; exact h.symm
    obtain ⟨ex, ey⟩ := exEq_cons e₂
    exact np ⟨fieldP_of shape fx fx' ex.symm, fieldP_of shape fy fy' ey.symm⟩

theorem allEmpty_put_kindA {S : List (Term × Term)} (hS : AllEmpty Nd (TDH Nd L N D) exp S) {j : Nat} {name : String}
    {x : Term} (fx : FieldT Nd L N j name x) (np : ¬FieldP Nd L N j name x) :
    AllEmpty Nd (TDH Nd L N D) exp (S ++ [(.cons (.atom name) x, .atom "true")]) := by
  intro n e me k gk c w hw
  rcases mem_put_seen.mp me with rfl | me
  · exact (grpKey_kind shape fx np gk c).elim
  · exact hS n e me k gk c w hw

theorem allEmpty_put_disjA {S : List (Term × Term)} (hS : AllEmpty Nd (TDH Nd L N D) exp S) {j : Nat} {name : String}
    {x y : Term} (fx : FieldT Nd L N j name x) (fy : FieldT Nd L N j name y)
    (np : ¬(FieldP Nd L N j name x ∧ FieldP Nd L N j name y)) :
    AllEmpty Nd (TDH Nd L N D) exp (S ++ [(disjKey name x y, .atom "true")]) := by
  intro n e me k gk c w hw
  rcases mem_put_seen.mp me with rfl | me
  · exact (grpKey_disj shape fx fy np gk c).elim
  · exact hS n e me k gk c w hw

theorem freshK_put_kind {S : List (Term × Term)} {i j : Nat} (hS : FreshK Nd L N D i S) (le : i ≤ j) {name : String}
    {x : Term} (fx : FieldT Nd L N j name x) (nl : ¬FieldT Nd L N i name x) :
    FreshK Nd L N D i (S ++ [(.cons (.atom name) x, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · exfalso
    rcases hk with ⟨name', y, rfl, fy⟩ | ⟨name', y, z, rfl, -, -⟩
    · obtain ⟨e₁, e₂⟩ := exEq_cons c
      obtain rfl : name' = name := by
        have h := (atom_compareExact_eq _ _).mp e₁; simp only [Term.atom.injEq] at h; exact h.symm
      have := fieldT_low shape fx fy e₂.symm
      rw [Nat.min_eq_right le] at this
      exact nl this
    · obtain ⟨e₁, -⟩ := exEq_cons c
      exact exEq_tuple_atom e₁
  · exact hS e me k hk c

theorem freshA_put_kind {S : List (Term × Term)} {i : Nat} (hS : FreshA Nd L N i S) {name : String} {x : Term} :
    FreshA Nd L N i (S ++ [(.cons (.atom name) x, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · obtain ⟨i', b, rfl, -⟩ := hk
    exact exEq_int_atom (exEq_cons c).1
  · exact hS e me k hk c

theorem freshK_put_disj {S : List (Term × Term)} {i j : Nat} (hS : FreshK Nd L N D i S) (le : i ≤ j) {name : String}
    {x y : Term} (fx : FieldT Nd L N j name x) (fy : FieldT Nd L N j name y)
    (nl : ¬(FieldT Nd L N i name x ∧ FieldT Nd L N i name y)) :
    FreshK Nd L N D i (S ++ [(disjKey name x y, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · exfalso
    rcases hk with ⟨name', y', rfl, -⟩ | ⟨name', x', y', rfl, fx', fy'⟩
    · exact exEq_atom_tuple (exEq_cons c).1
    · obtain ⟨e₁, e₂⟩ := exEq_cons c
      obtain ⟨-, e₁'⟩ := exEq_tuple2 e₁
      obtain rfl : name' = name := by
        have h := (atom_compareExact_eq _ _).mp e₁'; simp only [Term.atom.injEq] at h; exact h.symm
      obtain ⟨ex, ey⟩ := exEq_cons e₂
      have hx := fieldT_low shape fx fx' ex.symm
      have hy := fieldT_low shape fy fy' ey.symm
      rw [Nat.min_eq_right le] at hx hy
      exact nl ⟨hx, hy⟩
  · exact hS e me k hk c

theorem freshA_put_disj {S : List (Term × Term)} {i : Nat} (hS : FreshA Nd L N i S) {name : String} {x y : Term} :
    FreshA Nd L N i (S ++ [(disjKey name x y, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · obtain ⟨i', b, rfl, -⟩ := hk
    exact exEq_int_tuple (exEq_cons c).1
  · exact hS e me k hk c

theorem freshK_put_arity {S : List (Term × Term)} {i : Nat} (hS : FreshK Nd L N D i S) (n : Int) (b : Term) :
    FreshK Nd L N D i (S ++ [(.cons (.integer n) b, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · exfalso
    rcases hk with ⟨name', y', rfl, -⟩ | ⟨name', x', y', rfl, -, -⟩
    · exact exEq_atom_int (exEq_cons c).1
    · exact exEq_tuple_int (exEq_cons c).1
  · exact hS e me k hk c

theorem freshA_put_arity {S : List (Term × Term)} {i j : Nat} (hS : FreshA Nd L N i S) (le : i ≤ j) {n : Nat}
    {b : Term} (hb : Bdd (FunArityN (TDA Nd L N j) (.integer n)) b)
    (nl : ¬Bdd (FunArityN (TDA Nd L N i) (.integer n)) b) :
    FreshA Nd L N i (S ++ [(.cons (.integer n) b, .atom "true")]) := by
  intro e me k hk c
  rcases mem_put_seen.mp me with rfl | me
  · obtain ⟨i', b', rfl, hb'⟩ := hk
    obtain ⟨e₁, e₂⟩ := exEq_cons c
    obtain ⟨n', hn'⟩ : ∃ n' : Nat, (i' : Int) = n' := ⟨i', rfl⟩
    have := (integer_compareExact_eq _ _).mp e₁
    simp only [Term.integer.injEq] at this
    have ii : i' = n := by omega
    subst ii
    have := bddA_low shape hb hb' e₂.symm
    rw [Nat.min_eq_right le] at this
    exact nl this
  · exact hS e me k hk c

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N : Nat}

theorem fieldP_up {j d : Nat} (le : j ≤ d) {name : String} {x : Term} (fx : FieldP Nd L N j name x) :
    FieldT Nd L N d name x := by
  have toA : ∀ {y}, TDH Nd L N j y → TDA Nd L N d y := fun h => tda_mono le (tdh_tda h)
  exact (((single_descrC fx).mono_el (E' := TDA Nd L N d) fun _ h => toA h).mono_fun
    fun f => funTop_funA f).fields name x (lookup_single_self name x)

theorem fieldT_up {j d : Nat} (le : j ≤ d) {name : String} {x : Term} (fx : FieldT Nd L N j name x) :
    FieldT Nd L N d name x := by
  have toA : ∀ {y}, TDA Nd L N j y → TDA Nd L N d y := fun h => tda_mono le h
  exact (((single_descrC fx).mono_el (E' := TDA Nd L N d) fun _ h => toA h).mono_fun
    fun f => FunA.mono (fun _ h => toA h) f).fields name x (lookup_single_self name x)

theorem fieldP_mono {j d : Nat} (le : j ≤ d) {name : String} {x : Term} (fx : FieldP Nd L N j name x) :
    FieldP Nd L N d name x :=
  ((single_descrC fx).mono_el (E' := TDH Nd L N d) fun _ h => tdh_le le h).fields name x (lookup_single_self name x)

theorem single_tdhP {j : Nat} {name : String} {x : Term} (fx : FieldP Nd L N j name x) (hx : HashD N (· ∈ L) x) :
    TDH Nd L N (j + 1) (.map [(.atom name, x)]) :=
  ⟨Or.inr ⟨_, rfl, (single_descrC fx).mono_el (E' := TD FunTop Nd L N j) fun _ h => h.1⟩, single_hashD hx⟩

theorem single_tdaT {j : Nat} {name : String} {x : Term} (fx : FieldT Nd L N j name x) (hx : HashD N (· ∈ L) x) :
    TDA Nd L N (j + 1) (.map [(.atom name, x)]) :=
  Or.inr ⟨⟨_, rfl, single_descrC fx⟩, single_hashD hx⟩

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- Pure fields decide their emptiness, as maps with that field only, under seen sets whose pure keys hold no
values. -/
theorem pure_field_exact {Dd d' : Nat} (le : Dd ≤ d') : ∃ K', ∀ {S : List (Term × Term)},
    AllEmpty Nd (TDH Nd L N Dd) exp S → ∀ {j : Nat} {name : String} {x : Term}, j + 1 ≤ Dd → FieldP Nd L N j name x →
    HashD N (· ∈ L) x →
    ∃ b : Bool, (∀ m, K' ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KE, ex⟩ := pure_exact g no le
  have hKA := gcA.hK
  refine ⟨KA + KE + 4, fun {S} hS {j name x} hj fx hx => ?_⟩
  have hs : TDH Nd L N Dd (.map [(.atom name, x)]) := tdh_le hj (single_tdhP fx hx)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) (Or.inr rfl))⟩
  · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_basic_run (m := KE) (S := .map S) (x := x) (Or.inl rfl))⟩
  · have fx' := fieldC_fun fx
    have e : ∀ m, Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom "fun") x (.map S) =
        .ok (boolAtom Bool.false) := fun m => by
      rw [show x = funTopT from fx']
      simp [Elixir.Module.Types.Descr.«empty_key?/3», funTopT, Elixir.Module.Types.Descr.«fun_empty?/2», boolAtom]
    exact ⟨Bool.false, fun m _ => e m,
      (ex hS).1.empty hs rfl (Nat.le_refl _) (single_kind_run (by simp) (e KE))⟩
  all_goals
    obtain ⟨bk, rk⟩ := field_kind_run gcA (fieldP_up (by omega : j ≤ d') fx) (by simp) S
    exact ⟨bk, fun m hm => rk m (by omega),
      (ex hS).1.empty hs rfl (by omega) (single_kind_run (by simp) (rk (KA + KE + 4) (by omega)))⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem least_nat {P : Nat → Prop} : ∀ {n : Nat}, P n → ∃ j, P j ∧ j ≤ n ∧ ∀ i, i < j → ¬P i
  | 0, h => ⟨0, h, Nat.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    classical
    by_cases h' : ∃ i, i ≤ n ∧ P i
    · obtain ⟨i, hi, pi⟩ := h'
      obtain ⟨j, pj, le, min⟩ := least_nat pi
      exact ⟨j, pj, by omega, min⟩
    · exact ⟨n + 1, h, Nat.le_refl _, fun i hi pi => h' ⟨i, by omega, pi⟩⟩

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp) {d' : Nat}
include g no

/-- The structural fields of the types with arrows of depth `m + 1` decide their emptiness, as maps with that field
only, under the seen sets of the invariant of depth `m` without impure kind keys of depth `m`. -/
theorem field_exactT {m : Nat} (hm : m + 1 ≤ d') (IH : ∀ j, j ≤ m → ClaimA Nd L N d' exp j) : ∃ K₁,
    ∀ {T : List (Term × Term)}, InvA Nd L N d' exp m T → FreshK Nd L N d' m T →
    ∀ {name : String} {x : Term}, FieldT Nd L N m name x → (name = "tuple" ∨ name = "map" ∨ name = "list") →
    HashD N (· ∈ L) x →
    ∃ b : Bool, (∀ M, K₁ ≤ M →
        Elixir.Module.Types.Descr.«empty_key?/3» (D M) (.atom name) x (.map T) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) := by
  classical
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨KP, pf⟩ := pure_field_exact g no (Nat.le_refl d')
  obtain ⟨Kc, hc⟩ := claims_uniform m IH
  obtain ⟨Kg, gu⟩ := gclassA_uniform g no m
  have hKA := gcA.hK
  have shape := gcA.shape
  refine ⟨KP + KA + Kc + Kg + 8, fun {T} hT hFm {name x} fx lz hx => ?_⟩
  by_cases pure : FieldP Nd L N m name x
  · obtain ⟨b, rb, sb⟩ := pf hT.1 hm pure hx
    exact ⟨b, fun M hM => rb M (by omega), sb⟩
  obtain ⟨j0, hj0, le0, min0⟩ := least_nat (P := fun j => FieldT Nd L N j name x) fx
  have np0 : ¬FieldP Nd L N (j0) name x := fun h => pure (fieldP_mono le0 h)
  have fresh : seenK T (.cons (.atom name) x) = Bool.false := by
    cases h : seenK T (.cons (.atom name) x)
    · rfl
    · exfalso
      obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
      have kk : KeyK Nd L N (j0) (.cons (.atom name) x) := Or.inl ⟨name, x, rfl, hj0⟩
      have fr : FreshK Nd L N d' (j0) T := by
        rcases Nat.lt_or_ge (j0) m with lt | ge
        · exact (hT.2 _ lt).1
        · rw [show j0 = m by omega]; exact hFm
      exact grpKey_kind shape hj0 np0 (fr e me _ kk (of_decide_eq_true c)) (compareExact_self _)
  have hT' : InvA Nd L N d' exp (j0) (T ++ [(.cons (.atom name) x, .atom "true")]) :=
    ⟨allEmpty_put_kindA shape hT.1 hj0 np0, fun i hi =>
      ⟨freshK_put_kind shape (hT.2 i (by omega)).1 (Nat.le_of_lt hi) hj0 (min0 i hi),
        freshA_put_kind shape (hT.2 i (by omega)).2⟩⟩
  obtain ⟨sem, jsem, -⟩ := hc _ le0 _ hT'
  have gcj := gu _ le0
  have sub : ∀ {a}, TDA Nd L N (j0) a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  obtain ⟨b, rb, sb⟩ := kind_exactC gcA sub (K' := KA + Kc + Kg + 3) (by omega) (gcj.ops.mono (by omega))
    ((⟨gcj.diff⟩ : ElemDiff (TDA Nd L N (j0)) Kg).mono (by omega)) (gcj.jops.mono (by omega))
    (fun he => let ⟨e', run, he'⟩ := gcj.tail he; ⟨e', fun M hM => run M (by omega), he'⟩) hj0 lz fresh
    (sem.mono (by omega)) (jsem.mono (by omega))
  exact ⟨b, fun M hM => rb M (by omega), sb⟩

omit g no in
theorem lazy_names {name : String} (lz : LazyKey (.atom name)) : name = "tuple" ∨ name = "map" ∨ name = "list" := by
  rcases lazyKey_iff.mp lz with rfl | rfl | rfl <;> simp

/-- The lazy disjointness checks of the structural fields of the types with arrows of depth `m + 1` decide whether
they share values, under the seen sets of the invariant of depth `m` without impure kind keys of depth `m`. -/
theorem lazy_exactT {m : Nat} (hm : m + 1 ≤ d') (IH : ∀ j, j ≤ m → ClaimA Nd L N d' exp j) : ∃ K₂,
    ∀ {T : List (Term × Term)}, InvA Nd L N d' exp m T → FreshK Nd L N d' m T →
    ∀ {name : String} {x y : Term}, LazyKey (.atom name) → FieldT Nd L N m name x → FieldT Nd L N m name y →
    HashD N (· ∈ L) x → HashD N (· ∈ L) y →
    ∃ b : Bool, (∀ M, K₂ ≤ M →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D M) (.atom name) x y (.map T) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) := by
  classical
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K1, fe⟩ := field_exactT g no hm IH
  obtain ⟨Kc, hc⟩ := claims_uniform m IH
  obtain ⟨Kg, gu⟩ := gclassA_uniform g no m
  obtain ⟨K0, gcd0, -⟩ := gclass_depth g no m
  have gc0 := gclassH g no gcd0
  obtain ⟨KD, gcdD, -⟩ := gclass_depth g no d'
  have gcD := gclassH g no gcdD
  obtain ⟨KE, ex⟩ := pure_exact g no (Nat.le_refl d')
  have hKA := gcA.hK
  have shape := gcA.shape
  refine ⟨K0 + 5 + K1 + KA + Kc + Kg + 8, fun {T} hT hFm {name x y} lz fx fy hx hy => ?_⟩
  by_cases pure : FieldP Nd L N m name x ∧ FieldP Nd L N m name y
  · obtain ⟨px, py⟩ := pure
    obtain ⟨b, rb⟩ := lazy_disj_total gc0 gc0.ops ⟨gc0.diff⟩ gc0.jops px py lz T
    refine ⟨b, fun M hM => rb M (by omega), ?_⟩
    have hX : TDH Nd L N d' (.map [(.atom name, x)]) := tdh_le hm (single_tdhP px hx)
    have hY : TDH Nd L N d' (.map [(.atom name, y)]) := tdh_le hm (single_tdhP py hy)
    obtain ⟨s₁, rs⟩ := gcD.jops.disj hX hY T
    let mm := K0 + 5 + KD + 3 + KE + 6
    have ss := (ex hT.1).2.1.disj hX hY rfl (by omega) (rs mm (by omega))
    rw [← ss]
    have sX := single_descrC px
    have sY := single_descrC py
    have walk := rs mm (by omega)
    dsimp only at walk
    rw [disj_seen_walk_le _ _ sX.static sY.static (map_size_single _ _) (map_size_single _ _) (by omega)] at walk
    have walk' := not_bool_run walk
    have ex' := walk_disj_exact (K0 + 5) [(.atom name, y)] (.map T)
      (fun k x' y' => ∀ d'', K0 + 5 ≤ d'' →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D d'') k x' y' (.map T) = .ok (.atom "true"))
      (mapEntries [(.atom name, x)]) (descrC_keys sX)
      (fun e me y' hy' => by
        have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
        subst he
        simp only at hy' ⊢
        rw [lookup_single_self] at hy'
        cases hy'
        exact ⟨fun _ => ⟨b, rb⟩, fun nl => absurd lz nl⟩)
      (fun e me y' hy' o => by
        have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
        subst he
        simp only at hy' o ⊢
        rw [lookup_single_self] at hy'
        cases hy'
        obtain ⟨d'', hd'', r⟩ := o.1 lz
        have r' : Except.ok (boolAtom b) = Except.ok (Term.atom "true") := (rb d'' hd'').symm.trans r
        have : b = Bool.true := by cases b <;> simp_all [boolAtom]
        subst this
        exact fun d₂ hd₂ => rb d₂ hd₂)
      (fun e me y' hy' q d'' hd'' => ⟨fun _ => q d'' hd'', fun nl => by
        have he := List.mem_singleton.mp (mem_of_mem_mapEntries me)
        subst he
        exact absurd lz nl⟩)
      (m := mm) (by have := descrC_six sX; omega) walk'
    obtain ⟨e, me, qe, exv⟩ := lookup_entry (lookup_single_self name x)
    have e1 : e.1 = .atom name := by simpa using Lynx.Term.compareExact_eq_symm qe
    constructor
    · intro hb
      subst hb
      have := ex'.mpr (fun e' me' y' hy' => by
        have he := List.mem_singleton.mp (mem_of_mem_mapEntries me')
        subst he
        simp only at hy' ⊢
        rw [lookup_single_self] at hy'
        cases hy'
        exact fun d₂ hd₂ => rb d₂ hd₂)
      cases s₁ <;> simp_all
    · intro hs
      subst hs
      have q := ex'.mp rfl e me y (by rw [e1, lookup_single_self])
      rw [e1, exv] at q
      have := (rb mm (by omega)).symm.trans (q mm (by omega))
      cases b <;> simp_all [boolAtom]
  obtain ⟨j0, hj0, le0, min0⟩ := least_nat (P := fun j => FieldT Nd L N j name x ∧ FieldT Nd L N j name y)
    (n := m) ⟨fx, fy⟩
  have np0 : ¬(FieldP Nd L N (j0) name x ∧ FieldP Nd L N (j0) name y) :=
    fun h => pure ⟨fieldP_mono le0 h.1, fieldP_mono le0 h.2⟩
  have hT' : InvA Nd L N d' exp (j0) (T ++ [(disjKey name x y, .atom "true")]) :=
    ⟨allEmpty_put_disjA shape hT.1 hj0.1 hj0.2 np0, fun i hi =>
      ⟨freshK_put_disj shape (hT.2 i (by omega)).1 (Nat.le_of_lt hi) hj0.1 hj0.2 (min0 i hi),
        freshA_put_disj shape (hT.2 i (by omega)).2⟩⟩
  have gcj := gu _ le0
  have sub : ∀ {a}, TDA Nd L N (j0) a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  obtain ⟨b, rb, sb⟩ := lazy_disj_exactC gcA sub (K' := KA + Kc + Kg + 3) (by omega) (gcj.ops.mono (by omega))
    ((⟨gcj.diff⟩ : ElemDiff (TDA Nd L N (j0)) Kg).mono (by omega)) (gcj.jops.mono (by omega))
    (fun he => let ⟨e', run, he'⟩ := gcj.tail he; ⟨e', fun M hM => run M (by omega), he'⟩) hj0.1 hj0.2
    (lazy_names lz) (K₀ := K1) (fun _ => fe hT hFm fx (lazy_names lz) hx)
    (fun _ => by
      cases h : seenK T (disjKey name x y)
      · rfl
      · exfalso
        obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
        have kk : KeyK Nd L N (j0) (disjKey name x y) := Or.inr ⟨name, x, y, rfl, hj0.1, hj0.2⟩
        have fr : FreshK Nd L N d' (j0) T := by
          rcases Nat.lt_or_ge (j0) m with lt | ge
          · exact (hT.2 _ lt).1
          · rw [show j0 = m by omega]; exact hFm
        exact grpKey_disj shape hj0.1 hj0.2 np0 (fr e me _ kk (of_decide_eq_true c)) (compareExact_self _))
    (fun _ => ((hc _ le0 _ hT').1).mono (by omega)) (fun _ => ((hc _ le0 _ hT').2.1).mono (by omega))
  exact ⟨b, fun M hM => rb M (by omega), sb⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem uniformK {P : Nat → Nat → Prop} (mono : ∀ j K K', P j K → K ≤ K' → P j K') (m : Nat)
    (h : ∀ j, j ≤ m → ∃ K, P j K) : ∃ K, ∀ j, j ≤ m → P j K := by
  induction m with
  | zero =>
    obtain ⟨K, hK⟩ := h 0 (Nat.le_refl _)
    refine ⟨K, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hK
  | succ m ih =>
    obtain ⟨K₁, h₁⟩ := ih fun j hj => h j (by omega)
    obtain ⟨K₂, h₂⟩ := h (m + 1) (Nat.le_refl _)
    refine ⟨K₁ + K₂, fun j hj => ?_⟩
    by_cases e : j = m + 1
    · subst e; exact mono _ _ _ h₂ (by omega)
    · exact mono _ _ _ (h₁ j (by omega)) (by omega)

theorem bdd_and {ok₁ : Term → Prop} {b : Term} (w₁ : Bdd ok₁ b) :
    ∀ {ok₂ : Term → Prop}, Bdd ok₂ b → Bdd (fun t => ok₁ t ∧ ok₂ t) b := by
  refine Bdd.induction (P := fun ok₁ b => ∀ {ok₂ : Term → Prop}, Bdd ok₂ b → Bdd (fun t => ok₁ t ∧ ok₂ t) b)
    ?_ ?_ ?_ ?_ ok₁ b w₁
  · intros; exact Bdd.top
  · intros; exact Bdd.bot
  · intro ok k x y h ok₂ w₂; exact Bdd.leaf_iff.mpr ⟨h, Bdd.leaf_iff.mp w₂⟩
  · intro ok h lit c u d isLeaf okLit _ _ _ ihc ihu ihd ok₂ w₂
    obtain ⟨-, ol₂, wc₂, wu₂, wd₂⟩ := Bdd.node_iff.mp w₂
    refine Bdd.node_iff.mpr ⟨isLeaf, ⟨okLit, ol₂⟩, ?_, ?_, ?_⟩
    · exact (ihc wc₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩
    · exact (ihu wu₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩
    · exact (ihd wd₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩

section
variable {Nd L : List Term} {N : Nat}

theorem e0_tda {a : Term} (h : E0 Nd L N a) : TDA Nd L N 0 a := ⟨e0_eld h, h.1⟩

/-- Maps with arrows of depth `j + 1` have the fields of depth `j`. -/
theorem tda_succ_fields (shape : ∀ n ∈ Nd, IsNode n) {j : Nat} {A : List (Term × Term)}
    (h : TDA Nd L N (j + 1) (.map A)) : DescrT Nd L N j A := by
  rcases tda_cases h with ⟨⟨-, h | h | ⟨M, e, sM⟩⟩, -⟩ | ⟨c, hc, ⟨M, e, sM⟩, -⟩
  · cases h
  · obtain ⟨k, x, S, e⟩ := shape _ h; cases e
  · cases e
    exact (sM.mono_el fun a ha => tda_mono (Nat.zero_le _) (e0_tda ha)).mono_fun fun f => funTop_funA f
  · cases e
    exact (sM.mono_el fun a ha => tda_mono (by omega) ha).mono_fun
      fun f => FunA.mono (fun _ h => tda_mono (by omega) h) f

end

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp) {d' : Nat}
include g no

/-- Types with arrows unfold to maps of the same depth. -/
theorem unfA {j : Nat} : ∀ {a : Term} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N j (.map A) := by
  induction j with
  | zero =>
    intro a A ha uA
    obtain ⟨K0, gcd0, -⟩ := gclass_depth g no 0
    exact unf_ty (gclassH g no gcd0) (univH g no gcd0) ha uA
  | succ j ih =>
    intro a A ha uA
    rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
    · exact Or.inl (ih ha uA)
    · rcases uA 3 (Nat.le_refl _) with ⟨e, -⟩ | e | ⟨⟨x', y, z, e⟩, -⟩
      · cases e
      · cases e; exact Or.inr ⟨⟨_, rfl, sM⟩, hM⟩
      · cases e

omit no in
/-- Fields of depth `j` are closed under differences. -/
theorem fieldT_diff {j Kj : Nat} (gcj : GClass (FunA (TDA Nd L N j)) Nd (TDA Nd L N j) exp Kj) {name : String}
    {x y w : Term} {m : Nat} (fx : FieldT Nd L N j name x) (fy : FieldT Nd L N j name y) (hx : HashD N (· ∈ L) x)
    (hy : HashD N (· ∈ L) y) (hm : 3 ≤ m)
    (run : Elixir.Module.Types.Descr.«bare_difference/3» (D m) (.atom name) x y = .ok w)
    (kt : kept (.atom name, w) = Bool.true) : FieldT Nd L N j name w ∧ HashD N (· ∈ L) w := by
  obtain ⟨w', run', k', -⟩ := fieldC_diff (FV := fun _ _ => True)
    (shapeOps gcj.ops.term (fun h => (tyBase gcj).shape h) 1) (funOps 0) (m := m) (by omega) fx fy
  rw [run] at run'; cases run'
  exact ⟨(k' kt).1, (kind3_hashD g.hN (fun v h => g.leaf v h) m).2.2 _ _ _ _ run (.atom _) hx hy⟩

omit no in
/-- Fields of depth `j` are closed under intersections. -/
theorem fieldT_inter {j Kj : Nat} (gcj : GClass (FunA (TDA Nd L N j)) Nd (TDA Nd L N j) exp Kj) {name : String}
    {x y w : Term} {m : Nat} (fx : FieldT Nd L N j name x) (fy : FieldT Nd L N j name y) (hx : HashD N (· ∈ L) x)
    (hy : HashD N (· ∈ L) y) (hm : 2 ≤ m)
    (run : Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w)
    (kt : kept (.atom name, w) = Bool.true) : FieldT Nd L N j name w ∧ HashD N (· ∈ L) w := by
  obtain ⟨w', run', k', -⟩ := fieldC_inter (FV := fun _ _ => True)
    (shapeOps gcj.ops.term (fun h => (tyBase gcj).shape h) 1) (funOps 0) (m := m) (by omega) fx fy
  rw [run] at run'; cases run'
  exact ⟨(k' kt).1, (kind3_hashD g.hN (fun v h => g.leaf v h) m).2.1 _ _ _ _ run (.atom _) hx hy⟩

/-- The domains of arrows between types with arrows of depth `j` are domains of the function checks under the seen
sets of the invariant of depth `j` without impure kind keys of depth `j`. -/
theorem domA {j : Nat} (hj : j + 1 ≤ d') (IH : ∀ i, i ≤ j → ClaimA Nd L N d' exp i) : ∃ K₃,
    ∀ {T : List (Term × Term)}, InvA Nd L N d' exp j T → FreshK Nd L N d' j T →
    FunDom (fun t => TDA Nd L N (j + 1) t ∧ TupOnly t) (TDA Nd L N j) (gdw (TDA Nd L N d') Nd exp)
      (fun t x => gdw (TDA Nd L N d') Nd exp t (gwTup x)) K₃ (.map T) (DomH N L) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨K1, fe⟩ := field_exactT g no hj IH
  obtain ⟨Kj, gcj, -⟩ := gclassA g no j
  obtain ⟨KB, gcB, -⟩ := gclassA g no (j + 1)
  have hKA := gcA.hK
  have hKB := gcB.hK
  have shape := gcA.shape
  have toA : ∀ {a}, TDA Nd L N (j + 1) a → TDA Nd L N d' a := fun h => tda_mono hj h
  have toA0 : ∀ {a}, TDA Nd L N j a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  let FP : String → Term → Prop := fun name x => name = "tuple" ∧ FieldT Nd L N j name x ∧ HashD N (· ∈ L) x
  have upFP : ∀ {name x}, FP name x → FieldT Nd L N d' name x := fun h => fieldT_up (by omega) h.2.1
  have fpDiff : ∀ {name x y w m}, FP name x → FP name y → 3 ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w := fun hx hy hm run kt =>
    ⟨hx.1, fieldT_diff g gcj hx.2.1 hy.2.1 hx.2.2 hy.2.2 hm run kt⟩
  have domF : ∀ {a}, TDA Nd L N (j + 1) a ∧ TupOnly a → ∃ A, a = .map A ∧ DescrT Nd L N d' A ∧
      ∀ name x, mapLookup A (.atom name) = some x → FP name x := by
    rintro a ⟨ha, A, rfl, tA⟩
    have sA := tda_succ_fields shape ha
    have hA := tda_hashD ha
    refine ⟨A, rfl, (sA.mono_el fun _ h => toA0 h).mono_fun fun f => FunA.mono (fun _ h => toA0 h) f,
      fun name x hx => ⟨?_, sA.fields name x hx, hashD_mapLookup (hashD_map.mp hA) hx⟩⟩
    have := tA (.atom name) (by rw [hx]; rfl)
    simpa using this
  have feT : ∀ {T}, InvA Nd L N d' exp j T → FreshK Nd L N d' j T → ∀ {name x}, FP name x →
      ∃ b : Bool, (∀ m, K1 ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map T) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) :=
    fun {_} hT hF {_ _} h => fe hT hF h.2.1 (Or.inl h.1) h.2.2
  have emptyAt : ∀ {T}, InvA Nd L N d' exp j T → FreshK Nd L N d' j T → ∀ {a}, TDA Nd L N (j + 1) a ∧ TupOnly a →
      ∀ m, K1 ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map T) =
        .ok (boolAtom (bp (∀ x, ¬gdw (TDA Nd L N d') Nd exp a (gwTup x)))) := by
    intro T hT hF a ha m hm
    obtain ⟨A, rfl, sA, fA⟩ := domF ha
    obtain ⟨b, r, s⟩ := emptyG gcA upFP (feT hT hF) sA fA hm
    rw [r, bool_bp (s.trans (tupOnly_empty gcA ha.2))]
  refine ⟨K1 + KA + KB + Kj + 8, fun {T} hT hF => ?_⟩
  refine {
    dom := fun l hA hl => ?_
    none := ⟨⟨gcB.ops.none, [], rfl, fun q h => by simp [mapLookup] at h⟩, fun x => gdw_none gcA _⟩
    isMap := fun ⟨_, X, e, _⟩ => ⟨X, e⟩
    union := fun {a b} ha hb => ?_
    inter := fun {a b} ha hb => ?_
    diff := fun {a b} ha hb => ?_
    empty := fun ha m hm => emptyAt (invA_nil j) (fun e me => by simp at me) ha m (by omega)
    emptySeen := fun ha m hm => emptyAt hT hF ha m (by omega)
    ssub := fun {a b} ha hb m hm => ?_ }
  · have stat : ∀ e ∈ l, Static e := fun e me => by
      rcases gcj.cases (hl e me) with h | h | ⟨M, h, sM⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (gcj.shape e h))
      · exact Or.inr (Or.inl ⟨M, h, sM.static⟩)
    obtain ⟨k, run, key⟩ := args_domain_key l stat
    have lit : ∀ {E : Term → Prop}, (∀ e ∈ l, E e) → TLit E (.tuple #[.integer k, .atom "closed", Term.list l]) :=
      fun hE => ⟨⟨⟨k, "closed", l, rfl, Or.inr rfl, hE⟩, fun ⟨_, e⟩ => by simp at e⟩, key⟩
    refine ⟨_, ⟨Or.inr ⟨⟨_, rfl, ⟨fun q h => ?_, fun name w h => ?_⟩⟩, hA _ run⟩, _, rfl, fun q h => ?_⟩, run,
      fun x => dom_gdw gcA (fun a ma => toA0 (hl a ma)) (lit fun a ma => toA0 (hl a ma)) x⟩
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e; exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
      · simp at h
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e
        simp only [atom_compareExact_eq, Term.atom.injEq] at e
        subst e
        simp at h; subst h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Bdd.leaf_iff.mpr (lit fun e me => hl e me))⟩))))
      · simp at h
    · rw [lookup_single_tuple] at h; split at h
      · rename_i e; exact (compareExact_eq_atom _ _).mp e
      · simp at h
  · obtain ⟨c, hc, run⟩ := gcB.union ha.1 hb.1
    obtain ⟨c', -, run', semU⟩ := eld_union gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + KB + 3) (by omega)).symm.trans (run (KA + KB + 3) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_union A B (descr_nestFields (tda_succ_fields shape ha.1))
      (descr_nestFields (tda_succ_fields shape hb.1))
    have := (run (KB + 2) (by omega)).symm.trans (runU (KB + 2) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => (keys q h).elim (tA q) (tB q)⟩, fun m hm => run m (by omega),
      fun x => semU _⟩
  · obtain ⟨c, hc, run⟩ := gcB.inter ha.1 hb.1
    obtain ⟨c', -, run', semI⟩ := eld_inter gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + KB + 3) (by omega)).symm.trans (run (KA + KB + 3) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_inter A B (descr_nestFields (tda_succ_fields shape ha.1))
      (descr_nestFields (tda_succ_fields shape hb.1))
    have := (run (KB + 2) (by omega)).symm.trans (runU (KB + 2) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega), fun x => semI _⟩
  · obtain ⟨c, hc, run⟩ := gcB.diff ha.1 hb.1
    obtain ⟨c', -, run', semD⟩ := eld_diff gcA (toA ha.1) (toA hb.1)
    have := (run' (KA + KB + 3) (by omega)).symm.trans (run (KA + KB + 3) (by omega)); cases this
    obtain ⟨A, eA, tA⟩ := ha.2
    obtain ⟨B, eB, tB⟩ := hb.2
    subst eA eB
    obtain ⟨U, runU, -, keys⟩ := nest_diff_fold gcj.ops.term (.map A) A B
      (descr_nestFields (tda_succ_fields shape ha.1)) (descr_nestFields (tda_succ_fields shape hb.1)) (Or.inl rfl)
    have := (run (KB + 3) (by omega)).symm.trans (runU (KB + 3) (by omega)); cases this
    exact ⟨_, ⟨hc, U, rfl, fun q h => tA q (keys q h)⟩, fun m hm => run m (by omega), fun x => semD _⟩
  · show Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map T) = Except.ok (boolAtom (bp (∀ x,
      gdw (TDA Nd L N d') Nd exp a (gwTup x) → gdw (TDA Nd L N d') Nd exp b (gwTup x))))
    obtain ⟨s, rs⟩ := gcB.ops.sub ha.1 hb.1 T
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    by_cases same : compareExact (fuel b a) b a = .eq
    · have h : bp (∀ x, gdw (TDA Nd L N d') Nd exp a (gwTup x) → gdw (TDA Nd L N d') Nd exp b (gwTup x)) =
          Bool.true :=
        bp_true.mpr fun x hx => gdw_resp gcA (toA hb.1) (toA ha.1) (compare_eq_of_compareExact_eq _ _ same) _ hx
      rw [h]; simp [Erlang.erlang.«=:=/2», same, boolAtom]
    · obtain ⟨A, rfl, sA, fA⟩ := domF ha
      obtain ⟨B, rfl, sB, fB⟩ := domF hb
      have e : s = bp (∀ x, gdw (TDA Nd L N d') Nd exp (.map A) (gwTup x) →
          gdw (TDA Nd L N d') Nd exp (.map B) (gwTup x)) :=
        bool_bp ((subG gcA upFP (feT hT hF) fpDiff sA fA fB (m := m) (by omega) (rs m (by omega))).trans
          (tupOnly_sub gcA ha.2))
      simp [Erlang.erlang.«=:=/2», same, rs m (by omega), ← e]

/-- The types with arrows of depth `j` are element types of the function checks under the seen sets of their
invariant. -/
theorem funElemA {j : Nat} (hj : j ≤ d') (IH : ClaimA Nd L N d' exp j) : ∃ K₅,
    ∀ {T : List (Term × Term)}, InvA Nd L N d' exp j T →
    FunElem (TDA Nd L N j) (gdw (TDA Nd L N d') Nd exp) K₅ (.map T) := by
  obtain ⟨Kc, hc⟩ := IH
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨Kj, gcj, -⟩ := gclassA g no j
  refine ⟨KA + 3 + Kj + Kc + 3, fun {T} hT => ?_⟩
  obtain ⟨sem, jsem, gsub⟩ := hc T hT
  obtain ⟨sem0, jsem0, gsub0⟩ := hc [] (invA_nil j)
  have up : ∀ {X : Nat → Term → Term → Term → Prop}, (∀ {a b}, TDA Nd L N j a → TDA Nd L N j b → ∃ c,
      TDA Nd L N j c ∧ ∀ m, Kj ≤ m → X m a b c) →
      ∀ {a b}, TDA Nd L N j a → TDA Nd L N j b → ∃ c, TDA Nd L N j c ∧ ∀ m, KA + 3 + Kj + Kc ≤ m → X m a b c :=
    fun h _ _ ha hb => let ⟨c, hc, run⟩ := h ha hb; ⟨c, hc, fun m hm => run m (by omega)⟩
  exact funElem_of gcA (K' := KA + 3 + Kj + Kc) (by omega) (fun h => tda_mono hj h) gcj.ops.term gcj.ops.none
    (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) gcj.inter)
    (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) gcj.diff)
    (up (X := fun m a b c => Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) gcj.union)
    (fun ha uA => unfA g no ha uA) (gcj.ops.mono (by omega)) (gcj.jops.mono (by omega))
    (sem.mono (by omega)) (jsem.mono (by omega)) (fun ha hb hm run => gsub ha hb (by omega) run)
    (sem0.mono (by omega)) (jsem0.mono (by omega)) (fun ha hb hm run => gsub0 ha hb (by omega) run)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp) {d' : Nat}
include g no

/-- The function fields of the types with arrows of depth `n + 1` decide their emptiness, as maps with that field
only, under the seen sets of the invariant of depth `n + 1`, when the arrows of the deep invariant have domains under
it. -/
theorem fun_exactT (dc : DomClosed N L) {n : Nat} (hn : n + 1 ≤ d') (IH : ∀ j, j ≤ n → ClaimA Nd L N d' exp j) :
    ∃ K₄, ∀ {S : List (Term × Term)}, InvA Nd L N d' exp (n + 1) S → ∀ {f : Term}, FunA (TDA Nd L N n) f →
    HashD N (· ∈ L) f →
    ∃ b : Bool, (∀ M, K₄ ≤ M → Elixir.Module.Types.Descr.«fun_empty?/2» (D M) f (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom "fun", f)]) w) := by
  classical
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  have shape := gcA.shape
  obtain ⟨Kg, gu⟩ := gclassA_uniform g no n
  obtain ⟨Kd, hd⟩ := uniformK (P := fun j K => ∀ {T : List (Term × Term)}, InvA Nd L N d' exp j T →
      FreshK Nd L N d' j T → FunDom (fun t => TDA Nd L N (j + 1) t ∧ TupOnly t) (TDA Nd L N j)
        (gdw (TDA Nd L N d') Nd exp) (fun t x => gdw (TDA Nd L N d') Nd exp t (gwTup x)) K (.map T) (DomH N L))
    (fun j K K' h le T hT hF => (h hT hF).mono le) n
    (fun j hj => domA g no (by omega) fun i hi => IH i (by omega))
  obtain ⟨Ke, he⟩ := uniformK (P := fun j K => ∀ {T : List (Term × Term)}, InvA Nd L N d' exp j T →
      FunElem (TDA Nd L N j) (gdw (TDA Nd L N d') Nd exp) K (.map T))
    (fun j K K' h le T hT => (h hT).mono le) n (fun j hj => funElemA g no (by omega) (IH j hj))
  refine ⟨Kd + Ke + 5, fun {S} hS {f} fx hf => ?_⟩
  obtain ⟨p, R, rfl, ne, bR, kR⟩ := fx
  have hR : HashD N (· ∈ L) (.map R) := by
    have := (hashD_tuple (l := [.atom (if p then "union" else "negation"), .map R])).mp hf
    exact this.1 _ (by simp)
  -- the least depth of the arrows of each BDD
  let ArrB : Nat → Term → Prop := fun j b => ∃ i : Nat, Bdd (FunArityN (TDA Nd L N j) (.integer i)) b
  let J : Term → Nat := fun b =>
    if h : ArrB n b then Classical.choose (least_nat (P := fun j => ArrB j b) h) else n
  have hJn : ∀ b, J b ≤ n := fun b => by
    by_cases h : ArrB n b
    · simp only [J, dif_pos h]; exact (Classical.choose_spec (least_nat (P := fun j => ArrB j b) h)).2.1
    · simp only [J, dif_neg h]; exact Nat.le_refl _
  have hJ : ∀ b, ArrB n b → ArrB (J b) b ∧ ∀ i, i < J b → ¬ArrB i b := fun b h => by
    simp only [J, dif_pos h]
    exact ⟨(Classical.choose_spec (least_nat (P := fun j => ArrB j b) h)).1,
      (Classical.choose_spec (least_nat (P := fun j => ArrB j b) h)).2.2⟩
  have info : ∀ k b, mapLookup R k = some b → ∃ i : Nat, k = .integer i ∧
      Bdd (FunArityN (TDA Nd L N (J b)) (.integer i)) b ∧
      ∀ i', i' < J b → ¬Bdd (FunArityN (TDA Nd L N i') (.integer i)) b := by
    intro k b hb
    obtain ⟨i, rfl⟩ := kR k (by rw [hb]; rfl)
    have wb : Bdd (FunArityN (TDA Nd L N n) (.integer i)) b := bR _ _ hb
    obtain ⟨⟨i₂, w₂⟩, min⟩ := hJ b ⟨i, wb⟩
    have conv : ∀ t, (FunArityN (TDA Nd L N n) (.integer i) t ∧ FunArityN (TDA Nd L N (J b)) (.integer i₂) t) →
        FunArityN (TDA Nd L N (J b)) (.integer i) t := by
      rintro t ⟨⟨n₁, e₁, k₁, args, ret, et, len, -, -⟩, ⟨n₂, e₂, k₂, args₂, ret₂, et₂, -, ha₂, hr₂⟩⟩
      obtain ⟨-, rfl, rfl⟩ := enc_inj (et.symm.trans et₂)
      exact ⟨n₁, e₁, k₂, args, ret, et₂, len, ha₂, hr₂⟩
    exact ⟨i, rfl, (bdd_and wb w₂).mono conv, fun i' hi' h' => min i' hi' ⟨i, h'⟩⟩
  have toA : ∀ {a}, TDA Nd L N n a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  have cg : DenCongr (TDA Nd L N n) (gdw (TDA Nd L N d') Nd exp) := fun ha ha' c => gdw_cg gcA (toA ha) (toA ha') c
  obtain ⟨b, rb, sb⟩ := funA_empty_at (K := Kd + Ke) cg ⟨p, R, rfl, ne, bR, kR⟩ S
    (fun b => TDA Nd L N (J b)) (fun b a h => tda_mono (hJn b) h)
    (fun k b hb => by
      obtain ⟨i, rfl, -, -⟩ := info k b hb
      simp only [List.any_eq_false, decide_eq_true_eq]
      intro e me c
      exact (hS.2 n (Nat.lt_succ_self _)).2 e me _ ⟨i, b, rfl, bR _ _ hb⟩ c)
    (fun _ => DomH N L)
    (fun k b hb n' hn' => by
      obtain ⟨i, rfl, wJ, -⟩ := info k b hb
      exact funLitA_of dc (fun ha => tdh_static (gu (J b) (hJn b)) ha) wJ (hashD_mapLookup (hashD_map.mp hR) hb) hn')
    (fun k b hb => by
      obtain ⟨i, rfl, wJ, min⟩ := info k b hb
      have hS'' : InvA Nd L N d' exp (J b) (S ++ [(.cons (.integer i) b, .atom "true")]) :=
        ⟨allEmpty_put_arity shape hS.1 i b, fun i' hi' =>
          ⟨freshK_put_arity shape (hS.2 i' (by have := hJn b; omega)).1 i b,
            freshA_put_arity shape (hS.2 i' (by have := hJn b; omega)).2 (Nat.le_of_lt hi') wJ (min i' hi')⟩⟩
      have hF'' : FreshK Nd L N d' (J b) (S ++ [(.cons (.integer i) b, .atom "true")]) :=
        freshK_put_arity shape (hS.2 (J b) (by have := hJn b; omega)).1 i b
      exact ⟨_, _, (he (J b) (hJn b) hS'').mono (by omega), (hd (J b) (hJn b) hS'' hF'').mono (by omega)⟩)
  refine ⟨b, fun M hM => rb M (by omega), ?_⟩
  rw [sb, ← fun_field_empty gcA (C := TDA Nd L N n) (fun h => toA h) ⟨p, R, rfl, ne, bR, kR⟩]
  exact forall_congr' fun w => not_congr (single_gdw gcA w).symm

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp) {d' : Nat}
include g no

/-- The types with arrows of depth `n + 1` are exact under the seen sets of their invariant, when those of the lower
depths are and the arrows of the deep invariant have domains under it. -/
theorem claim_succ (dc : DomClosed N L) {n : Nat} (hn : n + 1 ≤ d') (IH : ∀ j, j ≤ n → ClaimA Nd L N d' exp j) :
    ClaimA Nd L N d' exp (n + 1) := by
  obtain ⟨KA, gcA, -⟩ := gclassA g no d'
  obtain ⟨Kn, gcn, -⟩ := gclassA g no n
  obtain ⟨KB, gcB, -⟩ := gclassA g no (n + 1)
  obtain ⟨KP, pf⟩ := pure_field_exact g no (Nat.le_refl d')
  obtain ⟨K1, fe⟩ := field_exactT g no hn IH
  obtain ⟨K2, ld⟩ := lazy_exactT g no hn IH
  obtain ⟨K4, fx⟩ := fun_exactT g no dc hn IH
  obtain ⟨Kc, hc⟩ := IH n (Nat.le_refl _)
  have hKA := gcA.hK
  have hKB := gcB.hK
  have hKn := gcn.hK
  have shape := gcA.shape
  have toA : ∀ {a}, TDA Nd L N (n + 1) a → TDA Nd L N d' a := fun h => tda_mono hn h
  have toAn : ∀ {a}, TDA Nd L N n a → TDA Nd L N d' a := fun h => tda_mono (by omega) h
  let FP : String → Term → Prop := fun name x => FieldT Nd L N n name x ∧ HashD N (· ∈ L) x
  have upFP : ∀ {name x}, FP name x → FieldT Nd L N d' name x := fun h => fieldT_up (by omega) h.1
  have fpDiff : ∀ {name x y w m}, FP name x → FP name y → 3 ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w := fun hx hy hm run kt =>
    fieldT_diff g gcn hx.1 hy.1 hx.2 hy.2 hm run kt
  have fpInter : ∀ {name x y w m}, FP name x → FP name y → 2 ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/3» (D m) (.atom name) x y = .ok w →
      kept (.atom name, w) = Bool.true → FP name w := fun hx hy hm run kt =>
    fieldT_inter g gcn hx.1 hy.1 hx.2 hy.2 hm run kt
  have liftD : ∀ {A}, DescrT Nd L N n A → DescrT Nd L N d' A := fun sA =>
    (sA.mono_el fun _ h => toAn h).mono_fun fun f => FunA.mono (fun _ h => toAn h) f
  have fieldsOf : ∀ {A}, TDA Nd L N (n + 1) (.map A) → DescrT Nd L N d' A ∧
      ∀ name x, mapLookup A (.atom name) = some x → FP name x := fun {A} hA =>
    ⟨liftD (tda_succ_fields shape hA), fun name x hx =>
      ⟨(tda_succ_fields shape hA).fields name x hx, hashD_mapLookup (hashD_map.mp (tda_hashD hA)) hx⟩⟩
  let K₀ := KP + K1 + K2 + K4 + KA + KB + Kn + Kc + 8
  refine ⟨K₀ + 20, fun S hS => ?_⟩
  have hSn : InvA Nd L N d' exp n S := invA_mono hS (Nat.le_succ n)
  have hFn : FreshK Nd L N d' n S := (hS.2 n (Nat.lt_succ_self n)).1
  have feS : ∀ {name x}, FP name x → ∃ b : Bool, (∀ m, K₀ ≤ m →
      Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) w) := by
    intro name x h
    obtain ⟨fxn, hx⟩ := h
    rcases fieldC_cases fxn with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨b, rb, sb⟩ := pf hS.1 (j := n) hn (Or.inl ⟨rfl, fieldC_bitmap fxn⟩) hx
      exact ⟨b, fun m hm => rb m (by omega), sb⟩
    · obtain ⟨b, rb, sb⟩ := pf hS.1 (j := n) hn (Or.inr (Or.inl ⟨rfl, fieldC_atom fxn⟩)) hx
      exact ⟨b, fun m hm => rb m (by omega), sb⟩
    · obtain ⟨b, rb, sb⟩ := fx hS (fieldC_fun fxn) hx
      exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using rb m (by omega), sb⟩
    all_goals
      obtain ⟨b, rb, sb⟩ := fe hSn hFn fxn (by simp) hx
      exact ⟨b, fun m hm => rb m (by omega), sb⟩
  have ldS : ∀ {name x y}, LazyKey (.atom name) → FP name x → FP name y → ∃ b : Bool, (∀ m, K₀ ≤ m →
      Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp (.map [(.atom name, x)]) v →
        gdw (TDA Nd L N d') Nd exp (.map [(.atom name, y)]) v → False) := fun lz hx hy => by
    obtain ⟨b, rb, sb⟩ := ld hSn hFn lz hx.1 hy.1 hx.2 hy.2
    exact ⟨b, fun m hm => rb m (by omega), sb⟩
  -- unfolding to maps of the fields of depth `n`
  have unfT : ∀ {a}, TDA Nd L N (n + 1) a → ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ TDA Nd L N (n + 1) (.map A) ∧
      ∀ w, gdw (TDA Nd L N d') Nd exp a w ↔ gdw (TDA Nd L N d') Nd exp (.map A) w := by
    intro a ha
    by_cases ta : a = .atom "term"
    · subst ta
      obtain ⟨T, term, -⟩ := unfolded_term_fields
      have uT : ∀ m, 3 ≤ m → Unf (D m) (.atom "term") T := fun m _ => Or.inl ⟨rfl, term⟩
      exact ⟨T, uT, unfA g no ha uT, fun w =>
        ⟨fun _ => (gdw_unfolded_term gcA term w).1, fun _ => (tyBase gcA).den_term w⟩⟩
    · obtain ⟨A, uA, -, eA⟩ := eld_unf gcA (toA ha) ta
      exact ⟨A, uA, unfA g no ha uA, eA⟩
  have emptyS : ∀ {a}, TDA Nd L N (n + 1) a → ∃ b : Bool, (∀ m, K₀ + 3 ≤ m →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ w, ¬gdw (TDA Nd L N d') Nd exp a w) := by
    intro a ha
    rcases ha with ha | ⟨⟨M, rfl, sM⟩, hM⟩
    · obtain ⟨b, rb⟩ := gcn.ops.empty ha S
      exact ⟨b, fun m hm => rb m (by omega), (hc S hSn).1.empty ha rfl (by omega) (rb (Kc + Kn) (by omega))⟩
    · obtain ⟨sM', fM⟩ := fieldsOf (Or.inr ⟨⟨M, rfl, sM⟩, hM⟩)
      refine ⟨bp (∀ w, ¬gdw (TDA Nd L N d') Nd exp (.map M) w), fun m hm => ?_, bp_true⟩
      obtain ⟨b, r, s⟩ := emptyG gcA upFP feS sM' fM (m := m) (by omega)
      rw [r, bool_bp s]
  have sem : ElemSemS (TDA Nd L N (n + 1)) (K₀ + 20) GW (gdw (TDA Nd L N d') Nd exp) (· = S) := {
    term := fun v => (tyBase gcA).den_term v
    inter := fun {a b c m} ha hb hm run v => by
      obtain ⟨c', -, runc', semc⟩ := eld_inter gcA (toA ha) (toA hb)
      have := run.symm.trans (runc' m (by omega)); cases this
      exact semc v
    diff := fun {a b c m} ha hb hm run v => by
      obtain ⟨c', -, runc', semc⟩ := eld_diff gcA (toA ha) (toA hb)
      have := run.symm.trans (runc' m (by omega)); cases this
      exact semc v
    resp := fun he he' c d => gdw_resp gcA (toA he) (toA he') c _ d
    empty := fun {a S' m b} ha hS' hm run => by
      subst hS'
      obtain ⟨bE, rE, sE⟩ := emptyS ha
      have e := (rE m (by omega)).symm.trans run
      have : bE = b := by cases bE <;> cases b <;> simp_all [boolAtom]
      subst this
      exact sE
    inhabited := ⟨⟨.atm .nil, wf_atm _⟩⟩
    sub := fun {a b S' m s} ha hb hS' hm run => by
      rw [hS'] at run
      by_cases tb : b = .atom "term"
      · subst tb
        have r : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a (.atom "term") (.map S) =
            .ok (.atom "true") := by
          rcases gcA.cases (toA ha) with rfl | mn | ⟨A, rfl, sA⟩
          · exact edsub_term_right _ _ (Or.inl rfl)
          · obtain ⟨k, x, S', e⟩ := gcA.shape a mn; rw [e]; exact edsub_node_term _ _
          · exact edsub_term_right _ _ (Or.inr ⟨A, rfl, sA.static⟩)
        rw [r] at run
        have : s = Bool.true := by cases s <;> simp_all [boolAtom]
        subst this
        exact ⟨fun _ w _ => (tyBase gcA).den_term w, fun _ => rfl⟩
      obtain ⟨A, uA, hA, eA⟩ := unfT ha
      obtain ⟨B, uB, hB, eB⟩ := unfT hb
      obtain ⟨sA, fA⟩ := fieldsOf hA
      obtain ⟨sB, fB⟩ := fieldsOf hB
      rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) tb sA.static sB.static] at run
      rw [subG gcA upFP feS fpDiff sA fA fB (m := m) (by omega) run]
      exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩ }
  have jsem : ElemDisjSem (TDA Nd L N (n + 1)) (K₀ + 20) GW (gdw (TDA Nd L N d') Nd exp) (· = S) := by
    refine ⟨fun {a b S' m s} ha hb hS' hm run => ?_⟩
    rw [hS'] at run
    have viaInter : (Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b).bind
        (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c (.map S)) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ v, gdw (TDA Nd L N d') Nd exp a v → gdw (TDA Nd L N d') Nd exp b v → False) := by
      intro r
      obtain ⟨c, hc', runc⟩ := gcB.inter ha hb
      obtain ⟨c', -, runc', semc⟩ := eld_inter gcA (toA ha) (toA hb)
      have : c = c' := by have := (runc m (by omega)).symm.trans (runc' m (by omega)); cases this; rfl
      subst this
      rw [runc m (by omega)] at r
      obtain ⟨bE, rE, sE⟩ := emptyS hc'
      have e := (rE m (by omega)).symm.trans r
      have : bE = s := by cases bE <;> cases s <;> simp_all [boolAtom]
      subst this
      rw [sE]
      exact ⟨fun h v hva hvb => h v ((semc v).mpr ⟨hva, hvb⟩), fun h v hv => h v ((semc v).mp hv).1 ((semc v).mp hv).2⟩
    rcases gcB.cases ha with ea | mn | ⟨A, rfl, -⟩
    · subst ea; rw [disj_seen_nonmap_l _ _ _ (fun X h => by cases h)] at run; exact viaInter run
    · obtain ⟨k, x, S', e⟩ := gcB.shape _ mn
      rw [disj_seen_nonmap_l _ _ _ (fun X h => by rw [e] at h; cases h)] at run; exact viaInter run
    rcases gcB.cases hb with eb | mn | ⟨B, rfl, -⟩
    · subst eb; rw [disj_seen_nonmap_r _ _ _ (fun X h => by cases h)] at run; exact viaInter run
    · obtain ⟨k, x, S', e⟩ := gcB.shape _ mn
      rw [disj_seen_nonmap_r _ _ _ (fun X h => by rw [e] at h; cases h)] at run; exact viaInter run
    obtain ⟨sA, fA⟩ := fieldsOf ha
    obtain ⟨sB, fB⟩ := fieldsOf hb
    exact disjG gcA upFP feS fpInter ldS sA fA sB fB (m := m) (by omega) run
  refine ⟨sem, jsem, fun {a b m s} ha hb hm run => ?_⟩
  obtain ⟨A, uA, hA, eA⟩ := unfT ha
  obtain ⟨B, uB, hB, eB⟩ := unfT hb
  obtain ⟨sA, -⟩ := fieldsOf hA
  obtain ⟨sB, -⟩ := fieldsOf hB
  rw [unf_sub3 _ (uA m (by omega)) (uB m (by omega)) sA.static sB.static] at run
  rw [sem.static_sub (a := .map A) (b := .map B) hA hB rfl hm run]
  exact ⟨fun h w hw => (eB w).mpr (h w ((eA w).mp hw)), fun h w hw => (eB w).mp (h w ((eA w).mpr hw))⟩

/-- The pure types of depth 0, the types with arrows of depth 0, are exact under the seen sets whose pure keys hold no
values. -/
theorem claim_zero : ClaimA Nd L N d' exp 0 := by
  obtain ⟨KE, ex⟩ := pure_exact g no (Nat.le_refl d')
  refine ⟨KE, fun S hS => ?_⟩
  obtain ⟨sem, jsem, gsub⟩ := ex hS.1
  have sub : ∀ {a}, TDA Nd L N 0 a → TDH Nd L N d' a := fun h => tdh_le (Nat.zero_le _) h
  exact ⟨sem.restrict sub, jsem.restrict sub, fun ha hb hm run => gsub (sub ha) (sub hb) hm run⟩

/-- The types with arrows of every depth up to `d'` are exact under the seen sets of their invariant, when the arrows of
the deep invariant have domains under it. -/
theorem claim_all (dc : DomClosed N L) : ∀ n, n ≤ d' → ClaimA Nd L N d' exp n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    cases n with
    | zero => exact claim_zero g no
    | succ n => exact claim_succ g no dc hn fun j hj => ih j (by omega) (by omega)

end

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them such that, with no seen set, the emptiness,
inclusion, `subtype?/3`, and disjointness checks of the types whose function fields are arrows at every depth decide
what values they hold, for the semantics of the types with arrows of any larger depth. -/
theorem arrow_exact_nil {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d d', d ≤ d' → ∃ K,
      ElemSemS (TDA (groupNodes k S A n) L N d) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ElemDisjSem (TDA (groupNodes k S A n) L N d) K GW
        (gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp) (· = []) ∧
      ∀ {a b : Term} {m : Nat} {s : Bool}, TDA (groupNodes k S A n) L N d a → TDA (groupNodes k S A n) L N d b →
        K ≤ m → Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map []) = .ok (boolAtom s) →
        (s = Bool.true ↔ ∀ w, gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp a w →
          gdw (TDA (groupNodes k S A n) L N d') (groupNodes k S A n) nodeExp b w) := by
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨L₀ ++ domLits L₀, N, fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt),
    fun d d' hd => ?_⟩
  obtain ⟨K, h⟩ := claim_all g no dc d hd
  exact ⟨K, h [] (invA_nil d)⟩

end Elixir.STTDescrProofsTest.Nest
