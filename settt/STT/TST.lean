import STT.ProvLib

/-!
# Simple type theory

Russell's simple theory of types (TST), the set-theoretic presentation of higher-order logic:
variables have levels; level-0 objects are individuals and level-`n+1` objects are sets of
level-`n` objects. Formulas are built from `x ∈ y`, `x = y`, a successor relation on
individuals (for the axiom of infinity), `⊥`, `→` and `∀` at a level. The axioms are
extensionality, the comprehension schema, and Peano's axioms for successor, which make the
individuals Dedekind-infinite. The proof system is classical natural deduction.

The translation into the core is structural: level `n` becomes the type `lvl n`, `∈` becomes
membership in `el`, `=` becomes singleton overlap, and quantifiers become `⋂`. Substitution in
TST only replaces variables by variables, so it is renaming in the core.
-/

namespace STT.TST

inductive Fm where
  | mem (x y : Nat)
  | eq (x y : Nat)
  /-- `y` is the successor of `x`, for individuals. -/
  | suc (x y : Nat)
  | bot
  | imp (φ ψ : Fm)
  /-- `∀` at level `n`; binds variable `0`. -/
  | all (n : Nat) (φ : Fm)
  deriving DecidableEq, Repr

namespace Fm

def rename (r : Nat → Nat) : Fm → Fm
  | mem x y => mem (r x) (r y)
  | eq x y => eq (r x) (r y)
  | suc x y => suc (r x) (r y)
  | bot => bot
  | imp φ ψ => imp (φ.rename r) (ψ.rename r)
  | all n φ => all n (φ.rename (Ty.up r))

def shift (φ : Fm) : Fm := φ.rename Nat.succ
def inst (φ : Fm) (x : Nat) : Fm := φ.rename (Ty.instVar x)
def neg (φ : Fm) : Fm := imp φ bot
def and (φ ψ : Fm) : Fm := neg (imp φ (neg ψ))
def iff (φ ψ : Fm) : Fm := and (imp φ ψ) (imp ψ φ)
def ex (n : Nat) (φ : Fm) : Fm := neg (all n (neg φ))

end Fm

/-! ## Axioms -/

/-- Extensionality at level `n + 1`. -/
def extAx (n : Nat) : Fm := .all (n + 1) (.all (n + 1) (.imp (.all n (.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

/-- Comprehension at level `n + 1` for `φ`, whose variable `0` is the member and whose other
variables are parameters. -/
def comprAx (n : Nat) (φ : Fm) : Fm := .ex (n + 1) (.all n (.iff (.mem 0 1) (φ.rename (Ty.up Nat.succ))))

def sucTotal : Fm := .all 0 (.ex 0 (.suc 1 0))
def sucFun : Fm := .all 0 (.all 0 (.all 0 (.imp (.suc 2 1) (.imp (.suc 2 0) (.eq 1 0)))))
def sucInj : Fm := .all 0 (.all 0 (.all 0 (.imp (.suc 2 0) (.imp (.suc 1 0) (.eq 2 1)))))
def zeroAx : Fm := .ex 0 (.all 0 (.neg (.suc 0 1)))

/-! ## Proofs -/

/-- Natural deduction. `Pf Δ H φ`: the variables have levels `Δ`, the hypotheses are `H`. -/
inductive Pf : List Nat → List Fm → Fm → Prop where
  | hyp {Δ H φ} : φ ∈ H → Pf Δ H φ
  | impI {Δ H φ ψ} : Pf Δ (φ :: H) ψ → Pf Δ H (.imp φ ψ)
  | impE {Δ H φ ψ} : Pf Δ H (.imp φ ψ) → Pf Δ H φ → Pf Δ H ψ
  | byContra {Δ H φ} : Pf Δ (φ.neg :: H) .bot → Pf Δ H φ
  | allI {Δ H n φ} : Pf (n :: Δ) (H.map Fm.shift) φ → Pf Δ H (.all n φ)
  | allE {Δ H n φ x} : Pf Δ H (.all n φ) → Δ[x]? = some n → Pf Δ H (φ.inst x)
  | eqRefl {Δ H} (x : Nat) : Pf Δ H (.eq x x)
  | eqSubst {Δ H x y} (φ : Fm) : Pf Δ H (.eq x y) → Pf Δ H (φ.inst x) → Pf Δ H (φ.inst y)
  | ext {Δ H} (n : Nat) : Pf Δ H (extAx n)
  | compr {Δ H} (n : Nat) (φ : Fm) : Pf Δ H (comprAx n φ)
  | sucTotal {Δ H} : Pf Δ H sucTotal
  | sucFun {Δ H} : Pf Δ H sucFun
  | sucInj {Δ H} : Pf Δ H sucInj
  | zero {Δ H} : Pf Δ H zeroAx

/-! ## Translation -/

/-- The objects of level `n`: data at level `0`, then sets of objects of the level below. -/
def lvl : Nat → Ty
  | 0 => Ty.rank 0
  | n + 1 => .big (.univ n) (.and (.sing 0) (.le (.el 0) (lvl n)))

def Fm.tr : Fm → Ty
  | .mem x y => .mem x (.el y)
  | .eq x y => eqP x y
  | .suc x y => .mem y (.prod (.atom "s") (.sing x))
  | .bot => .empty
  | .imp φ ψ => .or (.not φ.tr) ψ.tr
  | .all n φ => (lvl n).all φ.tr

def conj : List Ty → Ty
  | [] => .any
  | A :: As => .and A (conj As)

def ctxOf (Δ : List Nat) : Ctx := Δ.map lvl

/-! ## Syntactic lemmas -/

theorem lvl_rename (n : Nat) : ∀ r, (lvl n).rename r = lvl n := by
  induction n with
  | zero => intro r; rfl
  | succ n ih => intro r; simp only [lvl, Ty.rename, Ty.and, Ty.le, Ty.ne, Ty.diff, Ty.any, ih]; rfl

theorem tr_rename (φ : Fm) : ∀ r, (φ.rename r).tr = φ.tr.rename r := by
  induction φ with
  | mem | eq | suc | bot => intro r; rfl
  | imp φ ψ ihφ ihψ => intro r; simp only [Fm.rename, Fm.tr, Ty.rename, ihφ, ihψ]
  | all n φ ih =>
    intro r
    simp only [Fm.rename, Fm.tr, Ty.all, Ty.rename, ih, lvl_rename]

theorem conj_rename (L : List Ty) (r : Nat → Nat) : (conj L).rename r = conj (L.map (Ty.rename r)) := by
  induction L with
  | nil => rfl
  | cons A L ih => simp only [conj, List.map_cons, ← ih]; rfl

theorem lookup_ctxOf : ∀ (Δ : List Nat) (x n : Nat), Δ[x]? = some n → lookup (ctxOf Δ) x = lvl n
  | [], _, _, h => by simp at h
  | m :: Δ, 0, n, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp only [ctxOf, List.map_cons, lookup, Ty.shift, lvl_rename]
  | _ :: Δ, x + 1, n, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [ctxOf, List.map_cons, lookup]
    rw [show lookup (List.map lvl Δ) x = lvl n from lookup_ctxOf Δ x n h, Ty.shift, lvl_rename]

theorem Ty.isProp_rename (A : Ty) : ∀ r, (A.rename r).isProp = A.isProp := by
  induction A with
  | or A B iha ihb => intro r; simp only [Ty.rename, Ty.isProp, iha, ihb]
  | not A ih => intro r; simp only [Ty.rename, Ty.isProp, ih]
  | big A B _ ihb => intro r; simp only [Ty.rename, Ty.isProp, ihb]
  | prod | arr | mu => intro r; rfl
  | _ => intro r; rfl

theorem tr_isProp (φ : Fm) : φ.tr.isProp = true := by
  induction φ with
  | mem | eq | suc | bot => rfl
  | imp φ ψ _ ihψ => simp only [Fm.tr, Ty.isProp, ihψ, Bool.and_true]; exact (by assumption)
  | all n φ ih => simp only [Fm.tr, Ty.all, Ty.isProp, ih]

theorem conj_isProp : ∀ L : List Ty, (∀ A ∈ L, A.isProp = true) → (conj L).isProp = true
  | [], _ => rfl
  | A :: L, h => by
    simp only [conj, Ty.and, Ty.isProp, h A List.mem_cons_self,
      conj_isProp L fun B hB => h B (List.mem_cons_of_mem _ hB), Bool.and_self]

theorem pv_conj (v : Ty → Prop) : ∀ L : List Ty, (conj L).pv v ↔ ∀ A ∈ L, A.pv v
  | [] => by simp [conj]
  | A :: L => by simp [conj, pv_conj v L]

end STT.TST
