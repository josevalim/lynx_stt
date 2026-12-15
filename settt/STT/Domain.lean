import STT.Syntax

/-!
# The domain of values and evaluation

Values are Elixir-like data, closures, and sets. A set is given Aczel-style by a family
`f : α → D` indexed by a small type `α`. Sets are never inspected by programs: they fail every
runtime test, and no primitive accepts them. They are the objects of mathematics.

Closures capture **program values** only (`PV`: atoms, integers, pairs, closures), which form a
small type. A closure created where a variable holds a set captures the atom `nil` in its place.
So closures have rank 0, and every type of program values, function types included, is a set.
Programs can still pass sets around as arguments and results; they never store them in
closures.
-/

namespace STT

/-- Program values: Elixir's runtime values. Closures capture program values only. -/
inductive PV : Type where
  | atom (a : String)
  | int (n : Int)
  | pair (a b : PV)
  | clo (σ : Nat → PV) (b : Tm)

/-- All values: data, closures, and sets. -/
inductive D : Type 1 where
  | atom (a : String)
  | int (n : Int)
  | pair (a b : D)
  | clo (σ : Nat → PV) (b : Tm)
  | set (α : Type) (f : α → D)

instance : Inhabited D := ⟨.atom "nil"⟩
instance : Inhabited PV := ⟨.atom "nil"⟩

/-- Program values as values. -/
def PV.emb : PV → D
  | .atom a => .atom a
  | .int n => .int n
  | .pair a b => .pair a.emb b.emb
  | .clo σ b => .clo σ b

/-- The program part of a value: a set becomes the atom `nil`. -/
def D.toPV : D → PV
  | .atom a => .atom a
  | .int n => .int n
  | .pair a b => .pair a.toPV b.toPV
  | .clo σ b => .clo σ b
  | .set _ _ => .atom "nil"

@[simp] theorem PV.toPV_emb : ∀ p : PV, p.emb.toPV = p
  | .atom _ | .int _ | .clo _ _ => rfl
  | .pair a b => by simp [PV.emb, D.toPV, toPV_emb a, toPV_emb b]

/-- An environment of program values, as values. -/
def embE (τ : Nat → PV) : Nat → D := fun i => (τ i).emb

/-- The program part of an environment. -/
def toPVE (σ : Nat → D) : Nat → PV := fun i => (σ i).toPV

/-- No sets inside: exactly the program values. -/
def D.setFree : D → Prop
  | .atom _ | .int _ | .clo _ _ => True
  | .pair a b => a.setFree ∧ b.setFree
  | .set _ _ => False

theorem D.emb_toPV : ∀ {v : D}, v.setFree → v.toPV.emb = v
  | .atom _, _ | .int _, _ | .clo _ _, _ => rfl
  | .pair a b, h => by simp only [D.toPV, PV.emb, emb_toPV h.1, emb_toPV h.2]
  | .set _ _, h => h.elim

theorem PV.setFree_emb : ∀ p : PV, p.emb.setFree
  | .atom _ | .int _ | .clo _ _ => trivial
  | .pair a b => ⟨setFree_emb a, setFree_emb b⟩

/-- Extend an environment. -/
def cons {α : Type _} (u : α) (σ : Nat → α) : Nat → α
  | 0 => u
  | n + 1 => σ n

infixr:67 " ⊳ " => cons

@[simp] theorem cons_zero {α : Type _} (u : α) (σ : Nat → α) : (u ⊳ σ) 0 = u := rfl
@[simp] theorem cons_succ {α : Type _} (u : α) (σ : Nat → α) (n : Nat) : (u ⊳ σ) (n + 1) = σ n := rfl

def Test.check : Test → D → Bool
  | .any, _ => true
  | .atom a, .atom b => a == b
  | .atoms, .atom _ => true
  | .int, .int _ => true
  | .prod s t, .pair v w => s.check v && t.check w
  | .fn, .clo _ _ => true
  | .or s t, v => s.check v || t.check v
  | .not t, v => !t.check v
  | _, _ => false

/-- Data: atoms, integers and pairs of data. -/
def D.isData : D → Bool
  | .atom _ | .int _ => true
  | .pair v w => v.isData && w.isData
  | _ => false

/-- Structural equality of data. -/
def D.dataEq : D → D → Bool
  | .atom a, .atom b => a == b
  | .int m, .int n => m == n
  | .pair a b, .pair c d => a.dataEq c && b.dataEq d
  | _, _ => false

def D.ofBool (b : Bool) : D := .atom (if b then "true" else "false")

def primOp : Prim → D → D → Option D
  | .add, .int m, .int n => some (.int (m + n))
  | .sub, .int m, .int n => some (.int (m - n))
  | .mul, .int m, .int n => some (.int (m * n))
  | .lt, .int m, .int n => some (.ofBool (decide (m < n)))
  | .le, .int m, .int n => some (.ofBool (decide (m ≤ n)))
  | .eqv, v, w => if v.isData && w.isData then some (.ofBool (v.dataEq w)) else none
  | _, _, _ => none

/-- Big-step call-by-value evaluation in an environment. -/
inductive Eval : (Nat → D) → Tm → D → Prop where
  | var (σ : Nat → D) (i : Nat) : Eval σ (.var i) (σ i)
  | atom (σ : Nat → D) (a : String) : Eval σ (.atom a) (.atom a)
  | int (σ : Nat → D) (n : Int) : Eval σ (.int n) (.int n)
  | pair {σ a b v w} : Eval σ a v → Eval σ b w → Eval σ (.pair a b) (.pair v w)
  | fst {σ a v w} : Eval σ a (.pair v w) → Eval σ (.fst a) v
  | snd {σ a v w} : Eval σ a (.pair v w) → Eval σ (.snd a) w
  | fix (σ : Nat → D) (b : Tm) : Eval σ (.fix b) (.clo (toPVE σ) b)
  | app {σ f a τ b u w} : Eval σ f (.clo τ b) → Eval σ a u → Eval (u ⊳ .clo τ b ⊳ embE τ) b w →
      Eval σ (.app f a) w
  | caseT {σ e t e₁ e₂ v w} : Eval σ e v → t.check v = true → Eval σ e₁ w →
      Eval σ (.case e t e₁ e₂) w
  | caseF {σ e t e₁ e₂ v w} : Eval σ e v → t.check v = false → Eval σ e₂ w →
      Eval σ (.case e t e₁ e₂) w
  | prim {σ p a b A B w} : Eval σ a A → Eval σ b B → primOp p A B = some w →
      Eval σ (.prim p a b) w

/-- Applying a closure to an argument. -/
def Apply : D → D → D → Prop
  | .clo τ b, u, w => Eval (u ⊳ .clo τ b ⊳ embE τ) b w
  | _, _, _ => False

theorem Eval.det {σ : Nat → D} {t : Tm} {v : D} (h : Eval σ t v) : ∀ {w}, Eval σ t w → v = w := by
  induction h with
  | var | atom | int | fix => intro w h'; cases h'; rfl
  | pair _ _ iha ihb => intro w h'; cases h' with | pair ha hb => rw [iha ha, ihb hb]
  | fst _ ih => intro w h'; cases h' with | fst ha => cases ih ha; rfl
  | snd _ ih => intro w h'; cases h' with | snd ha => cases ih ha; rfl
  | app _ _ _ ihf iha ihb =>
    intro w h'
    cases h' with
    | app hf ha hb => cases ihf hf; cases iha ha; exact ihb hb
  | caseT _ hc _ ihe ih₁ =>
    intro w h'
    cases h' with
    | caseT _ _ h₁ => exact ih₁ h₁
    | caseF he hc' _ => cases ihe he; simp [hc] at hc'
  | caseF _ hc _ ihe ih₂ =>
    intro w h'
    cases h' with
    | caseT he hc' _ => cases ihe he; simp [hc] at hc'
    | caseF _ _ h₂ => exact ih₂ h₂
  | prim _ _ hp iha ihb =>
    intro w h'
    cases h' with
    | prim ha hb hp' => cases iha ha; cases ihb hb; rw [hp] at hp'; cases hp'; rfl

theorem Apply.det {f u v w : D} (h : Apply f u v) (h' : Apply f u w) : v = w := by
  cases f <;> simp only [Apply] at h h'
  exact h.det h'

end STT
