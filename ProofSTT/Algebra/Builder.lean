import ProofSTT.Algebra.Scope

/-!
Binder notation for describing larger relations in the object language.
Each builder produces ordinary well-scoped syntax at every depth. Its
arguments are syntax, including the arguments of binder callbacks.
A closed result no longer contains any Lean functions.
-/
namespace ProofSTT.Algebra
open Ty

structure Builder where
  run : Nat → T
  scope : ∀ n, (run n).scopedAt n

namespace Builder
variable (a b : Builder) (n i : Nat) (ρ : Model) (x : Val)

def closed := a.run 0

def eval := (a.run n).den ρ

def literal (t : T) (h : t.scopedAt 0) : Builder :=
  ⟨fun _ => t, Arithmetic.weaken h⟩

def nil := literal .nil rfl
def atom (s : String) := literal (.atom s) rfl
def nat := literal T.nat (T.scoped_nat _)

/-- Levels turn into de Bruijn indices at the final use site.
A level used outside its scope gives the empty type. -/
def level (i : Nat) : Builder :=
  ⟨fun n => if i < n then .var (n-i-1) else .bot,by
    intro n
    split
    · simp [T.scopedAt]; omega
    · rfl⟩

def neg : Builder := ⟨fun n => .neg (a.run n),a.scope⟩
def and : Builder := ⟨fun n => .meet (a.run n) (b.run n),by
  intro n; simp [T.scopedAt,a.scope,b.scope]⟩
def or : Builder := ⟨fun n => .join (a.run n) (b.run n),by
  intro n; simp [T.scopedAt,a.scope,b.scope]⟩
def imp : Builder := or (neg a) b
def iff : Builder := and (imp a b) (imp b a)
def incl : Builder := ⟨fun n => T.inc (a.run n) (b.run n),fun n => T.scoped_inc (a.scope n) (b.scope n)⟩
def eq : Builder := ⟨fun n => T.eqv (a.run n) (b.run n),fun n => T.scoped_eqv (a.scope n) (b.scope n)⟩
def pair : Builder := ⟨fun n => .prod (a.run n) (b.run n),by
  intro n; simp [T.scopedAt,a.scope,b.scope]⟩

def arrow : Builder := ⟨fun n => .arr (a.run n) (b.run n),by
  intro n; simp [T.scopedAt,a.scope,b.scope]⟩

variable (f : Builder → Builder)

def all : Builder := ⟨fun n => .all ((f (level n)).run (n+1)),
  fun n => (f (level n)).scope (n+1)⟩
def ex : Builder := neg (all (fun u => neg (f u)))
def every : Builder := ⟨fun n => T.every T.top ((f (level n)).run (n+1)),
  fun n => T.scoped_every rfl ((f (level n)).scope (n+1))⟩
def some : Builder := neg (every (fun u => neg (f u)))
def collect : Builder := ⟨fun n => T.collect ((f (level n)).run (n+1)),by
  intro n
  have h := (f (level n)).scope (n+1)
  simp [T.collect,T.someVal,T.bounded,T.single,T.inc,T.top,T.ex,T.scopedAt,T.up,T.rename,h]⟩

theorem closed_scope : a.closed.scopedAt 0 := a.scope _
theorem closed_den : a.closed.den ρ = a.eval 0 ρ := rfl
theorem literal_den {t : T} (h : t.scopedAt 0) : (literal t h).eval n ρ = t.den ρ := rfl
theorem nil_den : nil.eval n ρ = one .nil := rfl
theorem atom_den (s : String) : (atom s).eval n ρ = one (.atom s) := rfl
theorem nat_den : nat.eval n ρ x ↔ ∃ k, x = T.encode k := T.nat_den ρ x
theorem level_den : (level i).eval n ρ = if i < n then ρ (n-i-1) else empty := by
  simp only [eval,level]
  split <;> rfl
theorem neg_den : (neg a).eval n ρ x ↔ ¬ a.eval n ρ x := Iff.rfl
theorem and_den : (and a b).eval n ρ x ↔ a.eval n ρ x ∧ b.eval n ρ x := Iff.rfl
theorem or_den : (or a b).eval n ρ x ↔ a.eval n ρ x ∨ b.eval n ρ x := Iff.rfl
theorem imp_den : (imp a b).eval n ρ x ↔ (a.eval n ρ x → b.eval n ρ x) :=
  T.den_imp ρ (a.run n) (b.run n) x
theorem iff_den : (iff a b).eval n ρ x ↔ (a.eval n ρ x ↔ b.eval n ρ x) := by
  rw [iff,and_den,imp_den,imp_den]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem incl_den : (incl a b).eval n ρ x ↔ a.eval n ρ ⊑ b.eval n ρ :=
  T.den_inc ρ (a.run n) (b.run n) x
theorem eq_den : (eq a b).eval n ρ x ↔ a.eval n ρ = b.eval n ρ :=
  T.den_eqv ρ (a.run n) (b.run n) x
theorem pair_den : (pair a b).eval n ρ = Algebra.pair (a.eval n ρ) (b.eval n ρ) := rfl
theorem arrow_den : (arrow a b).eval n ρ = contract (a.eval n ρ) (b.eval n ρ) := rfl
theorem all_den : (all f).eval n ρ x ↔ ∀ X, (f (level n)).eval (n+1) (push X ρ) x := Iff.rfl
theorem ex_den : (ex f).eval n ρ x ↔ ∃ X, (f (level n)).eval (n+1) (push X ρ) x := T.den_ex ρ ((f (level n)).run (n+1)) x
theorem every_den : (every f).eval n ρ x ↔ ∀ v, (f (level n)).eval (n+1) (push (one v) ρ) x := by
  simp only [eval,every,T.den_every,T.den_top,any,true_implies]
theorem some_den : (some f).eval n ρ x ↔ ∃ v, (f (level n)).eval (n+1) (push (one v) ρ) x := by
  simp [some,neg_den,every_den]
theorem collect_den : (collect f).eval n ρ x ↔ (f (level n)).eval (n+1) (push (one x) ρ) x :=
  T.den_collect ρ ((f (level n)).run (n+1)) x

theorem one_inj {x y : Val} : one x = one y ↔ x = y :=
  ⟨fun h => (show one y x by rw [← h]; rfl),congrArg _⟩

end Builder
end ProofSTT.Algebra
