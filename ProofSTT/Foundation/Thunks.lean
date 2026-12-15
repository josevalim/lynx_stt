import ProofSTT.Foundation.InductiveCalls
import ProofSTT.Foundation.Demand

/-!
Length of a chain of delayed computations. Each link can be an
arbitrary executable closure. No decrease of the code, the argument
or the captured environment is required. Self-application implements
recursion and the smaller input type justifies the recursive call.
-/
namespace ProofSTT.Foundation.Thunks
open T D
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def link := T.join .nil (.total .nil (.var 0))
def chain := link.mu

def body := Expr.ifNil (.var 0) .nil (.cons .nil
  (.app (.app (.var 1) (.var 1)) (.app (.var 0) .nil)))
def gen := Val.closure (.lam body) []
def count := Val.closure body [gen]

/-- An annotation, erased to the actual body before checking. -/
def plan := Plan.ifNil (.var 0) .nil (.cons .nil
  (.app (.app (.var 1) (.var 1) (.lit count)) (.app (.var 0) .nil (.var 1)) .nat))

theorem erasure : plan.erase = body := rfl
theorem positive : link.positive := rfl

def tail {Γ x a} (u : D Γ x (.join .nil a)) (v : D Γ x (.neg .nil)) : D Γ x a :=
  (u.both v).trans (law (.meet (.join .nil (.var 0)) (.neg .nil)) (.var 0) [a])

def step : D [(.lit count,.pi (.var 0) .nat),(.var 0,chain)] (.lit count) (.pi link .nat) := by
  apply program link plan [gen]
  · exact piMono (refl _) (D.fold natBody)
  · exact .cons (fresh _ _) (.cons ((hyp 3).trans (piTotal (.var 1) .nat))
      (.cons (read (D.returns 2 gen gen count))
        (.cons (tail (hyp 2) (hyp 0)) .nil)))

def verified : D [] (.lit count) (.pi chain .nat) :=
  recursive link (.lit count) .nat
    ((D.returns 3 count .nil .nil (by decide)).read.projectL.trans (close (.call .kind) rfl))
    step

def total : D [] (.lit count) (.total chain .nat) := verified.trans (piTotal chain .nat)

def selfBody := Expr.app (.var 1) (.var 1)
def spin := Val.closure selfBody [.closure (.lam selfBody) []]

def cyclic : D [] truth (divergesAt (.lit count) (.lit spin)) :=
  cycle 5 0 4 count spin

def oneLink := Val.closure .nil []
def twoLinks := Val.closure (.var 1) [oneLink]
def computes : D [] truth (returns (.lit count) (.lit twoLinks) (.lit (encode 2))) :=
  D.returns 12 count twoLinks (encode 2)

/-- Count successful forces before reaching the empty list. -/
inductive Length : Val → Nat → Prop where
  | nil : Length .nil 0
  | more {x y n} : (Cmd.call x .nil).Runs y → Length y n → Length x (n+1)

theorem nonempty {x y : Val} (k : (Cmd.call x .nil).Runs y) : Cmd.isNil x = false := by
  have h := ordinary.success_callable k
  cases x <;> first | rfl | contradiction

theorem unfold_run (n : Nat) (x : Val) (h : Cmd.isNil x = false) :
    Cmd.run (n+7) (.call count x) =
      (Cmd.run (n+2) (.call x .nil)).bind (fun y =>
        (Cmd.run (n+3) (.call count y)).bind fun z => some (.cons .nil z)) := by
  change Cmd.run (n+5) (.eval [x,gen] (if Cmd.isNil x then .nil else _)) = _
  rw [h]
  change ((Cmd.run (n+2) (.call x .nil)).bind (fun y => Cmd.run (n+3) (.call count y))).bind _ = _
  cases Cmd.run (n+2) (.call x .nil) <;> rfl

theorem computes_length {x n} (p : Length x n) :
    (Cmd.call count x).Runs (encode n) := by
  induction p with
  | nil => exact ⟨3,rfl⟩
  | more k _ ih =>
    have h := nonempty k
    obtain ⟨a,u⟩ := k
    obtain ⟨b,v⟩ := ih
    refine ⟨a+b+7,?_⟩
    rw [unfold_run _ _ h,Cmd.mono (show a ≤ a+b+2 by omega) u]
    exact congrArg (fun z => z.bind (fun w => some (Val.cons .nil w)))
      (Cmd.mono (show b ≤ a+b+3 by omega) v)

theorem success_length {x y} (p : (Cmd.call count x).Runs y) :
    ∃ n, Length x n ∧ y = encode n := by
  obtain ⟨n,k⟩ := p
  have h := Cmd.mono (show n ≤ n+6 by omega) k
  clear k
  induction n generalizing x y with
  | zero =>
    cases x <;> first | contradiction | (cases h; exact ⟨0,.nil,rfl⟩)
  | succ n ih =>
    by_cases q : x = .nil
    · subst x; cases h; exact ⟨0,.nil,rfl⟩
    have d : Cmd.isNil x = false := by cases x <;> first | rfl | contradiction
    rw [show n.succ+6 = n+7 by rfl,unfold_run _ _ d,Option.bind_eq_some_iff] at h
    obtain ⟨z,u,h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨w,v,e⟩ := h
    cases e
    obtain ⟨n,k,rfl⟩ := ih (Cmd.mono (by omega) v)
    exact ⟨n+1,.more ⟨_,u⟩ k,rfl⟩

theorem graph (x y) : (Cmd.call count x).Runs y ↔ ∃ n, Length x n ∧ y = encode n :=
  ⟨success_length,by rintro ⟨_,k,rfl⟩; exact computes_length k⟩

variable (ρ : Model)

theorem length_in {x n} (p : Length x n) : chain.den ρ x := by
  induction p with
  | nil => exact T.fold ρ positive _ (.inl rfl)
  | more k _ ih =>
    apply T.fold ρ positive
    right
    apply (total_iff ρ .nil chain _).mpr
    exact ⟨ordinary.success_callable k,by rintro _ rfl; exact ⟨_,k,ih⟩⟩

theorem domain : successfulDomain count = chain.den ρ := by
  apply Ty.ext
  · rintro x ⟨y,h⟩
    obtain ⟨n,p,_⟩ := success_length h
    exact length_in _ p
  · intro x m
    have h := total.proves.valid ρ (by simp [Satisfies]) count rfl
    obtain ⟨y,k,_⟩ := ((total_iff ..).mp h).2 x m
    exact ⟨_,k⟩

theorem exact : (T.meet (T.success chain .nat) chain.totality).den ρ count :=
  (T.exact_domain ..).mpr ⟨total.proves.valid ρ (by simp [Satisfies]) count rfl,domain ρ⟩

theorem spin_returns : (Cmd.call spin .nil).Runs spin := ⟨4,rfl⟩

theorem rejects_spin : ¬chain.den ρ spin := by
  have d := (T.diverges_iff ρ (eval_lit ..) (eval_lit ..)).mp
    (cyclic.proves.valid ρ (by simp [Satisfies]) .nil rfl)
  rw [← domain]
  exact ((Execution.diverges_iff _).mp d).2

end ProofSTT.Foundation.Thunks
