import ProofSTT.Algebra

open ProofSTT ProofSTT.Algebra

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- Reduction by Lean's kernel, without native_decide or the external executable.
example : examples.all (fun (_, c) => c.check) = true := by decide +kernel

example : (T.all (.prod (.var 1) (.var 0))).inst (.var 0) =
    .all (.prod (.var 1) (.var 0)) := by decide

example : (T.all (.arr (.var 1) (.var 0))).positive = false := by decide
example : (T.all (.arr (.var 0) (.var 1))).positive = true := by decide
example : (T.neg (T.neg (.var 0))).positive = true := by decide

example : Signature.check 0 [⟨"tag",.nil⟩,⟨"tag",.nil⟩] = false := by decide
example : Signature.check 1 [⟨"bad",.var 2⟩] = false := by decide
example : (Universe.stage 1).codes.scopedAt 0 = true := by decide +kernel
example : (Universe.stage 1).decoder.scopedAt 0 = true := by decide +kernel
example : Program.involutive.scopedAt 0 = true := by decide +kernel
example : (T.call .nil .nil).scopedAt 0 = true := by decide

example : Certificate.check ⟨.var 0,.var 0,[.refl]⟩ = false := by decide
example : Certificate.check ⟨.nil,.nil,[.refl,.refl]⟩ = false := by decide
example : Certificate.check ⟨T.top,T.imp .nil .bot,[.intro,.bool 10]⟩ = false := by decide

def bad : T := .neg (.var 0)
example : Certificate.check ⟨bad.mu,bad.inst bad.mu,[.unroll bad,.refl]⟩ = false := by decide
example : Certificate.check ⟨bad.inst bad.mu,bad.mu,[.fold bad,.refl]⟩ = false := by decide
example : Certificate.check ⟨.lam (.var 0),.arr .nil .nil,[.compute 1]⟩ = false := by decide

example (ρ : Model) : (Vector.vec T.top (T.numeral 3)).den ρ = lists.vec Ty.any 3 := by
  rw [Vector.correct,T.den_top]

example (x y : Val) :
    Program.rev.run (Program.encodeList [x,y]) = Program.encodeList [y,x] := by
  rw [Program.run_rev]
  rfl

example (ρ : Model) : (Arithmetic.translate Arithmetic.induction).den ρ .nil :=
  Certificate.sound Arithmetic.induction_checked ρ _ (fun h => h)

example (p : Algebra.Arithmetic.Formula) :
    Upper.TrueInNat (Upper.query false T.top (Algebra.Arithmetic.translate p)) ↔ Upper.TrueInNat p :=
  Upper.round_trip p
example (p : Algebra.Arithmetic.Formula) :
    Upper.TrueInNat (Upper.query true Algebra.Guarded.observer (Upper.guardedTarget p)) ↔
      Upper.TrueInNat p := Upper.guarded_round_trip p
example (ρ : Model) : ∃ t : T, t.scopedAt 0 ∧
    ∀ x, Cantor.row ((Algebra.Universe.stage 1).decoder.den ρ) x ≠ t.den ρ :=
  Limits.no_self_universe ρ (by decide +kernel)

namespace ProofSTT.Algebra.Math

#guard Sorting.sort [5,1,1,4,0,9,0] == [0,0,1,1,4,5,9]
#guard Sorting.sort [] == []

example : Theorem Euclid.statement := Euclid.correctness
example : Theorem Cuts.lub := Cuts.complete
example : Theorem Structures.F₂.existsField := Structures.F₂.consistent

namespace Lambda
def redex : Expr := .app (.lam (.var 0)) .nil
example : Typed .nil redex .nil :=
  .app (.lam .unit (.var .here)) .unit
example : Step redex .nil := .beta .unit .hit
example : Typed .nil (.app .nil .nil) .nil → False := by
  intro t
  cases t with
  | app f _ => cases f
example : Theorem statement := safety
end Lambda
end ProofSTT.Algebra.Math

namespace ProofSTT.Algebra
open Ty

example {a b : T} (u : a.scopedAt 0) (v : b.scopedAt 0) (ρ : Static.Assignment) :
    Static.Observer.E .observer ρ ⊑ Static.Observer.E (Static.Observer.lower a b) ρ ↔
      Upper.ValidInclusion a b := Static.Observer.lower_iff u v ρ

example (p : Arithmetic.Formula) : (Comprehension.certificate p).check = true :=
  Comprehension.accepted p

example (rs : List Rule) : Certificate.check ⟨Limits.delta,Limits.avoidsSelf,rs⟩ = false :=
  Limits.incomplete.2.2.2 rs

example : Certificate.check ⟨.nil,.nil,[.schema (.var 0) (.var 0) [.nil],.refl]⟩ = true := by decide
example : Certificate.check ⟨.nil,.atom "other",[.schema (.var 0) (.var 0) [.nil],.refl]⟩ = false :=
  by decide

-- Schema instantiation cannot turn a local fact about a particular variable
-- into a global fact about all variables.
example : Certificate.check ⟨T.top,.all (T.imp (T.inc (.var 0) .bot) (T.inc .nil .bot)),
    [.allR,.intro,.reflect .nil .bot,.schema (.var 0) .bot [.nil],.read,.hyp 0]⟩ = false := by decide

namespace Static

def emptyGraph := Value.graph .nil
def badEdge := Value.graph (.add (.val .nil) .marker .nil)
def universal := Value.graph (.add .marker (.val .nil) .nil)
def diagonal : Form := .all (.join (.prod (.var 0) (.var 0))
  (.prod (.neg (.var 0)) (.neg (.var 0))))
def natural : Form := .join .nil (.prod .nil (.var 0))
def negative : Form := .prod .nil (.neg (.var 0))

#guard (Form.arr .nil .bot).member emptyGraph
#guard !(Form.arr .nil .bot).member badEdge
#guard (Form.arr .bot .bot).member badEdge
#guard !(Form.arr .bot .bot).member universal
#guard (Form.arr .bot .nil).member universal
#guard (Form.arr (Form.arr .nil .bot) .nil).member
  (.graph (.add (.val emptyGraph) (.val .nil) .nil))
#guard diagonal.member (.pair emptyGraph emptyGraph)
#guard !diagonal.member (.pair .nil emptyGraph)
#guard natural.least.member (.pair .nil .nil)
#guard !natural.least.member (.pair .observer .nil)
#guard natural.guarded.member (.pair .nil (.pair .nil .nil))
#guard negative.guards 0
#guard negative.guarded.member (.pair .nil .nil)
#guard !negative.guarded.member (.pair .nil (.pair .nil .nil))
#guard !((Form.neg (.var 0)).guards 0)
#guard !(Observer.identify.member emptyGraph)
#guard !(Observer.identify.member universal)
#guard !(Observer.identify.member .observer)
#guard Observer.simple 0 Observer.identify
#guard !Observer.identify.ordinary
#guard !(Observer.simple 0 .observer)
#guard Observer.feedback.guards 0

def nested : Form := .neg (.arr (.arr .nil .bot) (.prod (.atom "x") .nil))
example (ρ σ : Assignment) :
    nested.den ρ ⊑ Form.nil.den ρ ↔ Observer.E nested σ ⊑ Observer.E .nil σ :=
  Observer.conservative rfl rfl ρ σ
example (ρ : Assignment) : ¬ ∃ X, X = Observer.E Observer.feedback (push X ρ) :=
  (Observer.guarded_failure ρ).2.2

#guard refutes (.arr .bot .bot) .bot (code emptyGraph)
#guard enumerate (code (.atom "λ🐈")) == .atom "λ🐈"
#guard enumerate (code (.pair badEdge universal)) == .pair badEdge universal

example (ρ : Assignment) : natural.guarded.den ρ = natural.least.den ρ := by
  apply guarded_eq_least ρ rfl
  intro A B sub v h
  rcases h with m | m
  · exact .inl m
  · right
    cases v <;> try contradiction
    exact ⟨m.1,sub _ m.2⟩

end Static
end ProofSTT.Algebra

namespace ProofSTT.Algebra
-- Annotation mismatches, forged casts, an unreachable-branch claim about
-- a reachable branch, and attempts to bypass the list-step proof.
example : Certificate.check ⟨.lam .nil,.arr .nil .nil,
    [.program .nil (.var 0),.refl]⟩ = false := by decide
example : Certificate.check ⟨.lam (.var 2),.arr .nil .nil,
    [.program .nil (.var 2),.refl]⟩ = false := by decide
example : Certificate.check ⟨.lam .nil,.arr .nil (.atom "x"),
    [.program .nil (.cast .nil (.atom "x")),.refl,.refl]⟩ = false := by decide
example : Certificate.check ⟨.lam (.ifNil (.var 0) .nil (.atom "x")),.arr .nil (.atom "x"),
    [.program .nil (.select (.var 0) false (.atom "x") .nil),.refl,.refl]⟩ = false := by decide
example : Certificate.check ⟨.lam (.recList .nil (.atom "x")),.arr .nil (.arr T.nat .nil),
    [.program .nil (.recList .nil .nil .nil (.atom "x")),.refl,.refl]⟩ = false := by decide
end ProofSTT.Algebra

namespace ProofSTT.Algebra
-- The long proof has an acceptance theorem by composition. This also
-- exercises execution and reference expansion on the generated stream.
example : Reversal.certificate.check = true := Reversal.accepted
example : Reversal.certificate.rhs = Program.involutive := rfl
#guard (Bundle.pack Reversal.certificate).check
#guard !(Bundle.mk #[.neg (.var 0)] ⟨.var 0,.var 0,[.refl]⟩).check
#guard !(Bundle.mk #[.nil] ⟨.var 1,.var 1,[.refl]⟩).check
example : Certificate.check ⟨T.top,.all (T.eqv (.var 0) (.var 0)),
    [.allR,.reduce 1 (.var 0) (.var 0)]⟩ = false := by decide
example : Certificate.check ⟨T.top,.all (T.single (.var 0)),
    [.allR,.singletonOf (.var 0),.bool 64]⟩ = false := by decide
example : Certificate.check ⟨.nil,.atom "other",
    [.component .bot false,.bool 8,.bool 8]⟩ = false := by decide
end ProofSTT.Algebra

namespace ProofSTT.Algebra.Arithmetic

example (p : Formula) (d : Proof [] p) : d.certificate.check = true := d.accepted
example (Γ : List Formula) (p : Formula) (d : Proof Γ p)
    (ν : Numbers) (σ : Sets) (h : ∀ a ∈ Γ, a.holds ν σ) : p.holds ν σ := d.valid ν σ h

example : ∀ n : Nat, n+0 = n := Examples.equality
example : Examples.product.certificate.check = true := Examples.product.accepted
example : Examples.comprehension.certificate.check = true := Examples.comprehension.accepted

end ProofSTT.Algebra.Arithmetic
