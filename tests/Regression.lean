import ProofSTT
open ProofSTT ProofSTT.Portable

-- Run actual higher-order closures on a nonempty list.
def input : Expr := .cons .nil (.cons (.atom "x") .nil)
def output : Val := .cons (.atom "empty") (.cons (.atom "other") .nil)
example : Cmd.run 20 (.eval [] (.app (.app Programs.map Programs.tag) input)) =
    some output := rfl
example : Cmd.run 8 (.eval [] (.app (.atom "oops") .nil)) = none := rfl

-- Neither a free variable nor an incorrect branch may certify a program.
#guard !Deriv.var.check [] (.var 0) .top
#guard !classifyProof.check [] classify (.arr .top .nil)
#guard !mapProof.check [] Programs.map (.arr (.arr (.param 0) (.param 1))
  (.arr (.list (.param 0)) (.list (.param 0))))
#guard !firstProof.check [] first (.pi .top (.pi .top (.param 0)))
#guard !firstProof.check [] (.lam (.lam (.var 0))) firstClaim
#guard !appliedProof.check [] applied .nil
#guard !(Deriv.inst .top (.param 0) .top firstProof .nil .top).check [] applied .top

-- Test variance in both directions and a deliberately broken invariant.
#guard (Portable.Sub.arr .top .top).check (.arr .top .nil) (.arr .nil .top)
#guard !(Portable.Sub.arr .top .top).check (.arr .nil .top) (.arr .top .nil)
#guard !(listSub .top).check (.list .top) (.list .nil)
#guard !Portable.Sub.contra.check (.meet .top (.neg .nil)) .bot
#guard Portable.Sub.excluded.check .top (.join (.param 0) (.neg (.param 0)))

-- Under an additional binder, substituting a free parameter must shift it.
example : Code.inst (.pi .top (.param 1)) (.param 7) = .pi .top (.param 8) := rfl
example : Code.inst (.pi .top (.param 0)) (.param 7) = .pi .top (.param 0) := rfl

open Equations
#guard !check .ih none .zero (.succ .zero)
#guard !check (.induct 0 .ih .ih) none (.var 0) .zero
#guard !check assoc none lhs (.var 0)
#guard check .mulSucc none (.mul (.var 0) (.succ .zero)) (.add (.mul (.var 0) .zero) (.var 0))
#guard !Graph.check Graph.Examples.tests (Graph.edgesOf [0,1])
  (.not Graph.Examples.overloaded) (.not (.atom 2))
#guard Graph.check Graph.Examples.tests (Graph.edgesOf [0,1])
  (.not (.atom 2)) (.not Graph.Examples.overloaded)
#guard !BExpr.check (n := 2) (.atom 0) (.atom 1)

-- Both overloads are inhabited. The graph certificate is a typing premise.
example : Typing [] Programs.identity (Graph.Test.nilTests 2).runtime :=
  Graph.Test.subsume (.inter
    (.lam (fun x h => (Typing.var (v := x) rfl).weaken
      (fun y e => (show y = x from e).symm ▸ h)))
    (.lam (fun x h => (Typing.var (v := x) rfl).weaken
      (fun y e => (show y = x from e).symm ▸ h))))

-- Dependent codomain proofs run under the new singleton parameter.
#guard (Portable.Sub.pi .top (.inl .refl)).check
  (.pi .top (.param 0)) (.pi .nil (.join (.param 0) (.param 1)))
#guard !(Portable.Sub.pi .top .refl).check (.pi .top (.param 0)) (.pi .nil (.param 1))

-- The empty list and the atom named "nil" are separate values.
example : Cmd.run 5 (.eval [] (.app Programs.tag (.atom "nil"))) =
    some (.atom "other") := rfl
example : Cmd.run 5 (.eval [] (.app Programs.tag .nil)) =
    some (.atom "empty") := rfl
