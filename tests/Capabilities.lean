import ProofSTT

/-! Exercise the implemented judgments next to the Lean reference problems
in Expressiveness.lean. None of these tests import the reference proofs. -/
namespace Capabilities
open ProofSTT ProofSTT.Portable
universe u v

-- Proposition binding and capture avoidance. A free proposition in the
-- context must not turn into the locally bound proposition.
example : ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R := Portable.compose
#guard !(Deduction.hyp 0).check [] .bot
#guard !(Deduction.intro (.gen (.hyp 0))).check [] (.imp (.var 0) (.all (.var 0)))
#guard (Deduction.intro (.gen (.hyp 0))).check [] (.imp (.var 0) (.all (.var 1)))
#guard (Deduction.intro (.spec (.var 0) .bot (.hyp 0))).check [] (.imp (.all (.var 0)) .bot)
#guard !(Deduction.intro (.spec (.var 0) .bot (.hyp 0))).check [] (.imp (.all (.var 0)) (.var 0))
#guard (Deduction.intro (.witness (.var 0) (.hyp 0))).check [] (.imp (.var 0) (.ex (.var 0)))
#guard !(Deduction.intro (.unpack (.var 0) (.hyp 0) (.hyp 0))).check []
  (.imp (.ex (.var 0)) (.var 0))
#guard (Deduction.intro (.unpack (.var 1) (.hyp 0) (.hyp 0))).check []
  (.imp (.ex (.var 1)) (.var 0))
#guard (Deduction.intro (.split (.var 0) (.var 1) (.hyp 0)
  (.inr (.hyp 0)) (.inl (.hyp 0)))).check []
    (.imp (.disj (.var 0) (.var 1)) (.disj (.var 1) (.var 0)))
#guard (Deduction.inclusion excludeWrong).check [] (.incl endo (.neg (.arr .nil (.atom "wrong"))))

-- A lambda that discards its argument cannot claim the uniform identity type.
#guard !polyId.check [] (.lam .nil) endo
#guard !(Deriv.poly (.lam .nil)).check [] (.lam .nil) endo
#guard !(Deriv.lam (.poly .var)).check [] (.lam (.var 0)) (.arr (.param 0) (.all (.param 0)))
#guard (Deriv.lam (.poly .var)).check [] (.lam (.var 0)) (.arr (.param 0) (.all (.param 1)))
#guard !twiceProof.check [] twice (.arr (.arr .nil .nil) (.cell .nil (.atom "ok")))
#guard !(Portable.Sub.allR .refl).check (.param 0) (.all (.param 0))
#guard !(Portable.Sub.exL .refl).check (.ex (.param 0)) (.param 0)
#guard (Portable.Sub.allR .refl).check (.param 0) (.all (.param 1))
#guard (Portable.Sub.exL .refl).check (.ex (.param 1)) (.param 0)
#guard !(Portable.Sub.allL .nil .refl).check endo (.arr .nil (.atom "wrong"))
#guard !(Portable.Sub.disjointArrows .bot .bot .bot .nilAtom).check
  (.arr .nil .nil) (.neg (.arr (.atom "ok") (.atom "wrong")))
#guard (Portable.Sub.both .refl excludeWrong).check endo (.meet endo (.neg (.arr .nil (.atom "bad"))))
#guard (Portable.Sub.inl .refl).check endo (.join endo (.neg hiddenPair))
#guard (Portable.Sub.neg toExact).check (.neg exactId) (.neg endo)
example : Code.inst (.all (.ex (.pi (.param 2) (.param 3)))) (.param 4) =
    .all (.ex (.pi (.param 6) (.param 7))) := rfl
example : Code.inst (.all (.pi (.param 0) (.param 1))) .nil =
    .all (.pi (.param 0) (.param 1)) := rfl
example : Sentence.inst (.all (.imp (.var 1) (.var 0))) (.var 2) =
    .all (.imp (.var 3) (.var 0)) := rfl

example : (Cmd.eval [] (.app twice Programs.identity)).Runs (.cons .nil (.atom "ok")) :=
  Math.twiceResult.check
example : Math.useTwice Space.polyId = (7,true) := Math.twiceBeta.check
example : Math.uniform = dep Ty.any Ty.one := Math.uniformIdentity.check
example (x y : Val) (h : x ≠ y) : Ty.sub Math.uniform (Ty.neg (arr (Ty.one x) (Ty.one y))) :=
  Math.excludeWrong.check x y h

-- The two universe parameters are independent.
example (A : Type u) (B : A → Type v) (f : ∀ x, B x) {x y : A} (h : x = y) :
    (h ▸ f x) = f y := Math.transportSection.check A B f x y h
example (F : Type u → Type v) (map : Math.Operation F) (h : Math.identityLaw F map) :
    ∀ A : Type u, map A A id = id := Math.mapIdentity.check F map h
example (A : Type u) : List.map (@id A) = id := Math.listMapIdentity.check A
example : Math.listMapper.val Nat Bool (fun _ => true) [0,1] = [true,true] := rfl
example : ∃ A : Type, ∃ x y : A, x ≠ y := Math.hidden.check
example : (Space.snd Math.package).val = (7 : Nat) := Math.packageBeta.check
example (A : Type u) (B : A → Type v) (f g : ∀ x, B x) (e : ∀ x, f x = g x) :
    f = g := Math.sectionsEqual.check A B f g e
example (A : Type u) (P Q : A → Prop) (h : ∀ x, P x ↔ Q x) :
    P = Q := Math.predicatesEqual.check A P Q h
example (A : Type u) (S T : Ty A) (P : Ty A → Prop) :
    Ty.sub S T → Ty.sub T S → P S → P T := Math.rewriteType.check A S T P

open Math.Vector
example (A : Type u) (x : A) (n) (xs : Vec A n) : head (cons x xs) = x :=
  headBeta.check A n x xs
example (A : Type u) (n) (xs : Vec A n) : length n xs = n := (lengthIndex A).check n xs
#guard head (cons 42 (cons 7 nil)) == 42
#guard length 2 (cons 42 (cons 7 nil)) == 2

open Math.Relation
example (A : Type u) (R : A → A → Prop) (P : A → Prop) (x y : A)
    (keep : ∀ a b, P a → R a b → P b) (h : Reach R x y) (px : P x) : P y :=
  invariant.check A R P x keep y h px
example : Reach (fun a b : Nat => b = a+1) 0 2 :=
  (step (z := 2) (step (refl (fun a b : Nat => b = a+1) 0) (z := 1) (.refl 1))
    (.refl 2)).check

example : Math.Euclid.gcd 21 14 = 7 := Math.Euclid.computed.check
#guard Math.Euclid.run 21 14 == 7
#guard Math.Euclid.run 0 0 == 0
#guard Math.Euclid.run 0 11 == 11
#guard Math.Euclid.run 1071 462 == 21
#guard Math.Euclid.run 55 89 == 1
example : Math.Classes.repr Math.Parity.same 2 = Math.Classes.repr Math.Parity.same 4 :=
  Math.Parity.twoFour.check
example : Math.Parity.parity (Math.Classes.repr Math.Parity.same 5) = 1 :=
  Math.Parity.five.check

-- The intrinsic layer rejects ill-scoped proofs, zero-length head, a
-- nondecreasing call and a quotient lift that reveals the representative.
example : True := by
  fail_if_success have bad : Math.D.{0} [] False := .here
  fail_if_success have bad := head (nil (A := Nat))
  fail_if_success have bad : Math.Recursion Nat (fun _ => Nat) :=
    ⟨id,fun n recur => recur n (.ltSucc n)⟩
  fail_if_success have bad := Math.Classes.lift (R := Math.Parity.same) (@id Nat) Math.Parity.respect
  trivial
end Capabilities

namespace FamilyTests
open ProofSTT ProofSTT.Portable
#guard packProof.check [] Portable.pack packClaim
#guard !packProof.check [] (.lam (.lam (.cons (.var 0) (.var 1)))) packClaim
#guard !packProof.check [] Portable.pack
  (.all (.pi .top (.arr (.fiber (.param 1) (.param 0))
    (.cell (.param 0) (.fiber (.param 1) .nil)))))
#guard (Portable.Sub.fiber .top .top).check (.fiber (.param 0) .nil) (.fiber .top .top)
example (F : Val → VTy) (x : Val) :
    (Code.fiber (.param 1) (.param 0)).den
      (extend (Ty.one x) (extend (encodeFamily F) (fun _ => Ty.empty))) = F x :=
  fiberAt (a := .param 0) (x := x) (.param 1) rfl
end FamilyTests

namespace MixedTests
open ProofSTT ProofSTT.Portable
-- Substitution of a proposition containing a free type parameter must
-- shift that parameter under a type binder, even inside another proposition.
example : Sentence.inst (.types (.imp (.var 0) (.incl (.param 0) .top)))
    (.incl .nil (.param 0)) = .types (.imp (.incl .nil (.param 1)) (.incl (.param 0) .top)) := rfl
example : Sentence.instType (.all (.has Programs.identity (.all (.arr (.param 1) (.param 0)))))
    (.param 3) = .all (.has Programs.identity (.all (.arr (.param 4) (.param 0)))) := rfl

#guard !(Deduction.intro (.generalize (.hyp 0))).check []
  (.imp (.incl .nil (.param 0)) (.types (.incl .nil (.param 0))))
#guard (Deduction.intro (.generalize (.hyp 0))).check []
  (.imp (.incl .nil (.param 0)) (.types (.incl .nil (.param 1))))
#guard (Deduction.intro (.specialize (.incl .nil (.param 0)) .bot (.hyp 0))).check []
  (.imp (.types (.incl .nil (.param 0))) (.incl .nil .bot))
#guard (Deduction.hide .top (.inclusion .top)).check [] (.existsType (.incl .nil (.param 0)))
#guard !(Deduction.intro (.openType (.incl .nil (.param 0)) (.hyp 0) (.hyp 0))).check []
  (.imp (.existsType (.incl .nil (.param 0))) (.incl .nil (.param 0)))
#guard (Deduction.intro (.openType (.incl .nil (.param 1)) (.hyp 0) (.hyp 0))).check []
  (.imp (.existsType (.incl .nil (.param 1))) (.incl .nil (.param 0)))
#guard !mixedProof.check [] (.types (.types (.imp (.incl (.param 0) (.param 1)) (.all
  (.imp (.imp (.has Programs.identity (.arr (.param 1) (.param 0))) (.var 0)) (.var 0))))))
end MixedTests
