import ProofSTT.Foundation.Hierarchy.Kernel
import ProofSTT.Foundation.Examples

/-!
Portable proofs at several levels. Reflection, reading an inclusion,
the powerset rules, and decoding expand to small ordinary steps. The
checker does not evaluate the truth of formulas.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Derive

abbrev Script := List Rule
def refl : Script := [.order .refl]
def hyp (n : Nat) : Script := [.order (.hyp n)]
def both (p q : Script) : Script := .order .both :: (p ++ q)
def trans (x : Term) (p q : Script) : Script := .order (.trans x) :: (p ++ q)
def cut (i : Nat) (x y : Term) (p q : Script) : Script := .order (.cut i x y) :: (p ++ q)
def generalize (p : Script) := both refl (.bind .allR :: p)
def universal (p : Script) := both refl (.bind .interR :: p)
def witness (x : Term) (s m p : Script) : Script := .bind (.unionR x) :: (s ++ m ++ p)

def reflect (i : Nat) (x y : Term) (h : Script) := both refl (cut i x y h
  [.order .disjoint,.bind .unionL,.order (.empty i (.var 0)),.order (.hyp 0),
   .order (.trans (diff x.up y.up)),.order (.hyp 1),.order .contra,.order (.hyp 2)])

def read (i : Nat) (x y : Term) (h : Script) : Script :=
  let p := squash i (diff x.up y.up)
  cut 0 truth (inc i x y) h
    ([.order (.split i x y),.order (.hyp 0),.order (.empty 0 truth),.bridge (.literal .nil),
      .order (.trans (diff p p)),.order .both] ++
    witness (.var 0) (hyp 0) (hyp 1) refl ++
    trans (inc i x.up y.up) (hyp 2) [.order .right,.order .refl] ++
    [.order .contra,.order .refl])

def selectR (p : Script) := witness truth [.bridge (.literal .nil)] (both refl p) refl
def powerR (i : Nat) (a b : Term) (p : Script) : Script :=
  .bind (.exR a) :: selectR (reflect i a b p)

/-- After eliminating a conditional, its witness is a singleton
contained in truth ∩ P. Uniqueness identifies it with truth. -/
def selected (p : Term) : Script :=
  let q := Term.meet truth p
  trans q (trans (.var 0) ([.order .unique,.bridge (.literal .nil),.order (.hyp 0)] ++
    trans q (hyp 1) [.order .left,.order .refl]) (hyp 1)) [.order .right,.order .refl]

def decodeL (i : Nat) (a : Term) : Script :=
  let x := Term.var 1
  let y := a.up.up
  let p := memberOf i x y.box
  [.bind .exL,.bind .unionL,.bridge .unbox] ++ read (i+1) x.box y.box (selected p)

def decodeR (i : Nat) (a : Term) : Script :=
  .bind (.exR a) :: selectR (reflect (i+1) a.box a.box refl)

end Derive

namespace Examples
open Derive

def identity := Val.closure (.var 0) []
def identityTotal : Bundle := ⟨[],(D.idTotal (D.refl T.top)).certificate⟩
def graph : Certificate :=
  ⟨1,asMap (.lit identity) top,space 0 top top,
    [.bridge (.graph (.lit identity) top top),.bridge (.literal identity),.bridge (.base identityTotal)]⟩

def member (i : Nat) : Certificate :=
  ⟨0,truth,everyType i (memberOf i (.var 0) (universeOf i)),
    generalize (reflect (i+1) (.box (.var 0)) (universeOf i) [.bind (.exR (.var 0)),.order .refl])⟩

def subset (i : Nat) : Certificate :=
  ⟨0,truth,everyType i (memberOf i (.var 0) (power i top)),
    generalize (reflect (i+1) (.box (.var 0)) (power i top)
      (powerR i (.var 0) top [.order .top]))⟩

def decode (i : Nat) : Certificate :=
  let x := Term.var 0
  let u := decodeSet i x.box
  ⟨0,truth,everyType i (eqv i u x),generalize (both
    (reflect i u x (decodeL i x)) (reflect i x u (decodeR i x)))⟩

def chooseBox : Certificate :=
  ⟨0,truth,every 1 (universeOf 0) (.iUnion 1 (universeOf 0) (eqv 1 (.var 1) (.var 0))),
    universal (witness (.var 0) (hyp 0) (hyp 1)
      (both (reflect 1 (.var 0) (.var 0) refl) (reflect 1 (.var 0) (.var 0) refl)))⟩

def two : Certificate :=
  ⟨2,.box (power 0 truth),power 1 (universeOf 0),powerR 1 (power 0 truth) (universeOf 0)
    [.bind .exL,.bind .unionL,.bind (.exR (.var 1)),.order .refl]⟩

def boxPair : Certificate :=
  ⟨0,truth,single 1 (.prod (.box truth) (.box top)),
    [.bridge (.paired 1 (.box truth) (.box top)),.bridge (.boxed 0 truth),.bridge (.boxed 0 top)]⟩

def boxEqual : Certificate :=
  ⟨1,.box (.meet truth top),.box truth,
    [.bridge .box,.order .left,.order .refl,.order .both,.order .refl,.order .top]⟩

structure Checked where
  name : String
  value : Certificate
  accepted : value.check

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def examples : List Checked := [
  ⟨"graph",graph,by decide +kernel⟩,
  ⟨"boxEqual",boxEqual,by decide +kernel⟩,
  ⟨"boxPair",boxPair,by decide +kernel⟩,
  ⟨"universe",member 0,by decide +kernel⟩,
  ⟨"subset",subset 1,by decide +kernel⟩,
  ⟨"higher",subset 4,by decide +kernel⟩,
  ⟨"two",two,by decide +kernel⟩,
  ⟨"decode",decode 0,by decide +kernel⟩,
  ⟨"decodeHigh",decode 3,by decide +kernel⟩,
  ⟨"chooseBox",chooseBox,by decide +kernel⟩]

end Examples
end ProofSTT.Foundation.Hierarchy
