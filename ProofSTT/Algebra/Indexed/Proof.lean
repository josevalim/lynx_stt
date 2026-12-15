import ProofSTT.Algebra.Indexed.Alternating

/-! A simultaneous induction proof that runs in both checkers.
Every node has a natural number index. The successor case extracts
this property from the recursive child in the other family. -/
namespace ProofSTT.Algebra
open T

namespace D
variable {Γ : Context} {a b c d : T}

def apartFirst (h : D Γ a (.neg c)) : D Γ (.prod a b) (.neg (.prod c d)) :=
  one (.prodApart true) h rfl

def apartSecond (h : D Γ b (.neg d)) : D Γ (.prod a b) (.neg (.prod c d)) :=
  one (.prodApart false) h rfl

/-- A nonempty instance of a pair of shapes has a common index.
If one constraint names a singleton, it lies inside the other one. -/
def sharedIndex {w n I k : T}
    (s : D Γ top n.single) (t : D Γ top w.single)
    (u : D Γ w (.prod k (.prod top (.prod n top))))
    (v : D Γ w (.prod top (.prod top (.prod I top)))) : D Γ n I := by
  let a := T.prod k (.prod top (.prod n top))
  let b := T.prod top (.prod top (.prod I top))
  let split := T.join (inc n I) (inc n (.neg I))
  let facts := T.meet split (.meet (.neg (inc w .bot)) (inc w (.meet a b)))
  refine read (cut ((s.splitAt I).both (t.projectL.both (u.both v).reflect)) ?_)
  let h : D ((top,facts)::Γ) top facts := hyp 0
  refine orCases h.projectL rfl rfl (hyp 0) ?_
  let Δ := (top,inc n (.neg I))::(top,facts)::Γ
  let h : D Δ top facts := hyp 1
  let no : D Δ n (.neg I) := read (hyp 0)
  let separate : D Δ a (.neg b) := no.apartFirst.apartSecond.apartSecond
  let e := h.projectR.projectR.read
  let impossible := (e.projectR.contradiction (e.projectL.trans separate)).reflect
  exact (impossible.contradiction h.projectR.projectL).trans (absurd _)

end D

namespace Indexed.Alternating

def invariant := T.prod top (.prod top (.prod nat top))
def self := T.meet (data block) invariant

def baseProof : D [] (base.branch.inst self) invariant :=
  D.pair (D.greatest _) (D.pair (D.greatest _) (D.right (D.pair
    (D.fold natBody rfl (D.inl (D.refl _))) (D.greatest _))))

def stepProof (s t : String) : D [] ((next s t).branch.inst self) invariant := by
  refine D.pair (D.greatest _) (D.pair (D.greatest _) (D.right ?_))
  refine D.exL (D.assumeL (p := bounded top) rfl (D.bindSnd ?_))
  let n := T.var 1
  let x := T.var 0
  let c := select self t (.var 0)
  let Δ := (top,bounded c)::(top,(bounded top).up)::[]
  let w : D Δ top (bounded c) := D.hyp 0
  let h : D Δ top (bounded top).up := D.hyp 1
  let k := w.projectR.read
  have m : D Δ n nat := D.sharedIndex (k := .atom t) h.projectL w.projectL
    k.projectR k.projectL.projectR
  exact D.pair (D.fold natBody rfl (D.inr (D.pair (D.refl _) m))) (D.greatest x)

def cases (c : Clause) (m : c ∈ block) : D [] (c.branch.inst self) invariant := by
  if e : c = base then exact e.symm ▸ baseProof
  else if w : c = next "even" "odd" then exact w.symm ▸ stepProof "even" "odd"
  else
    have q : c = next "odd" "even" := by simpa [block,e,w] using m
    exact q.symm ▸ stepProof "odd" "even"

def indexCert := certificate ok invariant cases
theorem index_checked : indexCert.check = true := accepted ok invariant cases

theorem natural (ρ : Model) {s k : String} {i p : Val}
    (u : (data block).den ρ (node s k i p)) : ∃ n, i = encode n :=
  (nat_den ρ i).mp (((den_inc ..).mp
    (Certificate.sound index_checked ρ .nil (fun a => a)) _ u).2.2.1)

end Indexed.Alternating
end ProofSTT.Algebra
