import ProofSTT.Foundation.Hierarchy.Tarski.Context

/-!
Explicit dependent derivations. The sole interface to proofs about
arbitrary sets is a replayable inclusion. Conversion and computation
are *proved* equations, never calls to a semantic equality oracle.
-/
namespace ProofSTT.Foundation.Hierarchy.Tarski

/-- A family with a free slot at the indicated input level. -/
abbrev Family (Γ : Telescope) (i j : Nat) (b : E) :=
  b.compile.valid (i :: Γ.scope) j = true

/-- The judgment Γ ⊢ t : A, where t names a point of Dᵢ. -/
inductive Has : Telescope → Nat → E → E → Type where
  | var {Γ : Telescope} {n i a} (w : Γ.Ok) (h : Lookup Γ n i a) :
      Has Γ i (.var n) a
  | lit {Γ : Telescope} (w : Γ.Ok) (v : Val) :
      Has Γ 0 (.lit v) (.lit v)
  | code {Γ : Telescope} {i a} (w : Γ.Ok) (s : Γ.Form i a) :
      Has Γ (i+1) (.code a) (.univ i)
  | lam {Γ : Telescope} {i a j t b} (d : Has (.snoc Γ i a) j t b) :
      Has Γ (max i j + 1) (.lam i j a t) (.pi i j a b)
  | app {Γ : Telescope} {i j f a b x} (s : Family Γ i j b)
      (d : Has Γ (max i j + 1) f (.pi i j a b)) (u : Has Γ i x a) :
      Has Γ j (.app i j f x) (b.inst x)
  | pair {Γ : Telescope} {i j a b x y} (s : Family Γ i j b)
      (u : Has Γ i x a) (v : Has Γ j y (b.inst x)) :
      Has Γ (max i j) (.pair i j x y) (.sigma i j a b)
  | fst {Γ : Telescope} {i j a b p} (s : Γ.Form i a) (t : Family Γ i j b)
      (d : Has Γ (max i j) p (.sigma i j a b)) :
      Has Γ i (.fst i j p) a
  | snd {Γ : Telescope} {i j a b p} (s : Γ.Form i a) (t : Family Γ i j b)
      (d : Has Γ (max i j) p (.sigma i j a b)) :
      Has Γ j (.snd i j p) (b.inst (.fst i j p))
  | subst {Γ : Telescope} {i a j t b x} (d : Has (.snoc Γ i a) j t b) (u : Has Γ i x a) :
      Has Γ j (t.inst x) (b.inst x)
  | widen {Γ : Telescope} {i t a b} (u : Has Γ i t a) (s : Has Γ 0 .unit (.incl i a b)) :
      Has Γ i t b
  | conv {Γ : Telescope} {i t a b} (u : Has Γ i t a) (e : Has Γ 0 .unit (.eq i a b)) :
      Has Γ i t b
  | rewrite {Γ : Telescope} {i t x a} (u : Has Γ i t a) (e : Has Γ 0 .unit (.eq i t x)) :
      Has Γ i x a
  | transport {Γ : Telescope} {i j b t x y} (h : Family Γ i j b)
      (u : Has Γ j t (b.inst x)) (e : Has Γ 0 .unit (.eq i x y)) :
      Has Γ j t (b.inst y)
  | raise {Γ : Telescope} {i x a} (n : Nat) (u : Has Γ i x a) :
      Has Γ (i+n) (.raise i n x) (.promote i n a)
  | lower {Γ : Telescope} {i n x a} (u : Has Γ (i+n) x (.promote i n a)) :
      Has Γ i (.lower i n x) a
  | name {Γ : Telescope} {i} {x : E}
      (proof : Proof Γ.scope Γ.facts (Term.single i x.compile)) :
      Has Γ i x x
  | subset {Γ : Telescope} {i a b}
      (proof : Derivation Γ.scope Γ.facts i (E.compile a) (E.compile b)) :
      Has Γ 0 .unit (.incl i a b)
  | refl {Γ : Telescope} {i a} (w : Γ.Ok) (s : Γ.Form i a) :
      Has Γ 0 .unit (.eq i a a)
  | symm {Γ : Telescope} {i a b} (d : Has Γ 0 .unit (.eq i a b)) :
      Has Γ 0 .unit (.eq i b a)
  | trans {Γ : Telescope} {i a b c} (l : Has Γ 0 .unit (.eq i a b))
      (r : Has Γ 0 .unit (.eq i b c)) :
      Has Γ 0 .unit (.eq i a c)
  | cong {Γ : Telescope} {i j b x y} (h : Family Γ i j b) (d : Has Γ 0 .unit (.eq i x y)) :
      Has Γ 0 .unit (.eq j (b.inst x) (b.inst y))
  | beta {Γ : Telescope} {i j a b t x} (d : Has (.snoc Γ i a) j t b) (u : Has Γ i x a) :
      Has Γ 0 .unit (.eq j (.app i j (.lam i j a t) x) (t.inst x))
  | eta {Γ : Telescope} {i j f a b} (s : Γ.Form i a)
      (u : Has Γ (max i j + 1) f (.pi i j a b)) :
      Has Γ 0 .unit (.eq (max i j + 1) (.lam i j a (.app i j f.up (.var 0))) f)
  | betaFst {Γ : Telescope} {i j x y a b} (l : Has Γ i x a) (r : Has Γ j y b) :
      Has Γ 0 .unit (.eq i (.fst i j (.pair i j x y)) x)
  | betaSnd {Γ : Telescope} {i j x y a b} (l : Has Γ i x a) (r : Has Γ j y b) :
      Has Γ 0 .unit (.eq j (.snd i j (.pair i j x y)) y)
  | etaPair {Γ : Telescope} {i j p a b} (d : Has Γ (max i j) p (.sigma i j a b)) :
      Has Γ 0 .unit (.eq (max i j) (.pair i j (.fst i j p) (.snd i j p)) p)
  | decode {Γ : Telescope} {i a} (w : Γ.Ok) (s : Γ.Form i a) :
      Has Γ 0 .unit (.eq i (.el i (.code a)) a)
  | rebox {Γ : Telescope} {i c} (d : Has Γ (i+1) c (.univ i)) :
      Has Γ 0 .unit (.eq (i+1) (.code (.el i c)) c)
  | codeExt {Γ : Telescope} {i c d} (l : Has Γ (i+1) c (.univ i)) (r : Has Γ (i+1) d (.univ i))
      (e : Has Γ 0 .unit (.eq i (.el i c) (.el i d))) :
      Has Γ 0 .unit (.eq (i+1) c d)
  | downUp {Γ : Telescope} {i t a} (n : Nat) (u : Has Γ i t a) :
      Has Γ 0 .unit (.eq i (.lower i n (.raise i n t)) t)
  | upDown {Γ : Telescope} {i n t a} (u : Has Γ (i+n) t (.promote i n a)) :
      Has Γ 0 .unit (.eq (i+n) (.raise i n (.lower i n t)) t)
  | backSend {Γ : Telescope} {i a} (n : Nat) (w : Γ.Ok) (s : Γ.Form i a) :
      Has Γ 0 .unit (.eq i (.lower i n (.promote i n a)) a)

abbrev Proves (Γ : Telescope) (p : E) := Has Γ 0 .unit p

end ProofSTT.Foundation.Hierarchy.Tarski
