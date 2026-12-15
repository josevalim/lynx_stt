import ProofSTT.Foundation.Hierarchy.Higher.Proof.Substitution
import ProofSTT.Foundation.Hierarchy.Higher.Proof.Bits
import ProofSTT.Foundation.Hierarchy.Higher.Proof.Closure

/-!
Verified typing for the entire finite-type source. A layout records
where variable types and singleton assumptions are found, so proofs may
be built under additional local assumptions. No semantic premises.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Derivation

structure Layout (Γ : List Kind) (Δ : Context) where
  ok : Scoped (scope Γ) Δ
  pos : ∀ {a}, Index Γ a → Nat
  singleton : ∀ {a} (x : Index Γ a), Δ[pos x]? = some ⟨0,truth,single a.level (.var x.pos)⟩
  inside : ∀ {a} (x : Index Γ a), Δ[pos x + 1]? = some ⟨a.level,.var x.pos,a.carrier⟩

namespace Layout
variable {Γ : List Kind} {Δ : Context} {c : Claim} {a : Kind}

def empty : Layout [] [] where
  ok := rfl
  pos x := nomatch x
  singleton x := nomatch x
  inside x := nomatch x

def push (e : Layout Γ Δ) {i : Nat} {s t : Term} (l : s.valid (scope Γ) i)
    (r : t.valid (scope Γ) i) : Layout Γ (⟨i,s,t⟩::Δ) where
  ok := e.ok.cons l r
  pos x := e.pos x + 1
  singleton x := e.singleton x
  inside x := e.inside x

def extend (e : Layout Γ Δ) (s : Kind) :
    Layout (s::Γ) (Hierarchy.extend Δ s.level s.carrier) where
  ok := e.ok.extend (s.sorted _)
  pos := fun {_} x => match x with
    | .here => 0
    | .next y => e.pos y + 2
  singleton := by
    intro a x
    cases x with
    | here => rfl
    | next x =>
      change (liftCtx Δ)[e.pos x]? = some _
      rw [liftCtx,List.getElem?_map,e.singleton]
      simp only [Option.map,Claim.up,up_single]; rfl
  inside := by
    intro a x
    cases x with
    | here =>
      change some (Claim.mk s.level (.var 0) s.carrier.up) = some _
      rw [up_closed (s.sorted [])]; rfl
    | next x =>
      change (liftCtx Δ)[e.pos x + 1]? = some _
      rw [liftCtx,List.getElem?_map,e.inside]
      simp only [Option.map,Claim.up,up_closed (a.sorted [])]; rfl

def lookup (e : Layout Γ Δ) (x : Index Γ a) :
    Proof (scope Γ) Δ (typed a.level (.var x.pos) a.carrier) :=
  typing (hyp e.ok (e.pos x) (e.singleton x)) (hyp e.ok (e.pos x + 1) (e.inside x))

end Layout

namespace Form

/-- Type compilation has a proof in the ranked calculus, including
function and arithmetic applications, for any context layout. -/
def certify {Γ a} (t : Form Γ a) {Δ} (e : Layout Γ Δ) :
    Proof (scope Γ) Δ (Term.typed a.level t.compile a.carrier) :=
  match t with
  | .var x => e.lookup x
  | .num n => Peano.numeral e.ok n
  | .succ x => Peano.succ (certify x e)
  | .plus x y => Peano.use (Peano.plusClosed e.ok) (certify x e) (certify y e)
  | .times x y => Peano.use (Peano.timesClosed e.ok) (certify x e) (certify y e)
  | .absurd =>
    typing (literal e.ok (.atom "false"))
      ((refl e.ok (i := 0) (a := Bits.no) rfl).inr (c := truth) rfl)
  | .implies p q =>
    Bits.decideTyped e.ok (valid_join (Bits.valid_not (valid_read p.sorted))
      (valid_read q.sorted))
  | .equal x y => Bits.decideTyped e.ok (valid_eqv x.sorted y.sorted)
  | .every a p =>
    Bits.decideTyped e.ok (valid_every (a.sorted _) (valid_read p.sorted))
  | .lam a (b := b) body =>
    let d := certify body (e.extend a)
    let v := d.convert rfl (congrArg (Term.typed b.level body.compile)
      (up_closed (b.sorted [])).symm)
    Derivation.lambda (a := a.carrier) (i := a.level) (Γ := scope Γ) v
  | .app (a := c) f x =>
    let d := Derivation.application (a := c.carrier) (b := a.carrier.up)
      (i := c.level) (j := a.level) (f := f.compile) (x := x.compile)
      (valid_up (a.sorted _) _) (certify f e) (certify x e)
    d.convert rfl (congrArg (Term.typed a.level _) (inst_up a.carrier _))
termination_by structural t

def typingCertificate {a} (t : Form [] a) : Certificate := (t.certify Layout.empty).certificate
theorem typing_checked {a} (t : Form [] a) : t.typingCertificate.check :=
  (t.certify Layout.empty).accepted

end Form
end ProofSTT.Foundation.Hierarchy.Higher
