import ProofSTT.Foundation.Hierarchy.Higher.Proof.Typing
import ProofSTT.Foundation.Hierarchy.Higher.Correct

/-!
Verified changes of representation. An implication or a universal can
serve directly as a statement, or it can be evaluated to a truth value
and passed to another function. Substitution for a proposition variable
can switch representations. The conversion supplies proofs both ways.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Derivation

structure Equivalence (Γ : Scope) (p q : Term) where
  src : p.valid Γ 0
  dst : q.valid Γ 0
  forward : ∀ {Δ}, Proof Γ Δ p → Proof Γ Δ q
  backward : ∀ {Δ}, Proof Γ Δ q → Proof Γ Δ p

namespace Equivalence
variable {Γ : Scope} {p q r a b : Term} {i : Nat}

def refl (s : p.valid Γ 0) : Equivalence Γ p p := ⟨s,s,id,id⟩
def symm (u : Equivalence Γ p q) : Equivalence Γ q p :=
  ⟨u.dst,u.src,u.backward,u.forward⟩
def trans (u : Equivalence Γ p q) (v : Equivalence Γ q r) : Equivalence Γ p r :=
  ⟨u.src,v.dst,fun d => v.forward (u.forward d),fun d => u.backward (v.backward d)⟩

def bool (s : p.valid Γ 0) : Equivalence Γ p (read (decideP p)) :=
  ⟨s,valid_read (valid_decide s),Bits.introduce,Bits.eliminate s⟩

private def arrow {Δ} (l : Equivalence Γ p a) (r : Equivalence Γ q b)
    (u : Proof Γ Δ (imp p q)) : Proof Γ Δ (imp a b) :=
  let w := (u.ctx.cons u.src u.dst).cons (a := truth) rfl l.dst
  let f : Proof _ _ (imp p q) := hyp w 1
  let v : Proof _ _ a := hyp w 0
  cut u (introH (r.forward (f.mp (l.backward v))))

def implies (l : Equivalence Γ p a) (r : Equivalence Γ q b) :
    Equivalence Γ (imp p q) (imp a b) :=
  ⟨valid_join (Bits.valid_not l.src) r.src,valid_join (Bits.valid_not l.dst) r.dst,
    arrow l r,arrow l.symm r.symm⟩

private def quantify {Δ} (h : a.valid Γ i) (e : Equivalence (i::Γ) p q)
    (u : Proof Γ Δ (every i a p)) : Proof Γ Δ (every i a q) :=
  let w := (u.ctx.cons u.src u.dst).extend h
  let f : Proof _ _ (every i a.up p.under) := hyp w 2
  let d := f.specialize (fresh w) (bound w)
  cut u (universal (e.forward (d.convert rfl (here p))))

def every (h : a.valid Γ i) (e : Equivalence (i::Γ) p q) :
    Equivalence Γ (Term.every i a p) (Term.every i a q) :=
  ⟨valid_every h e.src,valid_every h e.dst,quantify h e,quantify h e.symm⟩

end Equivalence

namespace Form

variable {Γ Δ : List Kind} {a : Kind}

def reify {Γ} (p : Form Γ .prop) : Equivalence (scope Γ) p.statement (read p.compile) :=
  match p with
  | .var i => Equivalence.refl (valid_read i.valid)
  | .app f x => Equivalence.refl (valid_read (Form.app f x).sorted)
  | .absurd => ⟨rfl,valid_read (x := Bits.no) rfl,Bits.falseIntro,Bits.falseElim⟩
  | .equal x y => Equivalence.bool (valid_eqv x.sorted y.sorted)
  | .implies p q =>
    let e := Equivalence.implies p.reify q.reify
    e.trans (Equivalence.bool e.dst)
  | .every a p =>
    let e := Equivalence.every (a.sorted (scope Γ)) p.reify
    e.trans (Equivalence.bool e.dst)
termination_by sizeOf p

private theorem fixed_carrier (a : Kind) (r : Nat → Nat) : a.carrier.rename r = a.carrier := by
  have q := bind_closed (a.sorted []) (Term.var ∘ r)
  rwa [← bind_rename,bind_id] at q

theorem statement_rename {Γ Δ} (p : Form Γ .prop) (s : Ren Γ Δ) (r : Nat → Nat)
    (h : ∀ {k} (i : Index Γ k), (s i).pos = r i.pos) :
    (p.rename s).statement = p.statement.rename r := by
  match p with
  | .var i => exact congrArg (fun n => read (.var n)) (h i)
  | .absurd => rfl
  | .app f x =>
    change read (((Form.app f x).rename s).compile) = read ((Form.app f x).compile.rename r)
    rw [compile_rename _ _ _ h]
  | .equal (a := a) x y =>
    change eqv a.level (x.rename s).compile (y.rename s).compile =
      eqv a.level (x.compile.rename r) (y.compile.rename r)
    rw [compile_rename _ _ _ h,compile_rename _ _ _ h]
  | .implies p q =>
    change imp (p.rename s).statement (q.rename s).statement =
      imp (p.statement.rename r) (q.statement.rename r)
    rw [statement_rename _ _ _ h,statement_rename _ _ _ h]
  | .every a p =>
    change Term.every a.level a.carrier (p.rename (s.lift a)).statement =
      Term.every a.level (a.carrier.rename r) (p.statement.rename (T.liftRen r))
    rw [fixed_carrier]
    have lift : ∀ {b} (i : Index (a::Γ) b), (s.lift a i).pos = T.liftRen r i.pos := by
      intro b i; cases i with
      | here => rfl
      | next x => exact congrArg Nat.succ (h x)
    rw [statement_rename _ _ _ lift]
termination_by sizeOf p

theorem statement_up (p : Form Γ .prop) (a : Kind) :
    (p.up (b := a)).statement = p.statement.up :=
  statement_rename p _ Nat.succ (fun _ => rfl)

theorem read_inst (p : Form (a::Γ) .prop) (x : Form Γ a) :
    read (p.inst x).compile = (read p.compile).inst x.compile := by
  rw [compile_inst]; rfl

end Form
end ProofSTT.Foundation.Hierarchy.Higher
