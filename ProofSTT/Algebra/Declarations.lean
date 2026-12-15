import ProofSTT.Algebra.Proofs
import ProofSTT.Algebra.Terms

/-!
A declaration is a finite collection of tagged constructors. Each payload
may be any positive type expression over self and the declared parameters.
The elaborator, including the induction generator, is outside the kernel.
-/
namespace ProofSTT.Algebra
open Ty

structure Constructor where
  tag : String
  payload : T
  deriving Repr, DecidableEq

abbrev Signature := List Constructor

def Constructor.branch (c : Constructor) : T := .prod (.atom c.tag) c.payload

namespace Signature
def body : Signature → T
  | [] => .bot
  | c::cs => .join c.branch (body cs)

def datatype (cs : Signature) : T := (body cs).mu

def check (parameters : Nat) (cs : Signature) : Bool :=
  decide (cs.map Constructor.tag).Nodup &&
    (body cs).scopedAt (parameters+1) && (body cs).positive

theorem positive {n : Nat} {cs : Signature} (h : check n cs) : (body cs).positive :=
  (Bool.and_eq_true _ _).mp h |>.2

theorem branch_in {c : Constructor} {cs : Signature} (m : c ∈ cs) (ρ : Model) :
    c.branch.den ρ ⊑ (body cs).den ρ := by
  induction cs with
  | nil => contradiction
  | cons _ _ i =>
    rcases List.mem_cons.mp m with rfl | k
    · exact fun _ => Or.inl
    · exact fun v x => Or.inr (i k v x)

theorem construct {n : Nat} {cs : Signature} {c : Constructor} (h : check n cs)
    (m : c ∈ cs) {ρ : Model} {v : Val}
    (p : (c.payload.inst (datatype cs)).den ρ v) :
    (datatype cs).den ρ (.cons (.atom c.tag) v) := by
  apply T.fold ρ (positive h)
  rw [T.den_inst]
  apply branch_in m
  rw [T.den_inst] at p
  exact ⟨rfl,p⟩

theorem exhaustive {n : Nat} {cs : Signature} {ρ : Model} {v : Val}
    (h : check n cs) (p : (datatype cs).den ρ v) :
    ∃ c ∈ cs, ∃ x, v = .cons (.atom c.tag) x ∧
        (c.payload.inst (datatype cs)).den ρ x := by
  have q := T.unroll ρ (positive h) v p
  generalize e : (body cs).mu = self at q
  change ∃ c ∈ cs, ∃ x, v = .cons (.atom c.tag) x ∧
        (c.payload.inst (body cs).mu).den ρ x
  rw [e]
  clear e h p
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rcases q with u|w
    · cases v <;> try contradiction
      exact ⟨c,.head _,_,congrArg (fun y => Val.cons y _) u.1,u.2⟩
    · obtain ⟨d,k,a⟩ := ih w
      exact ⟨d,.tail _ k,a⟩

theorem disjoint {c d : Constructor} (different : c.tag ≠ d.tag) (ρ : Model) :
    c.branch.den ρ ⋒ d.branch.den ρ ⊑ empty := by
  intro v m
  obtain ⟨k,l⟩ := m
  cases v <;> try contradiction
  exact different (Val.atom.inj (Eq.trans (Eq.symm k.1) l.1))

/-- The caller supplies one proof per constructor. -/
def branches (proofs : Constructor → List Rule) : Signature → List Rule
  | [] => [.bool 1]
  | c::cs => [.casesOf] ++ proofs c ++ branches proofs cs

theorem branches_prove {Γ : Context} {cs : Signature} {I self : T} {ps : Constructor → List Rule}
    (h : ∀ c ∈ cs, Script.Proves (ps c) Γ (c.branch.inst self) I) :
    Script.Proves (branches ps cs) Γ ((body cs).inst self) I := by
  induction cs with
  | nil => intro tail gs; rfl
  | cons c cs ih =>
    intro tail gs
    simp only [branches,List.append_assoc,List.cons_append,List.nil_append]
    change replay (ps c ++ (branches ps cs ++ tail))
      (⟨Γ,c.branch.inst self,I⟩ :: ⟨Γ,(body cs).inst self,I⟩ :: gs) = _
    rw [h c (.head _),ih (fun d m => h d (.tail _ m))]

def induction (cs : Signature) (I : T) (ps : Constructor → List Rule) : List Rule :=
  Script.induction (body cs) I (branches ps cs)

theorem induction_proves {n : Nat} {cs : Signature} (wf : check n cs)
    {Γ : Context} {I : T} {ps : Constructor → List Rule}
    (h : ∀ c ∈ cs, Script.Proves (ps c) Γ (c.branch.inst (.meet (datatype cs) I)) I) :
    Script.Proves (induction cs I ps) Γ (datatype cs) I :=
  Script.induction_proves (positive wf) (branches_prove h)

def tree : Signature :=
  [⟨"leaf",.var 1⟩,⟨"node",.prod (.var 0) (.var 0)⟩]

theorem tree_ok : check 1 tree = true := by decide
theorem negative_rejected : check 0 [⟨"bad",.arr (.var 0) .bot⟩] = false := by decide

/-- An inductive declaration with a positive recursive function field. -/
def rose : Signature := [⟨"leaf",.var 1⟩,⟨"branch",.arr (.var 1) (.var 0)⟩]
theorem rose_ok : check 1 rose = true := by decide

def treeTop : Signature :=
  [⟨"leaf",T.top⟩,⟨"node",.prod (.var 0) (.var 0)⟩]

def treeProof (c : Constructor) : List Rule :=
  if c.tag = "leaf" then [.fold (body treeTop),.inl,.prod,.refl,.bool 5]
  else [.fold (body treeTop),.inr,.inl,.prod,.refl,.prod,.right,.refl,.right,.refl]

def treeCert : Certificate :=
  let lhs := datatype tree
  let rhs := datatype treeTop
  ⟨T.top,.all (T.inc lhs rhs),
    [.allR,.reflect lhs rhs] ++ induction tree rhs treeProof⟩

theorem tree_checked : treeCert.check = true := by decide +kernel
end Signature
end ProofSTT.Algebra
