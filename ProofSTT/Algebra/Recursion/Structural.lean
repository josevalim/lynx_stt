import ProofSTT.Algebra.Recursion.Termination

/-!
Structural recursion produces replayable termination evidence. To handle
paths deeper than one field, strengthen the induction invariant to require
accessibility at every node, including descendants skipped by a call.
-/
namespace ProofSTT.Algebra.Recursion
open T Ty

def nonpair := T.neg (.prod top top)
def treeStep (a : T) := T.join nonpair (.prod a a)
def treeBody := treeStep (.var 0)
def trees := treeBody.mu

theorem finite (ρ : Model) (x : Val) : trees.den ρ x := by
  induction x using (measure (fun v : Val => sizeOf v)).wf.induction with
  | h x ih =>
    apply T.fold ρ (b := treeBody) rfl
    cases x with
    | cons l r =>
      exact Or.inr ⟨ih l (by change sizeOf l < sizeOf (Val.cons l r); simp; omega),
        ih r (by change sizeOf r < sizeOf (Val.cons l r); simp; omega)⟩
    | _ => exact Or.inl (fun h => h)

namespace Plan
variable {Γ : Context} {q : Plan} {X : T}

def safeBody (p : Plan) := T.meet treeBody p.pre
def safe (p : Plan) := p.safeBody.mu

theorem safe_positive (p : Plan) : p.safeBody.positive :=
  Bool.and_eq_true_iff.mpr ⟨rfl,p.positive⟩

def safe_tree (p : Plan) : D Γ p.safe (treeStep p.safe) :=
  D.one (.unroll p.safeBody)
    (D.left (D.refl _) : D Γ (p.safeBody.inst p.safe) (treeStep p.safe))
    (by simp [Rule.step,p.safe_positive,safe]; rfl)

def subtree (d : D Γ X (treeStep X)) : (ds : Path) → D Γ X (Path.pre ds X)
  | [] => D.refl _
  | .left::ds => d.trans (D.casesOnJoin (D.inl (D.refl _))
      (D.inr (D.pair (subtree d ds) (D.greatest _))))
  | .right::ds => d.trans (D.casesOnJoin (D.inl (D.refl _))
      (D.inr (D.pair (D.greatest _) (subtree d ds))))

def path (d : D Γ X (treeStep X)) (ds : Path) (h : !ds.isEmpty) :
    D Γ (treeStep X) (Path.pre ds X) := by
  cases ds with
  | nil => contradiction
  | cons side ds =>
    cases side with
    | left =>
      exact D.casesOnJoin (D.inl (D.refl _))
        (D.inr (D.pair (subtree d ds) (D.greatest _)))
    | right =>
      exact D.casesOnJoin (D.inl (D.refl _))
        (D.inr (D.pair (D.greatest _) (subtree d ds)))

def stepProof (d : D Γ X (treeStep X)) :
    (p : Plan) → p.structural → D Γ (treeStep X) (p.pre.inst X)
  | .pure _, _ => D.greatest _
  | .map _ a, h => stepProof d a h
  | .pair a b,h => D.both (stepProof d a (Bool.and_eq_true_iff.mp h).1)
      (stepProof d b (Bool.and_eq_true_iff.mp h).2)
  | .branch _ a b,h => D.both (D.inr (stepProof d a (Bool.and_eq_true_iff.mp h).1))
      (D.inr (stepProof d b (Bool.and_eq_true_iff.mp h).2))
  | .down ds,h => by rw [pre,Path.inst_pre]; exact path d ds h
  | .jump _,h => by contradiction

def structuralProof (h : q.structural) : D Γ trees q.domain :=
  let step : D Γ (treeStep q.safe) q.safe :=
    D.fold q.safeBody q.safe_positive (D.both (D.refl _) (stepProof q.safe_tree q h))
  let all : D Γ trees q.safe := D.least treeBody q.safe step
  let enough : D Γ q.safe q.domain :=
    D.least q.safeBody q.domain (D.right (D.fold q.pre q.positive (D.refl _)))
  all.trans enough

def certificate (h : q.structural) : Certificate := (structuralProof h (Γ := [])).certificate

theorem accepted (h : q.structural) : q.verify trees (certificate h) = true := by
  have k := (structuralProof h (Γ := [])).checked rfl q.domain_closed
  simp only [verify,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨k,rfl⟩,rfl⟩

theorem structural_total (h : q.structural) (x : Val) : q.Terminates x :=
  verify_sound (accepted h) (fun _ => empty) (finite _ x)

end Plan
end ProofSTT.Algebra.Recursion
