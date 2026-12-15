import ProofSTT.Foundation.Hierarchy.Tarski.Naturality

/-!
Substitution of open ranked certificates. A change of context consists
of a simultaneous substitution of *types* and a map of assumption
positions. These data are used only when generating new proof streams.
In particular, a receiving checker never has to trust a substitution.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

theorem Term.bind_inst (σ : Nat → Term) (b x : Term) :
    (b.inst x).bind σ = (b.bind (liftSub σ)).inst (x.bind σ) := by
  rw [inst,inst,bind_comp,bind_comp]
  apply congrArg (fun s => b.bind s)
  funext n
  cases n with
  | zero => rfl
  | succ n => exact (inst_up (σ n) (x.bind σ)).symm

def Claim.subst (σ : Nat → Term) (c : Claim) :=
  Claim.mk c.level (c.lhs.bind σ) (c.rhs.bind σ)

theorem Claim.subst_up (σ : Nat → Term) (c : Claim) :
    c.up.subst (liftSub σ) = (c.subst σ).up := by
  simp only [Claim.up,Claim.subst,bind_up]

namespace Instantiation

structure Change where
  σ : Nat → Term
  idx : Nat → Nat

def Change.cons (m : Change) := Change.mk m.σ (T.liftRen m.idx)
def Change.lift (m : Change) := Change.mk (liftSub m.σ) m.idx
def Change.extend (m : Change) := m.lift.cons.cons

/-- Sorted contexts are sent to sorted contexts. The implication in
the third field lets us use the original replay's sorting checks
at *each* premise, including the premises of a cut. -/
structure Fits (m : Change) (Γ : Scope) (Δ : Context) (Θ : Scope) (Ξ : Context) : Prop where
  levels : ∀ n i, Γ[n]? = some i → (m.σ n).valid Θ i
  facts : ∀ n c, Δ[n]? = some c → Ξ[m.idx n]? = some (c.subst m.σ)
  sortedCtx : Scoped Γ Δ → Scoped Θ Ξ

variable {Γ Θ : Scope} {Δ Ξ : Context} {m : Change} {i j : Nat} {a b : Term}

namespace Fits

theorem term (f : Fits m Γ Δ Θ Ξ) (s : a.valid Γ i) :
    (a.bind m.σ).valid Θ i := valid_bind s f.levels

theorem cons (f : Fits m Γ Δ Θ Ξ) (i : Nat) (a b : Term) :
    Fits m.cons Γ (⟨i,a,b⟩ :: Δ) Θ (⟨i,a.bind m.σ,b.bind m.σ⟩ :: Ξ) where
  levels := f.levels
  facts n c h := by
    cases n with
    | zero =>
      cases Option.some.inj h
      rfl
    | succ n => exact f.facts n c h
  sortedCtx s := (f.sortedCtx s.tail).cons (f.term s.head.1) (f.term s.head.2)

theorem lift (f : Fits m Γ Δ Θ Ξ) (i : Nat) :
    Fits m.lift (i::Γ) (liftCtx Δ) (i::Θ) (liftCtx Ξ) where
  levels n j h := by
    cases n with
    | zero => cases Option.some.inj h; exact valid_here ..
    | succ n => exact valid_up (f.levels n j h) i
  facts n c h := by
    simp only [liftCtx,List.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨d,k,rfl⟩ := h
    simp only [liftCtx,List.getElem?_map,Change.lift,f.facts n d k,Option.map_some,Claim.subst_up]
  sortedCtx s := (f.sortedCtx s.drop).lift i

theorem family (f : Fits m Γ Δ Θ Ξ) (s : a.valid (j::Γ) i) :
    (a.bind (liftSub m.σ)).valid (j::Θ) i := (f.lift j).term s

theorem extend (f : Fits m Γ Δ Θ Ξ) (i : Nat) (a : Term) :
    Fits m.extend (i::Γ) (Hierarchy.extend Δ i a) (i::Θ) (Hierarchy.extend Ξ i (a.bind m.σ)) := by
  have t := ((f.lift i).cons i (.var 0) a.up).cons 0 truth (single i (.var 0))
  simp only [Change.lift,Change.cons,bind_up,bind_single] at t
  exact t

theorem sorted (f : Fits m Γ Δ Θ Ξ) (s : (Goal.mk Γ Δ i a b).sorted) :
    (Goal.mk Θ Ξ i (a.bind m.σ) (b.bind m.σ)).sorted := by
  simp only [Goal.sorted,Bool.and_eq_true] at s
  exact (f.sortedCtx s.2).goal (f.term s.1.1) (f.term s.1.2)

end Fits

inductive Stack : List Change → List Goal → List Goal → Prop where
  | nil : Stack [] [] []
  | cons {Γ Δ Θ Ξ m ms gs hs i a b} (f : Fits m Γ Δ Θ Ξ) (tail : Stack ms gs hs) :
      Stack (m::ms) (⟨Γ,Δ,i,a,b⟩::gs) (⟨Θ,Ξ,i,a.bind m.σ,b.bind m.σ⟩::hs)

theorem Stack.append {ms ns gs hs xs ys} (h : Stack ms gs hs) (l : Stack ns xs ys) :
    Stack (ms ++ ns) (gs ++ xs) (hs ++ ys) := by
  induction h with
  | nil => exact l
  | cons f _ ih => exact .cons f ih

def Preserves (m : Change) (step next : Goal → Option (List Goal)) (kids : List Change) :=
  ∀ {Γ Δ Θ Ξ i a b gs}, Fits m Γ Δ Θ Ξ → step ⟨Γ,Δ,i,a,b⟩ = some gs →
    ∃ hs, next ⟨Θ,Ξ,i,a.bind m.σ,b.bind m.σ⟩ = some hs ∧ Stack kids gs hs

end Instantiation
end ProofSTT.Foundation.Hierarchy
