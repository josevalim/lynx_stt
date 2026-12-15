import ProofSTT.Algebra.Arithmetic.Closure

/-!
Open arithmetic judgments compile under a context of inclusion hypotheses.
A number variable is either the default zero or has a retained singleton
and membership hypothesis. A set variable denotes an unrestricted type.
-/
namespace ProofSTT.Algebra.Arithmetic
open T

def bound (a : T) : T := .meet a.single (inc a nat)

structure Number (Δ : Context) (a : T) where
  single : D Δ top a.single
  member : D Δ a nat

structure Environment (Δ : Context) (e s : Subst) (Γ : List Formula) : Prop where
  numbers : ∀ i, e i = .nil ∨ (top,bound (e i)) ∈ Δ
  facts : ∀ p ∈ Γ, (top,p.compile e s) ∈ Δ

namespace Environment
variable {Δ : Context} {e s : Subst} {Γ : List Formula}

theorem init : Environment [] (fun _ => .nil) (fun _ => .bot) [] :=
  ⟨fun _ => .inl rfl,by simp⟩

theorem assume (h : Environment Δ e s Γ) (p : Formula) :
    Environment ((top,p.compile e s)::Δ) e s (p::Γ) := by
  constructor
  · intro i
    exact (h.numbers i).imp_right (List.mem_cons_of_mem _)
  · intro q k
    rcases List.mem_cons.mp k with rfl | m
    · exact .head _
    · exact .tail _ (h.facts _ m)

theorem bound_up (a : T) : (bound a).up = bound a.up := by
  have k : a.up.rename (liftRen Nat.succ) = a.up.up := by
    unfold up
    rw [rename_comp,rename_comp]
    rfl
  change T.meet (T.meet _ (.all (.join
    (inc (a.up.rename (liftRen Nat.succ)) (.var 0))
    (inc (a.up.rename (liftRen Nat.succ)) (.neg (.var 0)))))) _ = _
  rw [k]
  rfl

theorem lift_fact {p : T} (h : (top,p) ∈ Δ) : (top,p.up) ∈ liftCtx Δ :=
  List.mem_map.mpr ⟨(top,p),h,rfl⟩

theorem lift_number (h : Environment Δ e s Γ) (i : Nat) :
    lift e i = .nil ∨ (top,bound (lift e i)) ∈ liftCtx Δ := by
  rcases h.numbers i with a | b
  · left; rw [lift,a]; rfl
  · right
    have d := lift_fact b
    rw [bound_up] at d
    exact d

theorem num (h : Environment Δ e s Γ) :
    Environment ((top,bounded nat)::liftCtx Δ) (extend e) (lift s) (Γ.map Formula.upNum) := by
  constructor
  · intro i
    cases i with
    | zero => exact .inr (.head _)
    | succ i => exact (h.lift_number i).imp_right (List.mem_cons_of_mem _)
  · intro p k
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp k
    rw [Formula.upNum_compile]
    exact .tail _ (lift_fact (h.facts a m))

theorem set (h : Environment Δ e s Γ) :
    Environment (liftCtx Δ) (lift e) (extend s) (Γ.map Formula.upSet) := by
  refine ⟨h.lift_number,?_⟩
  intro p k
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp k
  rw [Formula.upSet_compile]
  exact lift_fact (h.facts a m)

def variableAt (h : Environment Δ e s Γ) (i : Nat) : Number Δ (e i) := by
  by_cases k : e i = .nil
  · rw [k]; exact ⟨D.single_nil,Closure.zero⟩
  · have d : D Δ top (bound (e i)) := D.assumption ((h.numbers i).resolve_left k)
    exact ⟨d.projectL,d.projectR.read⟩

def term (h : Environment Δ e s Γ) : (x : Num) → Number Δ (x.compile e)
  | .var i => h.variableAt i
  | .zero => ⟨D.single_nil,Closure.zero⟩
  | .succ a =>
    let i := term h a
    ⟨D.single_pair D.single_nil i.single,Closure.next (D.refl _) i.member⟩
  | .add a b =>
    let i := term h a
    let j := term h b
    ⟨D.singletonImage _ add_closed (D.single_pair i.single j.single),
      Closure.app add_closed (D.lemmaOf Closure.addition_checked)
        i.single i.member j.single j.member⟩
  | .mul a b =>
    let i := term h a
    let j := term h b
    ⟨D.singletonImage _ mul_closed (D.single_pair i.single j.single),
      Closure.app mul_closed (D.lemmaOf Closure.multiplication_checked)
        i.single i.member j.single j.member⟩

end Environment
end ProofSTT.Algebra.Arithmetic
