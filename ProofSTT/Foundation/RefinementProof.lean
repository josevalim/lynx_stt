import ProofSTT.Foundation.ProgramProof

/-!
Proofs about the selector and refinements, constructed solely from
Boolean, substitution and binder rules. The elimination premise checks
that the selected condition can only contain the truth witness.
-/
namespace ProofSTT.Foundation.D
open T

variable {Γ : Context} {a b p x : T}

def refinementIn (p : T) (s : D Γ truth (single x)) (m : D Γ x a)
    (u : D Γ truth (p.inst x)) : D Γ x (refinement a p) := by
  apply unionR _ s m
  exact whenIntro u _

def refineBound (a p : T) : D Γ (refinement a p) a :=
  unionL (unionL (hyp 3))

def away (s : D Γ truth (single x)) (n : D Γ truth (notP (p.inst x)))
    (pure : ∀ {Δ}, D Δ p.up truth) : D Γ (refinement a p) (.neg x) := by
  apply cut (s.both n)
  apply unionL
  apply unionL
  apply split (.var 1) x.up.up
  · let Δ := (T.var 1,x.up.up) :: extend (extend ((truth,.meet (single x)
      (notP (p.inst x)))::Γ) a) p
    have old : D Δ truth (.meet (single x.up.up) (notP (p.inst x).up.up)) :=
      hyp 5 (by rw [← T.up_single,← T.up_single]; rfl)
    have back := unique old.projectL (hyp 3) (hyp 0)
    have atZ : D Δ truth p.up :=
      (unique (literal .nil) (hyp 1) ((hyp 2).trans pure)).trans (hyp 2)
    have sub := replace p.under.under (hyp 0) back
    change D Δ (p.under.under.inst (T.var 0).up) (p.under.under.inst x.up.up) at sub
    rw [inst_shift,here,inst_shift,inst_shift] at sub
    exact empty (literal .nil) ((atZ.trans sub).contradiction old.projectR.projectR)
  · exact (unique (hyp 4) (hyp 0) (hyp 1).projectL).trans (hyp 1).projectR

def refinementOut (s : D Γ truth (single x)) (u : D Γ x (refinement a p))
    (pure : ∀ {Δ}, D Δ p.up truth) : D Γ truth (p.inst x) := by
  apply cut (s.both u.reflect)
  apply byContra
  have k : D ((truth,notP (p.inst x))::(truth,.meet (single x)
      (inc x (refinement a p)))::Γ) truth (.meet (single x) (inc x (refinement a p))) := hyp 1
  exact empty k.projectL (k.projectR.read.contradiction (away k.projectL (hyp 0) pure).disjoint)

def collectIn (p : T) (s : D Γ truth (single x)) (u : D Γ truth (p.inst x)) :
    D Γ x (collect p) := refinementIn p s (greatest _) u

def extractInc (s : D Γ truth (single x)) {u v : T}
    (m : D Γ x (refinement a (inc u v))) : D Γ (u.inst x) (v.inst x) :=
  read (refinementOut s m (left (refl _)))

end ProofSTT.Foundation.D
