import ProofSTT.Algebra.Derivation
import ProofSTT.Algebra.Scope

/-!
Deriving comprehension from singletons, Boolean operations and quantifiers.
There is no rule in the kernel for comprehension or predicate application.
The proof of the difficult direction opens the existential in collect,
separates the two singletons, and uses substitution in the equal case.
-/
namespace ProofSTT.Algebra
open T

namespace D
variable {Γ : Context} {p x y : T}

/-- Two singletons with different answers to the same test are disjoint. -/
def separate (p : T) (sx : D Γ top x.single) (sy : D Γ top y.single)
    (u : D Γ top (p.inst x)) (v : D Γ top (.neg (p.inst y))) :
    D Γ x (.neg y) := by
  apply read
  let facts := T.meet (T.join (inc x y) (inc x (.neg y)))
    (.meet (T.join (inc y x) (inc y (.neg x))) (.meet (p.inst x) (.neg (p.inst y))))
  refine cut ((sx.splitAt y).both ((sy.splitAt x).both (u.both v))) ?_
  refine orCases (projectL (hyp (a := top) (b := facts) 0)) rfl rfl ?_ (hyp 0)
  refine orCases (projectL (projectR (hyp (a := top) (b := facts) 1))) rfl rfl ?_ ?_
  · have tests := (hyp (Γ := (top,inc y x)::(top,inc x y)::(top,facts)::Γ)
      (a := top) (b := facts) 2).projectR.projectR
    let eq := replace p (Γ := (top,inc y x)::(top,inc x y)::(top,facts)::Γ) (a := x) (b := y) (read (hyp 1)) (read (hyp 0))
    exact ((tests.projectL.trans eq).contradiction tests.projectR).trans (absurd _)
  · exact reflect (flipNeg (read (hyp 0)))

/-- If the test fails at x, every y selected by collect is disjoint from x. -/
def excludes (hp : p.uniform) (sx : D Γ top x.single)
    (n : D Γ top (.neg (p.inst x))) : D Γ (collect p) (.neg x) := by
  refine cut (sx.both n) ?_
  apply exL
  refine assumeL (p := bounded top) rfl (assumeL hp ?_)
  let y := T.var 0
  let facts := T.meet x.single (.neg (p.inst x))
  let Δ := (top,p)::(top,bounded top)::liftCtx ((top,facts)::Γ)
  let b : D Δ top y.single := projectL (hyp (a := top) (b := bounded top) 1)
  let f : D Δ top facts.up := hyp 2
  have t : D Δ top x.up.single := by
    have d := f.projectL
    change D Δ top (.meet (.neg (inc x.up .bot))
      (.all (.join (inc (x.up.rename (liftRen Nat.succ)) y)
        (inc (x.up.rename (liftRen Nat.succ)) (.neg y))))) at d
    have e : x.up.rename (liftRen Nat.succ) = x.up.up := by
      unfold up
      rw [rename_comp,rename_comp]
      rfl
    rw [e] at d
    exact d
  refine separate (Γ := Δ) (x := y) (y := x.up) p.under b t ?_ ?_
  · rw [here]
    exact hyp 0
  · rw [inst_shift]
    exact f.projectR

def collect_out (hp : p.uniform) (sx : D Γ top x.single) :
    D Γ (inc x (collect p)) (p.inst x) := by
  refine cut sx (assumeH rfl (byContra (uniform_bind hp _) ?_))
  let Δ := (top,T.neg (p.inst x))::(top,inc x (collect p))::(top,x.single)::Γ
  let s : D Δ top x.single := hyp 2
  let m : D Δ x (collect p) := read (hyp 1)
  let n : D Δ (collect p) (.neg x) := excludes hp s (hyp 0)
  let empty := (refl x).contradiction (m.trans n)
  exact empty.reflect.contradiction s.projectL

theorem single_inst (x : T) : (single (.var 0)).inst x = single x := rfl

def collect_in (hp : p.uniform) (sx : D Γ top x.single) :
    D Γ (p.inst x) (inc x (collect p)) := by
  refine cut sx (assumeH (uniform_bind hp _) (reflect ?_))
  refine exR (.meet (bounded top) (.meet p (.var 0))) x ?_
  let Δ := (top,p.inst x)::(top,x.single)::Γ
  let s : D Δ top x.single := hyp 1
  let m : D Δ top (p.inst x) := hyp 0
  exact both ((greatest x).trans (s.both (greatest x).reflect))
    (((greatest x).trans m).both (refl x))

def beta (hp : p.uniform) (sx : D Γ top x.single) :
    D Γ top (eqv (inc x (collect p)) (p.inst x)) :=
  (collect_out hp sx).reflect.both (collect_in hp sx).reflect

end D

namespace Comprehension
/-- The free position zero in p denotes the element. In the conclusion it
has moved under an extra binder for the set being constructed. -/
def schema (p : T) := ex (every top (eqv (inc (.var 0) (.var 1)) p.under))

def proof {p : T} (hp : p.uniform) (Γ : Context) : D Γ top (schema p) := by
  refine D.exR _ (collect p) ?_
  apply D.allR
  apply D.introH (b := bounded top) rfl
  change D _ top (eqv (inc (.var 0) (collect p).up)
    (p.under.bind (liftSub (push (collect p) T.var))))
  rw [inst_under]
  have s : D ((top,bounded top)::liftCtx Γ) top (single (.var 0)) :=
    D.projectL (D.hyp (a := top) (b := bounded top) 0)
  have d := D.beta (p := p.under) (uniform_rename hp _) s
  rw [here] at d
  exact d

theorem closed {p : T} (h : p.scopedAt 1) : (schema p).scopedAt 0 := by
  apply scoped_every (a := top) (n := 1) rfl
  apply scoped_eqv (scoped_inc rfl rfl)
  apply scoped_rename h
  intro i hi
  have e : i = 0 := by omega
  subst i
  decide

theorem checked {p : T} (hp : p.uniform) (h : p.scopedAt 1) :
    (proof hp []).certificate.check = true :=
  (proof hp []).checked rfl (closed h)

end Comprehension
end ProofSTT.Algebra

namespace ProofSTT.Algebra.Comprehension
open T Ty

theorem meaning {p : T} (hp : p.uniform) (ρ : Model) (v : Val) :
    (schema p).den ρ v ↔ ∃ A : SetV, ∀ x, A x ↔ p.den (push (one x) ρ) v := by
  simp only [schema,den_ex,den_every,den_top,any,true_implies,den_eqv]
  apply exists_congr
  intro A
  apply forall_congr'
  intro x
  have shift : p.under.den (push (one x) (push A ρ)) = p.den (push (one x) ρ) := by
    unfold under den
    rw [eval_rename]
    congr 1
    funext i
    cases i <;> rfl
  rw [shift]
  have e (w : Val) :
      (inc (.var 0) (.var 1)).den (push (one x) (push A ρ)) w ↔ A x := by
    rw [den_inc]
    exact one_sub x A
  constructor
  · intro h
    exact (e v).symm.trans (iff_of_eq (congrFun h v))
  · intro h
    funext w
    exact propext ((e w).trans (h.trans
      ⟨uniform_sound runtime hp _ _ _,uniform_sound runtime hp _ _ _⟩))

/-- The arithmetic language is a source of uniform predicate templates.
The quantifiers may include full set quantifiers of arbitrary nesting. -/
theorem uniform (p : Arithmetic.Formula) (e s : Arithmetic.Subst) : (p.compile e s).uniform := by
  induction p generalizing e s with
  | falsum | eq | mem => rfl
  | imp p q i j => exact Bool.and_eq_true_iff.mpr ⟨i _ _,j _ _⟩
  | allNum p i => exact Bool.and_eq_true_iff.mpr ⟨rfl,i _ _⟩
  | allSet p i => exact i _ _

def instanceFor (p : Arithmetic.Formula) : T := p.compile (fun _ => .var 0) (fun _ => .bot)

def certificate (p : Arithmetic.Formula) : Certificate :=
  (proof (p := instanceFor p) (uniform p _ _) []).certificate

theorem accepted (p : Arithmetic.Formula) : (certificate p).check = true :=
  checked (p := instanceFor p) (uniform p _ _) (p.scoped (fun _ => rfl) (fun _ => rfl))

/-- Obtain comprehension for a numerical predicate from the checked stream.
The one free number argument replaces all free numerical positions. -/
theorem arithmetic (p : Arithmetic.Formula) :
    ∃ A : Ty Nat, ∀ n, A n ↔ p.holds (fun _ => n) (fun _ => empty) := by
  let ρ : Model := fun _ => empty
  have m : (schema (instanceFor p)).den ρ .nil :=
    Certificate.sound (accepted p) ρ .nil (fun h => h)
  obtain ⟨A,h⟩ := (meaning (uniform p _ _) ρ _).mp m
  exact ⟨fun n => A (encode n),fun n => (h _).trans
    (p.correct _ (fun _ => rfl) (fun _ _ => Iff.rfl))⟩

def sample : Certificate := certificate (.allSet (.imp (.mem (.var 0) 0) (.mem .zero 0)))

end ProofSTT.Algebra.Comprehension
