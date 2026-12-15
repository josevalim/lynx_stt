import ProofSTT.Foundation.Hierarchy.Abstraction
import ProofSTT.Foundation.Hierarchy.Goals

/-!
Certificate rules for extensional dependent functions. Each rule matches
an expansion in the original syntax. In particular a mathematical lambda
is a boxed set of pairs, and its application is a decoded fiber.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

namespace Mixed

theorem same_sum (i : Nat) (a b : Term) :
    sum (.id (i := i)) .id a b = sigma i a b := rfl
theorem same_pi (i : Nat) (a b : Term) :
    pi (.id (i := i)) .id a b = piSpace i a b := rfl
theorem same_app (i : Nat) (f x : Term) :
    app (.id (i := i)) .id f x = applyTo i f x := rfl

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j k)

theorem extensional {ρ : Assignment} {a b f g : Term} {w z : Domain (k+1)}
    (hf : eval ρ (k+1) f = one w) (hg : eval ρ (k+1) g = one z)
    (df : eval ρ (k+1) (pi u v a b) w) (dg : eval ρ (k+1) (pi u v a b) z) :
    eval ρ (k+1) f = eval ρ (k+1) g ↔ ∀ x, eval ρ i a x →
      eval (add (one x) ρ) j (app u v f.up (.var 0)) =
      eval (add (one x) ρ) j (app u v g.up (.var 0)) := by
  obtain ⟨F,rfl⟩ := (full ..).mp df
  obtain ⟨G,rfl⟩ := (full ..).mp dg
  have e (x : {x // eval ρ i a x}) (t : Term) (H : Section (eval ρ i a) (family ρ i j b))
      (s : eval ρ (k+1) t = one (Hierarchy.box (graph u v H))) :
      eval (add (one x.val) ρ) j (app u v t.up (.var 0)) = one (H x).val :=
    v.back_single _ _ ((application _ _
      (show eval (add (one x.val) ρ) (k+1) t.up = _ from (eval_up ..).trans s)
      (u.singleton _ (.var 0) (by simp))).trans (graph_apply u v H x))
  rw [hf,hg]
  constructor
  · intro h x m
    rw [e ⟨x,m⟩ f F hf,e ⟨x,m⟩ g G hg]
    have q : Hierarchy.box (graph u v F) = Hierarchy.box (graph u v G) := by
      change one _ _
      rw [← h]; rfl
    rw [(graph_ext ..).mp ((box_eq ..).mp q)]
  · intro h
    have q : F = G := by
      funext x; apply Subtype.ext
      have l := h _ x.property
      rw [e x f F hf,e x g G hg] at l
      change one _ _
      rw [← l]; rfl
    rw [q]

end Mixed

namespace Term

/-- A value expression denotes a singleton and its point is in the type. -/
def typed (i : Nat) (x a : Term) := meet (single i x) (inc i x a)

@[simp] theorem holds_typed (ρ : Assignment) (i : Nat) (x a : Term) :
    holds ρ (typed i x a) ↔ ∃ z, eval ρ i x = one z ∧ eval ρ i a z := by
  rw [typed,holds_meet,holds_single,holds_inc]
  constructor
  · rintro ⟨⟨z,h⟩,s⟩
    rw [h,one_le] at s
    exact ⟨z,h,s⟩
  · rintro ⟨z,h,s⟩
    exact ⟨⟨z,h⟩,by rw [h,one_le]; exact s⟩

/-- Reject implausibly large rank gaps before constructing their nested
lifts. Each lift or decoding contributes at least one node to the goal. -/
def height : Term → Nat
  | .neg a | .box a | .all _ a => height a + 1
  | .meet a b | .join a b | .arr a b | .prod a b | .iUnion _ a b =>
    max (height a) (height b) + 1
  | _ => 1

end Term

inductive MapRule where
  | intro (domain family body : Term)
  | apply (domain family f x : Term)
  | beta (domain body x : Term)
  | eta (domain family f : Term)
  deriving Repr

namespace MapRule
open Mixed

def expand {i j k : Nat} (u : Promotion i k) (v : Promotion j k) (r : MapRule) (g : Goal) :
    Option (List Goal) :=
  let ⟨Γ,Δ,l,a,b⟩ := g
  match r with
  | .intro d p t =>
    if l = k+1 ∧ a = lam u v d t ∧ b = pi u v d p then
      some [⟨i::Γ,extend Δ i d,0,truth,single j t⟩,⟨i::Γ,extend Δ i d,j,t,p⟩]
    else none
  | .apply d p f x =>
    if l = 0 ∧ a = truth ∧ p.valid (i::Γ) j ∧ b = typed j (app u v f x) (p.inst x) then
      some [⟨Γ,Δ,0,truth,typed (k+1) f (pi u v d p)⟩,⟨Γ,Δ,0,truth,typed i x d⟩]
    else none
  | .beta d t x =>
    if l = 0 ∧ a = truth ∧ t.valid (i::Γ) j ∧ b = eqv j (app u v (lam u v d t) x) (t.inst x)
    then some [⟨Γ,Δ,0,truth,typed i x d⟩] else none
  | .eta d p f =>
    if l = 0 ∧ a = truth ∧ b = eqv (k+1) (lam u v d (app u v f.up (.var 0))) f then
      some [⟨Γ,Δ,0,truth,typed (k+1) f (pi u v d p)⟩]
    else none

theorem sound_expand {i j k : Nat} (u : Promotion i k) (v : Promotion j k) (r : MapRule)
    (g : Goal) (h : Solved (r.expand u v g)) : g.Valid := by
  obtain ⟨Γ,Δ,l,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Δ at e
  change eval ρ l a ⊑ eval ρ l b
  cases r <;> simp only [expand] at h <;> split at h <;> try contradiction
  case intro.isTrue d p t cond =>
    obtain ⟨rfl,rfl,rfl⟩ := cond
    obtain ⟨s,m⟩ := (solved_two ..).mp h
    exact Mixed.intro u v ρ d p t fun _ n => Goal.witness s m (e.extend n)
  case apply.isTrue d p f x cond =>
    obtain ⟨rfl,rfl,hp,rfl⟩ := cond
    obtain ⟨s,m⟩ := (solved_two ..).mp h
    obtain ⟨_,hf,df⟩ := (holds_typed ..).mp (Goal.fact s e)
    obtain ⟨_,hx,dx⟩ := (holds_typed ..).mp (Goal.fact m e)
    exact (one_le ..).mpr ((holds_typed ..).mpr (elimination u v ρ d p hp hf df hx dx))
  case beta.isTrue d t x cond =>
    obtain ⟨rfl,rfl,ht,rfl⟩ := cond
    obtain ⟨_,hx,dx⟩ := (holds_typed ..).mp (Goal.fact ((solved_one ..).mp h) e)
    exact (one_le ..).mpr ((holds_eqv ..).mpr (beta_inst u v ρ d t ht dx hx))
  case eta.isTrue d p f cond =>
    obtain ⟨rfl,rfl,rfl⟩ := cond
    obtain ⟨_,hf,df⟩ := (holds_typed ..).mp (Goal.fact ((solved_one ..).mp h) e)
    exact (one_le ..).mpr ((holds_eqv ..).mpr (Mixed.eta u v ρ d p hf df))

def step (i j : Nat) (r : MapRule) (g : Goal) : Option (List Goal) :=
  if i-j + (j-i) ≤ g.rhs.height then r.expand (Promotion.left i j) (Promotion.right i j) g
  else none

theorem sound (i j : Nat) (r : MapRule) (g : Goal) (h : Solved (r.step i j g)) : g.Valid := by
  unfold step at h
  split at h
  · exact sound_expand _ _ _ _ h
  · contradiction

end MapRule
end ProofSTT.Foundation.Hierarchy
