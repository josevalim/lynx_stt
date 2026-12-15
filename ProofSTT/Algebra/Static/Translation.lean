import ProofSTT.Algebra.Static.Observer

/-!
Translate the bare algebra by naming intermediate sets and checking the
relations between their names at the identity observer. The map on syntax
does not use the classical isomorphism between the two value domains.
-/
namespace ProofSTT.Algebra.Static.Observer
open Ty Carrier

abbrev Ren := Nat → Nat
def shift (r : Ren) : Ren := fun i => r i + 1
def under (r : Ren) : Ren := push 1 (fun i => r i + 5)
def env (ρ : Assignment) (r : Ren) : Model := fun i => pull (ρ (r i))

def spec : T → Ren → Nat → Form
  | .bot, _, z => same (.var z) .bot
  | .nil, _, z => same (.var z) .nil
  | .var i, r, z => same (.var z) (.var (r i))
  | .neg a, r, z =>
    name (spec a (shift r) 0) (same (.var (z+1)) (.neg (.var 0)))
  | .join a b, r, z =>
    name (spec a (shift r) 0) (name (spec b (shift (shift r)) 0)
      (same (.var (z+2)) (.join (.var 1) (.var 0))))
  | .meet a b, r, z =>
    name (spec a (shift r) 0) (name (spec b (shift (shift r)) 0)
      (same (.var (z+2)) (.meet (.var 1) (.var 0))))
  | .prod a b, r, z =>
    name (spec a (shift r) 0) (name (spec b (shift (shift r)) 0)
      (same (.var (z+2)) (.prod (.var 1) (.var 0))))
  | .arr a .bot, r, z => name (spec a (shift r) 0) (truth (z+1))
  | .all b, r, z => glb z (spec b (under r) 0)
  | _,_,_ => .bot

theorem env_under (ρ : Assignment) (r : Ren) (Z B A X Y : SetD) :
    env (AtFive ρ Z B A X Y) (under r) = push (pull X) (env ρ r) := by
  funext i
  cases i <;> rfl

theorem bottom (A : SetV) : image (contract A empty) = fun _ => image A ⊑ empty := by
  have e : image (empty : SetV) = empty := rfl
  have h : image A ⊑ empty ↔ A ⊑ empty := image_inclusion A empty
  simp only [h]
  funext v
  apply propext
  constructor
  · intro k x m
    obtain ⟨_,_,u⟩ := k x m
    exact u
  · exact fun k x m => False.elim (k x m)

theorem interchange (f : SetV → SetV) :
    image (fun x => ∀ A, f A x) = fun v => ∀ X, image (f (pull X)) v := by
  funext v
  apply propext
  change (∀ A, f A (back v)) ↔ ∀ X, f (pull X) (back v)
  exact ⟨fun h X => h _,fun h A => by simpa using h (image A)⟩

theorem spec_iff {t : T} (h : t.bare) (ρ : Assignment) (r : Ren) (z : Nat) :
    atId (spec t r z) ρ ↔ ρ z = image (t.den (env ρ r)) := by
  induction t generalizing ρ r z with
  | bot => rw [spec,same_iff]; rfl
  | nil =>
    rw [spec,same_iff]
    change ρ z = one .nil ↔ ρ z = image (one .nil)
    rw [image_nil]
  | var i =>
    rw [spec,same_iff]
    change ρ z = ρ (r i) ↔ ρ z = image (pull (ρ (r i)))
    rw [image_pull]
  | lam | atom => contradiction
  | neg a i =>
    rw [spec,name_iff (A := image (a.den (env ρ r)))
      (fun X => i h (push X ρ) (shift r) 0),same_iff]
    rfl
  | arr a b i j =>
    cases b <;> try contradiction
    rw [spec,name_iff (A := image (a.den (env ρ r)))
      (fun X => i h (push X ρ) (shift r) 0),truth_iff]
    change _ ↔ ρ z = image (contract (a.den (env ρ r)) empty)
    rw [bottom]
  | join a b i j | meet a b i j | prod a b i j =>
    simp only [T.bare,Bool.and_eq_true] at h
    let A := image (a.den (env ρ r))
    let B := image (b.den (env ρ r))
    rw [spec,name_iff (A := A) (fun X => i h.1 (push X ρ) (shift r) 0),
      name_iff (A := B) (fun Y => j h.2 (push Y (push A ρ)) (shift (shift r)) 0),same_iff]
    first | rfl | change ρ z = product A B ↔ ρ z = image (pair (a.den (env ρ r)) (b.den (env ρ r)))
    all_goals rw [image_pair]
  | all b i =>
    let f := fun A => b.den (push A (env ρ r))
    change atId (glb z (spec b (under r) 0)) ρ ↔ ρ z = image (fun x => ∀ A, f A x)
    rw [interchange]
    apply glb_iff
    intro Z B A X Y
    rw [i h,env_under]
    rfl

def check (a b : T) : Form :=
  name (spec a (shift id) 0) (name (spec b (shift (shift id)) 0) (.arr (.var 1) (.var 0)))

theorem check_iff {a b : T} (u : a.bare) (v : b.bare) (ρ : Assignment) :
    E .observer ρ ⊑ E (check a b) ρ ↔ a.den (env ρ id) ⊑ b.den (env ρ id) := by
  have s (p : Form) : E .observer ρ ⊑ E p ρ ↔ atId p ρ :=
    ⟨fun h => h _ rfl,by rintro h _ rfl; exact h⟩
  let A := a.den (env ρ id)
  let B := b.den (env ρ id)
  rw [s,check,name_iff (A := image A) (fun X => spec_iff u (push X ρ) (shift id) 0),
    name_iff (A := image B) (fun Y => spec_iff v (push Y (push (image A) ρ)) (shift (shift id)) 0)]
  exact image_inclusion A B

def arithmetic (p : Arithmetic.Formula) := check T.top (Arithmetic.translate p)
def lower (a b : T) := arithmetic (Upper.query false a b)

theorem arithmetic_iff (p : Arithmetic.Formula) (ρ : Assignment) :
    E .observer ρ ⊑ E (arithmetic p) ρ ↔ Upper.TrueInNat p :=
  (check_iff (a := T.top) rfl (Arithmetic.bare p) ρ).trans (Arithmetic.reduction ..)

theorem lower_iff {a b : T} (ha : a.scopedAt 0) (hb : b.scopedAt 0) (ρ : Assignment) :
    E .observer ρ ⊑ E (lower a b) ρ ↔ Upper.ValidInclusion a b :=
  (arithmetic_iff _ _).trans (Upper.upper false ha hb)

theorem certificate {c : Certificate} (h : c.check) (ρ : Assignment) :
    E .observer ρ ⊑ E (lower c.lhs c.rhs) ρ := by
  have bounds := h
  simp only [Certificate.check,Bool.and_eq_true] at bounds
  exact (lower_iff bounds.1.1 bounds.1.2 ρ).mpr (Certificate.sound h)

end ProofSTT.Algebra.Static.Observer

namespace ProofSTT.Algebra.Static.Observer

/-- Check scope and exclude recursive binders, atom literals and the observer literal. -/
def simple (n : Nat) : Form → Bool
  | .var i => decide (i < n)
  | .neg a => simple n a
  | .join a b | .meet a b | .prod a b | .arr a b => simple n a && simple n b
  | .all b => simple (n+1) b
  | .least _ | .guarded _ | .atom _ | .observer => false
  | .nil | .bot => true

theorem glb_simple {n z : Nat} {p : Form} (u : z < n) (h : simple (n+5) p) :
    simple n (glb z p) := by
  simp [glb,imp,iffF,ex,same,simple,h,u]

theorem spec_simple {n m z : Nat} {t : T} (r : Ren) (h : t.scopedAt n) (k : z < m)
    (e : ∀ i, i < n → r i < m) : simple m (spec t r z) := by
  induction t generalizing n m z r with
  | nil | bot | lam | atom => simp [spec,same,simple,k]
  | var i =>
    simp [T.scopedAt] at h
    simp [spec,same,simple,k,e i h]
  | neg a i =>
    have u := i (m := m+1) (z := 0) (shift r) h (Nat.zero_lt_succ _)
      (fun j p => Nat.succ_lt_succ (e j p))
    simp [spec,name,ex,same,simple,u,k]
  | arr a b i j =>
    simp only [T.scopedAt,Bool.and_eq_true] at h
    have u := i (m := m+1) (z := 0) (shift r) h.1 (Nat.zero_lt_succ _)
      (fun j p => Nat.succ_lt_succ (e j p))
    cases b <;> try rfl
    simp [spec,name,ex,truth,imp,same,simple,top,u,k]
  | join a b i j | meet a b i j | prod a b i j =>
    simp only [T.scopedAt,Bool.and_eq_true] at h
    have u := i (m := m+1) (z := 0) (shift r) h.1 (Nat.zero_lt_succ _)
      (fun j p => Nat.succ_lt_succ (e j p))
    have v := j (m := m+2) (z := 0) (shift (shift r)) h.2 (Nat.zero_lt_succ _)
      (fun j p => Nat.succ_lt_succ (Nat.succ_lt_succ (e j p)))
    simp [spec,name,ex,same,simple,u,v,k]
  | all b i =>
    apply glb_simple k
    apply i (n := n+1) (under r) h (Nat.zero_lt_succ _)
    intro j p
    cases j with
    | zero => simp [under,push]
    | succ j =>
      have q := e j (Nat.lt_of_succ_lt_succ p)
      simp [under,push,q]

theorem check_simple {a b : T} {n : Nat} (u : a.scopedAt n) (v : b.scopedAt n) :
    simple n (check a b) := by
  have x := spec_simple (m := n+1) (z := 0) (shift id) u (Nat.zero_lt_succ _)
    (fun _ => Nat.succ_lt_succ)
  have y := spec_simple (m := n+2) (z := 0) (shift (shift id)) v (Nat.zero_lt_succ _)
    (fun _ h => Nat.succ_lt_succ (Nat.succ_lt_succ h))
  simp [check,name,ex,simple,x,y]

theorem closed (p : Arithmetic.Formula) : simple 0 (arithmetic p) :=
  check_simple (a := T.top) rfl (Arithmetic.closed p)

end ProofSTT.Algebra.Static.Observer
