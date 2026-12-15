import ProofSTT.Algebra.Static.Locality

/-!
Contractive recursion permits a negative occurrence below a pair or arrow.
The fixed point is then unique by induction on the rank of the observation.
For positive recursion the usual least fixed point and induction also apply.
-/
namespace ProofSTT.Algebra.Static
open Ty

theorem rank_hull (n : Nat) (x v : Value) (h : x ∈ hull n v) : rank x ≤ rank v := by
  induction n generalizing v with
  | zero => simp [hull] at h; exact Nat.le_of_eq (congrArg rank h)
  | succ n ih =>
    simp only [hull,List.mem_cons,List.mem_flatMap] at h
    rcases h with rfl | ⟨y,m,k⟩
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih y k) (Nat.le_of_lt (smaller m))

def Form.guards (i : Nat) : Form → Bool
  | .var j => j != i
  | .neg a => a.guards i
  | .join a b | .meet a b => a.guards i && b.guards i
  | .all b | .least b | .guarded b => b.guards (i+1)
  | _ => true

def Until (n i : Nat) (ρ σ : Assignment) :=
  ∀ j x, rank x ≤ n → (j ≠ i ∨ rank x < n) → (ρ j x ↔ σ j x)

def Same (n : Nat) (A B : SetD) := ∀ x, rank x ≤ n → (A x ↔ B x)

variable {n i : Nat} {ρ σ : Assignment} {A B : SetD}

theorem Until.symm (e : Until n i ρ σ) : Until n i σ ρ := fun j x h k => (e j x h k).symm

theorem Until.push (e : Until n i ρ σ) (u : Same n A B) :
    Until n (i+1) (push A ρ) (push B σ) := by
  intro j x h k
  cases j with
  | zero => exact u x h
  | succ j => exact e j x h (k.imp_left (fun g l => g (congrArg Nat.succ l)))

theorem Until.below (e : Until n i ρ σ) {v : Value} (h : rank v ≤ n) (t : Form) :
    On (children v) (t.den ρ) (t.den σ) := by
  intro x m
  apply local_at t
  intro j y k
  have b := rank_hull _ y x (mem_support.mp k)
  have a := smaller m
  exact e j y (by omega) (.inr (by omega))

theorem least_until {t : Form} (e : Until n i ρ σ)
    (ih : ∀ {ρ σ}, Until n (i+1) ρ σ → Same n (t.den ρ) (t.den σ))
    {v : Value} (m : rank v ≤ n) (h : (Form.least t).den ρ v) : (Form.least t).den σ v := by
  intro A ha
  let B : SetD := fun x => rank x ≤ n → A x
  have k : Same n B A := fun _ p => ⟨fun f => f p,fun a _ => a⟩
  apply h B _ m
  intro x u p
  exact ha x ((ih (e.push k) x p).mp u)

theorem guards_sound {t : Form} (g : t.guards i) (e : Until n i ρ σ) :
    Same n (t.den ρ) (t.den σ) := by
  induction t generalizing i ρ σ with
  | var j =>
    simp [Form.guards] at g
    exact fun x h => e _ _ h (.inl g)
  | nil | observer | atom | bot => exact fun _ _ => Iff.rfl
  | neg a k => exact fun x h => not_congr (k g e x h)
  | join a b k l =>
    simp only [Form.guards,Bool.and_eq_true] at g
    exact fun x h => or_congr (k g.1 e x h) (l g.2 e x h)
  | meet a b k l =>
    simp only [Form.guards,Bool.and_eq_true] at g
    exact fun x h => and_congr (k g.1 e x h) (l g.2 e x h)
  | prod a b =>
    exact fun v m => product_iff (fun _ h => h) (e.below m a) (e.below m b)
  | arr a b =>
    exact fun v m => arrow_iff (fun _ h => h) (e.below m a) (e.below m b)
  | all t k =>
    intro v h
    exact forall_congr' fun A => k g (e.push (A := A) (B := A) (fun _ _ => Iff.rfl)) v h
  | least t k =>
    intro v m
    exact ⟨least_until e (k g) m,least_until e.symm (k g) m⟩
  | guarded t k =>
    have eq (m : Nat) :
        Same n (iter (fun X => t.den (push X ρ)) empty m)
               (iter (fun X => t.den (push X σ)) empty m) := by
      induction m with
      | zero => exact fun _ _ => Iff.rfl
      | succ _ w => exact k g (e.push w)
    exact fun v m => eq (rank v+1) v m

def step (ρ : Assignment) (b : Form) (A : SetD) := b.den (push A ρ)

theorem contractive (ρ : Assignment) {b : Form} (g : b.guards 0) (v : Value)
    (u : ∀ x, rank x < rank v → (A x ↔ B x)) : step ρ b A v ↔ step ρ b B v := by
  apply guards_sound (n := rank v) g _ v (Nat.le_refl _)
  intro j x _ k
  cases j with
  | zero => exact u _ (k.resolve_left (fun e => e rfl))
  | succ => rfl

theorem stable (ρ : Assignment) {b : Form} (g : b.guards 0) (v : Value)
    {m k : Nat} (a : rank v < m) (c : rank v < k) :
    iter (step ρ b) A m v ↔ iter (step ρ b) B k v := by
  induction m generalizing k v with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      apply contractive ρ g
      intro x p
      exact ih x (by omega) (by omega)

theorem guarded_fixed (ρ : Assignment) {b : Form} (g : b.guards 0) :
    b.guarded.den ρ = step ρ b (b.guarded.den ρ) := by
  funext v
  apply propext
  apply contractive ρ g v
  intro x m
  exact stable ρ g x m (Nat.lt_succ_self _)

theorem guarded_unique (ρ : Assignment) {b : Form} (g : b.guards 0)
    (h : A = step ρ b A) : b.guarded.den ρ = A := by
  have same (n : Nat) (v : Value) (k : rank v < n) : b.guarded.den ρ v ↔ A v := by
    induction n generalizing v with
    | zero => omega
    | succ n ih =>
      rw [guarded_fixed ρ g,congrFun h v]
      apply contractive ρ g v
      exact fun x u => ih x (by omega)
  exact funext fun v => propext (same _ v (Nat.lt_succ_self _))

theorem least_fixed (ρ : Assignment) (b : Form)
    (monotone : ∀ {A B}, A ⊑ B → step ρ b A ⊑ step ρ b B) :
    b.least.den ρ = step ρ b (b.least.den ρ) :=
  (Operator.fixed ⟨step ρ b,monotone⟩).symm

theorem least_induction (ρ : Assignment) (b : Form)
    (monotone : ∀ {A B}, A ⊑ B → step ρ b A ⊑ step ρ b B)
    (h : step ρ b (b.least.den ρ ⋒ A) ⊑ A) : b.least.den ρ ⊑ A :=
  Operator.induction ⟨step ρ b,monotone⟩ h

theorem guarded_eq_least (ρ : Assignment) {b : Form} (g : b.guards 0)
    (monotone : ∀ {A B}, A ⊑ B → step ρ b A ⊑ step ρ b B) :
    b.guarded.den ρ = b.least.den ρ :=
  guarded_unique ρ g (least_fixed ρ b monotone)

end ProofSTT.Algebra.Static
