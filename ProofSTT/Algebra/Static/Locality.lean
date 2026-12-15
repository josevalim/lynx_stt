import ProofSTT.Algebra.Static.Domain

/-!
Static types with full powerset quantification. We consider both intersections
of all pre-fixed points and rank-bounded unfolding of guarded types. Locality
does not require positivity or contractivity. The corresponding fixed-point
laws do require side conditions, proved separately.
-/
namespace ProofSTT.Algebra.Static
open Ty

inductive Form where
  | bot
  | nil
  | observer
  | atom (a : String)
  | var (i : Nat)
  | join (a b : Form)
  | meet (a b : Form)
  | neg (a : Form)
  | prod (a b : Form)
  | arr (a b : Form)
  | all (body : Form)
  | least (body : Form)
  | guarded (body : Form)
  deriving Repr, DecidableEq

def iter {α : Type} (f : α → α) (z : α) : Nat → α
  | 0 => z
  | n+1 => f (iter f z n)

def Form.eval (op : SetD → SetD → SetD) (ρ : Assignment) : Form → SetD
  | .bot => empty
  | .nil => one .nil
  | .observer => one .observer
  | .atom a => one (.atom a)
  | .var i => ρ i
  | .join a b => eval op ρ a ⋓ eval op ρ b
  | .meet a b => eval op ρ a ⋒ eval op ρ b
  | .neg a => ∼ₜ (eval op ρ a)
  | .prod a b => product (eval op ρ a) (eval op ρ b)
  | .arr a b => op (eval op ρ a) (eval op ρ b)
  | .all t => fun v => ∀ A : SetD, eval op (push A ρ) t v
  | .least t => fun v => ∀ A : SetD, eval op (push A ρ) t ⊑ A → A v
  | .guarded t => fun v => iter (fun A => eval op (push A ρ) t) empty (rank v + 1) v

abbrev Form.den (ρ : Assignment) (t : Form) := t.eval arrow ρ

def On (s : List Value) (A B : SetD) := ∀ x ∈ s, A x ↔ B x
def Agree (s : List Value) (ρ σ : Assignment) := ∀ i, On s (ρ i) (σ i)

variable {s : List Value} {ρ σ : Assignment} {A B C D : SetD}

theorem Agree.symm (e : Agree s ρ σ) : Agree s σ ρ := fun i x m => (e i x m).symm

theorem Agree.extend (e : Agree s ρ σ) (u : On s A B) : Agree s (push A ρ) (push B σ) := by
  intro i
  cases i with
  | zero => exact u
  | succ i => exact e i

theorem edge_iff (g : Edges) (h : ∀ x ∈ g.values, x ∈ s) (a : On s A C) (b : On s B D) :
    Graph.arrow A B g.get ↔ Graph.arrow C D g.get := by
  cases g with
  | nil => exact ⟨fun _ => Graph.vacuous _ _,fun _ => Graph.vacuous _ _⟩
  | add i o g =>
    simp only [Edges.values,List.mem_append] at h
    have hu : Graph.accepts A i.get ↔ Graph.accepts C i.get := by
      cases i with
      | marker => rfl
      | val x => exact a x (h x (.inl (.inl (List.mem_singleton_self _))))
    have hv : Graph.returns B o.get ↔ Graph.returns D o.get := by
      cases o with
      | marker => rfl
      | val x => exact b x (h x (.inl (.inr (List.mem_singleton_self _))))
    have tail := edge_iff g (fun x m => h x (.inr m)) a b
    have eq (X Y : SetD) : Graph.arrow X Y (Edges.add i o g).get ↔
        (Graph.accepts X i.get → Graph.returns Y o.get) ∧ Graph.arrow X Y g.get := by
      change Graph.arrow X Y ((i.get,o.get)::g.get) ↔ _
      constructor
      · exact fun f => ⟨f _ _ (.head _),fun _ _ m => f _ _ (.tail _ m)⟩
      · rintro ⟨p,q⟩ u v m
        rcases List.mem_cons.mp m with e|k
        · cases e; exact p
        · exact q _ _ k
    rw [eq,eq,hu,hv,tail]

theorem product_iff {v : Value} (h : ∀ x ∈ children v, x ∈ s) (a : On s A C) (b : On s B D) :
    product A B v ↔ product C D v := by
  cases v with
  | pair x y =>
    exact and_congr (a x (h x (.head _))) (b y (h y (.tail _ (.head _))))
  | _ => rfl

theorem arrow_iff {v : Value} (h : ∀ x ∈ children v, x ∈ s) (a : On s A C) (b : On s B D) :
    arrow A B v ↔ arrow C D v := by
  cases v with
  | graph g => exact edge_iff g h a b
  | _ => rfl

/-- Pre-fixed points used locally can be extended with every outside value.
This is the key case for recursive types. No global test about the variable
can thereby be communicated back to this finite set. -/
theorem local_least {t : Form} (e : Agree s ρ σ)
    (ih : ∀ {ρ σ}, Agree s ρ σ → On s (t.den ρ) (t.den σ))
    {v : Value} (m : v ∈ s) (h : (Form.least t).den ρ v) : (Form.least t).den σ v := by
  intro A ha
  let B : SetD := fun x => x ∈ s → A x
  have k : On s B A := fun _ p => ⟨fun f => f p,fun a _ => a⟩
  apply h B _ m
  intro x u p
  exact ha x ((ih (e.extend k) x p).mp u)

/-- One finite set of observations suffices for *every* formula, regardless
of its size, number of quantifiers, or number of recursive binders. -/
theorem locality (t : Form) (c : Closed s) (e : Agree s ρ σ) : On s (t.den ρ) (t.den σ) := by
  induction t generalizing ρ σ with
  | var i => exact e i
  | bot | nil | observer | atom => exact fun _ _ => Iff.rfl
  | neg t i => exact fun v m => not_congr (i e v m)
  | meet a b i j => exact fun v m => and_congr (i e v m) (j e v m)
  | join a b i j => exact fun v m => or_congr (i e v m) (j e v m)
  | prod a b i j => exact fun v m => product_iff (c v m) (i e) (j e)
  | arr a b i j => exact fun v m => arrow_iff (c v m) (i e) (j e)
  | all t i =>
    intro v m
    exact forall_congr' fun A => i (e.extend (A := A) (B := A) (fun _ _ => Iff.rfl)) v m
  | least t i =>
    intro v m
    exact ⟨local_least e i m,local_least e.symm i m⟩
  | guarded t i =>
    have eq (n : Nat) :
        On s (iter (fun A => t.den (push A ρ)) empty n)
             (iter (fun A => t.den (push A σ)) empty n) := by
      induction n with
      | zero => exact fun _ _ => Iff.rfl
      | succ _ k => exact i (e.extend k)
    exact fun v m => eq (rank v+1) v m

theorem local_at (t : Form) (v : Value) (e : Agree (support v) ρ σ) :
    t.den ρ v ↔ t.den σ v := locality t (closed v) e v (member v)

/-- No expression reflects emptiness even at one chosen value. -/
theorem no_observer (ρ : Assignment) (v : Value) (p : Form) :
    ¬ ∀ A : SetD, p.den (push A ρ) v ↔ A ⊑ empty := by
  intro h
  obtain ⟨w,n⟩ := fresh (support v)
  have eq : On (support v) empty (one w) := by
    intro x m
    exact ⟨False.elim,by rintro rfl; exact n m⟩
  have s : Agree (support v) ρ ρ := fun _ _ _ => Iff.rfl
  have u := (local_at p v (s.extend eq)).mp ((h empty).mpr (Ty.refl _))
  exact (h _).mp u w rfl

/-- Even allowing the whole subtype judgment, no pair of open types can
represent nonemptiness of their parameter by success of that judgment. -/
theorem no_nonempty (ρ : Assignment) (a b : Form) :
    ¬ ∀ A : SetD, (a.den (push A ρ) ⊑ b.den (push A ρ)) ↔ ∃ x, A x := by
  intro h
  apply (show ¬ ∃ x, (empty : SetD) x from by simp [empty])
  apply (h empty).mp
  intro v m
  obtain ⟨w,n⟩ := fresh (support v)
  have eq : On (support v) empty (one w) := by
    intro x k
    exact ⟨False.elim,by rintro rfl; exact n k⟩
  have s : Agree (support v) ρ ρ := fun _ _ _ => Iff.rfl
  have e := s.extend eq
  exact (local_at b v e).mpr ((h (one w)).mpr ⟨w,rfl⟩ v ((local_at a v e).mp m))

end ProofSTT.Algebra.Static
