import ProofSTT.Foundation.Hierarchy.Recursor.Unique

/-!
Semantic characterization for **any** step set, including the empty
and many-valued cases. Ordinary iteration here is a specification.
The object expression uses a single positive least fixed point.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Ty Higher Higher.Peano

def number (n : Nat) : Domain 0 := Algebra.T.encode n
def key (j n : Nat) (y : Domain j) : Domain (rank j) :=
  Mixed.pair (left j) (right j) (number n) y

def atNumber (ρ : Assignment) (n : Nat) := add (one (number n)) ρ
def stepAt (ρ : Assignment) (j : Nat) (s : Term) (n : Nat) (y : Domain j) :=
  eval (add (one y) (atNumber ρ n)) j s

def runs (ρ : Assignment) (j : Nat) (z s : Term) : Nat → SetAt j
  | 0 => eval ρ j z
  | n+1 => fun y => ∃ u, runs ρ j z s n u ∧ stepAt ρ j s n u y

def rows (ρ : Assignment) (j : Nat) (z s : Term) : SetAt (rank j) :=
  fun w => ∃ n y, w = key j n y ∧ runs ρ j z s n y

variable {Γ : Scope} {ρ : Assignment} {i j : Nat} {s z x y g : Term} {n m : Nat}

theorem key_eq {p q : Domain j} : key j n p = key j m q ↔ n = m ∧ p = q := by
  rw [key,key,Mixed.pair,Mixed.pair,node_inj]
  exact ⟨fun ⟨a,b⟩ => ⟨nats.injective ((left j).inj a),(right j).inj b⟩,
    by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

theorem at_key (n) (y : Domain j) : rows ρ j z s (key j n y) ↔ runs ρ j z s n y := by
  constructor
  · rintro ⟨m,p,e,h⟩
    obtain ⟨rfl,rfl⟩ := key_eq.mp e
    exact h
  · exact fun h => ⟨n,y,rfl,h⟩

theorem eval_emit (h : eval ρ 0 x = one (number n)) (w : Domain (rank j)) :
    eval ρ (rank j) (emit j x y) w ↔ ∃ b, eval ρ j y b ∧ w = key j n b := by
  have e (b : Domain j) : eval (add (one b) ρ) (rank j) (row j x.up (.var 0)) = one (key j n b) :=
    Mixed.eval_pack _ _ _ (by rw [eval_up,h]) (by simp)
  simp only [emit,eval_iUnion,e,one]

theorem eval_out (h : eval ρ 0 x = one (number n)) (p : Domain j) :
    eval ρ j (out j g x) p ↔ eval ρ (rank j) g (key j n p) := by
  have e : eval (add (one p) ρ) (rank j) (row j x.up (.var 0)) = one (key j n p) :=
    Mixed.eval_pack _ _ _ (by rw [eval_up,h]) (by simp)
  rw [out,eval_collect,test,holds_inc,e,eval_up,one_le]

theorem eval_liftTwo (ρ : Assignment) (j) (s : Term) {i k l} (X : SetAt i)
    (Y : SetAt k) (Z : SetAt l) :
    eval (add Z (add Y (add X ρ))) j (liftTwo s) = eval (add Z (add Y ρ)) j s := by
  rw [liftTwo,eval_rename]
  congr 1
  funext n; rcases n with _|_|n <;> rfl

theorem eval_layer (ρ : Assignment) (j : Nat) (z s : Term) (R : SetAt (rank j)) (w : Domain (rank j)) :
    eval (add R ρ) (rank j) (layer j z s) w ↔
    (∃ y, eval ρ j z y ∧ w = key j 0 y) ∨
    (∃ n u y, R (key j n u) ∧ stepAt ρ j s n u y ∧ w = key j (n+1) y) := by
  rw [layer,stage,eval_join,eval_emit (n := 0) (by rfl),eval_up,advance,eval_iUnion]
  apply or_congr_right
  have s1 (n : Nat) : eval (atNumber (add R ρ) n) 0 (.var 0) = one (number n) := by
    simp [atNumber]
  have s2 (n : Nat) (a : Domain j) :
      eval (add (one a) (atNumber (add R ρ) n)) 0 (successor (Term.var 0).up) = one (number (n+1)) := by
    rw [successor,eval_prod,eval_up,s1]
    exact product_one (i := 0) Val.nil (number n)
  have e (n : Nat) (u : Domain j) :
      eval (atNumber (add R ρ) n) j (out j (Term.var 0).up (.var 0)) u ↔ R (key j n u) := by
    rw [eval_out (s1 n)]
    simp [atNumber]
  have v (n : Nat) (u : Domain j) :
      eval (add (one u) (atNumber (add R ρ) n)) (rank j)
        (emit j (successor (Term.var 0).up) (liftTwo s)) w ↔
        ∃ y, stepAt ρ j s n u y ∧ w = key j (n+1) y := by
    rw [eval_emit (s2 n u),atNumber,eval_liftTwo]; rfl
  constructor
  · rintro ⟨x,h,p⟩
    obtain ⟨n,rfl⟩ := (numbers_iff ..).mp h
    obtain ⟨u,a,b⟩ := (eval_iUnion ..).mp p
    obtain ⟨y,c,d⟩ := (v n u).mp b
    exact ⟨n,u,y,(e n u).mp a,c,d⟩
  · rintro ⟨n,u,y,a,b,c⟩
    exact ⟨number n,nats.mem _ n,u,(e n u).mpr a,(v n u).mpr ⟨y,b,c⟩⟩

theorem eval_graph (ρ : Assignment) (j : Nat) (z s : Term) :
    eval ρ (rank j) (graph j z s) = rows ρ j z s := by
  funext w
  apply propext
  constructor
  · have h : eval (add (rows ρ j z s) ρ) (rank j) (layer j z s) ⊑ rows ρ j z s := by
      intro r e
      rcases (eval_layer ..).mp e with ⟨y,d,u⟩|⟨n,u,y,d,v,k⟩
      · exact ⟨0,y,u,d⟩
      · exact ⟨n+1,y,k,u,(at_key ..).mp d,v⟩
    exact Term.least ρ h w
  · rintro ⟨n,y,rfl,h⟩
    apply (eval_mu ..).mpr
    intro R closed
    induction n generalizing y with
    | zero => exact closed _ ((eval_layer ..).mpr (.inl ⟨y,h,rfl⟩))
    | succ n ih =>
      obtain ⟨u,p,q⟩ := h
      exact closed _ ((eval_layer ..).mpr (.inr ⟨n,u,y,ih u p,q,rfl⟩))

theorem eval_compute (h : eval ρ 0 x = one (number n)) :
    eval ρ j (compute j z s x) = runs ρ j z s n := by
  funext y
  apply propext
  rw [compute,eval_out h,eval_graph,at_key]

end ProofSTT.Foundation.Hierarchy.Recursor
