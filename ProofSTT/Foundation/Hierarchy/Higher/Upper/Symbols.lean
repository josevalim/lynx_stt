import ProofSTT.Foundation.Hierarchy.Higher.Upper.Tree

/-! Pairing and box formation are finite-type arithmetic expressions.
Box formation discards any entries outside the represented carrier. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Reverse
open Form

abbrev Point (Γ : List Kind) (i : Nat) := Form Γ (shape i)
abbrev Family (Γ : List Kind) (i : Nat) := Form Γ (predKind i)

variable {Γ : List Kind}

def leftRow (k : Form Γ .num) := Form.plus (.times (.num 2) k) (.num 2)
def rightRow (k : Form Γ .num) := Form.plus (.times (.num 2) k) (.num 3)

def forkF {i} (l r : Point Γ (i+1)) : Point Γ (i+1) :=
  .lam .num (.lam (shape i) (existsAt .num
    (.disj
      (.conj (.equal (.var (.next (.next .here))) (leftRow (.var .here)))
        (.app (.app l.up.up.up (.var .here)) (.var (.next .here))))
      (.conj (.equal (.var (.next (.next .here))) (rightRow (.var .here)))
        (.app (.app r.up.up.up (.var .here)) (.var (.next .here)))))))

def leafF {i} (ok p : Family Γ i) : Point Γ (i+1) :=
  .lam .num (.lam (shape i)
    (.disj (.equal (.var (.next .here)) (.num 0))
      (.conj (.equal (.var (.next .here)) (.num 1))
        (.conj (.app ok.up.up (.var .here)) (.app p.up.up (.var .here))))))

def pairAt : (i : Nat) → Point Γ i → Point Γ i → Point Γ i
  | 0 => pairF
  | _+1 => forkF

variable (ν : Values Γ) {i : Nat}

theorem forkF_value (l r : Point Γ (i+1)) :
    (forkF l r).value ν = fork (l.value ν) (r.value ν) := by
  funext n x; apply propext
  simp only [forkF,value,exists_iff,disj_iff,conj_iff,value_up,leftRow,rightRow]
  rfl

theorem leafF_value (ok p : Family Γ i) (h : ok.value ν = validCode i) :
    (leafF ok p).value ν = encode (i+1) (Hierarchy.box (restrict (p.value ν))) := by
  rw [encode_leaf]
  funext n x; apply propext
  simp only [leafF,value,disj_iff,conj_iff,value_up,h,leaf,canonical]
  rfl

theorem pairAt_value {l r : Point Γ i} {x y : Domain i}
    (a : l.value ν = encode i x) (b : r.value ν = encode i y) :
    (pairAt i l r).value ν = encode i (node i x y) := by
  cases i with
  | zero => exact pairF_value ν a b
  | succ i => rw [pairAt,forkF_value,a,b,encode_fork]

/-- At successor ranks, inductively close all canonical boxes under
pairing. The predicate W is a full mathematical function to truth values. -/
def generated (i : Nat) (ok : Family Γ i) : Family Γ (i+1) :=
  .lam _ (.every (predKind (i+1))
    (.implies
      (.every (predKind i) (.app (.var (.next .here)) (leafF ok.up.up.up (.var .here))))
      (.implies
        (.every (shape (i+1)) (.every (shape (i+1))
          (.implies (.app (.var (.next (.next .here))) (.var (.next .here)))
            (.implies (.app (.var (.next (.next .here))) (.var .here))
              (.app (.var (.next (.next .here))) (forkF (.var (.next .here)) (.var .here)))))))
        (.app (.var .here) (.var (.next .here))))))

def good {Γ} : (i : Nat) → Family Γ i
  | 0 => .lam .num (isValue (.var .here))
  | i+1 => generated i (good i)

def ClosedAt (i : Nat) (W : Code (i+1) → Prop) :=
  (∀ P : Code i → Prop, W (encode (i+1) (Hierarchy.box (restrict P)))) ∧
  ∀ x y, W x → W y → W (fork x y)

theorem closed (i : Nat) : ClosedAt i (validCode (i+1)) := by
  refine ⟨fun P => ⟨_,rfl⟩,?_⟩
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨node _ x y,rfl⟩

theorem least {W : Code (i+1) → Prop} (h : ClosedAt i W) :
    ∀ z, validCode (i+1) z → W z := by
  rintro _ ⟨x,rfl⟩
  change Tier (Domain i) at x
  induction x with
  | box X =>
    have k := h.1 (extend X)
    rw [recover] at k
    exact k
  | pair x y l r => exact h.2 _ _ l r

theorem generated_value {ok : Family Γ i} (h : ok.value ν = validCode i) :
    (generated i ok).value ν = validCode (i+1) := by
  funext z; apply propext
  simp only [generated,value,forkF_value]
  have e (W : Code (i+1) → Prop) (P : Code i → Prop) :
      (leafF ok.up.up.up (.var .here)).value
        (extendEnv (a := predKind i) (extendEnv (a := predKind (i+1))
          (extendEnv (a := shape (i+1)) ν z) W) P) =
        encode (i+1) (Hierarchy.box (restrict P)) := by
    apply leafF_value
    simp only [value_up,h]
  simp only [e]
  change (∀ W : Code (i+1) → Prop, _ → _ → W z) ↔ _
  constructor
  · intro t; exact t _ (closed i).1 (closed i).2
  · intro hz W u c; exact least ⟨u,c⟩ z hz

theorem good_value (i : Nat) : (good i).value ν = validCode i := by
  induction i with
  | zero => exact funext fun _ => propext (isValue_iff _ _)
  | succ i ih => exact generated_value ν ih

end ProofSTT.Foundation.Hierarchy.Higher.Reverse
