import ProofSTT.Foundation.Hierarchy.FunctionRanks.Bounds

/-! Sharp rank of the full function space. The lower bound applies
even to encodings with no syntax or computability restriction. The
upper bound is realized by a closed type in the ranked grammar. -/
namespace ProofSTT.Foundation.Hierarchy.FunctionRanks
open Term Ty

def Injects (α β : Type) := ∃ f : α → β, ∀ {x y}, f x = f y → x = y

theorem no_embedding (i : Nat) (f : SetAt i → Domain i) (h : ∀ {x y}, f x = f y → x = y) :
    False := by
  let r : Domain i → SetAt i := fun z v => ∃ A, f A = z ∧ A v
  obtain ⟨A,e⟩ := diagonal r
  apply e (f A)
  funext x; apply propext
  constructor
  · rintro ⟨B,k,m⟩; exact h k ▸ m
  · exact fun m => ⟨A,rfl,m⟩

theorem injection_order (i j : Nat) : Injects (Domain i) (Domain j) ↔ i ≤ j := by
  constructor
  · rintro ⟨f,h⟩
    apply Classical.byContradiction
    intro e
    let u := Promotion.ofLE (show j+1 ≤ i by omega)
    exact no_embedding j (fun A => f (u.point (Hierarchy.box A))) (fun p => (box_eq ..).mp (u.inj (h p)))
  · intro h
    let u := Promotion.ofLE h
    exact ⟨u.point,fun p => u.inj p⟩

abbrev Functions (i j : Nat) := Domain i → Domain j

theorem lower (i j n : Nat) (s : Injects (Functions i j) (Domain n)) :
    max (i+1) j ≤ n := by
  obtain ⟨f,h⟩ := s
  apply Nat.max_le.mpr
  constructor
  · classical
    apply Classical.byContradiction
    intro e
    let u := Promotion.ofLE (show n ≤ i by omega)
    let flag := fun A : SetAt i => fun x => Universes.point j (decide (A x))
    apply no_embedding i (fun A => u.point (f (flag A)))
    intro A B eq
    have same := h (u.inj eq)
    funext x
    have p := congrFun same x
    apply propext
    by_cases a : A x <;> by_cases b : B x <;> simp [flag,a,b] at p ⊢
    · exact Universes.apart _ p
    · exact Universes.apart _ p.symm
  · apply (injection_order j n).mp
    exact ⟨fun z => f (fun _ => z), fun e => congrFun (h e) (Universes.point i true)⟩

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j (k+1))

def sectionOf (f : Functions i j) :
    Mixed.Section (eval zero i top) (Mixed.family zero i j top) :=
  fun x => ⟨f x.val,eval_top _ _ _⟩

def encode (f : Functions i j) := code u v (sectionOf f)

theorem encode_inj {f g : Functions i j} (h : encode u v f = encode u v g) : f = g := by
  funext x
  exact congrArg Subtype.val (congrFun (code_inj u v h) ⟨x,eval_top _ _ _⟩)

theorem all_maps (z : Domain (k+1)) :
    eval zero (k+1) (pi u v top top) z ↔ ∃ f : Functions i j, z = encode u v f := by
  rw [full]
  constructor
  · rintro ⟨g,rfl⟩
    let f : Functions i j := fun x => (g ⟨x,eval_top _ _ _⟩).val
    have e : sectionOf f = g := by funext x; rfl
    exact ⟨f,by rw [encode,e]⟩
  · exact fun ⟨f,h⟩ => ⟨sectionOf f,h⟩

/-- All functions, with a unique value for each, no extraneous
values, and no use of higher-level binders anywhere in the type. -/
def Representable (i j n : Nat) :=
  ∃ (a : Term) (f : Functions i j → Domain n),
    a.valid [] n ∧ a.bounded n ∧ (∀ {x y}, f x = f y → x = y) ∧
    ∀ z, eval zero n a z ↔ ∃ g, z = f g

theorem represented (u : Promotion i k) (v : Promotion j (k+1)) : Representable i j (k+1) :=
  let s := safe_pi u v (Γ := []) .any .any
  ⟨pi u v top top,encode u v,s.valid,s.bounded,fun h => encode_inj u v h,all_maps u v⟩

theorem exact (i j n : Nat) :
    Representable i j n ↔ max (i+1) j ≤ n := by
  constructor
  · rintro ⟨_,f,_,_,h,_⟩
    exact lower i j n ⟨f,h⟩
  · intro h
    cases n with
    | zero => omega
    | succ k =>
      exact represented (Promotion.ofLE (by omega)) (Promotion.ofLE (by omega))

theorem cardinal (i j n : Nat) :
    Injects (Functions i j) (Domain n) ↔ max (i+1) j ≤ n := by
  refine ⟨lower i j n,fun h => ?_⟩
  obtain ⟨_,f,_,_,u,_⟩ := (exact i j n).mpr h
  exact ⟨f,u⟩

theorem same_level_impossible (i : Nat) : ¬ Representable i i i := by
  rw [exact]; omega

theorem higher_output {i j : Nat} (h : i < j) : Representable i j j := by
  rw [exact]; omega

end ProofSTT.Foundation.Hierarchy.FunctionRanks
