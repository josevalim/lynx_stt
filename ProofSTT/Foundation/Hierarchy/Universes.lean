import ProofSTT.Foundation.Hierarchy.Cantor

/-!
Quantification over all type constructors, and a limitation of the
powerset hierarchy. Even the full space of maps to two points cannot
in general be represented by values at the input level.
-/
namespace ProofSTT.Foundation.Hierarchy.Universes
open Term Ty

def constructors (i : Nat) := space (i+1) (universeOf i) (universeOf i)
theorem valid (i : Nat) (Γ : Scope) : (constructors i).valid Γ (i+2) :=
  valid_space (valid_universe Γ i) (valid_universe Γ i)

variable (ρ : Assignment) (i : Nat)

abbrev Member (ρ : Assignment) (i : Nat) :=
  {z : Domain (i+1) // eval ρ (i+1) (universeOf i) z}

def pack (X : SetAt i) : Member ρ i :=
  ⟨Hierarchy.box X,(eval_universe ..).mpr ⟨X,rfl⟩⟩

theorem repack (v : Member ρ i) : pack ρ i (decode v.val) = v := by
  apply Subtype.ext
  obtain ⟨A,h⟩ := (eval_universe ..).mp v.property
  change Hierarchy.box (decode v.val) = v.val
  rw [h,decode_box]

def action (F : SetAt i → SetAt i) (x : Member ρ i) : Member ρ i :=
  pack ρ i (F (decode x.val))

theorem action_unique (F G : SetAt i → SetAt i) : action ρ i F = action ρ i G ↔ F = G := by
  refine ⟨?_,congrArg (action ρ i)⟩
  intro h
  funext X
  exact congrArg (fun v : Member ρ i => decode v.val) (congrFun h (pack ρ i X))

def code (F : SetAt i → SetAt i) : Domain (i+2) :=
  Hierarchy.box (graph (A := eval ρ (i+1) (universeOf i))
    (B := fun _ => eval ρ (i+1) (universeOf i)) (action ρ i F))

theorem code_inj {F G : SetAt i → SetAt i} (e : code ρ i F = code ρ i G) : F = G :=
  (action_unique ..).mp ((graph_ext ..).mp ((box_eq ..).mp e))

theorem full (z : Domain (i+2)) :
    eval ρ (i+2) (constructors i) z ↔ ∃ F : SetAt i → SetAt i, z = code ρ i F := by
  rw [constructors,eval_space]
  constructor
  · rintro ⟨f,rfl⟩
    let F (A : SetAt i) := decode (f (pack ρ i A)).val
    have e : action ρ i F = f := by
      funext x
      unfold action F
      rw [repack,repack]
    exact ⟨F,by unfold code; rw [e]⟩
  · rintro ⟨F,rfl⟩; exact ⟨action ρ i F,rfl⟩

theorem quantify (p : Term) :
    holds ρ (every (i+2) (constructors i) p) ↔
      ∀ F : SetAt i → SetAt i, holds (add (one (code ρ i F)) ρ) p := by
  rw [holds_every]
  constructor
  · exact fun h F => h _ ((full ..).mpr ⟨F,rfl⟩)
  · intro h z u
    obtain ⟨F,rfl⟩ := (full ..).mp u
    exact h F

theorem compute (F : SetAt i → SetAt i) (A : SetAt i) {f x : Term}
    (hf : eval ρ (i+2) f = one (code ρ i F)) (hx : eval ρ i x = A) :
    eval ρ i (decodeSet i (applyTo (i+1) f (.box x))) = F A := by
  have b : eval ρ (i+1) (.box x) = one (pack ρ i A).val := by rw [eval_box,hx]; rfl
  rw [eval_decode,application _ _ hf b,graph_apply]
  exact union_one (F A)

def point : (j : Nat) → Bool → Domain j
  | 0, false => Val.nil
  | 0, true => Val.atom "other"
  | j+1, b => lift (point j b)

def token : Nat → Bool → Term
  | 0, false => .lit .nil
  | 0, true => .lit (.atom "other")
  | j+1, b => .box (token j b)

theorem token_valid (Γ : Scope) (b : Bool) : (token i b).valid Γ i := by
  induction i with
  | zero => cases b <;> rfl
  | succ i ih => exact valid_box ih

theorem token_eval (b : Bool) : eval ρ i (token i b) = one (point i b) := by
  induction i with
  | zero => cases b <;> rfl
  | succ i ih => rw [token,eval_box,ih]; rfl

theorem apart : point i true ≠ point i false := by
  induction i with
  | zero => intro e; cases e
  | succ i ih => exact fun e => ih (lift_inj e)

def bits (i : Nat) := Term.join (token i false) (token i true)

theorem bit_mem (b : Bool) : eval ρ i (bits i) (point i b) := by
  rw [bits,eval_join,token_eval,token_eval]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

abbrev Functions (ρ : Assignment) (i : Nat) :=
  {z : Domain (i+1) // eval ρ (i+1) (space i top (bits i)) z}

open Classical in
noncomputable def characteristic (X : SetAt i) :
    Section (eval ρ i top) (fun _ => eval ρ i (bits i)) :=
  fun x => ⟨point i (decide (X x.val)),bit_mem ρ i _⟩

noncomputable def indicator (X : SetAt i) : Functions ρ i :=
  ⟨Hierarchy.box (graph (characteristic ρ i X)),
    (eval_space ..).mpr ⟨characteristic ρ i X,rfl⟩⟩

theorem indicator_inj {X Y : SetAt i} (h : indicator ρ i X = indicator ρ i Y) : X = Y := by
  have e : characteristic ρ i X = characteristic ρ i Y :=
    (graph_ext ..).mp ((box_eq ..).mp (congrArg Subtype.val h))
  funext x; apply propext
  have k := congrArg Subtype.val (congrFun e ⟨x,eval_top ρ i x⟩)
  by_cases u : X x <;> by_cases v : Y x <;> simp [characteristic,u,v] at k ⊢
  · exact apart i k
  · exact apart i k.symm

/-- No injective representation of the entire function space in its
own input carrier, including at a higher rank. -/
theorem no_same_level (encode : Functions ρ i → Domain i) :
    ¬∀ x y, encode x = encode y → x = y := by
  intro inj
  let row : Domain i → SetAt i := fun x y =>
    ∃ B, encode (indicator ρ i B) = x ∧ B y
  obtain ⟨A,k⟩ := diagonal row
  apply k (encode (indicator ρ i A))
  funext y
  apply propext
  constructor
  · rintro ⟨B,e,h⟩
    exact indicator_inj ρ i (inj _ _ e) ▸ h
  · exact fun h => ⟨A,rfl,h⟩

end ProofSTT.Foundation.Hierarchy.Universes
