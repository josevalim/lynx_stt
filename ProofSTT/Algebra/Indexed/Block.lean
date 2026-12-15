import ProofSTT.Algebra.Generalize
import ProofSTT.Algebra.Declarations
import ProofSTT.Algebra.Scope

/-!
Mutually indexed declarations. A node stores a family, a constructor,
a value index and a payload. A constructor constrains the pair of index
and payload by an arbitrary positive expression in the whole block.
`select` restricts a recursive occurrence to one family and a set of
indices. The only recursion in the compiled expression is a single μ.
-/
namespace ProofSTT.Algebra.Indexed
open Ty T

structure Clause where
  family : String
  tag : String
  shape : T
  deriving Repr, DecidableEq

abbrev Block := List Clause
abbrev Key := String × String

def Clause.key (c : Clause) : Key := (c.family,c.tag)

def node (s k : String) (i p : Val) : Val :=
  .cons (.atom s) (.cons (.atom k) (.cons i p))

def select (r : T) (s : String) (i : T) : T :=
  .meet r (.prod (.atom s) (.prod top (.prod i top)))

def Clause.branch (c : Clause) : T :=
  .prod (.atom c.family) (.prod (.atom c.tag) (.meet (.prod top top) c.shape))

def body : Block → T
  | [] => .bot
  | c::cs => .join c.branch (body cs)

def data (cs : Block) : T := (body cs).mu
def atIndex (cs : Block) (s : String) (i : T) : T := select (data cs) s i

def check (parameters : Nat) (cs : Block) : Bool :=
  decide (cs.map Clause.key).Nodup &&
    (body cs).scopedAt (parameters+1) && (body cs).positive

variable {cs : Block} {n : Nat} {ρ : Model} {c : Clause} {i p v : Val}

theorem distinct (h : check n cs) : (cs.map Clause.key).Nodup := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

theorem scope (h : check n cs) : (data cs).scopedAt n := by
  simp only [check,Bool.and_eq_true] at h
  exact scoped_mu h.1.2

theorem positive (h : check n cs) : (body cs).positive :=
  (Bool.and_eq_true_iff.mp h).2

theorem select_node (ρ : Model) (r : T) (s : String) (ix : T)
    (t k : String) (i p : Val) :
    (select r s ix).den ρ (node t k i p) ↔
      r.den ρ (node t k i p) ∧ t = s ∧ ix.den ρ i := by
  change _ ∧ one (Val.atom s) (.atom t) ∧ top.den ρ (.atom k) ∧ ix.den ρ i ∧ top.den ρ p ↔ _
  simp [one,any]

theorem branch_iff (ρ : Model) (c : Clause) (v : Val) :
    c.branch.den ρ v ↔ ∃ i p, v = node c.family c.tag i p ∧ c.shape.den ρ (.cons i p) := by
  cases v with
  | cons s t =>
    cases t with
    | cons k w =>
      cases w with
      | cons i p =>
        change (one (.atom c.family) s ∧ one (.atom c.tag) k ∧
          (top.den ρ i ∧ top.den ρ p) ∧ c.shape.den ρ (.cons i p)) ↔ _
        simp [node,one,any,and_assoc]
      | _ => simp [Clause.branch,node,den,eval,pair,Ty.meet]
    | _ => simp [Clause.branch,node,den,eval,pair]
  | _ => simp [Clause.branch,node,den,eval,pair]

def layer (cs : Block) (ρ : Model) (R : SetV) : SetV := fun v =>
  ∃ c ∈ cs, ∃ i p, v = node c.family c.tag i p ∧ c.shape.den (push R ρ) (.cons i p)

theorem body_eq (cs : Block) (ρ : Model) (R : SetV) :
    (body cs).den (push R ρ) = layer cs ρ R := by
  funext v
  apply propext
  induction cs with
  | nil => simp [body,layer,empty]
  | cons c cs ih => simp [body,branch_iff,ih,layer]

theorem cases_iff (h : check n cs) (ρ : Model) (v : Val) :
    (data cs).den ρ v ↔ layer cs ρ ((data cs).den ρ) v := by
  rw [← body_eq,← den_inst]
  exact ⟨unroll ρ (positive h) v,fold ρ (positive h) v⟩

theorem construct (h : check n cs) (m : c ∈ cs)
    (u : (c.shape.inst (data cs)).den ρ (.cons i p)) :
    (data cs).den ρ (node c.family c.tag i p) := by
  rw [den_inst] at u
  exact (cases_iff h ..).mpr ⟨c,m,i,p,rfl,u⟩

theorem rec_induction (h : check n cs) (ρ : Model) (P : SetV)
    (step : ∀ c ∈ cs, ∀ i p, c.shape.den (push ((data cs).den ρ ⋒ P) ρ) (.cons i p) →
      P (node c.family c.tag i p)) :
    (data cs).den ρ ⊑ P := by
  unfold data at *
  rw [mu_eq ρ (positive h)] at *
  refine (operator ρ (body cs) (positive h)).induction (P := P) ?_
  change (body cs).den (push _ ρ) ⊑ P
  rw [body_eq]
  rintro _ ⟨d,m,x,y,rfl,u⟩
  exact step d m x y u

/-- A simultaneous family of relations on index, constructor and payload. -/
abbrev Families := String → Val → String → Val → Prop

def flatten (P : Families) : SetV := fun v =>
  ∃ s i k p, v = node s k i p ∧ P s i k p

theorem flatten_node (P : Families) (s k : String) (i p : Val) :
    flatten P (node s k i p) ↔ P s i k p := by simp [flatten,node,and_assoc]

def solution (cs : Block) (ρ : Model) : Families :=
  fun s i k p => (data cs).den ρ (node s k i p)

def step (cs : Block) (ρ : Model) (P : Families) : Families :=
  fun s i k p => ∃ c ∈ cs, c.family = s ∧ c.tag = k ∧
    c.shape.den (push (flatten P) ρ) (.cons i p)

theorem flatten_solution (h : check n cs) (ρ : Model) :
    flatten (solution cs ρ) = (data cs).den ρ := by
  apply Ty.ext
  · rintro _ ⟨_,_,_,_,rfl,u⟩
    exact u
  · intro w m
    obtain ⟨_,_,_,_,rfl,_⟩ := (cases_iff h ρ w).mp m
    exact ⟨_,_,_,_,rfl,m⟩

theorem simultaneous (h : check n cs) (ρ : Model) :
    solution cs ρ = step cs ρ (solution cs ρ) := by
  funext s i k p
  apply propext
  rw [solution,cases_iff h,step,flatten_solution h]
  simp [layer,node,eq_comm,and_assoc]

theorem simultaneous_induction (h : check n cs) (ρ : Model) (P : Families)
    (cases : ∀ c ∈ cs, ∀ i p,
      c.shape.den (push (flatten (fun s i k p => solution cs ρ s i k p ∧ P s i k p)) ρ) (.cons i p) →
        P c.family i c.tag p) :
    ∀ s i k p, solution cs ρ s i k p → P s i k p := by
  have eq : flatten (fun s i k p => solution cs ρ s i k p ∧ P s i k p) =
      (data cs).den ρ ⋒ flatten P := by
    apply Ty.ext
    · rintro _ ⟨_,_,_,_,rfl,u,v⟩
      exact ⟨u,⟨_,_,_,_,rfl,v⟩⟩
    · rintro _ ⟨u,_,_,_,_,rfl,v⟩
      exact ⟨_,_,_,_,rfl,u,v⟩
  rw [eq] at cases
  intro s i k p m
  exact (flatten_node ..).mp (rec_induction h ρ (flatten P)
    (fun c e x y u => (flatten_node ..).mpr (cases c e x y u)) _ m)

theorem least_solution (cs : Block) (ρ : Model) (P : Families)
    (closed : ∀ s i k p, step cs ρ P s i k p → P s i k p) :
    ∀ s i k p, solution cs ρ s i k p → P s i k p := by
  intro s i k p u
  apply (flatten_node ..).mp
  apply (den_mu ρ (body cs) _).mp u
  rw [body_eq]
  rintro _ ⟨c,e,x,y,rfl,m⟩
  exact (flatten_node ..).mpr (closed _ _ _ _ ⟨c,e,rfl,rfl,m⟩)

/-- Generate the ordinary induction proof with one premise per clause.
A premise may use the intersection of the result and the invariant at
every recursive occurrence, including in other families of the block. -/
def branches {Γ : Context} {self I : T} (cs : Block)
    (d : ∀ c ∈ cs, D Γ (c.branch.inst self) I) : D Γ ((body cs).inst self) I :=
  match cs with
  | [] => D.absurd I
  | c::more => D.casesOnJoin (d c (.head _)) (branches more (fun x m => d x (.tail _ m)))

def induction {Γ : Context} (h : check n cs) (I : T)
    (d : ∀ c ∈ cs, D Γ (c.branch.inst (.meet (data cs) I)) I) : D Γ (data cs) I :=
  ⟨_,Script.induction_proves (positive h) (branches cs d).proves⟩

def certificate (h : check n cs) (I : T)
    (d : ∀ c ∈ cs, D [] (c.branch.inst (.meet (data cs) I)) I) :=
  (induction h I d).reflect.exportAll

theorem accepted (h : check n cs) (I : T)
    (d : ∀ c ∈ cs, D [] (c.branch.inst (.meet (data cs) I)) I) :
    (certificate h I d).check = true :=
  (induction h I d).reflect.export_checked

end ProofSTT.Algebra.Indexed
