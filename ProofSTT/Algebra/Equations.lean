import ProofSTT.Algebra.ListInduction

/-!
Verified generators for equational reasoning. Every chain and congruence
step expands to the original two inclusions. The normalizer may discharge
only equations whose symbolic inputs have separate singleton proofs.
-/
namespace ProofSTT.Algebra.D
open T

variable {Γ : Context} {a b c t : T}

def forward (d : D Γ top (eqv a b)) : D Γ a b := d.projectL.read
def backward (d : D Γ top (eqv a b)) : D Γ b a := d.projectR.read

def symmetry (d : D Γ top (eqv a b)) : D Γ top (eqv b a) :=
  d.trans (both (right (refl _)) (left (refl _)))

def chain (u : D Γ top (eqv a b)) (v : D Γ top (eqv b c)) : D Γ top (eqv a c) := by
  refine (u.both v).trans (assumeH rfl ?_)
  let facts := T.meet (eqv a b) (eqv b c)
  let d : D ((top,facts)::Γ) top facts := hyp 0
  exact both (d.projectL.forward.trans d.projectR.forward).reflect
    (d.projectR.backward.trans d.projectL.backward).reflect

def congruence (p : T) (d : D Γ top (eqv a b)) :
    D Γ top (eqv (p.inst a) (p.inst b)) := by
  refine d.trans (assumeH rfl ?_)
  let e : D ((top,eqv a b)::Γ) top (eqv a b) := hyp 0
  exact both (replace p e.forward e.backward).reflect (replace p e.backward e.forward).reflect

def reflexive (a : T) : D Γ top (eqv a a) := (refl a).reflect.both (refl a).reflect

abbrev Inputs (Γ : Context) (is : List Nat) :=
  ∀ i ∈ is, D Γ top (single (.var i))

def inputCode (is : List Nat) (h : Inputs Γ is) : List Rule :=
  is.attach.flatMap fun i => (h i.val i.property).code

theorem inputCode_proves (is : List Nat) (h : Inputs Γ is) (rs : List Rule) (gs : List Goal) :
    replay (inputCode is h ++ rs) ((is.map fun i => ⟨Γ,top,single (.var i)⟩) ++ gs) =
      replay rs gs := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    let k : Inputs Γ is := fun j m => h j (.tail _ m)
    have e : inputCode (i::is) h = (h i (.head _)).code ++ inputCode is k := by
      simp [inputCode,List.attach_cons,List.flatMap_map,k]
    rw [e,List.append_assoc,List.map_cons,List.cons_append,(h i (.head _)).proves]
    exact ih k

def compute (n : Nat) (l r : Pattern) (h : Inputs Γ (l.indices ++ r.indices))
    (ok : l.reduce n = r.reduce n := by decide) : D Γ top (eqv l.type r.type) :=
  let is := l.indices ++ r.indices
  let k : Inputs Γ is.eraseDups := fun i m => h i (List.mem_eraseDups.mp m)
  ⟨.reduce n l r :: inputCode _ k, by
    intro rs gs
    have e : Rule.step (.reduce n l r) ⟨Γ,top,eqv l.type r.type⟩ =
        some (Rule.inputs Γ is) := by simp [Rule.step,ok,is]
    rw [List.cons_append,replay,e]
    exact inputCode_proves _ k rs gs⟩

def exactValue (t : Pattern) (h : Inputs Γ t.indices) : D Γ top (single t.type) :=
  let k : Inputs Γ t.indices.eraseDups := fun i m => h i (List.mem_eraseDups.mp m)
  ⟨.singletonOf t :: inputCode _ k, by
    intro rs gs
    have e : Rule.step (.singletonOf t) ⟨Γ,top,single t.type⟩ =
        some (Rule.inputs Γ t.indices) := by simp [Rule.step]
    rw [List.cons_append,replay,e]
    exact inputCode_proves _ k rs gs⟩

def inputs1 {is : List Nat} (a : D Γ top (single (.var 0)))
    (e : is.all (· < 1) := by decide) : D.Inputs Γ is := by
  intro i m
  have h := List.all_eq_true.mp e i m
  have k : i = 0 := by simp at h; omega
  subst i
  exact a

def inputs2 {is : List Nat} (a : D Γ top (single (.var 0))) (b : D Γ top (single (.var 1)))
    (e : is.all (· < 2) := by decide) : D.Inputs Γ is := by
  intro i m
  have h := List.all_eq_true.mp e i m
  cases i with
  | zero => exact a
  | succ i =>
    have k : i = 0 := by simp at h; omega
    subst i
    exact b

def inputs3 {is : List Nat} (a : D Γ top (single (.var 0))) (b : D Γ top (single (.var 1)))
    (c : D Γ top (single (.var 2))) (e : is.all (· < 3) := by decide) : D.Inputs Γ is := by
  intro i m
  have h := List.all_eq_true.mp e i m
  match i with
  | 0 => exact a
  | 1 => exact b
  | i+2 =>
    have k : i = 0 := by simp at h; omega
    subst i
    exact c

end ProofSTT.Algebra.D
