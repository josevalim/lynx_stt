import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Embed

/-!
Arrows and products on runtime values have arithmetical graphs. Compile
the membership formula with two arbitrary input sets. Only the two
argument slots and the number under test remain free.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank.Numeric
open Term Ty
open Algebra.Arithmetic (Formula Sets Subst)
open Algebra.Upper (isVal nv conj isVal_iff conj_iff value)

def args : Subst
  | 0 => .var 1
  | 1 => .var 2
  | _ => .bot

theorem args_bare (i) : (args i).bare := by match i with | 0 | 1 | _+2 => rfl
theorem args_scoped (i) : (args i).scopedAt 3 := by match i with | 0 | 1 | _+2 => rfl

def sets (ρ : Model) : Sets
  | 0 => fun m => ρ 0 (Algebra.T.encode m)
  | 1 => fun m => ρ 1 (Algebra.T.encode m)
  | _ => empty

def body (p : Formula) := Upper.erase (p.compile Truth.input args)

theorem body_minimal (p : Formula) : (body p).minimal :=
  Upper.minimal (p.bare Truth.input_bare args_bare)

theorem body_closed (p : Formula) : (body p).scopedAt 3 :=
  Upper.erase_scope (p.scoped (e := Truth.input) (fun i => by cases i <;> rfl) args_scoped)

theorem body_iff (p : Formula) (ρ : Model) (n) (w : Val) :
    (body p).den (push (one (Algebra.T.encode n)) ρ) w ↔
      p.holds (Algebra.push n (fun _ => 0)) (sets ρ) := by
  rw [body,T.den,Upper.erase_den _ _ (p.bare Truth.input_bare args_bare)]
  apply p.correct
  · intro l; cases l <;> rfl
  · intro l m; match l with | 0 | 1 | _+2 => rfl

def test (t : T) := conj (isVal (nv 0)) (Upper.membership t 0)
def template (t : T) := T.refinement Truth.nums (body (test t))

theorem template_closed (t : T) : (template t).scopedAt 2 := by
  have hn := T.weaken Truth.nums_closed (m := 2) (by decide)
  simp [template,T.refinement,T.whenTrue,T.up,T.rename,T.scopedAt,hn,body_closed]

theorem template_minimal (t : T) : (template t).minimal := by
  simp [template,T.refinement,T.whenTrue,T.up,T.rename,T.minimal,Truth.nums_minimal,body_minimal]

theorem template_iff (t : T) (ρ : Model) (v : Val) :
    (template t).den ρ v ↔ pushSet (i := 0) (t.den (Algebra.Upper.pull (sets ρ))) v := by
  rw [template,T.den,T.eval_refinement]
  constructor
  · rintro ⟨m,w,p⟩
    obtain ⟨n,rfl⟩ := (Truth.nums_den ρ v).mp m
    obtain ⟨d,k⟩ := (conj_iff ..).mp ((body_iff (test t) ρ n w).mp p)
    obtain ⟨x,e⟩ := (isVal_iff ..).mp d
    change n = value x at e
    subst n
    exact ⟨x,(Upper.membership_iff _ _ _ _ x rfl).mp k,rfl⟩
  · rintro ⟨x,m,rfl⟩
    refine ⟨(Truth.nums_den ..).mpr ⟨value x,rfl⟩,.nil,
      (body_iff (test t) ρ (value x) _).mpr ?_⟩
    exact (conj_iff ..).mpr ⟨(isVal_iff ..).mpr ⟨x,rfl⟩,
      (Upper.membership_iff _ _ _ _ x rfl).mpr m⟩

def replace (a b : Term) : Nat → Term
  | 0 => a
  | 1 => b
  | _ => .bot

def binary (t : T) (a b : Term) := (base (template t)).bind (replace a b)

theorem binary_valid (t : T) {Γ : Scope} {a b : Term} (l : a.valid Γ 0) (r : b.valid Γ 0) :
    (binary t a b).valid Γ 0 := by
  apply valid_bind (base_valid (template_closed t))
  intro j i h
  match j with
  | 0 => have e : i = 0 := (Option.some.inj h).symm; subst i; exact l
  | 1 => have e : i = 0 := (Option.some.inj h).symm; subst i; exact r
  | _+2 => rfl

def unpack (A : SetAt 0) : VTy := fun x => A (name 0 x)
theorem unpack_image (A : SetAt 0) : unpack (pushSet A) = A :=
  funext fun x => propext (at_name A x)

theorem eval_binary (ρ : Assignment) (t : T) (a b : Term) :
    eval ρ 0 (binary t a b) = pushSet (i := 0) (t.den (Algebra.Upper.pull
      (sets (fun i => eval ρ 0 (replace a b i))))) := by
  rw [binary,eval_bind,base_eval]
  funext x; exact propext (template_iff _ _ x)

theorem product_code (ρ : Assignment) (a b : Term) {A B : SetAt 0}
    (l : eval ρ 0 a = pushSet A) (r : eval ρ 0 b = pushSet B) :
    eval ρ 0 (binary (.prod (.var 0) (.var 1)) a b) = pushSet (product A B) := by
  rw [eval_binary,base_product]
  change pushSet (i := 0) (Foundation.pair (unpack (eval ρ 0 a)) (unpack (eval ρ 0 b))) = _
  rw [l,r,unpack_image,unpack_image]

theorem arrow_code (ρ : Assignment) (a b : Term) {A B : SetAt 0}
    (l : eval ρ 0 a = pushSet A) (r : eval ρ 0 b = pushSet B) :
    eval ρ 0 (binary (.arr (.var 0) (.var 1)) a b) = pushSet (i := 0) (ordinary A B) := by
  rw [eval_binary]
  change pushSet (i := 0) (ordinary (unpack (eval ρ 0 a)) (unpack (eval ρ 0 b))) = _
  rw [l,r,unpack_image,unpack_image]

end ProofSTT.Foundation.Hierarchy.Rank.Numeric
