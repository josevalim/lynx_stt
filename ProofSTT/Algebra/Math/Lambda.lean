import ProofSTT.Algebra.Upper

/-!
A separate, simply typed, call-by-value lambda calculus using the same raw
expression codes. Unit is nil, arrows in type position use app, and contexts
use cons. Typing selects the well-formed sublanguage. Beta substitution in a
closed reduction never needs to lift the replacement.
-/
namespace ProofSTT.Algebra.Math.Lambda

inductive Simple : Expr → Prop where
  | unit : Simple .nil
  | arr : Simple a → Simple b → Simple (.app a b)

inductive Lookup : Expr → Nat → Expr → Prop where
  | here : Lookup (.cons a g) 0 a
  | there : Lookup g i a → Lookup (.cons b g) (i+1) a

inductive Typed : Expr → Expr → Expr → Prop where
  | var : Lookup g i a → Typed g (.var i) a
  | unit : Typed g .nil .nil
  | lam : Simple a → Typed (.cons a g) b c → Typed g (.lam b) (.app a c)
  | app : Typed g f (.app a b) → Typed g x a → Typed g (.app f x) b

inductive Final : Expr → Prop where
  | unit : Final .nil
  | lam : Final (.lam b)

inductive Replace : Nat → Expr → Expr → Expr → Prop where
  | hit : Replace i x (.var i) x
  | before : j < i → Replace i x (.var j) (.var j)
  | after : i < j+1 → Replace i x (.var (j+1)) (.var j)
  | unit : Replace i x .nil .nil
  | lam : Replace (i+1) x b c → Replace i x (.lam b) (.lam c)
  | app : Replace i x f g → Replace i x a b → Replace i x (.app f a) (.app g b)

inductive Step : Expr → Expr → Prop where
  | beta : Final x → Replace 0 x b c → Step (.app (.lam b) x) c
  | left : Step f g → Step (.app f x) (.app g x)
  | right : Final f → Step x y → Step (.app f x) (.app f y)

def append : Expr → Expr → Expr
  | .cons a g, d => .cons a (append g d)
  | _, d => d

def depth : Expr → Nat
  | .cons _ g => (depth g).succ
  | _ => 0

def snoc (g a : Expr) := append g (.cons a .nil)

theorem Lookup.weaken {g i a} (h : Lookup g i a) (d : Expr) : Lookup (append g d) i a := by
  induction h with
  | here => exact .here
  | there _ k => exact .there k

theorem Typed.weaken {g t a} (h : Typed g t a) (d : Expr) : Typed (append g d) t a := by
  induction h with
  | var m => exact .var (m.weaken d)
  | unit => exact .unit
  | lam s _ k => exact .lam s k
  | app _ _ i j => exact .app i j

theorem last {g : Expr} {i a b} (m : Lookup (snoc g a) i b) :
    (i < depth g ∧ Lookup g i b) ∨ (i = depth g ∧ b = a) := by
  induction g using depth.induct generalizing i with
  | case1 t g ih =>
    change Lookup (.cons t (snoc g a)) i b at m
    cases m with
    | here => exact .inl ⟨Nat.zero_lt_succ _,.here⟩
    | there k =>
      rcases ih k with ⟨l,u⟩|⟨e,q⟩
      · exact .inl ⟨Nat.succ_lt_succ l,.there u⟩
      · exact .inr ⟨congrArg Nat.succ e,q⟩
  | case2 g k =>
    have e : snoc g a = .cons a .nil := by
      unfold snoc
      cases g <;> first | rfl | exact False.elim (k _ _ rfl)
    rw [e] at m
    cases m with
    | here =>
      right
      cases g <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (k _ _ rfl)
    | there u => cases u

theorem exists_replace {g e a} (t : Typed g e a) (x : Expr) (i : Nat) :
    ∃ r, Replace i x e r := by
  induction t generalizing i with
  | @var _ j _ _ =>
    rcases Nat.lt_trichotomy j i with l | rfl | r
    · exact ⟨_,.before l⟩
    · exact ⟨_,.hit⟩
    · cases j with
      | zero => omega
      | succ j => exact ⟨_,.after r⟩
  | unit => exact ⟨_,.unit⟩
  | lam _ _ k =>
    obtain ⟨_,m⟩ := k (i+1)
    exact ⟨_,.lam m⟩
  | app _ _ j k =>
    obtain ⟨_,m⟩ := j i
    obtain ⟨_,n⟩ := k i
    exact ⟨_,.app m n⟩

theorem substitution {g x a b c t}
    (m : Typed (snoc g a) b t) (u : Typed .nil x a) (s : Replace (depth g) x b c) :
    Typed g c t := by
  generalize e : depth g = i at s
  induction s generalizing g t with
  | hit =>
    cases m with
    | var l =>
      rcases last l with ⟨k,_⟩|⟨_,rfl⟩
      · omega
      · exact u.weaken g
  | before p =>
    cases m with
    | var l =>
      rcases last l with ⟨_,k⟩|⟨k,_⟩
      · exact .var k
      · omega
  | after p =>
    cases m with
    | var l => rcases last l with ⟨k,_⟩|⟨k,_⟩ <;> omega
  | unit =>
    cases m
    exact .unit
  | lam _ ih =>
    cases m with
    | @lam d _ _ _ a k =>
      exact .lam a (ih (g := .cons d g) k u (congrArg Nat.succ e))
  | app _ _ i j =>
    cases m with
    | app k l => exact .app (i k u e) (j l u e)

theorem progress {e a} (t : Typed .nil e a) : Final e ∨ ∃ f, Step e f := by
  generalize eq : Expr.nil = g at t
  induction t with
  | var m => cases eq; cases m
  | unit => exact .inl .unit
  | lam => exact .inl .lam
  | @app _ _ _ _ x k _ i j =>
    rcases i eq with val|⟨_,s⟩
    · rcases j eq with arg|⟨_,s⟩
      · cases val with
        | unit => cases k
        | lam =>
          cases k with
          | lam _ m =>
            obtain ⟨_,u⟩ := exists_replace m x 0
            exact .inr ⟨_,.beta arg u⟩
      · exact .inr ⟨_,.right val s⟩
    · exact .inr ⟨_,.left s⟩

theorem preservation {e f a} (t : Typed .nil e a) (s : Step e f) : Typed .nil f a := by
  induction s generalizing a with
  | beta _ r =>
    cases t with
    | app k u =>
      cases k with
      | lam _ h => exact substitution (g := .nil) h u r
  | left _ i =>
    cases t with
    | app k u => exact .app (i k) u
  | right _ _ i =>
    cases t with
    | app k u => exact .app k (i u)

end ProofSTT.Algebra.Math.Lambda
