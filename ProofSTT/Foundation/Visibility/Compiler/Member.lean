import ProofSTT.Foundation.Visibility.Compiler.Rename

/-! The clauses computing membership at the identity are the same
syntactic operations as Point.member. Every premise concerns a direct
subexpression or a renaming of a previously constructed expression. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open Ty T
open Point (idFn member singleton swap)
open Decision (blank Permitted Selected)
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}

def someTree (p : Val) := unary 3 (unary 4 (unary 3 (binary 6 (code singleton) p)))
def allTree (p : Val) := unary 4 (binary 5 (code (.neg singleton)) p)
def prodEnd := T.arr (.var 2) (.prod (.var 1) (.var 0))
def arrStart := T.arr (.var 0) funs
def arrCheck := T.arr (.var 1) (.arr (.var 0) top)

def prodOut (l r : Val) := someTree (binary 6 l (someTree (binary 6 r (code prodEnd))))
def arrOut (l r : Val) := binary 6 (code arrStart) (allTree (binary 5 (unary 3 l)
  (binary 6 (code arrCheck) (allTree (binary 5 (code (.neg Point.finished)) r)))))

def simple (M : VTy) (tag : Nat) :=
  ∀ x y u v, translates M x u → translates M y v →
    translates M (binary tag x y) (binary tag u v)
def dependent (M : VTy) (tag : Nat) (out : Val → Val → Val) :=
  ∀ x y u v l r w, translates M x u → translates M y v →
    terms M under u l → terms M under v r → terms M under r w →
    translates M (binary tag x y) (out l w)

structure Members (M : VTy) : Prop where
  bot : translates M (code .bot) (code .bot)
  lit : ∀ v, translates M (unary 1 v) (binary 8 (code (.var 0)) (unary 1 v))
  var : ∀ x y, indices M .nil x y →
    translates M (unary 2 x) (binary 8 (code (.var 0)) (unary 2 y))
  neg : ∀ x y, translates M x y → translates M (unary 3 x) (unary 3 y)
  all : ∀ x y u, translates M x y → terms M flip y u → translates M (unary 4 x) (unary 4 u)
  join : simple M 5
  meet : simple M 6
  prod : dependent M 7 prodOut
  arr : dependent M 8 arrOut
  iUnion : ∀ x y u v l r, translates M x u → translates M y v →
    terms M under u l → terms M flip v r →
    translates M (binary 9 x y) (someTree (binary 6 l r))

theorem member_solution : Members intended where
  bot := ⟨.bot,rfl,rfl⟩
  lit v := ⟨.lit v,rfl,rfl⟩
  var := by rintro x y ⟨n,rfl,rfl⟩; exact ⟨.var n,rfl,rfl⟩
  neg := by rintro x y ⟨t,rfl,rfl⟩; exact ⟨.neg t,rfl,rfl⟩
  all := by
    rintro x y u ⟨t,rfl,rfl⟩ h
    rw [uniqueness h]
    exact ⟨.all t,rfl,rfl⟩
  join := by rintro x y u v ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩; exact ⟨.join a b,rfl,rfl⟩
  meet := by rintro x y u v ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩; exact ⟨.meet a b,rfl,rfl⟩
  prod := by
    rintro x y u v l r w ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ h i j
    rw [uniqueness i] at j
    rw [uniqueness h,uniqueness j]
    exact ⟨.prod a b,rfl,rfl⟩
  arr := by
    rintro x y u v l r w ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ h i j
    rw [uniqueness i] at j
    rw [uniqueness h,uniqueness j]
    exact ⟨.arr a b,rfl,rfl⟩
  iUnion := by
    rintro x y u v l r ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ h i
    rw [uniqueness h,uniqueness i]
    exact ⟨.iUnion a b,rfl,rfl⟩

theorem Members.correct (h : Members M) (i : Indices M) (r : Rename M) (a : T) :
    translates M (code a) (code (member a)) := by
  have up (t) : terms M under (code t) (code t.under) := r.correct i (.lift .shift) t
  have sw (t) : terms M flip (code t) (code (swap t)) := r.correct i .swap t
  induction a with
  | bot => exact h.bot
  | lit => exact h.lit _
  | var n => exact h.var _ _ (i.shift n)
  | neg _ ih => exact h.neg _ _ ih
  | all _ ih => exact h.all _ _ _ ih (sw _)
  | join _ _ l q => exact h.join _ _ _ _ l q
  | meet _ _ l q => exact h.meet _ _ _ _ l q
  | prod _ _ l q => exact h.prod _ _ _ _ _ _ _ l q (up _) (up _) (up _)
  | arr _ _ l q => exact h.arr _ _ _ _ _ _ _ l q (up _) (up _) (up _)
  | iUnion _ _ l q => exact h.iUnion _ _ _ _ _ _ l q (up _) (sw _)

end ProofSTT.Foundation.Boundary.Visibility.Compiler
