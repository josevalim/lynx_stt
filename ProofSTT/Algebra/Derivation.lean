import ProofSTT.Algebra.Substitution
import ProofSTT.Algebra.Proofs

/-!
Verified generators of plain prefix streams. Derivations carry an invariant
strong enough to concatenate scripts. All proofs of that invariant erase.
Only the list of instructions is submitted to the checker.
-/
namespace ProofSTT.Algebra
open T

structure D (Γ : Context) (a b : T) where
  code : List Rule
  proves : Script.Proves code Γ a b

namespace D
variable {Γ Δ Θ : Context} {a b c d p q x y : T}

def close (r : Rule) (ok : r.step ⟨Γ,a,b⟩ = some []) : D Γ a b :=
  ⟨[r], by intro rs gs; simp only [List.cons_append,List.nil_append,replay,ok,List.nil_append]⟩

def one (r : Rule) (u : D Δ c d)
    (ok : r.step ⟨Γ,a,b⟩ = some [⟨Δ,c,d⟩]) : D Γ a b :=
  ⟨r :: u.code,by
    intro rs gs
    rw [List.cons_append,replay,ok]
    exact u.proves rs gs⟩

def two (r : Rule) (u : D Δ c d) (v : D Θ x y)
    (ok : r.step ⟨Γ,a,b⟩ = some [⟨Δ,c,d⟩,⟨Θ,x,y⟩]) : D Γ a b :=
  ⟨r :: (u.code ++ v.code),by
    intro rs gs
    rw [List.cons_append,List.append_assoc,replay,ok]
    change replay (u.code ++ (v.code ++ rs)) (⟨Δ,c,d⟩ :: ⟨Θ,x,y⟩ :: gs) = _
    rw [u.proves,v.proves]⟩

def certificate (u : D [] a b) : Certificate := ⟨a,b,u.code⟩

theorem checked (u : D [] a b) (ha : a.scopedAt 0) (hb : b.scopedAt 0) :
    u.certificate.check = true := by
  have h := u.proves [] []
  rw [List.append_nil] at h
  simp only [certificate,Certificate.check,ha,hb,h]
  rfl

def refl (a : T) : D Γ a a := ⟨_,Script.refl Γ a⟩

def hyp (i : Nat) (k : Γ[i]? = some (a,b) := by rfl) : D Γ a b :=
  close (.hyp i) (by simp [Rule.step,k])

def cut (u : D Γ a b) (v : D ((a,b)::Γ) c d) : D Γ c d := two (.cut a b) u v rfl
def trans (u : D Γ a b) (v : D Γ b c) : D Γ a c := two (.trans b) u v rfl
def both (u : D Γ a b) (v : D Γ a c) : D Γ a (.meet b c) := two .both u v rfl
def left (u : D Γ a b) : D Γ (.meet a c) b := one .left u rfl
def right (u : D Γ a b) : D Γ (.meet c a) b := one .right u rfl
def inl (u : D Γ a b) : D Γ a (.join b c) := one .inl u rfl
def inr (u : D Γ a b) : D Γ a (.join c b) := one .inr u rfl
def casesOnJoin (u : D Γ a c) (v : D Γ b c) : D Γ (.join a b) c := two .casesOf u v rfl
def neg (u : D Γ a b) : D Γ (.neg b) (.neg a) := one .neg u rfl
def exclude (u : D Γ top a) : D Γ (.neg a) b := one .exclude u rfl
def allR (u : D (liftCtx Γ) a.up b) : D Γ a (.all b) := one .allR u rfl
def allL (a x : T) (u : D Γ (a.inst x) b) : D Γ (.all a) b := one (.allL x) u rfl
def exR (b x : T) (u : D Γ a (b.inst x)) : D Γ a (ex b) := one (.exR x) u rfl
def exL (u : D (liftCtx Γ) a b.up) : D Γ (ex a) b := one .exL u rfl
def into (u : D Γ (.meet a b) c) : D Γ a (imp b c) := one .into u rfl

def introH (h : b.uniform) (u : D ((top,b)::Γ) a c) : D Γ a (imp b c) :=
  one .intro u (by simp [imp,Rule.step,h])

def reflect (u : D Γ a b) : D Γ top (inc a b) :=
  one (.reflect a b) u (by simp [Rule.step])

def read (u : D Γ top (inc a b)) : D Γ a b := one .read u rfl

def replace (p : T) (u : D Γ a b) (v : D Γ b a) : D Γ (p.inst a) (p.inst b) :=
  two (.replace p a b) u v (by simp [Rule.step])

def least (body inv : T) (u : D Γ (body.inst inv) inv) : D Γ body.mu inv :=
  ⟨_,Script.least_proves u.proves⟩

/-- Prove a Boolean schema in isolation before instantiating the atoms.
Even a very large argument counts as a single atom in this step. -/
def law (a b : T) (args : List T) (ok : Tableau.prove 24 [] a b := by decide) :
    D Γ (a.bind (Rule.assign args)) (b.bind (Rule.assign args)) :=
  one (.schema a b args) (close (.bool 24) (Γ := []) (a := a) (b := b)
    (by simp [Rule.step,ok])) (by simp [Rule.step])

def greatest (a : T) : D Γ a top := law (.var 0) top [a]
def absurd (a : T) : D Γ .bot a := law .bot (.var 0) [a]
def cancelNeg (a : T) : D Γ (.neg (.neg a)) a := law (.neg (.neg (.var 0))) (.var 0) [a]
def contra (a : T) : D Γ (.meet a (.neg a)) .bot := law (.meet (.var 0) (.neg (.var 0))) .bot [a]

def projectL (u : D Γ a (.meet b c)) : D Γ a b := u.trans (left (refl _))
def projectR (u : D Γ a (.meet b c)) : D Γ a c := u.trans (right (refl _))
def specialize (u : D Γ a (.all b)) (x : T) : D Γ a (b.inst x) :=
  u.trans (allL b x (refl _))

def mp (u : D Γ top (imp p q)) (v : D Γ top p) : D Γ top q :=
  u.trans (casesOnJoin v.exclude (refl _))

def elimImp (u : D Γ a (imp p q)) : D Γ (.meet p a) q :=
  ((left (refl p)).both u.right).trans
    (law (.meet (.var 0) (imp (.var 0) (.var 1))) (.var 1) [p,q])

def ofImp (u : D Γ top (imp p q)) : D Γ p q :=
  ((refl p).both (greatest p)).trans u.elimImp

def assumeH (h : p.uniform) (u : D ((top,p)::Γ) top q) : D Γ p q :=
  ofImp (introH h u)

def assumeL (h : p.uniform) (u : D ((top,p)::Γ) a q) : D Γ (.meet p a) q :=
  elimImp (introH h u)

def contradiction (u : D Γ a p) (v : D Γ a (.neg p)) : D Γ a .bot :=
  (u.both v).trans (contra p)

def byContra (h : p.uniform) (u : D ((top,.neg p)::Γ) top .bot) : D Γ top p :=
  (introH (b := .neg p) h u).trans
    (law (imp (.neg (.var 0)) .bot) (.var 0) [p])

def orCases (u : D Γ top (.join p q)) (hp : p.uniform) (hq : q.uniform)
    (v : D ((top,p)::Γ) top b) (w : D ((top,q)::Γ) top b) : D Γ top b :=
  u.trans (casesOnJoin (assumeH hp v) (assumeH hq w))

def flipNeg (u : D Γ a (.neg b)) : D Γ b (.neg a) :=
  (law (.var 0) (.neg (.neg (.var 0))) [b]).trans u.neg

def splitAt (u : D Γ top (single a)) (x : T) :
    D Γ top (.join (inc a x) (inc a (.neg x))) := by
  let v := u.projectR.specialize x
  change D Γ top (.join (inc (a.up.inst x) x) (inc (a.up.inst x) (.neg x))) at v
  rw [inst_up] at v
  exact v

end D
end ProofSTT.Algebra
