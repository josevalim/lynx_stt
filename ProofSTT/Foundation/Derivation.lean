import ProofSTT.Foundation.Kernel

/-!
Verified generators of proof streams. A derivation must work before
*any* continuation, which makes the concatenation of proofs sound.
-/
namespace ProofSTT.Foundation
open T

def Proves (rs : List Rule) (Γ : Context) (a b : T) : Prop :=
  ∀ tail gs, replay (rs ++ tail) (⟨Γ,a,b⟩ :: gs) = replay tail gs

theorem Proves.valid {rs : List Rule} {Γ : Context} {a b : T}
    (h : Proves rs Γ a b) : Goal.Valid ⟨Γ,a,b⟩ ordinary := by
  have ok := h [] []
  rw [List.append_nil] at ok
  exact replay_sound ok _ (List.mem_singleton_self _)

structure D (Γ : Context) (a b : T) where
  code : List Rule
  proves : Proves code Γ a b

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
  simp only [certificate,Certificate.check,Certificate.under,ha,hb,h]
  rfl


def three {Λ : Context} {t u : T} (r : Rule) (l : D Δ c d) (m : D Θ x y) (n : D Λ t u)
    (ok : r.step ⟨Γ,a,b⟩ = some [⟨Δ,c,d⟩,⟨Θ,x,y⟩,⟨Λ,t,u⟩]) : D Γ a b :=
  ⟨r :: (l.code ++ m.code ++ n.code),by
    intro rs gs
    rw [List.cons_append,List.append_assoc,List.append_assoc,replay,ok]
    change replay (l.code ++ (m.code ++ (n.code ++ rs)))
      (⟨Δ,c,d⟩ :: ⟨Θ,x,y⟩ :: ⟨Λ,t,u⟩ :: gs) = _
    rw [l.proves,m.proves,n.proves]⟩

def refl (a : T) : D Γ a a := close (.order .refl) (by simp [Rule.step,Order.step])
def greatest (a : T) : D Γ a top := close (.order .top) (by simp [Rule.step,Order.step])
def absurd (a : T) : D Γ .bot a := close (.order .bot) (by simp [Rule.step,Order.step])

def hyp (i : Nat) (k : Γ[i]? = some (a,b) := by rfl) : D Γ a b :=
  close (.order (.hyp i)) (by simp [Rule.step,Order.step,k])

def cut (u : D Γ a b) (v : D ((a,b)::Γ) c d) : D Γ c d := two (.order (.cut a b)) u v rfl
def split (x y : T) (u : D ((x,y)::Γ) a b) (v : D (extend Γ (diff x y)) a.up b.up) :
    D Γ a b := two (.order (.split x y)) u v rfl
def trans (u : D Γ a b) (v : D Γ b c) : D Γ a c := two (.order (.trans b)) u v rfl
def both (u : D Γ a b) (v : D Γ a c) : D Γ a (.meet b c) := two (.order .both) u v rfl
def left (u : D Γ a b) : D Γ (.meet a c) b := one (.order .left) u rfl
def right (u : D Γ a b) : D Γ (.meet c a) b := one (.order .right) u rfl
def inl (u : D Γ a b) : D Γ a (.join b c) := one (.order .inl) u rfl
def inr (u : D Γ a b) : D Γ a (.join c b) := one (.order .inr) u rfl
def casesOnJoin (u : D Γ a c) (v : D Γ b c) : D Γ (.join a b) c :=
  two (.order .casesOf) u v rfl
def neg (u : D Γ a b) : D Γ (.neg b) (.neg a) := one (.order .neg) u rfl
def exclude (u : D Γ top a) : D Γ (.neg a) b := one (.order .exclude) u rfl
def disjoint (u : D Γ a (.neg b)) : D Γ b (.neg a) := one (.order .disjoint) u rfl
def prod (u : D Γ a b) (v : D Γ c d) : D Γ (.prod a c) (.prod b d) :=
  two (.order .prod) u v rfl
def arr (u : D Γ b a) (v : D Γ c d) : D Γ (.arr a c) (.arr b d) :=
  two (.call .arr) u v rfl

def allR (u : D (liftCtx Γ) a.up b) : D Γ a (.all b) := one (.bind .allR) u rfl
def allL (a x : T) (u : D Γ (a.inst x) b) : D Γ (.all a) b := one (.bind (.allL x)) u rfl
def exR (b x : T) (u : D Γ a (b.inst x)) : D Γ a (ex b) := one (.bind (.exR x)) u rfl
def exL (u : D (liftCtx Γ) a b.up) : D Γ (ex a) b := one (.bind .exL) u rfl

def value (u : D (extend Γ a) (.var 0) b.up) : D Γ a b := one (.bind .value) u rfl
def unionL (u : D (extend Γ a) b c.up) : D Γ (.iUnion a b) c := one (.bind .unionL) u rfl
def unionR (b : T) (s : D Γ truth (single x)) (h : D Γ x a) (u : D Γ c (b.inst x)) :
    D Γ c (.iUnion a b) := three (.bind (.unionR x)) s h u rfl
def unionMono (u : D Γ a c) (v : D (extend Γ a) b d) : D Γ (.iUnion a b) (.iUnion c d) :=
  two (.bind .unionMono) u v rfl
def interR (u : D (extend Γ a) b.up c) : D Γ b (.iInter a c) := one (.bind .interR) u rfl
def interL (b : T) (s : D Γ truth (single x)) (h : D Γ x a) (u : D Γ (b.inst x) c) :
    D Γ (.iInter a b) c := three (.bind (.interL x)) s h u rfl

def literal (v : Val) : D Γ truth (single (.lit v)) :=
  close (.order (.literal v)) (by simp [Rule.step,Order.step])
def paired (u : D Γ truth (single x)) (v : D Γ truth (single y)) :
    D Γ truth (single (.prod x y)) :=
  two (.order (.paired x y)) u v (by simp [Rule.step,Order.step])
def empty (s : D Γ truth (single x)) (h : D Γ x .bot) : D Γ a b :=
  two (.order (.empty x)) s h rfl

def replace (p : T) (u : D Γ a b) (v : D Γ b a) : D Γ (p.inst a) (p.inst b) :=
  two (.order (.replace p a b)) u v (by simp [Rule.step,Order.step])

def law (a b : T) (args : List T) (ok : Tableau.prove 96 [] a b := by decide) :
    D Γ (a.bind (Order.assign args)) (b.bind (Order.assign args)) :=
  one (.order (.schema a b args)) (close (.order (.bool 96)) (Γ := []) (a := a) (b := b)
    (by simp [Rule.step,Order.step,ok])) (by simp [Rule.step,Order.step])

def cancelNeg (a : T) : D Γ (.neg (.neg a)) a := law (.neg (.neg (.var 0))) (.var 0) [a]
def contra (a : T) : D Γ (.meet a (.neg a)) .bot := law (.meet (.var 0) (.neg (.var 0))) .bot [a]
def projectL (u : D Γ a (.meet b c)) : D Γ a b := u.trans (left (refl _))
def projectR (u : D Γ a (.meet b c)) : D Γ a c := u.trans (right (refl _))
def contradiction (u : D Γ a p) (v : D Γ a (.neg p)) : D Γ a .bot :=
  (u.both v).trans (contra p)

def specialize (u : D Γ a (.all b)) (x : T) : D Γ a (b.inst x) :=
  u.trans (allL b x (refl _))
def allMono (u : D (liftCtx Γ) a b) : D Γ (.all a) (.all b) := by
  apply allR
  apply allL a.under (.var 0)
  rw [T.here]
  exact u

def fresh (Γ : Context) (a : T) : D (extend Γ a) truth (single (.var 0)) := hyp 0
def bound (Γ : Context) (a : T) : D (extend Γ a) (.var 0) a.up := hyp 1

end D
end ProofSTT.Foundation
