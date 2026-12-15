import ProofSTT.Foundation.Hierarchy.Proof.Replay

/-! Composition, Boolean rules and equality substitution at arbitrary ranks. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Term
variable {Γ : Scope} {i j : Nat} {a b : Term}
theorem valid_meet (h : a.valid Γ i) (k : b.valid Γ i) :
    (meet a b).valid Γ i := Bool.and_eq_true_iff.mpr ⟨h,k⟩
theorem valid_join (h : a.valid Γ i) (k : b.valid Γ i) :
    (join a b).valid Γ i := Bool.and_eq_true_iff.mpr ⟨h,k⟩
theorem valid_prod (h : a.valid Γ i) (k : b.valid Γ i) :
    (prod a b).valid Γ i := Bool.and_eq_true_iff.mpr ⟨h,k⟩
theorem valid_diff (h : a.valid Γ i) (k : b.valid Γ i) :
    (diff a b).valid Γ i := Bool.and_eq_true_iff.mpr ⟨h,k⟩
theorem valid_union (h : a.valid Γ i) (k : b.valid (i::Γ) j) :
    (iUnion i a b).valid Γ j := Bool.and_eq_true_iff.mpr ⟨h,k⟩
theorem valid_of_single (h : (single i a).valid Γ 0) : a.valid Γ i :=
  (Bool.and_eq_true_iff.mp h).1
end Term

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b c d t : Term}

def refl (w : Scoped Γ Δ) (s : a.valid Γ i) : Derivation Γ Δ i a a :=
  close (.order .refl) (w.goal s s) (by simp [Rule.step,Order.step])

def top (w : Scoped Γ Δ) (s : a.valid Γ i) : Derivation Γ Δ i a Term.top :=
  close (.order .top) (w.goal s rfl) (by simp [Rule.step,Order.step])

def bot (w : Scoped Γ Δ) (s : a.valid Γ i) : Derivation Γ Δ i .bot a :=
  close (.order .bot) (w.goal rfl s) (by simp [Rule.step,Order.step])

def hyp (w : Scoped Γ Δ) (n : Nat) (p : Δ[n]? = some ⟨i,a,b⟩ := by rfl) :
    Derivation Γ Δ i a b :=
  let v := Bool.and_eq_true_iff.mp (List.all_eq_true.mp w _ (List.mem_of_getElem? p))
  close (.order (.hyp n)) (w.goal v.1 v.2) (by simp [Rule.step,Order.step,p])

def trans (p : Derivation Γ Δ i a b) (q : Derivation Γ Δ i b c) : Derivation Γ Δ i a c :=
  two (.order (.trans b)) p q (p.ctx.goal p.src q.dst) rfl

def cut (p : Derivation Γ Δ i a b) (q : Derivation Γ (⟨i,a,b⟩::Δ) j c d) :
    Derivation Γ Δ j c d :=
  two (.order (.cut i a b)) p q (p.ctx.goal q.src q.dst) rfl

def split (p : Derivation Γ (⟨i,a,b⟩::Δ) j c d)
    (q : Derivation (i::Γ) (extend Δ i (diff a b)) j c.up d.up) :
    Derivation Γ Δ j c d :=
  two (.order (.split i a b)) p q (p.ctx.tail.goal p.src p.dst) rfl

def left (p : Derivation Γ Δ i a b) (s : c.valid Γ i) :
    Derivation Γ Δ i (.meet a c) b :=
  one (.order .left) p (p.ctx.goal (valid_meet p.src s) p.dst) rfl

def right (p : Derivation Γ Δ i a b) (s : c.valid Γ i) :
    Derivation Γ Δ i (.meet c a) b :=
  one (.order .right) p (p.ctx.goal (valid_meet s p.src) p.dst) rfl

def both (p : Derivation Γ Δ i a b) (q : Derivation Γ Δ i a c) :
    Derivation Γ Δ i a (.meet b c) :=
  two (.order .both) p q (p.ctx.goal p.src (valid_meet p.dst q.dst)) rfl

def projectL (p : Derivation Γ Δ i a (.meet b c)) : Derivation Γ Δ i a b :=
  let s := Bool.and_eq_true_iff.mp p.dst
  p.trans ((refl p.ctx (a := b) s.1).left s.2)

def projectR (p : Derivation Γ Δ i a (.meet b c)) : Derivation Γ Δ i a c :=
  let s := Bool.and_eq_true_iff.mp p.dst
  p.trans ((refl p.ctx (a := c) s.2).right s.1)

def inl (p : Derivation Γ Δ i a b) (s : c.valid Γ i) :
    Derivation Γ Δ i a (.join b c) :=
  one (.order .inl) p (p.ctx.goal p.src (valid_join p.dst s)) rfl

def inr (p : Derivation Γ Δ i a b) (s : c.valid Γ i) :
    Derivation Γ Δ i a (.join c b) :=
  one (.order .inr) p (p.ctx.goal p.src (valid_join s p.dst)) rfl

def casesOnJoin (p : Derivation Γ Δ i a c) (q : Derivation Γ Δ i b c) :
    Derivation Γ Δ i (.join a b) c :=
  two (.order .casesOf) p q (p.ctx.goal (valid_join p.src q.src) p.dst) rfl

def neg (p : Derivation Γ Δ i a b) : Derivation Γ Δ i (.neg b) (.neg a) :=
  one (.order .neg) p (p.ctx.goal p.dst p.src) rfl

def contra (p : Derivation Γ Δ i a b) : Derivation Γ Δ i (diff a b) .bot :=
  one (.order .contra) p (p.ctx.goal (valid_diff p.src p.dst) rfl) rfl

def disjoint (p : Derivation Γ Δ i a (.neg b)) : Derivation Γ Δ i b (.neg a) :=
  one (.order .disjoint) p (p.ctx.goal p.dst p.src) rfl

def byCases (p : Derivation Γ Δ i (.meet a c) b) (q : Derivation Γ Δ i (diff a c) b) :
    Derivation Γ Δ i a b :=
  two (.order (.byCases c)) p q (p.ctx.goal (Bool.and_eq_true_iff.mp p.src).1 p.dst) rfl

def prod (p : Derivation Γ Δ i a b) (q : Derivation Γ Δ i c d) :
    Derivation Γ Δ i (.prod a c) (.prod b d) :=
  two (.order .prod) p q (p.ctx.goal (valid_prod p.src q.src) (valid_prod p.dst q.dst)) rfl

def arr (p : Derivation Γ Δ 0 a b) (q : Derivation Γ Δ 0 c d) :
    Derivation Γ Δ 0 (.arr b c) (.arr a d) :=
  two (.order .arr) p q (p.ctx.goal (by simp [valid,p.dst,q.src]) (by simp [valid,p.src,q.dst])) rfl

def unique (s : Proof Γ Δ (single i a)) (t : Proof Γ Δ (single i b))
    (p : Derivation Γ Δ i b a) : Derivation Γ Δ i a b :=
  three (.order .unique) s t p (p.ctx.goal p.dst p.src) rfl

def empty (s : Proof Γ Δ (single i a)) (p : Derivation Γ Δ i a .bot)
    (l : c.valid Γ j) (r : d.valid Γ j) : Derivation Γ Δ j c d :=
  two (.order (.empty i a)) s p (p.ctx.goal l r) rfl

def replace (h : t.valid (i::Γ) j) (p : Derivation Γ Δ i a b) (q : Derivation Γ Δ i b a) :
    Derivation Γ Δ j (t.inst a) (t.inst b) :=
  two (.order (.replace i t a b)) p q (p.ctx.goal (valid_inst h p.src) (valid_inst h p.dst))
    (by simp [Rule.step,Order.step,h])

def contradiction (p : Derivation Γ Δ i a b) (q : Derivation Γ Δ i a (.neg b)) :
    Derivation Γ Δ i a .bot :=
  (p.both q).trans (refl p.ctx p.dst).contra

end Derivation
end ProofSTT.Foundation.Hierarchy
