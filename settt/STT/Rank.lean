import STT.Ext

/-!
# Ranks and comprehension

A value of rank `n` is built from data, closures and sets whose members have rank below.
Closures have rank 0 like data: they capture program values only, which form a small type.

The main theorem is comprehension: every closed predicate on values of rank `n` is the
membership of a set of rank `n + 1`. Sets are indexed by small types, so the proof builds small
representatives for all values of rank `n`, as a tower of types `R n`.
-/

namespace STT

def Rk : D → Nat → Prop
  | .atom _, _ => True
  | .int _, _ => True
  | .pair a b, n => Rk a n ∧ Rk b n
  | .clo _ _, _ => True
  | .set _ f, n => match n with
    | 0 => False
    | m + 1 => ∀ a, Rk (f a) m

theorem Rk.ext {v w : D} {n : Nat} (e : Ext v w) (h : Rk v n) : Rk w n := by
  induction v generalizing w n with
  | atom => rw [Ext.atom_iff.1 e]; trivial
  | int => rw [Ext.int_iff.1 e]; trivial
  | pair a b iha ihb =>
    obtain ⟨c, d, rfl, e₁, e₂⟩ := e.pair_inv
    exact ⟨iha e₁ h.1, ihb e₂ h.2⟩
  | clo => obtain ⟨_, _, rfl⟩ := e.clo_inv; trivial
  | set α f ih =>
    obtain ⟨β, g, rfl, _, h₂⟩ := e.set_inv
    cases n with
    | zero => exact h.elim
    | succ m =>
      intro b
      obtain ⟨a, ha⟩ := h₂ b
      exact ih a ha (h a)

theorem Rk.succ {v : D} {n : Nat} (h : Rk v n) : Rk v (n + 1) := by
  induction v generalizing n with
  | atom | int | clo => trivial
  | pair a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | set α f ih =>
    cases n with
    | zero => exact h.elim
    | succ m => exact fun a => ih a (h a)

theorem Rk.mono {v : D} {n m : Nat} (h : Rk v n) (hle : n ≤ m) : Rk v m := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

/-! ## Small representatives -/

/-- Values of rank `n + 1`, with sets given by predicates on a type `S` of values of rank `n`.
Since `S → Prop : Type`, these are small. -/
inductive W (S : Type) : Type where
  | atom (a : String)
  | int (n : Int)
  | pair (a b : W S)
  | clo (σ : Nat → PV) (b : Tm)
  | set (p : S → Prop)

def R : Nat → Type
  | 0 => W Empty
  | n + 1 => W (R n)

def W.emb {S : Type} (e : S → D) : W S → D
  | .atom a => .atom a
  | .int n => .int n
  | .pair a b => .pair (a.emb e) (b.emb e)
  | .clo σ b => .clo σ b
  | .set p => .set {s // p s} fun s => e s.1

def R.emb : (n : Nat) → R n → D
  | 0 => W.emb Empty.elim
  | n + 1 => W.emb (R.emb n)

def R.atom : (n : Nat) → String → R n
  | 0, a => W.atom a
  | _ + 1, a => W.atom a

def R.int : (n : Nat) → Int → R n
  | 0, k => W.int k
  | _ + 1, k => W.int k

def R.pair : (n : Nat) → R n → R n → R n
  | 0, a, b => W.pair a b
  | _ + 1, a, b => W.pair a b

def R.clo : (n : Nat) → (Nat → PV) → Tm → R n
  | 0, σ, b => W.clo σ b
  | _ + 1, σ, b => W.clo σ b

theorem R.emb_clo : ∀ n σ b, R.emb n (R.clo n σ b) = .clo σ b
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem R.emb_atom : ∀ n a, R.emb n (R.atom n a) = .atom a
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem R.emb_int : ∀ n k, R.emb n (R.int n k) = .int k
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem R.emb_pair : ∀ n a b, R.emb n (R.pair n a b) = .pair (R.emb n a) (R.emb n b)
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

/-- Every value of rank `n` is equal to a small representative. -/
theorem represent (v : D) : ∀ n, Rk v n → ∃ r : R n, Ext v (R.emb n r) := by
  induction v with
  | atom a => intro n _; exact ⟨R.atom n a, by rw [R.emb_atom]; exact Ext.refl _⟩
  | int k => intro n _; exact ⟨R.int n k, by rw [R.emb_int]; exact Ext.refl _⟩
  | pair a b iha ihb =>
    intro n h
    obtain ⟨r₁, e₁⟩ := iha n h.1
    obtain ⟨r₂, e₂⟩ := ihb n h.2
    exact ⟨R.pair n r₁ r₂, by rw [R.emb_pair]; exact Ext.pair e₁ e₂⟩
  | clo σ b => intro n _; exact ⟨R.clo n σ b, by rw [R.emb_clo]; exact Ext.refl _⟩
  | set α f ih =>
    intro n h
    cases n with
    | zero => exact h.elim
    | succ m =>
      have hr : ∀ a, ∃ r : R m, Ext (f a) (R.emb m r) := fun a => ih a m (h a)
      let rf a := Classical.choose (hr a)
      have hrf a : Ext (f a) (R.emb m (rf a)) := Classical.choose_spec (hr a)
      refine ⟨(W.set fun s : R m => ∃ a, Ext (f a) (R.emb m s) : W (R m)), ?_⟩
      exact Ext.set (fun a => ⟨⟨rf a, a, hrf a⟩, hrf a⟩) (fun s => s.2)

/-- **Comprehension.** A closed predicate on values of rank `n` is the membership of a set of
rank `n + 1`. -/
theorem comprehension {T : D → Prop} (hT : Closed T) (n : Nat) (hR : ∀ v, T v → Rk v n) :
    ∃ s, IsSet s ∧ Rk s (n + 1) ∧ ∀ v, Mem v s ↔ T v := by
  refine ⟨.set {r : R n // T (R.emb n r)} (fun r => R.emb n r.1), trivial,
    fun r => hR _ r.2, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨r, e⟩
    exact hT _ _ r.2 e.symm
  · intro hv
    obtain ⟨r, e⟩ := represent v n (hR v hv)
    exact ⟨⟨r, hT _ _ hv e⟩, e⟩

end STT
