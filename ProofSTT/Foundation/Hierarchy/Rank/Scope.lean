import ProofSTT.Foundation.Hierarchy.Rank.Syntax

/-!
Shared scoping and rank bounds for the interpreter. In particular,
quantifying over the table costs a binder of rank n+1 even if the
result of the whole interpretation is at rank zero.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Term

structure Safe (n : Nat) (Γ : Scope) (i : Nat) (t : Term) : Prop where
  valid : t.valid Γ i
  bounded : t.bounded (n+1)

theorem bounded_rename (n : Nat) (a : Term) (r) :
    (a.rename r).bounded n = a.bounded n := by
  induction a generalizing r <;> simp [Term.bounded,Term.rename, *]

theorem bounded_send {n i k} (p : Promotion i k) (h : k ≤ n) {x : Term} (s : x.bounded n) :
    (p.send x).bounded n := by
  induction p with
  | id => exact s
  | step t ih =>
    have d := Nat.le_of_succ_le h
    simp [Promotion.send,liftSet,Term.bounded,d,ih d]

namespace Safe

variable {n i j l : Nat} {Γ : Scope} {a b e r c : Term}

theorem nil : Safe n Γ i .bot := ⟨rfl,rfl⟩
theorem any : Safe n Γ i top := ⟨rfl,rfl⟩
theorem yes : Safe n Γ 0 truth := ⟨rfl,rfl⟩
theorem lit (x : Val) : Safe n Γ 0 (.lit x) := ⟨rfl,rfl⟩
theorem here : Safe n (i::Γ) i (.var 0) := ⟨valid_here ..,rfl⟩
theorem next : Safe n (i::j::Γ) j (.var 1) := ⟨valid_here Γ j,rfl⟩
theorem up (h : Safe n Γ i a) : Safe n (j::Γ) i a.up :=
  ⟨valid_up h.valid _,by rw [Term.up,bounded_rename]; exact h.bounded⟩

theorem meet (h : Safe n Γ i a) (k : Safe n Γ i b) : Safe n Γ i (.meet a b) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨h.valid,k.valid⟩,Bool.and_eq_true_iff.mpr ⟨h.bounded,k.bounded⟩⟩
theorem prod (h : Safe n Γ i a) (k : Safe n Γ i b) : Safe n Γ i (.prod a b) :=
  ⟨(meet h k).valid,(meet h k).bounded⟩
theorem join (h : Safe n Γ i a) (k : Safe n Γ i b) : Safe n Γ i (.join a b) :=
  ⟨(meet h k).valid,(meet h k).bounded⟩
theorem arr (h : Safe n Γ 0 a) (k : Safe n Γ 0 b) : Safe n Γ 0 (.arr a b) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,h.valid⟩,k.valid⟩,
    (meet h k).bounded⟩
theorem neg (h : Safe n Γ i a) : Safe n Γ i (.neg a) := ⟨h.valid,h.bounded⟩
theorem box (h : Safe n Γ i a) : Safe n Γ (i+1) (.box a) := ⟨h.valid,h.bounded⟩

theorem union (d : j ≤ n+1) (h : Safe n Γ j a) (k : Safe n (j::Γ) i b) :
    Safe n Γ i (.iUnion j a b) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨h.valid,k.valid⟩,by simp [Term.bounded,d,h.bounded,k.bounded]⟩
theorem all (d : j ≤ n+1) (h : Safe n (j::Γ) i b) : Safe n Γ i (.all j b) :=
  ⟨h.valid,by simp [Term.bounded,d,h.bounded]⟩
theorem every (d : j ≤ n+1) (h : Safe n Γ j a) (k : Safe n (j::Γ) 0 b) :
    Safe n Γ 0 (Term.every j a b) := meet yes (neg (union d h (neg k)))
theorem everyType (d : j ≤ n+1) (h : Safe n (j::Γ) 0 b) :
    Safe n Γ 0 (Term.everyType j b) := meet yes (all d h)
theorem inc (d : i ≤ n+1) (h : Safe n Γ i a) (k : Safe n Γ i b) :
    Safe n Γ 0 (Term.inc i a b) := meet yes (neg (union d (meet h (neg k)) yes))
theorem eqv (d : i ≤ n+1) (h : Safe n Γ i a) (k : Safe n Γ i b) :
    Safe n Γ 0 (Term.eqv i a b) := meet (inc d h k) (inc d k h)
theorem select (h : Safe n Γ 0 a) (k : Safe n Γ i b) : Safe n Γ i (Term.select a b) :=
  union (Nat.zero_le _) (meet yes h) k.up
theorem collect (d : i ≤ n+1) (h : Safe n (i::Γ) 0 a) : Safe n Γ i (Term.collect i a) :=
  union d any (select h here)
theorem send (p : Promotion i j) (d : j ≤ n+1) (h : Safe n Γ i a) :
    Safe n Γ j (p.send a) := ⟨p.valid_send h.valid,bounded_send p d h.bounded⟩

theorem mark (h : Safe n Γ 0 c) : Safe n Γ (n+1) (markT n c) := send _ (Nat.le_refl _) h
theorem tag (k : Nat) : Safe n Γ (n+1) (label n k) := mark (lit _)
theorem extend (k : j ≤ n) (h : Safe n Γ j a) (q : Safe n Γ (n+1) e) :
    Safe n Γ (n+1) (Rank.extend k a e) :=
  prod (prod (tag _) (box (send _ (Nat.le_succ n) h))) q
theorem fetch (k : i ≤ n) (hr : Safe n Γ (n+1) r) (he : Safe n Γ (n+1) e)
    (hc : Safe n Γ 0 c) : Safe n Γ i (Rank.fetch k r e c) :=
  collect (Nat.le_succ_of_le k) (inc (Nat.le_refl _) (prod (tag _)
    (prod he.up (prod (mark hc.up) (send _ (Nat.le_refl _) here)))) hr.up)

theorem head (i j) : Safe n (j::Γ) i (Rank.head i j) := by
  unfold Rank.head
  split
  · subst j; exact here
  · exact nil

theorem through (m) {f : (i : Nat) → i ≤ m → Term} (h : ∀ i p, Safe n Γ 0 (f i p)) :
    Safe n Γ 0 (Rank.through m f) := by
  induction m with
  | zero => exact h 0 (Nat.le_refl _)
  | succ m ih => exact meet (ih (fun _ _ => h _ _)) (h _ _)

theorem tagged (m) (hc : Safe n Γ 0 c) : Safe n Γ 0 (Rank.tagged m c) :=
  prod (lit _) hc

theorem initial : Safe n Γ (n+1) Rank.initial := box nil

variable (k : i ≤ n) (d : j ≤ n) (hr : Safe n Γ (n+1) r) (he : Safe n Γ (n+1) e)
include hr

theorem nilRule : Safe n Γ 0 (Rank.nilRule k r) :=
  every (Nat.zero_le _) any (eqv (Nat.le_succ_of_le k)
    (fetch k hr.up initial (tagged 2 here)) nil)

include he

theorem basic : Safe n Γ 0 (Rank.basic k r e) :=
  let m := Nat.le_succ_of_le k
  let l := Nat.zero_le (n+1)
  let a := fetch k hr.up.up he.up.up (Safe.next (i := 0) : Safe n (0::0::Γ) 0 (.var 1))
  let b := fetch k hr.up.up he.up.up (here : Safe n (0::0::Γ) 0 (.var 0))
  let c := fun j => fetch k hr.up.up he.up.up
    (tagged j (prod (next : Safe n (0::0::Γ) 0 (.var 1)) here))
  meet (eqv m (fetch k hr he (tagged 0 yes)) nil)
    (meet (every l any (eqv m (fetch k hr.up he.up (tagged 3 here))
       (neg (fetch k hr.up he.up here))))
      (every l any (every l any (meet (eqv m (c 5) (join a b))
        (meet (eqv m (c 6) (meet a b)) (eqv m (c 7) (prod a b)))))))

theorem runtime : Safe n Γ 0 (Rank.runtime n r e) :=
  let m := Nat.zero_le n
  let l := Nat.zero_le (n+1)
  meet (every l any (eqv l (fetch m hr.up he.up (tagged 1 here)) here))
    (every l any (every l any (eqv l (fetch m hr.up.up he.up.up (tagged 8 (prod next here)))
      (arr (fetch m hr.up.up he.up.up next) (fetch m hr.up.up he.up.up here)))))

theorem boxes : Safe n Γ 0 (Rank.boxes k r e) := by
  cases i with
  | zero => exact yes
  | succ i =>
    exact every (Nat.zero_le _) any (eqv (Nat.le_succ_of_le k)
      (fetch k hr.up he.up (tagged 10 here))
      (box (fetch (Nat.le_of_succ_le k) hr.up he.up here)))

theorem variables : Safe n Γ 0 (Rank.variables k d r e) :=
  let m := Nat.le_succ_of_le k
  everyType (Nat.le_succ_of_le d) (meet
    (eqv m (fetch k hr.up (extend d here he.up) (tagged 2 yes)) (head i j))
    (every (Nat.zero_le _) any (eqv m
      (fetch k hr.up.up (extend d next he.up.up) (tagged 2 (prod yes here)))
      (fetch k hr.up.up he.up.up (tagged 2 here)))))

theorem binders : Safe n Γ 0 (Rank.binders k d r e) :=
  let m := Nat.le_succ_of_le k
  let l := Nat.zero_le (n+1)
  let q := Nat.le_succ_of_le d
  meet (every l any (eqv m (fetch k hr.up he.up (tagged 4 (tagged j here)))
    (all q (fetch k hr.up.up (extend d here he.up.up) next))))
    (every l any (every l any (eqv m (fetch k hr.up.up he.up.up (tagged 9 (tagged j (prod next here))))
      (union q (fetch d hr.up.up he.up.up next)
        (fetch k hr.up.up.up (extend d here he.up.up.up) next)))))

omit he in
theorem equations : Safe n Γ 0 (Rank.equations n r) :=
  meet (through n fun _ h => nilRule h hr)
    (every (Nat.le_refl _) any (meet (runtime hr.up here) (through n fun _ h =>
      meet (boxes h hr.up here) (meet (basic h hr.up here)
        (through n fun _ q => meet (variables h q hr.up here) (binders h q hr.up here))))))

omit he hr in
theorem interpret (hc : Safe n Γ 0 c) : Safe n Γ i (Rank.interpret k c) :=
  neg (all (Nat.le_refl _) (neg (select (equations here) (fetch k here initial hc.up))))

omit he hr in
theorem self (n : Nat) : Safe n Γ 0 (Rank.self n) :=
  collect (Nat.zero_le _) (inc (Nat.zero_le _) here (interpret (Nat.zero_le n) here))

end Safe
end ProofSTT.Foundation.Hierarchy.Rank
