import ProofSTT.Algebra.Static.Membership
import ProofSTT.Algebra.Upper.Coding

/-!
A computable enumeration of all finite observations. Combined with the
membership algorithm, a failed inclusion always has a finite, independently
checkable witness. A successful inclusion need not be found by enumeration.
-/
namespace ProofSTT.Algebra.Static
open Upper Ty

def unpack (n : Nat) : Nat × Nat :=
  let w := n.sqrt
  let x := n - w*w
  (x,w-x)

@[simp] theorem unpack_pack (x y : Nat) : unpack (pack x y) = (x,y) := by
  have sq : (pack x y).sqrt = x+y := by
    rcases Nat.lt_trichotomy (pack x y).sqrt (x+y) with h | h | h
    · have a := Nat.lt_succ_sqrt (pack x y)
      have b := Nat.mul_self_le_mul_self (show (pack x y).sqrt.succ ≤ x+y from h)
      have c : (x+y)*(x+y) ≤ pack x y := Nat.le_add_right _ _
      omega
    · exact h
    · have a := Nat.sqrt_le (pack x y)
      have b := Nat.mul_self_le_mul_self (show (x+y).succ ≤ (pack x y).sqrt from h)
      rw [Nat.succ_mul,Nat.mul_succ] at b
      have c : pack x y = (x+y)*(x+y)+x := rfl
      omega
  unfold unpack
  rw [sq]
  simp [pack]

theorem sides (x y : Nat) : x ≤ pack x y ∧ y ≤ pack x y := by
  have := Nat.le_mul_self (x+y)
  unfold pack
  omega

private def chars : List Char → Nat
  | [] => 0
  | c::cs => (c.toNat + 1114112 * chars cs).succ

private def stringAt : Nat → List Char
  | 0 => []
  | n+1 => Char.ofNat (n % 1114112) :: stringAt (n / 1114112)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

private theorem stringAt_chars (l : List Char) : stringAt (chars l) = l := by
  induction l with
  | nil => rw [chars,stringAt]
  | cons c cs h =>
    have u : c.toNat.isValidChar := c.valid
    have e : c.toNat < 1114112 := by unfold Nat.isValidChar at u; omega
    rw [chars,stringAt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e,
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt e,Nat.zero_add,Char.ofNat_toNat,h]

mutual
  def code : Value → Nat
    | .nil => 0
    | .observer => 4
    | .atom a => 1 + 5 * chars a.toList
    | .pair x y => 2 + 5 * pack (code x) (code y)
    | .graph g => 3 + 5 * edgesCode g

  def pointCode : Endpt → Nat
    | .marker => 0
    | .val x => (code x).succ

  def edgesCode : Edges → Nat
    | .nil => 0
    | .add i o g => (pack (pack (pointCode i) (pointCode o)) (edgesCode g)).succ
end

mutual
  def read : Nat → Nat → Value
    | 0,_ => .nil
    | n+1,k =>
      let z := k / 5
      match k % 5 with
      | 1 => .atom (String.ofList (stringAt z))
      | 2 => .pair (read n (unpack z).1) (read n (unpack z).2)
      | 3 => .graph (readEdges n z)
      | 4 => .observer
      | _ => .nil

  def readPoint : Nat → Nat → Endpt
    | 0,_ | _,0 => .marker
    | n+1,k+1 => .val (read n k)

  def readEdges : Nat → Nat → Edges
    | 0,_ | _,0 => .nil
    | n+1,k+1 =>
      let p := unpack k
      let q := unpack p.1
      .add (readPoint n q.1) (readPoint n q.2) (readEdges n p.2)
end

mutual
  theorem read_code (v : Value) (n : Nat) (h : code v < n) : read n (code v) = v := by
    cases n with
    | zero => omega
    | succ n =>
      cases v with
      | nil | observer => rfl
      | atom a => simp [code,read,Nat.add_mul_div_left,stringAt_chars]
      | pair x y =>
        have e := sides (code x) (code y)
        simp only [code] at h
        simp [code,read,Nat.add_mul_div_left,read_code x n (by omega),read_code y n (by omega)]
      | graph g =>
        simp only [code] at h
        simp [code,read,Nat.add_mul_div_left,readEdges_code g n (by omega)]

  theorem readPoint_code (a : Endpt) (n : Nat) (h : pointCode a < n) :
      readPoint n (pointCode a) = a := by
    cases n with
    | zero => omega
    | succ n =>
      cases a with
      | marker => rfl
      | val x =>
        simp only [pointCode] at h
        rw [pointCode,readPoint,read_code x n (by omega)]

  theorem readEdges_code (g : Edges) (n : Nat) (h : edgesCode g < n) :
      readEdges n (edgesCode g) = g := by
    cases n with
    | zero => omega
    | succ n =>
      cases g with
      | nil => rfl
      | add i o g =>
        have u := sides (pointCode i) (pointCode o)
        have w := sides (pack (pointCode i) (pointCode o)) (edgesCode g)
        simp only [edgesCode] at h
        simp only [edgesCode,readEdges,unpack_pack,readPoint_code i n (by omega),
          readPoint_code o n (by omega),readEdges_code g n (by omega)]
end

def enumerate (n : Nat) := read (n+1) n

@[simp] theorem enumerate_code (v : Value) : enumerate (code v) = v :=
  read_code v _ (Nat.lt_succ_self _)

theorem code_inj {x y : Value} (h : code x = code y) : x = y := by
  simpa only [enumerate_code] using congrArg enumerate h

def refutes (a b : Form) (n : Nat) := counterexample a b (enumerate n)

theorem subtype_iff (a b : Form) :
    a.den (fun _ => empty) ⊑ b.den (fun _ => empty) ↔ ∀ n : Nat, refutes a b n = false := by
  rw [inclusion_iff]
  exact ⟨fun h n => h _,fun h v => by simpa [refutes] using h (code v)⟩

theorem failure_iff (a b : Form) :
    ¬ a.den (fun _ => empty) ⊑ b.den (fun _ => empty) ↔ ∃ n : Nat, refutes a b n := by
  simp [subtype_iff]

end ProofSTT.Algebra.Static
