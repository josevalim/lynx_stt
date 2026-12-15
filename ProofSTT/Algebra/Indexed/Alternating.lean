import ProofSTT.Algebra.Indexed.Block
import ProofSTT.Algebra.ListInduction
import ProofSTT.Algebra.Vector

/-!
Two families with a shared successor tag. Zero is even. Each successor
must carry evidence from the other family at exactly the previous index.
-/
namespace ProofSTT.Algebra.Indexed.Alternating
open T Ty

def base : Clause := ⟨"even","zero",.prod .nil .nil⟩
def next (s t : String) : Clause :=
  ⟨s,"succ",someVal top (.prod (succ (.var 0)) (select (.var 1) t (.var 0)))⟩
def block : Block := [base,next "even" "odd",next "odd" "even"]
theorem ok : check 0 block := by decide

def other (s : String) := if s = "even" then "odd" else "even"
def owner : Nat → String
  | 0 => "even"
  | n+1 => other (owner n)

theorem even (n : Nat) : owner (2*n) = "even" := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,owner,owner,ih]; rfl

theorem odd (n : Nat) : owner (2*n+1) = "odd" := by rw [owner,even]; rfl

def chain : Nat → Val
  | 0 => node "even" "zero" .nil .nil
  | n+1 => node (owner (n+1)) "succ" (encode (n+1)) (chain n)

theorem chain_node (n : Nat) : ∃ k p, chain n = node (owner n) k (encode n) p := by
  cases n <;> exact ⟨_,_,rfl⟩

theorem select_chain (n : Nat) (ρ : Model) (r : T) (s : String) (ix : T) :
    (select r s ix).den ρ (chain n) ↔
      r.den ρ (chain n) ∧ owner n = s ∧ ix.den ρ (encode n) := by
  obtain ⟨k,p,h⟩ := chain_node n
  rw [h,select_node]

theorem next_iff (ρ : Model) (s t : String) (i p : Val) :
    (next s t).shape.den ρ (.cons i p) ↔ ∃ z, i = .cons .nil z ∧
      (select (.var 1) t (.var 0)).den (push (one z) ρ) p := by
  simp only [next,den_someVal,den_top,any,true_and]
  apply exists_congr
  intro z
  change pair (one Val.nil) (one z) i ∧ _ ↔ _
  rw [pair_one]; rfl

theorem owner_next (n : Nat) : next (owner (n+1)) (owner n) ∈ block := by
  have h : owner n = "even" ∨ owner n = "odd" := by
    cases n with
    | zero => exact Or.inl rfl
    | succ n => unfold owner other; split <;> simp
  rw [owner]
  rcases h with e|e <;> rw [e] <;> first | exact .tail _ (.tail _ (.head _)) | exact .tail _ (.head _)

theorem in_block (ρ : Model) (n : Nat) : (data block).den ρ (chain n) := by
  induction n with
  | zero => exact construct ok (c := base) (.head _) ⟨rfl,rfl⟩
  | succ n ih =>
    refine construct ok (owner_next n) ?_
    rw [den_inst,next_iff]
    exact ⟨encode n,rfl,(select_chain ..).mpr ⟨ih,rfl,rfl⟩⟩

theorem complete (ρ : Model) (v : Val) :
    (data block).den ρ v ↔ ∃ n, v = chain n := by
  refine ⟨?_,by rintro ⟨n,rfl⟩; exact in_block ρ n⟩
  refine rec_induction ok ρ (fun w => ∃ n, w = chain n) ?_ v
  intro c m i p k
  have step (s t : String) (e : other t = s)
      (u : (next s t).shape.den (push ((data block).den ρ ⋒ (fun w => ∃ n, w = chain n)) ρ) (.cons i p)) :
      ∃ n, node s "succ" i p = chain n := by
    obtain ⟨z,rfl,h⟩ := (next_iff ..).mp u
    obtain ⟨n,rfl⟩ := h.1.2
    obtain ⟨_,q,eq⟩ := (select_chain ..).mp h
    change encode n = z at eq
    refine ⟨n+1,?_⟩
    rw [chain,owner,q,e,eq.symm]; rfl
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · obtain ⟨rfl,rfl⟩ := k
    exact ⟨0,rfl⟩
  · exact step "even" "odd" rfl k
  · exact step "odd" "even" rfl k

theorem at_iff (ρ : Model) (s : String) (n : Nat) (v : Val) :
    (atIndex block s (numeral n)).den ρ v ↔ owner n = s ∧ v = chain n := by
  constructor
  · intro h
    obtain ⟨m,rfl⟩ := (complete ..).mp h.1
    obtain ⟨_,e,q⟩ := (select_chain ..).mp h
    rw [numeral_den] at q
    cases Vector.injective q
    exact ⟨e,rfl⟩
  · rintro ⟨e,rfl⟩
    exact (select_chain ..).mpr ⟨in_block ρ n,e,by rw [numeral_den]; rfl⟩

end ProofSTT.Algebra.Indexed.Alternating
