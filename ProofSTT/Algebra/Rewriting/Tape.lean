import ProofSTT.Algebra.Rewriting.Fragment

/-!
A one-tape machine with a finite transition table and blank symbol 0.
The nearest symbol of each half of the tape is first. A move past the
represented portion reads a fresh blank. Acceptance is reaching the
specified state after any finite number of transitions, including zero.
-/
namespace ProofSTT.Algebra.Rewriting.Tape
open Static Ty

inductive Move | left | right | stay deriving Repr, DecidableEq

structure Instruction where
  source : Nat
  read : Nat
  write : Nat
  move : Move
  target : Nat
  deriving Repr, DecidableEq

abbrev Machine := List Instruction

structure Config where
  state : Nat
  left : List Nat
  head : Nat
  right : List Nat
  deriving Repr, DecidableEq

def Config.advance (c : Config) (i : Instruction) : Config :=
  match i.move with
  | .stay => ⟨i.target,c.left,i.write,c.right⟩
  | .left => ⟨i.target,c.left.tail,c.left.headD 0,i.write :: c.right⟩
  | .right => ⟨i.target,i.write :: c.left,c.right.headD 0,c.right.tail⟩

def Enabled (c : Config) (i : Instruction) := c.state = i.source ∧ c.head = i.read

inductive Runs (M : Machine) : Config → Config → Prop
  | done {c} : Runs M c c
  | step {c k i} : i ∈ M → Enabled c i → Runs M (c.advance i) k → Runs M c k

def Accepts (M : Machine) (c : Config) (halt : Nat) := ∃ k, Runs M c k ∧ k.state = halt

def num : Nat → Tree
  | 0 => .nil
  | n+1 => .pair .nil (num n)

def tape : List Nat → Tree
  | [] => .nil
  | n::l => .pair (num n) (tape l)

def val : Nat → Value
  | 0 => .nil
  | n+1 => .pair .nil (val n)

def cells : List Nat → Value
  | [] => .nil
  | n::l => .pair (val n) (cells l)

def frame (s : Nat) (l x r : Tree) := Tree.pair (num s) (.pair l (.pair x r))

def Config.pattern (c : Config) := frame c.state (tape c.left) (num c.head) (tape c.right)
def Config.code (c : Config) :=
  Value.pair (val c.state) (.pair (cells c.left) (.pair (val c.head) (cells c.right)))

def final (halt : Nat) := Tree.pair (num halt) (.var 0)

def block (i : Instruction) : System :=
  let a := num i.read
  let b := num i.write
  let x := Tree.var 0
  let y := Tree.var 1
  let z := Tree.var 2
  let p := frame i.source
  let q := frame i.target
  match i.move with
  | .stay => [(p x a y, q x b y)]
  | .left => [(p (.pair x y) a z,q y x (.pair b z)),(p .nil a z,q .nil .nil (.pair b z))]
  | .right => [(p x a (.pair y z),q (.pair b x) y z),(p x a .nil,q (.pair b x) .nil .nil)]

def compile (M : Machine) : System := M.flatMap block

@[simp] theorem num_eval (n) (θ) : (num n).eval finite θ = val n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num,Tree.eval,ih]; rfl

@[simp] theorem tape_eval (l) (θ) : (tape l).eval finite θ = cells l := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [tape,Tree.eval,num_eval,ih]; rfl

@[simp] theorem num_inj (x y) : val x = val y ↔ x = y := by
  induction x generalizing y <;> cases y <;> simp [val, *]

theorem frame_eval (s) (a b c) (θ) :
    (frame s a b c).eval finite θ =
      .pair (val s) (.pair (a.eval finite θ) (.pair (b.eval finite θ) (c.eval finite θ))) := by
  simp only [frame,Tree.eval,num_eval]
  rfl

theorem initial_iff (c : Config) (x) : Instance finite c.pattern x ↔ x = c.code := by
  have e (θ) : c.pattern.eval finite θ = c.code := by
    simp [Config.pattern,Config.code,frame_eval]
  exact ⟨fun ⟨θ,u⟩ => u.trans (e θ),by rintro rfl; exact ⟨fun _ => .nil,(e _).symm⟩⟩

theorem final_iff (c : Config) (halt : Nat) : Instance finite (final halt) c.code ↔ c.state = halt := by
  have e (θ) : (final halt).eval finite θ = .pair (val halt) (θ 0) := by
    rw [final,Tree.eval,num_eval]; rfl
  constructor
  · rintro ⟨θ,h⟩
    rw [e] at h
    exact (num_inj ..).mp (Value.pair.inj h).1
  · intro h
    refine ⟨fun _ => .pair (cells c.left) (.pair (val c.head) (cells c.right)),?_⟩
    rw [e,Config.code,h]

theorem block_sound (c : Config) (i : Instruction) {y} (h : Step finite (block i) c.code y) :
    Enabled c i ∧ y = (c.advance i).code := by
  obtain ⟨s,l,a,r⟩ := c
  obtain ⟨p,u,w,d,q⟩ := i
  obtain ⟨f,g,m,θ,h,rfl⟩ := h
  cases d
  case' left => cases l
  case' right => cases r
  all_goals
    simp only [block,List.mem_cons,List.not_mem_nil] at m
    rcases m with e | e
  all_goals first | contradiction | (rcases e with e | e <;> first | contradiction | cases e) | cases e
  all_goals
    simp only [frame_eval,Tree.eval,num_eval] at h ⊢
    simp only [Config.code,cells,finite,Value.pair.injEq,num_inj] at h
    simp only [Enabled,Config.advance,Config.code,cells,finite,
      List.tail_cons,List.tail_nil,List.headD_cons,List.headD_nil]
    grind [val]

theorem block_complete (c : Config) (i : Instruction) (h : Enabled c i) :
    Step finite (block i) c.code (c.advance i).code := by
  obtain ⟨s,l,a,r⟩ := c
  obtain ⟨p,u,w,d,q⟩ := i
  obtain ⟨rfl,rfl⟩ : s = p ∧ a = u := h
  cases d with
  | stay =>
    refine ⟨_,_,.head _,push (cells l) (fun _ => cells r),?_,?_⟩
    all_goals rw [frame_eval]; simp only [num_eval]; rfl
  | left =>
    cases l with
    | nil =>
      refine ⟨_,_,.tail _ (.head _),fun _ => cells r,?_,?_⟩
      all_goals rw [frame_eval]; simp only [Tree.eval,num_eval]; rfl
    | cons x xs =>
      refine ⟨_,_,.head _,push (val x) (push (cells xs) (fun _ => cells r)),?_,?_⟩
      all_goals rw [frame_eval]; simp only [Tree.eval,num_eval]; rfl
  | right =>
    cases r with
    | nil =>
      refine ⟨_,_,.tail _ (.head _),fun _ => cells l,?_,?_⟩
      all_goals rw [frame_eval]; simp only [Tree.eval,num_eval]; rfl
    | cons x xs =>
      refine ⟨_,_,.head _,push (cells l) (push (val x) (fun _ => cells xs)),?_,?_⟩
      all_goals rw [frame_eval]; simp only [Tree.eval,num_eval]; rfl

theorem step_iff (M : Machine) (c : Config) (y) :
    Step finite (compile M) c.code y ↔ ∃ i ∈ M, Enabled c i ∧ y = (c.advance i).code := by
  constructor
  · rintro ⟨p,q,m,t⟩
    obtain ⟨i,u,v⟩ := List.mem_flatMap.mp m
    exact ⟨i,u,block_sound c i ⟨p,q,v,t⟩⟩
  · rintro ⟨i,u,v,rfl⟩
    obtain ⟨p,q,m,t⟩ := block_complete c i v
    exact ⟨p,q,List.mem_flatMap.mpr ⟨i,u,m⟩,t⟩

theorem simulate {M : Machine} {c d : Config} (p : Runs M c d) :
    Reach finite (compile M) c.code d.code := by
  induction p with
  | done => exact .done
  | step h m _ i => exact .more ((step_iff ..).mpr ⟨_,h,m,rfl⟩) i

theorem recover {M : Machine} {c : Config} {y} (p : Reach finite (compile M) c.code y) :
    ∃ d, Runs M c d ∧ y = d.code := by
  generalize e : c.code = x at p
  induction p generalizing c with
  | done => exact ⟨c,.done,e.symm⟩
  | more s _ ih =>
    rw [← e] at s
    obtain ⟨i,m,u,rfl⟩ := (step_iff ..).mp s
    obtain ⟨d,r,h⟩ := ih rfl
    exact ⟨d,.step m u r,h⟩

theorem possible_iff (M : Machine) (c : Config) (halt : Nat) :
    Possible finite (compile M) c.pattern (final halt) ↔ Accepts M c halt := by
  constructor
  · rintro ⟨x,y,h,r,k⟩
    obtain rfl := (initial_iff ..).mp h
    obtain ⟨d,u,rfl⟩ := recover r
    exact ⟨d,u,(final_iff ..).mp k⟩
  · rintro ⟨d,r,h⟩
    exact ⟨_,_,(initial_iff ..).mpr rfl,simulate r,(final_iff ..).mpr h⟩

def lists (M : Machine) (c : Config) (halt : Nat) : Form := query (compile M) c.pattern (final halt)
def graphs (M : Machine) (c : Config) (halt : Nat) : Form := Cuts.query (compile M) c.pattern (final halt)

/-- A positive answer is witnessed by an ordinary finite value. -/
theorem witnesses (M : Machine) (c : Config) (halt : Nat) :
    (Accepts M c halt ↔ ∃ v, (lists M c halt).member v) ∧
    (Accepts M c halt ↔ ∃ v, (graphs M c halt).member v) := by
  rw [← possible_iff]
  exact ⟨executable ..,Cuts.executable ..⟩

/-- Both reductions turn non-acceptance into a closed inclusion. -/
theorem reduction (ρ : Assignment) (M : Machine) (c : Config) (halt : Nat) :
    fragment false true 0 (lists M c halt) ∧ fragment true false 0 (graphs M c halt) ∧
    ((lists M c halt).den ρ ⊑ empty ↔ ¬ Accepts M c halt) ∧
    ((graphs M c halt).den ρ ⊑ empty ↔ ¬ Accepts M c halt) := by
  rw [← possible_iff]
  exact ⟨history_fragment ..,graph_fragment ..,exclusion ..,Cuts.exclusion ..⟩

end ProofSTT.Algebra.Rewriting.Tape
