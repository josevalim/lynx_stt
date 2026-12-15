import ProofSTT.Foundation.Omega.Pure.Small

/-!
Even the literal [] can be removed when only the trace on unary
numerals matters. It is the leftmost leaf of every such numeral, so
the input itself identifies which singleton the formula needs.
-/
namespace ProofSTT.Foundation.Omega.Pure.Small
open Term Ty

def translate (letter : Nat) : Term → Small
  | .bot => zero
  | .lit _ => .var letter
  | .var n => .var n
  | .meet a b => .meet (translate letter a) (translate letter b)
  | .join a b => join (translate letter a) (translate letter b)
  | .neg t => .neg (translate letter t)
  | .prod a b => .prod (translate letter a) (translate letter b)
  | .iUnion a b => indexed (translate letter a) (translate (letter+1) b)
  | .all b => .all (translate (letter+1) b)
  | _ => zero

theorem translate_valid {n i t} (s : valid n t) (k : i < n) :
    (translate i t).expand.valid n := by
  induction t generalizing n i <;> simp only [valid,Bool.and_eq_true] at s
  case iUnion l r =>
    exact valid_indexed (l s.1 k) (r s.2 (Nat.succ_lt_succ k))
  case all ih => exact ih s (Nat.succ_lt_succ k)
  case lit => exact decide_eq_true k
  case neg ih => exact ih s k
  all_goals first | rfl | exact s | (rename_i l r; exact Bool.and_eq_true_iff.mpr ⟨l s.1 k,r s.2 k⟩)

theorem translate_eval {ρ : Env} {t i} (p : data t) (h : ρ i = one (runtime .nil)) :
    eval ρ (translate i t).expand = eval ρ t := by
  induction t generalizing ρ i <;> try simp only [data,Bool.and_eq_true] at p
  case bot => exact eval_zero ρ
  case var => rfl
  case lit v => cases v <;> first | contradiction | exact h
  case join l r => rw [translate,eval_choice,l p.1 h,r p.2 h]; rfl
  case meet l r | prod l r => rw [translate,expand,eval,l p.1 h,r p.2 h]; rfl
  case neg ih => rw [translate,expand,eval_neg,ih p h]; rfl
  case all ih =>
    funext z; apply propext
    exact forall_congr' fun A => (congrFun
      (ih (ρ := push A ρ) (i := i+1) p h) z).to_iff
  case iUnion l r =>
    rw [translate,eval_indexed]
    funext z; apply propext
    simp only [eval_union,l p.1 h,fun x => r (ρ := push (one x) ρ) (i := i+1) p.2 h]
  all_goals contradiction

def head := join (.var 0) (.prod (.var 0) full)
def choose (t : Term) := indexed leaves (.meet head (translate 0 t.up))

theorem choose_valid {t n} (s : valid n t) : (choose t).expand.valid n := by
  apply valid_indexed
  · simp [leaves,full,zero,expand,valid]
  · exact Bool.and_eq_true_iff.mpr ⟨by simp [head,Small.join,expand,full,zero,valid],
      translate_valid (valid_up s) (Nat.zero_lt_succ _)⟩

theorem identifies (ρ n x) (h : Reduction.Atom x) :
    eval (push (one x) ρ) head.expand (num n) ↔ x = runtime .nil := by
  rw [head,eval_choice,expand,expand,eval_prod,eval_full,expand,eval_var,push,Ty.join]
  cases n
  · change (runtime .nil = x ∨ False) ↔ _
    exact ⟨fun k => k.resolve_right id |>.symm,fun k => .inl k.symm⟩
  · constructor
    · rintro (rfl|⟨k,_⟩)
      · contradiction
      · exact Eq.symm k
    · exact fun k => .inr ⟨k.symm,trivial⟩

theorem choose_iff {t} (p : data t) (ρ n) :
    eval ρ (choose t).expand (num n) ↔ eval ρ t (num n) := by
  have k : data t.up := by rwa [data_up]
  have e := translate_eval (ρ := push (one (runtime .nil)) ρ) (i := 0) k rfl
  rw [eval_up] at e
  rw [choose,eval_indexed,eval_union,eval_leaves]
  constructor
  · rintro ⟨x,h,q,m⟩
    obtain rfl := (identifies ρ n x h).mp q
    exact (congrFun e _).mp m
  · exact fun h => ⟨runtime .nil,trivial,(identifies ρ n (runtime .nil) trivial).mpr rfl,(congrFun e _).mpr h⟩

theorem numerical (P : Ty Nat) :
    Defines P ↔ ∃ t : Small, t.expand.valid 0 ∧ ∀ n, eval emptyEnv t.expand (num n) ↔ P n := by
  rw [Pure.numerical]
  constructor
  · rintro ⟨t,s,p,h⟩
    refine ⟨choose t,choose_valid s,fun n => (choose_iff p _ _).trans ?_⟩
    rw [num,Hierarchy.Higher.same_numeral]
    exact h n
  · rintro ⟨t,s,h⟩
    apply (Pure.numerical P).mp
    refine ⟨t.expand,s,fun n => ?_⟩
    rw [← Hierarchy.Higher.same_numeral]
    exact h n

theorem strict :
    ∃ t : Small, t.expand.valid 0 ∧ ∀ p : Hierarchy.Higher.Reverse.Unary,
      ¬∀ n, Hierarchy.Higher.Reverse.test p n ↔ eval emptyEnv t.expand (num n) := by
  obtain ⟨t,s,k⟩ := (numerical Omega.witness).mp beyond_ranks.1
  exact ⟨t,s,fun p c => beyond_finite_types p (fun n => (c n).trans (k n))⟩

end ProofSTT.Foundation.Omega.Pure.Small
