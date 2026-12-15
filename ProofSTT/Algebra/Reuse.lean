import ProofSTT.Algebra.PatternLaws

/-!
A previously checked closed result can be replayed as a lemma in an
arbitrary local context. Its proof remains part of the resulting stream.
-/
namespace ProofSTT.Algebra
open T

theorem replay_append {rs : List Rule} {gs : List Goal} (h : replay rs gs)
    (tail : List Rule) (rest : List Goal) :
    replay (rs ++ tail) (gs ++ rest) = replay tail rest := by
  induction rs generalizing gs with
  | nil => simp [replay] at h; simp [h]
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [replay] at h
      split at h <;> try contradiction
      rename_i ps p
      simp only [List.cons_append,replay,p]
      rw [← List.append_assoc]
      exact ih h

namespace D
variable {Γ : Context} {a b : T}

def fromChecked (c : Certificate) (ok : c.check) : D [] c.lhs c.rhs :=
  ⟨c.proof, fun rs gs =>
    replay_append (gs := [⟨[],c.lhs,c.rhs⟩]) (Bool.and_eq_true_iff.mp ok).2 rs gs⟩

def reuse (d : D [] a b) (ha : a.scopedAt 0) (hb : b.scopedAt 0) : D Γ a b :=
  one (.schema a b []) d (by simp [Rule.step,closed_bind ha,closed_bind hb])

def lemmaOf {c : Certificate} (h : c.check) : D Γ c.lhs c.rhs :=
  let v := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  reuse (fromChecked c h) v.1 v.2

def assumption (h : (a,b) ∈ Γ) : D Γ a b :=
  hyp (Γ.idxOf (a,b)) (by
    have e := List.idxOf_lt_length_iff.mpr h
    rw [List.getElem?_eq_getElem e,List.getElem_idxOf e])

def singletonImage (p : Program) (h : p.compile.scopedAt 0) (s : D Γ top a.single) :
    D Γ top (p.compile.fiber a).single := by
  let t := Pattern.run p (.var 0)
  have d : D Γ top (.all (imp (single (.var 0)) t.type.single)) := by
    refine allR (introH (b := single (.var 0)) rfl (exactValue t ?_))
    intro i m
    have e : i = 0 := List.mem_singleton.mp m
    subst i
    exact hyp 0
  have v := d.specialize a
  have k (x : T) : x.single.inst a = (x.inst a).single := by
    simp only [inst,single,inc,T.bind,bind_up]
    rfl
  change D Γ top (imp a.single ((p.compile.fiber (.var 0)).single.inst a)) at v
  rw [k,inst,bind_fiber,closed_bind h] at v
  exact mp v s

end D
end ProofSTT.Algebra
