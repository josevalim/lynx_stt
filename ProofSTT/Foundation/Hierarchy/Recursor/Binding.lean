import ProofSTT.Foundation.Hierarchy.Recursor.Syntax

/-! Simultaneous substitution through the derived recursor. -/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano
variable (j : Nat) (σ : Nat → Term) (s z g x y : Term)

theorem bind_liftTwo :
    (liftTwo s).bind (liftSub (liftSub (liftSub σ))) =
      liftTwo (s.bind (liftSub (liftSub σ))) := by
  rw [liftTwo,liftTwo,bind_rename,rename_bind]
  congr 1
  funext n
  rcases n with _|_|n
  · rfl
  · rfl
  · change (σ n).up.up.up = (σ n).up.up.rename (T.liftRen (T.liftRen Nat.succ))
    simp only [up,rename_comp]
    rfl

theorem drop_liftTwo :
    (liftTwo s).bind (liftSub (liftSub (push g Term.var))) = s := by
  rw [liftTwo,bind_rename]
  have e : liftSub (liftSub (push g Term.var)) ∘ T.liftRen (T.liftRen Nat.succ) = Term.var := by
    funext n; rcases n with _|_|n <;> rfl
  rw [e,bind_id]

theorem bind_next :
    (nextRows j g x s).bind σ = nextRows j (g.bind σ) (x.bind σ) (s.bind (liftSub σ)) := by
  simp only [nextRows,Term.bind,bind_out,bind_emit,successor,bind_up]; rfl

theorem inst_next :
    (nextRows j g.up (.var 0) s).inst x = nextRows j g x (specializeAt s x) := by
  rw [inst,bind_next]
  change nextRows j (g.up.inst x) x _ = _
  rw [inst_up]; rfl

theorem inst_branch :
    (emit j (successor x.up) (specializeAt s x)).inst y =
    emit j (successor x) (applyStep s x y) := by
  rw [inst,bind_emit]
  change emit j (successor (x.up.inst y)) _ = _
  rw [inst_up]; rfl

theorem bind_stage :
    (stage j g z s).bind σ =
      stage j (g.bind σ) (z.bind σ) (s.bind (liftSub (liftSub σ))) := by
  have n := bind_closed (numbersValid []) σ
  simp only [stage,advance,Term.bind,bind_emit,bind_next,n,bind_up]; rfl

theorem inst_layer : (layer j z s).inst g = stage j g z s := by
  rw [layer,inst,bind_stage,drop_liftTwo]
  change stage j g (z.up.inst g) s = _
  rw [inst_up]

theorem bind_layer : (layer j z s).bind (liftSub σ) =
    layer j (z.bind σ) (s.bind (liftSub (liftSub σ))) := by
  simp only [layer,bind_stage,bind_up,bind_liftTwo]; rfl

theorem bind_graph : (graph j z s).bind σ =
    graph j (z.bind σ) (s.bind (liftSub (liftSub σ))) := by
  simp only [graph,mu,Term.bind,bind_select,bind_inc,bind_layer]; rfl

theorem bind_compute : (compute j z s x).bind σ =
    compute j (z.bind σ) (s.bind (liftSub (liftSub σ))) (x.bind σ) := by
  simp only [compute,bind_out,bind_graph]

theorem bind_function : (function j z s).bind σ =
    function j (z.bind σ) (s.bind (liftSub (liftSub σ))) := by
  simp only [function,Mixed.bind_lam,bind_closed (numbersValid []),bind_compute,bind_up,
    bind_liftTwo]; rfl

theorem lifted : s.bind (liftSub (liftSub (Term.var ∘ Nat.succ))) = liftTwo s := by
  have e : liftSub (liftSub (Term.var ∘ Nat.succ)) =
      Term.var ∘ T.liftRen (T.liftRen Nat.succ) := by
    funext n; rcases n with _|_|n <;> rfl
  rw [e,← bind_rename,bind_id]; rfl

theorem up_graph : (graph j z s).up = graph j z.up (liftTwo s) := by
  have h := bind_graph j (Term.var ∘ Nat.succ) s z
  rw [lifted] at h
  simpa only [Term.up,← bind_rename,bind_id] using h

theorem up_compute : (compute j z s x).up = compute j z.up (liftTwo s) x.up := by
  rw [compute,up_out,up_graph]; rfl

theorem inst_compute :
    (compute j z.up (liftTwo s) (.var 0)).inst x = compute j z s x := by
  rw [inst,bind_compute,drop_liftTwo]
  change compute j (z.up.inst x) s x = _
  rw [inst_up]

theorem apply_eq : applyStep s x y = s.bind (push y (push x Term.var)) := by
  rw [applyStep,specializeAt,inst,bind_comp]
  congr 1
  funext n
  rcases n with _|_|n
  · rfl
  · exact inst_up x y
  · rfl

theorem up_apply :
    (applyStep s x y).up = applyStep (liftTwo s) x.up y.up := by
  simp only [apply_eq,liftTwo,up,rename_bind,bind_rename]
  congr 1
  funext n
  rcases n with _|_|n <;> rfl

end ProofSTT.Foundation.Hierarchy.Recursor
