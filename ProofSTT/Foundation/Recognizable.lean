import ProofSTT.Foundation.Observation

/-!
For inputs recognizable by an executable test, the usual simple
arrow criterion is recovered, with the necessary empty-domain
qualification. Recognizability itself is expressible by a Π-type.
-/
namespace ProofSTT.Foundation
open Ty

def Recognizable (A : VTy) : Prop :=
  ∃ p : Val, ∀ x : Val, ∃ y, (Cmd.call p x).Runs y ∧ (y = .nil ↔ A x)

def T.recognizer (a : T) : T :=
  let p := inc (.var 0) a.up
  pi top (join (whenTrue p .nil) (whenTrue (notP p) (.neg .nil)))

theorem T.recognizer_iff (ρ : Model) (a : T) (p : Val) :
    a.recognizer.den ρ p ↔ ∀ x, ∃ y, (Cmd.call p x).Runs y ∧ (y = .nil ↔ a.den ρ x) := by
  let t := inc (.var 0) a.up
  have res (x y : Val) :
      (join (whenTrue t .nil) (whenTrue (notP t) (.neg .nil))).den (push (one x) ρ) y ↔
        (y = .nil ↔ a.den ρ x) := by
    simp only [t,den,eval_join,eval_when,eval_inc,eval_var,push,eval_up,one_sub,
      eval_notP,eval_neg,nil,eval_lit,Ty.one,exists_eq_left]
    grind
  rw [recognizer,den_pi]
  constructor
  · intro h x
    obtain ⟨y,k,m⟩ := h.2 x (by exact fun h => h)
    exact ⟨_,k,(res x y).mp m⟩
  · intro h
    obtain ⟨y,k,_⟩ := h .nil
    refine ⟨ordinary.success_callable k,fun x _ => ?_⟩
    obtain ⟨y,k,m⟩ := h x
    exact ⟨_,k,(res x y).mpr m⟩

theorem T.recognized (ρ : Model) (a : T) :
    holds ordinary ρ (squash (recognizer a)) ↔ Recognizable (a.den ρ) := by
  rw [holds_squash]; exact exists_congr fun p => recognizer_iff ρ a p

namespace Observation
open Execution

def probe := Val.closure (.ifNil (.var 0) (.app (.var 1) .nil) .nil) [forever]

theorem probe_nil : Diverges (.call probe .nil) := by
  intro n
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => exact forever_diverges .nil (n+1)

theorem probe_other {x : Val} (q : x ≠ .nil) : (Cmd.call probe x).Runs .nil := by
  refine ⟨3,?_⟩; cases x <;> first | rfl | contradiction

variable {A B C D : VTy}

theorem recognizable_closed (r : Recognizable A) : observed A ⊑ A := by
  obtain ⟨p,h⟩ := r
  have test : ordinary A empty (seq p probe) := by
    refine (bottom ..).mpr ⟨trivial,fun x k => ?_⟩
    obtain ⟨y,u,m⟩ := h x
    exact seq_then u ((m.mpr k).symm ▸ probe_nil)
  intro x k
  obtain ⟨y,u,m⟩ := h x
  apply m.mp
  apply Classical.byContradiction
  intro q
  have forbidden := ((ordinary.diverges ..).mp (k _ test)).2
  obtain ⟨i,e⟩ := seq_after u ((Execution.success ..).mpr (probe_other q))
  rw [forbidden] at e; contradiction

theorem exact_domain (closed : observed A ⊑ A) :
    ordinary A B ⊑ ordinary C D ↔ C ⊑ A ∧ ((∃ x, C x) → B ⊑ D) := by
  refine ⟨fun h => ⟨Ty.trans (necessary h) closed,necessary_result h⟩,?_⟩
  rintro ⟨d,r⟩ f m
  exact ⟨m.1,fun x k => ⟨(m.2 x (d x k)).1,
    fun y v => r ⟨x,k⟩ _ ((m.2 x (d x k)).2 y v)⟩⟩

theorem graph_iff (r : Recognizable A) (u : ∃ x, C x) :
    ordinary A B ⊑ ordinary C D ↔ Graph.arrow A B ⊑ Graph.arrow C D := by
  rw [exact_domain (recognizable_closed r),Graph.arrow_sub]
  exact and_congr_right (fun _ => ⟨fun h => h u,fun h _ => h⟩)

theorem nil_test : Recognizable (one .nil) :=
  ⟨.closure (.var 0) [],fun x => ⟨x,Execution.identity x,Iff.rfl⟩⟩

theorem input_extra : observed (one Regression.ident) Regression.captured :=
  Contextual.input_gap.1

theorem no_identity_test : ¬ Recognizable (one Regression.ident) := by
  intro r
  have e : Regression.captured = Regression.ident := recognizable_closed r _ input_extra
  contradiction

end Observation
end ProofSTT.Foundation
