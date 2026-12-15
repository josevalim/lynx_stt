import ProofSTT.Binding

namespace ProofSTT.Portable
open Ty

inductive Sub where
  | refl | top | bot
  | trans (mid : Code) (l r : Sub)
  | left (p : Sub) | right (p : Sub) | both (l r : Sub)
  | inl (p : Sub) | inr (p : Sub) | casesOf (l r : Sub)
  | contra | excluded
  | neg (p : Sub)
  | cell (l r : Sub)
  | fiber (relation indices : Sub)
  | arr (dom cod : Sub)
  | pi (dom cod : Sub)
  | allR (p : Sub)
  | allL (arg : Code) (p : Sub)
  | exR (arg : Code) (p : Sub)
  | exL (p : Sub)
  | toPi (p : Sub)
  | fromSelf (dom cod : Sub)
  | disjointArrows (arg : Code) (dom₁ dom₂ apart : Sub)
  | nilAtom
  | fold (p : Sub)
  | induct (step : Sub)
  deriving Repr

namespace Sub
/-- Check the stated conclusion, never a conclusion supplied by a subproof. -/
def check : Sub → Code → Code → Bool
  | .refl, a, b => decide (a = b)
  | .top, _, .top | .bot, .bot, _ => true
  | .trans c p q, a, b => check p a c && check q c b
  | .left p, .meet a _, b | .right p, .meet _ a, b => check p a b
  | .both p q, a, .meet b c => check p a b && check q a c
  | .inl p, a, .join b _ | .inr p, a, .join _ b => check p a b
  | .casesOf p q, .join a b, c => check p a c && check q b c
  | .contra, .meet a (.neg b), _ | .excluded, _, .join a (.neg b) => decide (a = b)
  | .neg p, .neg a, .neg b => check p b a
  | .cell p q, .cell a b, .cell c d => check p a c && check q b d
  | .fiber p q, .fiber a b, .fiber c d => check p a c && check q b d
  | .arr p q, .arr a b, .arr c d | .pi p q, .pi a b, .pi c d => check p c a && check q b d
  | .allR p, a, .all b => check p a.up b
  | .allL c p, .all a, b => check p (a.inst c) b
  | .exR c p, a, .ex b => check p a (b.inst c)
  | .exL p, .ex a, b => check p a b.up
  | .toPi p, a, .pi d b => check p a.up (.arr (.meet (.param 0) d.up) b)
  | .fromSelf p q, .pi a (.param 0), .arr c d => check p c a && check q c d
  | .disjointArrows x p q r, .arr a b, .neg (.arr c d) =>
    x.singleton && check p x a && check q x c && check r b (.neg d)
  | .nilAtom, .nil, .neg (.atom _) => true
  | .fold p, a, .list b => check p a (.join .nil (.cell b (.list b)))
  | .induct p, .list a, b => check p (.join .nil (.cell a (.meet (.list a) b))) b
  | _, _, _ => false

theorem sound {M : Model} {d : Sub} {a b : Code} (ok : d.check a b = true) :
    a.den M ⊑ b.den M := by
  induction d generalizing a b M with
  | refl => simp [check] at ok; subst b; exact Ty.refl _
  | top => cases b <;> simp [check] at ok; exact fun _ _ => trivial
  | bot => cases a <;> simp [check] at ok; exact fun _ h => False.elim h
  | trans c _ _ i j =>
    simp [check] at ok
    exact Ty.trans (i ok.1) (j ok.2)
  | left _ i =>
    cases a <;> simp [check] at ok
    exact fun x h => i ok x h.1
  | right _ i =>
    cases a <;> simp [check] at ok
    exact fun x h => i ok x h.2
  | both _ _ i j =>
    cases b <;> simp [check] at ok
    exact fun x h => ⟨i ok.1 x h,j ok.2 x h⟩
  | inl _ i =>
    cases b <;> simp [check] at ok
    exact fun x h => .inl (i ok x h)
  | inr _ i =>
    cases b <;> simp [check] at ok
    exact fun x h => .inr (i ok x h)
  | casesOf _ _ i j =>
    cases a <;> simp [check] at ok
    exact fun x h => Or.elim h (i ok.1 x) (j ok.2 x)
  | contra =>
    cases a <;> try contradiction
    rename_i c d
    cases d <;> simp [check] at ok
    subst c
    exact fun _ h => False.elim (h.2 h.1)
  | excluded =>
    cases b <;> try contradiction
    rename_i c d
    cases d <;> simp [check] at ok
    subst c
    exact fun _ _ => Classical.em _
  | neg _ i =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    exact fun x h k => h (i ok x k)
  | cell _ _ i j =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    intro x h
    cases x <;> try contradiction
    exact ⟨i ok.1 _ h.1,j ok.2 _ h.2⟩
  | fiber _ _ i j =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    rintro y ⟨x,m,r⟩
    exact ⟨x,j ok.2 x m,i ok.1 _ r⟩
  | arr _ _ i j =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    exact dep_sub (i ok.1) (fun _ _ => j ok.2)
  | pi _ _ i j =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    exact dep_sub (i ok.1) (fun x _ => j (M := extend (one x) M) ok.2)
  | allR _ i =>
    cases b <;> try contradiction
    intro x h A
    apply i (M := extend A M) ok x
    rwa [Code.den_up]
  | allL c _ i =>
    cases a <;> try contradiction
    intro x h
    apply i ok x
    rw [Code.den_inst]
    exact h _
  | exR c _ i =>
    cases b <;> try contradiction
    intro x h
    have r := i (M := M) ok x h
    rw [Code.den_inst] at r
    exact ⟨_,r⟩
  | exL _ i =>
    cases a <;> try contradiction
    rintro x ⟨A,h⟩
    have r := i (M := extend A M) ok x h
    rwa [Code.den_up] at r
  | toPi _ i =>
    cases b <;> try contradiction
    rename_i dom cod
    intro f h
    have k (x : Val) := i (M := extend (one x) M) ok f
    simp only [Code.den, Code.den_up, extend] at k
    exact ⟨(k .nil h).1,fun x a => (k x h).2 x ⟨rfl,a⟩⟩
  | fromSelf _ _ i j =>
    cases a <;> try contradiction
    rename_i dom body
    cases body <;> try contradiction
    rename_i n
    cases n <;> try contradiction
    cases b <;> simp [check] at ok
    intro f h
    refine ⟨h.1,fun x a => ?_⟩
    obtain ⟨v,r,e⟩ := h.2 x (i ok.1 _ a)
    exact ⟨v,r,(show v = x from e).symm ▸ j ok.2 x a⟩
  | disjointArrows arg _ _ _ i j k =>
    cases a <;> try contradiction
    cases b <;> try contradiction
    rename_i b
    cases b <;> simp [check] at ok
    obtain ⟨⟨⟨sg,p⟩,q⟩,r⟩ := ok
    obtain ⟨x,e⟩ := Code.singleton_sound M sg
    have m : arg.den M x := by rw [e]; rfl
    intro f h g
    obtain ⟨y,run,t⟩ := h.2 x (i p _ m)
    exact k r y t ((g.2 x (j q _ m)).result run)
  | nilAtom =>
    cases a <;> try contradiction
    cases b <;> try contradiction
    rename_i b
    cases b <;> try contradiction
    intro x e r
    change x = .nil at e
    subst e
    cases r
  | fold _ i =>
    cases b <;> simp [check] at ok
    exact Ty.trans (i ok) (listOp _).fold
  | induct _ i =>
    cases a <;> simp [check] at ok
    exact (listOp _).induction (P := b.den M) (i ok)

def toProof (M : Model) {d : Sub} {a b : Code} (ok : d.check a b = true) :
    Proof [] (.incl (a.den M) (b.den M)) :=
  .gen fun _ => .sub (sound (M := M) ok) .here
end Sub
end ProofSTT.Portable
