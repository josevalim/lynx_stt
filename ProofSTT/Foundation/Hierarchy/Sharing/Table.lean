import ProofSTT.Foundation.Hierarchy.Sharing.Decode
import ProofSTT.Algebra.Sharing

/-!
Verified construction of shared terms. Hashing is an optimization.
A cache hit is used only after checking the value already stored.
Each result remains a valid encoding in every extension of the table.
-/
namespace ProofSTT.Foundation.Hierarchy.Packed
deriving instance Hashable for Val, Term

structure Table where
  nodes : Array Term := #[]
  full : Array Term := #[]
  ids : Std.HashMap Term Nat := {}
  ok : readNodes nodes = some full

def Extends (a b : Array Term) : Prop := ∀ (i : Nat) x, a[i]? = some x → b[i]? = some x

theorem Extends.refl (a) : Extends a a := fun _ _ h => h

theorem Extends.trans {a b c} (l : Extends a b) (r : Extends b c) :
    Extends a c := fun i x h => r i x (l i x h)

theorem Extends.push (a : Array Term) (x : Term) : Extends a (a.push x) := by
  intro i y h
  rw [Array.getElem?_push]
  split
  · subst i; simp at h
  · exact h

structure Result {α : Type} (d : Decode α) (x : α) (s : Table) where
  dst : Table
  code : α
  more : Extends s.full dst.full
  ok : ∀ {u}, Extends dst.full u → d u code = some x

abbrev Write {α} (d : Decode α) (x : α) := (s : Table) → Result d x s

namespace Write
variable {α β γ δ ε : Type} {a : Decode α} {b : Decode β} {c : Decode γ}
  {d : Decode δ} {e : Decode ε} {x : α} {y : β} {z : γ} {w : δ}

def atom (x : α) (h : ∀ t, a t x = some x := by intro; rfl) : Write a x := fun s =>
  ⟨s,x,.refl _,fun _ => h _⟩

def one (f : α → ε) (xw : Write a x)
    (eq : ∀ t x, e t (f x) =
      (do return f (← a t x)) := by intros; rfl) :
    Write e (f x) := fun s =>
  let x' := xw s
  ⟨x'.dst,f x'.code,x'.more.trans (.refl _),by
    intro t h
    rw [eq,x'.ok (h)]
    rfl⟩

def two (f : α → β → ε) (xw : Write a x) (yw : Write b y)
    (eq : ∀ t x y, e t (f x y) =
      (do return f (← a t x) (← b t y)) := by intros; rfl) :
    Write e (f x y) := fun s =>
  let x' := xw s
  let y' := yw x'.dst
  ⟨y'.dst,f x'.code y'.code,x'.more.trans (y'.more.trans (.refl _)),by
    intro t h
    rw [eq,x'.ok (y'.more.trans (h)),
      y'.ok (h)]
    rfl⟩

def three (f : α → β → γ → ε) (xw : Write a x) (yw : Write b y) (zw : Write c z)
    (eq : ∀ t x y z, e t (f x y z) =
      (do return f (← a t x) (← b t y) (← c t z)) := by intros; rfl) :
    Write e (f x y z) := fun s =>
  let x' := xw s
  let y' := yw x'.dst
  let z' := zw y'.dst
  ⟨z'.dst,f x'.code y'.code z'.code,x'.more.trans (y'.more.trans (z'.more.trans (.refl _))),by
    intro t h
    rw [eq,x'.ok (y'.more.trans (z'.more.trans (h))),
      y'.ok (z'.more.trans (h)),
      z'.ok (h)]
    rfl⟩

def four (f : α → β → γ → δ → ε) (xw : Write a x) (yw : Write b y) (zw : Write c z) (ww : Write d w)
    (eq : ∀ t x y z w, e t (f x y z w) =
      (do return f (← a t x) (← b t y) (← c t z) (← d t w)) := by intros; rfl) :
    Write e (f x y z w) := fun s =>
  let x' := xw s
  let y' := yw x'.dst
  let z' := zw y'.dst
  let w' := ww z'.dst
  ⟨w'.dst,f x'.code y'.code z'.code w'.code,x'.more.trans (y'.more.trans (z'.more.trans (w'.more.trans (.refl _)))),by
    intro t h
    rw [eq,x'.ok (y'.more.trans (z'.more.trans (w'.more.trans (h)))),
      y'.ok (z'.more.trans (w'.more.trans (h))),
      z'.ok (w'.more.trans (h)),
      w'.ok (h)]
    rfl⟩

def list (item : ∀ x, Write a x) : (xs : List α) → Write (readList a) xs
  | [] => atom [] (by simp [readList])
  | x::xs => two List.cons (item x) (list item xs) (by intros; simp only [readList,List.mapM_cons])

def fresh {x : Term} (p : Write node x) : Write ref x := fun s =>
  let r := p s
  let d := r.dst
  let t : Table := {
    nodes := d.nodes.push r.code
    full := d.full.push x
    ids := d.ids.insert x d.full.size
    ok := by
      unfold readNodes
      rw [Array.foldlM_push]
      have h := d.ok
      unfold readNodes at h
      rw [h]
      change (do return d.full.push (← node d.full r.code)) = _
      rw [r.ok (.refl _)]
      rfl
  }
  ⟨t,.var d.full.size,r.more.trans (.push _ _),fun h => h _ _ (by simp [t])⟩

def cache {t : Term} (p : Write node t) : Write ref t := fun s =>
  match s.ids[t]? with
  | none => fresh p s
  | some i =>
    if h : s.full[i]? = some t then
      ⟨s,.var i,.refl _,fun e => e _ _ h⟩
    else fresh p s

def term : (t : Term) → Write ref t
  | .bot => cache (atom Term.bot)
  | .lit v => cache (atom (Term.lit v))
  | .var n => cache (atom (Term.var n))
  | .join x y => cache (two Term.join (term x) (term y))
  | .meet x y => cache (two Term.meet (term x) (term y))
  | .neg x => cache (one Term.neg (term x))
  | .prod x y => cache (two Term.prod (term x) (term y))
  | .arr x y => cache (two Term.arr (term x) (term y))
  | .iUnion j x y => cache (two (Term.iUnion j) (term x) (term y))
  | .all j x => cache (one (Term.all j) (term x))
  | .box x => cache (one Term.box (term x))

end Write
end ProofSTT.Foundation.Hierarchy.Packed
