import ProofSTT.Foundation.Hierarchy.Tarski.Language

/-!
Each declaration in a dependent context asserts singletonhood and
membership. De Bruijn lookup reconstructs both, lifting the annotation
over the declaration itself and all more recent declarations.
-/
namespace ProofSTT.Foundation.Hierarchy.Tarski
open Term

inductive Telescope where
  | nil
  | snoc (prev : Telescope) (rank : Nat) (type : E)
  deriving Repr, DecidableEq

namespace Telescope

def scope : Telescope → Scope
  | .nil => []
  | .snoc Γ i _ => i :: Γ.scope

def facts : Telescope → Context
  | .nil => []
  | .snoc Γ i a => extend Γ.facts i a.compile

abbrev Ok (Γ : Telescope) := Scoped Γ.scope Γ.facts

abbrev Form (Γ : Telescope) (i : Nat) (a : E) := a.compile.valid Γ.scope i = true

theorem ok : Ok nil := Scoped.nil []

theorem Ok.snoc {Γ i a} (w : Ok Γ) (s : Form Γ i a) : Ok (.snoc Γ i a) :=
  Scoped.extend w s

theorem ok_iff {Γ i a} : Ok (.snoc Γ i a) ↔ Ok Γ ∧ Form Γ i a :=
  ⟨fun w => ⟨Scoped.parent w,Scoped.domain w⟩, fun ⟨w,s⟩ => w.snoc s⟩

def close : Telescope → Term → Term
  | .nil, p => p
  | .snoc Γ i a, p => Γ.close (every i a.compile p)

def discharge : (Γ : Telescope) → {p : Term} → Proof Γ.scope Γ.facts p →
    Proof [] [] (Γ.close p)
  | .nil, _, d => d
  | .snoc Γ _ _, _, d => Γ.discharge (Derivation.universal d)

end Telescope

abbrev Evidence (Γ : Telescope) (i : Nat) (t a : E) :=
  Proof Γ.scope Γ.facts (typed i t.compile a.compile)

inductive Lookup : Telescope → Nat → Nat → E → Prop where
  | here {Γ i a} : Lookup (.snoc Γ i a) 0 i a.up
  | there {Γ n i a j b} (h : Lookup Γ n i a) : Lookup (.snoc Γ j b) (n+1) i a.up

namespace Lookup
variable {Γ : Telescope} {n i : Nat} {a : E}

theorem claims (h : Lookup Γ n i a) :
    Γ.facts[n*2]? = some ⟨0,truth,single i (.var n)⟩ ∧
    Γ.facts[n*2+1]? = some ⟨i,.var n,a.compile⟩ := by
  induction h with
  | here => rw [E.compile_up]; exact ⟨rfl,rfl⟩
  | @there Γ n i a j b _ ih =>
    rw [E.compile_up,Nat.succ_mul]
    change (liftCtx Γ.facts)[n*2]? = _ ∧ (liftCtx Γ.facts)[n*2+1]? = _
    simp only [liftCtx,List.getElem?_map,ih.1,ih.2,Option.map_some,Claim.up,up_single]
    exact ⟨rfl,rfl⟩

def evidence (h : Lookup Γ n i a) (w : Γ.Ok) : Evidence Γ i (.var n) a :=
  Derivation.typing (Derivation.hyp w (n*2) h.claims.1) (Derivation.hyp w (n*2+1) h.claims.2)

end Lookup
end ProofSTT.Foundation.Hierarchy.Tarski
