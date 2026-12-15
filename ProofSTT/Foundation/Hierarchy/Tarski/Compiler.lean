import ProofSTT.Foundation.Hierarchy.Tarski.Judgment

/-!
A compiler for dependent derivations. The resulting stream uses
the existing ranked instructions exclusively. A theorem transports
in either direction between a derivation of P and a derivation that
the distinguished point [] inhabits P.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Derivation
variable {Γ : Scope} {Δ : Context} {p : Term}

def asTerm (u : Proof Γ Δ p) : Proof Γ Δ (typed 0 truth p) :=
  typing (literal u.ctx .nil) u

def proposition (u : Proof Γ Δ (typed 0 truth p)) : Proof Γ Δ p := u.projectR.read

end Derivation

namespace Tarski.Has
variable {Γ : Telescope} {i : Nat} {t a b p : E}

def compile {Γ : Telescope} {i : Nat} {t a : E} (d : Has Γ i t a) : Evidence Γ i t a :=
  match d with
  | .var w h => by exact h.evidence w
  | .lit w v => by exact Derivation.typing (Derivation.literal w v) (Derivation.refl w rfl)
  | .code w s => by exact Derivation.quote w s
  | .lam u' => by
    let u := compile u'
    exact Derivation.lambda u
  | .app h f' x' => by
    let f := compile f'
    let x := compile x'
    unfold Evidence
    rw [E.compile_inst]
    exact Derivation.application h f x
  | .pair h x' y' => by
    let x := compile x'
    let y := compile y'
    unfold Evidence at y
    rw [E.compile_inst] at y
    exact Derivation.pairIn h x y
  | .fst s h p' => by
    let p := compile p'
    exact (Derivation.pairOut s h p).projectL
  | .snd s h p' => by
    let p := compile p'
    unfold Evidence
    rw [E.compile_inst]
    exact (Derivation.pairOut s h p).projectR
  | .subst u' x' => by
    let u := compile u'
    let x := compile x'
    unfold Evidence
    rw [E.compile_inst,E.compile_inst]
    exact Derivation.substTerm u x
  | .widen u' s' => by
    let u := compile u'
    let s := compile s'
    exact Derivation.widen u (Derivation.proposition s).read
  | .conv u' e' => by
    let u := compile u'
    let e := compile e'
    exact Derivation.changeType u (Derivation.proposition e)
  | .rewrite u' e' => by
    let u := compile u'
    let e := compile e'
    exact Derivation.changeValue u (Derivation.proposition e)
  | .transport h u' e' => by
    let u := compile u'
    let e := compile e'
    unfold Evidence at u ⊢
    rw [E.compile_inst] at u ⊢
    exact Derivation.changeIndex h u (Derivation.proposition e)
  | @Has.raise _ i _ _ n u' => by
    let u := compile u'
    exact Derivation.raiseIn (.iterate i n) u
  | @Has.lower _ i n _ _ u' => by
    let u := compile u'
    exact Derivation.lowerIn (.iterate i n) u
  | .name proof =>
    Derivation.typing proof (Derivation.refl proof.ctx (valid_of_single proof.dst))
  | .subset proof => by exact proof.reflect.asTerm
  | .refl w s => by
    let k := Derivation.refl w s
    exact (Derivation.reflectEq k k).asTerm
  | .symm u' => by
    let u := compile u'
    exact (Derivation.proposition u).symm.asTerm
  | .trans l' r' => by
    let l := compile l'
    let r := compile r'
    exact ((Derivation.proposition l).chain (Derivation.proposition r)).asTerm
  | .cong h d' => by
    let d := compile d'
    unfold Evidence
    rw [E.compile,E.compile_inst,E.compile_inst]
    exact (Derivation.congruence h (Derivation.proposition d)).asTerm
  | .beta d' u' => by
    let d := compile d'
    let u := compile u'
    unfold Evidence
    rw [E.compile,E.compile_inst]
    exact (Derivation.beta (Derivation.point d) u).asTerm
  | .eta s u' => by
    let u := compile u'
    unfold Evidence
    simp only [E.compile,E.compile_up]
    exact (Derivation.eta s u).asTerm
  | .betaFst l' r' => by
    let l := compile l'
    let r := compile r'
    exact (Derivation.pairBeta l.projectL r.projectL).projectL.asTerm
  | .betaSnd l' r' => by
    let l := compile l'
    let r := compile r'
    exact (Derivation.pairBeta l.projectL r.projectL).projectR.asTerm
  | .etaPair p' => by
    let p := compile p'
    exact (Derivation.pairEta p).asTerm
  | .decode w s => by exact (Derivation.decodeQuote w s).asTerm
  | .rebox u' => by
    let u := compile u'
    exact (Derivation.rebox u).asTerm
  | .codeExt l' r' e' => by
    let l := compile l'
    let r := compile r'
    let e := compile e'
    exact (Derivation.codeExt l r (Derivation.proposition e)).asTerm
  | @Has.downUp _ i _ _ n u' => by
    let u := compile u'
    exact (Derivation.downUp (.iterate i n) u).asTerm
  | @Has.upDown _ i n _ _ u' => by
    let u := compile u'
    exact (Derivation.upDown (.iterate i n) u).asTerm
  | @Has.backSend _ i _ n w s => by exact (Derivation.backSend (.iterate i n) w s).asTerm

def statement (d : Proves Γ p) : Proof Γ.scope Γ.facts p.compile :=
  Derivation.proposition d.compile

def inclusion (d : Proves Γ (.incl i a b)) : Derivation Γ.scope Γ.facts i a.compile b.compile :=
  d.statement.read

def close (d : Has Γ i t a) : Proof [] [] (Γ.close (typed i t.compile a.compile)) :=
  Γ.discharge d.compile

def certificate (d : Has Γ i t a) := d.close.certificate

theorem accepted (d : Has Γ i t a) : d.certificate.check := d.close.accepted

theorem sound_open (d : Has Γ i t a) {ρ : Assignment} (h : Satisfies ρ Γ.facts) :
    ∃ z, eval ρ i t.compile = Ty.one z ∧ eval ρ i a.compile z :=
  (holds_typed ..).mp (Goal.fact d.compile.sound h)

theorem sound (d : Has .nil i t a) (ρ : Assignment) :
    ∃ z, eval ρ i t.compile = Ty.one z ∧ eval ρ i a.compile z :=
  d.sound_open (by simp [Telescope.facts,Satisfies])

theorem valid (d : Has Γ i t a) : Γ.Ok ∧ Γ.Form i t ∧ Γ.Form i a :=
  ⟨d.compile.ctx, d.compile.point, d.compile.carrier⟩

/-- Use a certified inclusion as a proposition, including when P
is a derived construction which has no special rule above. -/
def ofStatement (d : Proof Γ.scope Γ.facts p.compile) : Proves Γ p :=
  .widen (.lit d.ctx .nil) (.subset d)

def ofEvidence (d : Evidence Γ i t a) : Has Γ i t a :=
  .widen (.name d.projectL) (.subset d.projectR.read)

theorem evidence_iff :
    Nonempty (Has Γ i t a) ↔ Nonempty (Evidence Γ i t a) :=
  ⟨fun ⟨d⟩ => ⟨d.compile⟩,fun ⟨d⟩ => ⟨ofEvidence d⟩⟩

theorem statement_iff :
    Nonempty (Proves Γ p) ↔ Nonempty (Proof Γ.scope Γ.facts p.compile) :=
  ⟨fun ⟨d⟩ => ⟨d.statement⟩,fun ⟨d⟩ => ⟨ofStatement d⟩⟩

theorem inclusion_iff :
    Nonempty (Proves Γ (.incl i a b)) ↔ Nonempty (Derivation Γ.scope Γ.facts i a.compile b.compile) :=
  ⟨fun ⟨d⟩ => ⟨d.inclusion⟩,fun ⟨d⟩ => ⟨.subset d⟩⟩

theorem conservative {x y : Term} :
    Nonempty (Proves .nil (.incl i (.core x) (.core y))) ↔
      ∃ (code : List Rule), (Certificate.mk i x y code).check := by
  rw [inclusion_iff,E.compile_core,E.compile_core]
  exact ⟨fun ⟨d⟩ => ⟨d.code,d.checked⟩,fun ⟨rs,h⟩ => ⟨⟨rs,h⟩⟩⟩

end Tarski.Has
end ProofSTT.Foundation.Hierarchy
