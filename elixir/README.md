# Proof construction in Elixir

Use an Elixir installation with the built-in `JSON` module. No Hex packages are required. The [current foundation](../CLOSURES.md) has its own frontend and independent checker. From the repository root, try

```sh
elixir elixir/native.exs | elixir elixir/foundation.exs
elixir elixir/native.exs witness | elixir elixir/foundation.exs
elixir elixir/native.exs map | elixir elixir/foundation.exs
elixir elixir/growing.exs | elixir elixir/foundation.exs
elixir elixir/cantor.exs | elixir elixir/foundation.exs --levels
```

The first proof places identity in the recursive type from the regression. The next two construct a witness for value equality and a totality proof for polymorphic map. The fourth proves divergence on every argument without using a cycle. The last proves Cantor's diagonal theorem at a higher level. Use `.lake/build/bin/foundation` as the receiving command to replay any of these in Lean. Keep `--levels` for the last command.

## Type arguments and dependent results

[The dependent language](../UNIVERSES.md) also has a [native builder](lib/proof_stt/foundation/tarski.ex). Use `iex -r elixir/lib/proof_stt/foundation.exs` and try

```elixir
alias ProofSTT.Foundation.Tarski, as: U

poly = U.lam(U.universe(0), fn a -> U.lam(U.el(a), fn x -> x end) end)
nil_type = U.literal(nil)
id_nil = U.app(poly, U.code(nil_type))
arg = U.convert(nil_type, U.symm(U.decode(nil_type)))
result = U.convert(U.app(id_nil, arg), U.decode(nil_type))
{0, _, {:lit, nil}} = U.infer(result)
:accepted = ProofSTT.Foundation.Levels.check(U.export(result))

packaged = U.forall(U.universe(0), fn a ->
  U.forall(U.el(a), fn x -> U.pack(x) end)
end)
:accepted = ProofSTT.Foundation.Levels.check(U.export(packaged))
```

`code` names a set one rank up. `el` decodes that name. The two conversions in the example prove that El(code({[]})) equals {[]}. `infer` gives the rank and the two ranked expressions. `export` also constructs and checks the evidence before emitting shared JSON. Binders receive fresh names. A name from an unrelated context is rejected.

```sh
elixir elixir/tarski.exs | .lake/build/bin/foundation --levels
elixir elixir/tarski.exs family | .lake/build/bin/foundation --levels
elixir elixir/tarski.exs package | elixir elixir/foundation.exs --levels
elixir elixir/tarski.exs unpack | elixir elixir/foundation.exs --levels
```

## Coinduction and program contexts

`elixir elixir/behavior.exs | .lake/build/bin/foundation` checks a [contextual equivalence proof](../BEHAVIOR.md) built entirely in Elixir. `Behavior.compare` takes two captured environments. `Derive.coinduct` expects a body, a candidate relation and the proof that a single step preserves the candidate. `Derive.co_unroll` and `Derive.co_fold` construct the two directions of the equation for positive bodies. `Types.corecursive` checks polarity just like `Types.recursive`. The wire format carries ordinary proof steps, including the three premises for `context`.

## Named binders and native proofs

Run `iex -r elixir/lib/proof_stt/foundation.exs` and try

```elixir
import ProofSTT.Foundation

id = identity()
{:ok, proof} = inclusion(id, all(fn a -> pi(a, fn x -> x end) end))
:accepted = ProofSTT.Foundation.Checker.check(proof)

law = all_types(fn a ->
  all_types(fn b ->
    implies(subtype(a, b), subtype(list(a), list(b)))
  end)
end)
{:ok, _} = prove(law)

diagonal = indexed_union(top(), fn x -> product(x, x) end)
{:ok, _} = inclusion(product(atom(:ok), atom(:ok)), diagonal)
{:ok, _} = prove(returns(id, atom(:ok), atom(:ok)))
```

[The builder](lib/proof_stt/foundation/syntax.ex) turns fresh Elixir names into finite trees with de Bruijn indices. A function passed to a binder is local construction code. It is never in the JSON file. `all` intersects types over all subsets of the value domain. `all_types` forms a universal proposition. `every` and `exists` range over values. `same` compares singleton values and `equal` compares types. `arrow` permits divergence. `total` requires successful return on every argument in the input type. Both require callability.

`inclusion(a,b)` requests a proof of A ⊆ B. `prove(p)` requests a proof of `{[]} ⊆ P`. [Search](lib/proof_stt/foundation/search.ex) accepts `depth:`, `nodes:` and `steps:` options. A prefix can include `:auto` to fill intermediate goals. For example, `inclusion(atom(:ok), union(atom(:ok), bottom()), steps: [{:order, :inl}, :auto])` supplies the first rule. A search failure leaves the question open.

## Quoted programs in the closure calculus

```elixir
map = quote do: (fn f -> fn xs -> Enum.map(xs, f) end end)
expected = all(fn a -> all(fn b -> total(total(a, b), total(list(a), list(b))) end) end)
{:ok, ^expected, json} = infer(map)
{:ok, {[], {_, ^expected, _}}} = ProofSTT.Wire.decode_foundation(json)

invoke = quote do: (fn f -> f.([]) end)
unit = empty_list()
{:ok, _} = verify(invoke, arrow(arrow(unit, top()), top()))
{:ok, _} = verify(invoke, total(total(unit, top()), top()))
{:error, :unsolved} = verify(invoke, total(arrow(unit, top()), top()))
```

The final goal permits the callback to diverge at `[]` and demands termination from the caller. A callback of type `⊤ → ⊥` shows why this guarantee is impossible.

The [native elaborator](lib/proof_stt/foundation/program.ex) shares syntax parsing and type suggestions with the [earlier frontend](lib/proof_stt/infer.ex). It generates new annotations and obligations for the closure machine. The empty list of prior lemmas in the decoded example means the certificate is entirely native. Inference covers a small pure unary fragment including lambdas, unary calls, atoms, cons cells, `[]`, tests against `[]` and a translation of `Enum.map`. `empty_list()` describes `[]`. `atom(nil)` describes the Elixir atom `nil`. Quoted syntax is parsed without running user code. The checked theorem concerns the erased machine program. The translation to that program and correspondence to BEAM execution are unverified.

## Explicit evidence and wire formats

The [low-level type functions](lib/proof_stt/foundation/types.ex) expose the forms consumed by the checker. The [derivation helpers](lib/proof_stt/foundation/derive.ex) build prefix instructions. [closure.exs](closure.exs) gives the full recursive identity proof with explicit folding steps. [growing.exs](growing.exs) demonstrates the [partial-correctness annotations](lib/proof_stt/foundation/safety.ex). An annotation is erased and compared with the closure's code before the verifier generates its obligations. A timeout is never a successful, failing or diverging outcome.

| Mode | Decoded Elixir data | Meaning |
| --- | --- | --- |
| default | `{prior, {lhs, rhs, steps}}` | A closed runtime inclusion. Each earlier lemma is rechecked and translated first. |
| `--legacy` | `{lhs, rhs, steps}` after expansion | An earlier certificate or shared bundle, rechecked with the original arrow semantics. |
| `--levels` | `{level, lhs, rhs, steps}` | A sorted inclusion in the stratified calculus. Base proof imports contain a checked runtime bundle. |

Use [Wire](lib/proof_stt/wire.ex) for serialization. [Ranked](lib/proof_stt/foundation/ranked.ex) provides the higher-level type operations. [LevelProof](lib/proof_stt/foundation/level_proof.ex) generates proof instructions and [Levels](lib/proof_stt/foundation/levels.ex) replays them. [levels.exs](levels.exs) checks decoding a higher-level box. All single-request commands return 0 for acceptance, 1 for a failed proof and 2 for invalid input. Add `--batch` before the mode flag to read newline-delimited JSON and obtain a status per request.

For large ranked proofs use `Wire.encode_levels_shared(c)`. Both receivers accept it with the same `--levels` option. The JSON object contains `nodes` and `root`. A variable at the top of a node is a de Bruijn variable. Each child and each ranked term field of the root is a reference encoded as a variable. Node references must point backwards. Programs and nested runtime proofs use their own formats. [Lean proves](../ProofSTT/Foundation/Hierarchy/Sharing/Encode.lean) that expanding a packed certificate restores the exact original.

### Higher functions and translated proofs

`Ranked.mixed_pi` takes input and output ranks. The domain lives at the input rank. The family has a fresh singleton variable of that rank in scope. Both components are promoted to the greater rank. A mathematical function is a boxed graph one rank higher. [The map rules](lib/proof_stt/foundation/levels.ex) check abstraction, application, β and η. `LevelProof.polymorphic(i)` builds a proof of an identity graph for every type at rank i, all packaged in a single higher map.

Both checkers support [`--plain-total`](../VISIBILITY.md). [Eliminate.convert](lib/proof_stt/foundation/eliminate.ex) takes a verified domain fact and derives an equality between `totality(A)` and a type without indexed unions. The three accepted goals are A ⊆ ⊥, 1 ⊆ [A = {[]}] and 1 ⊆ ‖A ∖ {[]}‖. The verification rules independently compute the [plain expression](lib/proof_stt/foundation/visibility.ex).

```sh
f=.lake/build/bin/foundation
"$f" --example wideDomain | elixir elixir/foundation.exs --plain-total | "$f"
"$f" --example onlyNil | "$f" --plain-total | elixir elixir/foundation.exs
```

The Lean command `--constant-body` verifies and converts a runtime proof. On both main endpoints every indexed union then has body ⊤. The remaining proof can use the full checker. [Types.constant_body](lib/proof_stt/foundation/types.ex) independently computes the same endpoint transformation. [The guide](../EXPRESSIVENESS.md) explains why this suffices.

```sh
f=.lake/build/bin/foundation
"$f" --example map | "$f" --constant-body | elixir elixir/foundation.exs
"$f" --example polymorphic --levels | elixir elixir/foundation.exs --levels
"$f" --example higherInduction --levels | elixir elixir/foundation.exs --levels
```

### Finite-type arithmetic

[Higher](lib/proof_stt/foundation/higher.ex) offers named binders and checked sorts for ℕ, propositions and full mathematical function spaces. `compile` returns the sort and singleton-valued expression of a closed term. `statement` turns a proposition into a subset of truth. `Levels` still requires explicit evidence.

```elixir
alias ProofSTT.Foundation.{Higher, LevelProof, Levels}

predicate = Higher.arrow(:num, :prop)
law = Higher.leibniz(predicate)
goal = Higher.statement(law)
{0, _, ^goal, _} = proof = LevelProof.leibniz(predicate)
:accepted = Levels.check(LevelProof.export(proof))

double = Higher.lam(:num, fn x -> Higher.plus(x, x) end)
{:num, _term} = Higher.compile(Higher.app(double, Higher.num(3)))
```

[Calculation](lib/proof_stt/foundation/calculation.ex) checks singleton evidence for each argument and verifies every supplied symbolic reduction. `LevelProof.arithmetic(op, point)` generates proofs for `:plus` or `:times` at `:zero` or `:succ`. The corresponding Lean examples are `addBase`, `mulBase`, `addStep` and `mulStep`. For a [compiled deduction](../EXPRESSIVENESS.md#which-deductions-compile) using induction and substitution, try

```sh
.lake/build/bin/foundation --example addZero --levels --shared | elixir elixir/foundation.exs --levels
```

[The independent tests](test/higher.exs) compare generated syntax, including arithmetic graphs and nested binders, with the [Lean compiler](../ProofSTT/Foundation/Hierarchy/Higher/Language.lean). The [certificate tests](test/levels.exs) compare nine complete proof streams and check examples across rank pairs. To replay arithmetic induction or higher-order equality from Elixir, run

```sh
elixir elixir/higher.exs | elixir elixir/foundation.exs --levels
elixir elixir/higher.exs leibniz | .lake/build/bin/foundation --levels
elixir elixir/higher.exs package | .lake/build/bin/foundation --levels
```

### Dependent recursion and map

The [pointwise proof builder](lib/proof_stt/foundation/pointwise.ex) takes a relation as the output family of the function passed to map. The [recursor](lib/proof_stt/foundation/recursor.ex) builds type expressions for vector lengths, with local proofs of folding and unfolding. Use the existing ranked checker for the complete [length theorem](../RECURSION.md).

```sh
f=.lake/build/bin/foundation
elixir elixir/pointwise.exs | "$f"
"$f" --example natRec --levels --shared | elixir elixir/foundation.exs --levels
"$f" --example vectorSucc --levels --shared | elixir elixir/foundation.exs --levels
"$f" --example mapLength --levels --shared | elixir elixir/foundation.exs --levels
```

[The tests](test/levels.exs) independently reconstruct the claims with `Recursor.formation/1`, `Recursor.vector_successor/1` and `Pointwise.lengths/0`. Changing the target length from n to n+1 while retaining the proof must fail.

### Quantifying over the rank

Use `--omega` for the [limit experiment](../LIMIT.md). A script can introduce a numeral n, then reason about types and mathematical functions at rank n. Its JSON has one `omega` field enclosing `lhs`, `rhs` and `proof`. The unranked binders range over all mixed objects and their subsets. Each finite-level rule needs evidence for the index.

```sh
elixir elixir/omega.exs | .lake/build/bin/foundation --omega
elixir elixir/omega.exs quote | elixir elixir/foundation.exs --omega
.lake/build/bin/foundation --example tower --omega | elixir elixir/foundation.exs --omega
```

[OmegaProof](lib/proof_stt/foundation/omega_proof.ex) builds proofs of identity and the rank laws. [OmegaBridge](lib/proof_stt/foundation/omega_bridge.ex) embeds a ranked proof in either of two ways. `direct` translates the endpoints. `quote_proof` uses the quoted statement and the single algebraic truth set. [The verifier](lib/proof_stt/foundation/omega.ex) checks every imported proof and the correspondence of its conclusion with the enclosing claim.

```elixir
alias ProofSTT.Foundation.{LevelProof, Omega, OmegaBridge, OmegaProof}
alias ProofSTT.Wire
:accepted = Omega.check(Wire.encode_omega(OmegaProof.identity()))
lower = LevelProof.cantor(0)
:accepted = Omega.check(Wire.encode_omega(OmegaBridge.quote_proof(lower)))
```

The [box elimination translation](../LIMIT.md#can-we-remove-the-box-constructor) changes the two endpoints into a claim in the grammar without boxes. `OmegaReduction.hide` and `OmegaReduction.restore` convert portable proofs in either direction. A conversion discharges its premise in the empty context, with the original proof checked again. The new proof can still mention boxes in auxiliary expressions.

```sh
f=.lake/build/bin/foundation
"$f" --example identity --omega | "$f" --without-boxes | elixir elixir/foundation.exs --omega
```

### Closed universes and W-types

[UniverseProof](lib/proof_stt/foundation/universe_proof.ex) builds proofs over the [well-founded domain](../INNER.md). Declarations list the precise initial segment of the canonical hierarchy whose members must be small. The checker reconstructs each declaration. The result is conditional on the corresponding size assumption, with a model in Lean for every specified finite height.

```elixir
alias ProofSTT.Foundation.UniverseProof, as: V
text = V.identity(1) |> V.export()
:accepted = ProofSTT.Foundation.Universes.check(text)
```

```sh
elixir elixir/universes.exs space | "$f" --universes
elixir elixir/universes.exs beta | "$f" --universes
"$f" --example rootFunction --universes | elixir elixir/foundation.exs --universes
```

[UniverseProgram](lib/proof_stt/foundation/universe_program.ex) builds the graph and totality claims for runtime programs. `UniverseBridge.runtime` imports a checked bundle. `UniverseProof.graph(bundle, a, b)` uses an inclusion of a literal program in the runtime Π type with domain a and body b. `copy` proves that a recursive copy implements the mathematical identity on lists. `diagonal` proves that a particular mathematical function has no implementation.

```sh
elixir elixir/universes.exs copy | "$f" --universes
elixir elixir/universes.exs diagonal | "$f" --universes
```

[UniverseStrata](lib/proof_stt/foundation/universe_strata.ex) computes levels at variable indices and builds [relative interpretations](../STRATA.md). The `room` proof quantifies over every hereditary universe and every numeral. The `lift` proof names the whole lower domain in the larger universe. `UniverseReduction.hide/1` takes the original proof to an inclusion without boxes, keeping any size assumptions in the statement.

```sh
elixir elixir/universes.exs room | "$f" --universes
elixir elixir/universes.exs lift | "$f" --universes
elixir elixir/universes.exs | "$f" --without-boxes --universes |
  elixir elixir/foundation.exs --universes
```

Use `direct` or `quote` with `elixir/universes.exs` to import an Ω proof. In both cases the independent Elixir checker verifies the original proof and computes the required endpoints.

[UniverseTruth](lib/proof_stt/foundation/universe_truth.ex) builds the [truth set for a smaller universe](../HEIGHT.md). `UniverseProof.read_in(term, i)` proves its interpretation equation, and `UniverseProof.reflect_program(bundle, i)` quotes an inclusion proved by a runtime bundle. Both use i+1 explicit height declarations. The default i is zero. The two `--reflect` transformers check a runtime or legacy proof before quoting it at that default level.

```sh
elixir elixir/universes.exs reflect | "$f" --universes
"$f" --example copy | elixir elixir/foundation.exs --reflect | "$f" --universes
.lake/build/bin/algebra --example depBeta | "$f" --reflect --legacy |
  elixir elixir/foundation.exs --universes
```

### Impredicative propositions and data sorts

[Calculus](lib/proof_stt/foundation/calculus.ex) translates the [dependent source language](../CALCULUS.md) and checks evidence for the translated claim. The following proof certifies that the type of propositions belongs to the first data universe.

```elixir
alias ProofSTT.Foundation.{Calculus, UniverseProof}
prop_wire = UniverseProof.export(Calculus.prop_sort())
true = Calculus.proves?(prop_wire, 0, {:form, {:sort, 0}, 1})
false = Calculus.proves?(prop_wire, 0, {:form, {:sort, 0}, 0})
false = Calculus.scoped?({:lam, 0, :void, {:var, 1}})
```

`Calculus.identity(0)` gives the judgment for identity over propositions. At positive indices the same construction takes an explicit type code and returns a mathematical graph. The translation checks raw scope before erasure. It verifies the conclusion of a supplied proof, with its exact size header. It does not infer a source derivation from that conclusion.

```sh
elixir elixir/universes.exs prop | "$f" --universes
"$f" --example unpack --universes | elixir elixir/foundation.exs --universes
```

### Automatic conversion and checking the expected goal

[`Wire.query`](lib/proof_stt/wire.ex) encodes a source goal with a size header and search depth. The following example asks for a point at a type which reduces to its singleton by β. The Lean synthesizer emits evidence, and Elixir independently computes the translated claim and verifies the proof.

```elixir
alias ProofSTT.Wire
point_type = {:singleton, nil}
type_id = {:lam, 2, {:sort, 1}, {:var, 0}}
expected = {:apply, 2, type_id, point_type}
goal = {:typed, {:point, nil}, expected}
request = Wire.query(1, 24, goal)
%{"fuel" => 24, "height" => 1} = JSON.decode!(request)
```

```sh
f=.lake/build/bin/foundation
elixir elixir/calculus.exs | "$f" --derive --universes | elixir elixir/calculus.exs check
elixir elixir/calculus.exs | "$f" --derive --universes --type | elixir elixir/calculus.exs check-type
elixir elixir/calculus.exs vector | "$f" --derive --universes | elixir elixir/calculus.exs check-vector
```

The second pipeline checks the formation of the expected type. The third uses `Wire.query/4` to supply a proved equation for the index of a vector. [Search](../CALCULUS.md#automatic-conversion) replays each equation it uses and can return `unresolved`. Neither search nor the Lean compiler is needed to verify the resulting proof in Elixir.

### Quotients and inductive families

[Quotients](lib/proof_stt/foundation/quotients.ex) and [Indexed](lib/proof_stt/foundation/indexed.ex) reconstruct the required premises. The following examples create and replay two computation proofs locally.

```elixir
alias ProofSTT.Foundation.{Indexed, Universes, UniverseProof, Vectors}
true = Indexed.signature?(Vectors.declaration(), 0)
:accepted = Universes.check(UniverseProof.export(Vectors.beta()))
:accepted = Universes.check(UniverseProof.export(UniverseProof.quotient(:beta)))
```

```sh
elixir elixir/universes.exs quotient | "$f" --universes
elixir elixir/universes.exs vector | "$f" --universes
"$f" --example vecLengthCorrect --universes | elixir elixir/foundation.exs --universes
```

[`Vectors.judgments/0`](lib/proof_stt/foundation/vectors.ex) supplies six expected judgments for the [declared family](../DECLARATIONS.md). Pass the desired judgment and height to `Calculus.proves?/3` to require that exact translated statement. `Universes.check/1` checks whatever theorem is in the certificate. For the all-vectors theorem, `Vectors.correct/0` independently constructs the target proposition.

## Earlier total-contract interface

The following examples use the original `ProofSTT` module, its older type language and the `algebra` wire format. In this interface arrows carry the earlier total-contract meaning. Use `elixir elixir/foundation.exs --legacy` to import the resulting proof into the closure calculus. The original verifier is also available.

```sh
elixir elixir/example.exs | elixir elixir/check.exs
elixir elixir/map.exs | elixir elixir/check.exs
elixir elixir/witness.exs | elixir elixir/check.exs
```

The first proof shows that A ⊆ B implies List A ⊆ List B. The second infers a higher-order contract from quoted syntax. It compares the result to ∀ A B. (A → B) → (List A → List B) and emits the proof. The third constructs a polymorphic program paired with an equality witness.

## Prove an inclusion

Run `iex -r elixir/load.exs` and try the following.

```elixir
import ProofSTT

claim =
  all(fn a ->
    all(fn b ->
      implies(subtype(a, b), subtype(list(a), list(b)))
    end)
  end)

{:ok, json} = prove(claim)
:accepted = ProofSTT.Checker.check(json)
{:ok, {lhs, rhs, instructions}} = ProofSTT.Wire.decode(json)
```

`inclusion(a, b)` asks for a proof of A ⊆ B. `prove(p)` asks for ⊤ ⊆ P. The [surface notation](lib/proof_stt.ex) uses functions as binders. Those functions run while a trusted Elixir caller builds the formula. The checker only reads JSON data.

[Search](lib/proof_stt/search.ex) attempts small Boolean goals, structural subtyping, introduction of quantifiers and implications, recursive folding and leastness. It has depth and node budgets. Its results go through the verifier. `{:error, :unsolved}` or `{:error, :search_limit}` means that no proof was produced. To construct a proof explicitly, supply instructions directly or ask search to fill specific steps.

```elixir
a = atom("ok")
b = union(a, atom("other"))
:accepted = ProofSTT.Checker.check(ProofSTT.Wire.encode({a, b, [:inl, :refl]}))
{:ok, _} = ProofSTT.Search.finish(a, b, [:inl, :auto])
```

## Infer or check a function contract

```elixir
compose = quote do: (fn f -> fn g -> fn x -> f.(g.(x)) end end end)
{:ok, type, proof} = infer(compose)
:accepted = ProofSTT.Checker.check(proof)

duplicate = quote do: (fn x -> [x | x] end)
{:ok, _} = verify(duplicate, pi(top(), fn x -> product(x, x) end))

branch = quote do: (fn x -> if x == [], do: :none, else: [x] end)
overload = intersection(
  arrow(nil, atom("none")),
  arrow(complement(nil), product(complement(nil), nil))
)
{:ok, _} = verify(branch, overload)
```

In this type notation `nil` denotes the empty list. Use `atom("nil")` for the Elixir atom `nil`. Products denote cons cells, including improper lists. The dependent contract of `duplicate` says both parts of the result are the exact input.

[Inference](lib/proof_stt/infer.ex) recognizes closed, single-clause unary functions, variables, unary calls, atoms, empty lists, cons cells, list literals, branches comparing to `[]` and the syntax `Enum.map(xs, f)` over proper lists. The latter expands to structural list recursion. The elaborator uses unification with an occurs check. It generalizes remaining variables and can try explicit intersection contracts one arm at a time. It makes no claim to infer principal types. Free variables, arbitrary remote calls, patterns, effects, exceptions and general recursion are outside this subset.

The contract concerns the [machine program](../ProofSTT/Machine.lean) in the left-hand type. The verifier erases the supplied annotations and checks that this gives exactly the program being certified. It reconstructs subtyping goals at applications, casts and recursive steps. A proof that skips a branch must show that its test always selects the other branch. Lean proves [soundness of these checks](../ProofSTT/Algebra/Functions.lean) for the modeled semantics. Quoted Elixir syntax is parsed without expansion or evaluation. Neither source translation nor agreement with BEAM execution has been proved.

## Construct dependent programs

Use the scoped term builder alongside the type builders. This example constructs a witness of ∀ A. Π x ∈ A. Σ y ∈ A. y = x.

```elixir
import ProofSTT.Term

program =
  poly(fn a ->
    lam(a, fn x ->
      pack(a, fn y -> id_type(y, x) end, x, refl(x))
    end)
  end)

{:ok, machine, ty, json} = certify(program)
{:lam, {:cons, {:var, 0}, {:cons, nil, nil}}} = machine
^ty = elaborate(all(fn a -> pi(a, fn x -> dep_pair(a, fn y -> id_type(y, x) end) end) end))
:accepted = ProofSTT.Checker.check(json)
```

A value variable such as `x` denotes a runtime argument in a term and its singleton in a type. `dep_pair` stores both fields in a two-element list. The simpler `sigma` uses a single cons. The identity type `id_type(a, b)` contains the empty list exactly when the two sets agree. The empty list also serves as the equality witness. `poly` erases its type parameter.

[The term builder](lib/proof_stt/term.ex) supports application, specialization, projections, elimination of dependent pairs, transport and J, β and pair η. `as(term, type)` asks search for inclusion evidence. The generated proof establishes that the program has a unique result and that this result belongs to the displayed type. Every proof is replayed before `certify` returns. See the [dependent examples and rejection tests](test/dependent.exs) for all operations. The trusted Elixir caller constructs the term. The JSON verifier never calls the binder functions.

## Replay mathematics

With the Lean executable built once, export any proof to a file and copy the file to a machine with just Elixir and this directory.

```sh
.lake/build/bin/algebra --example reversal > .lake/reversal.json
elixir elixir/check.exs < .lake/reversal.json
```

[The foundations notes](../FOUNDATIONS.md) describe the two wire representations, individual theorems and limits. [Tests](test) cover ordinary and shared certificates, edits to proofs, scoped elaboration, program inference and invalid input.
