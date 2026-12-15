# Design and scope

## Scope of these notes

These notes describe the earlier Lean embedding and its `proofstt` command. The [current foundation](CLOSURES.md) and `foundation` command use executable closures with separate success, failure and divergence. Throughout the older embedding below, runtime arrows require successful evaluation. In the revised foundation that contract is derived from ordinary arrows and indexed union. [The earlier algebra](FOUNDATIONS.md) documents the `algebra` command and the nested finite-graph model, including its [locality theorem](ProofSTT/Algebra/Static/Locality.lean) and [identity observer](ProofSTT/Algebra/Static/Observer.lean).

For the revised design see [the boundary of the plain algebra](EXPRESSIVENESS.md#how-much-of-indexed-union-is-essential), the [least fixed point construction](CLOSURES.md#6-least-fixed-points-and-program-recursion) and the [finite-type comparison](EXPRESSIVENESS.md#what-changes-as-ranks-increase). The new hierarchy encodes higher functions by extensional graphs internally. The following notes about shallow Lean functions and guarded recursion concern the earlier embedding.

## The foundational choice

Fix a carrier D and write Ty D for predicates on D. The judgment x ∈ A means A x. An inclusion A ⊑ B is a proof that every member of A belongs to B. It preserves the underlying value. For example, a closure seen through either half of an intersection has the same code and environment. The two paths through a chain of inclusions agree by `Space.coherent`.

The carrier determines the meaning of complement. At the runtime carrier, the complement of a function type includes nonfunctions, closures which return a wrong answer and closures which fail to return on some required input. Complement at a carrier of graphs ranges over graphs. Complement at a carrier of mathematical functions ranges over mathematical functions. Changing carrier is a substantive operation that requires a justification.

For any A and B the inclusion test reduces to emptiness of A ∩ ¬B. This is a theorem for every predicate, including predicates whose membership is computationally inaccessible. It does not confer an algorithm for emptiness. The model uses classical propositions. In particular, the branch rule uses excluded middle.

## Three meanings of function

### Finite observations

The starting point is Duboc's [typing background](thesis-duboc/chapters/03_typingbg.tex), especially “The empty domain problem”, “Set-theoretic interpretation of static types” and “Subtyping as set inclusion”. [The static chapter](thesis-duboc/chapters/04_static.tex) also motivates contractive recursion and the treatment of intersections of arrows. The supplied [Lean reference](descr/BasicSubtypeSound.lean) and [function application proofs](descr/FunctionApply.lean) concern the Elixir implementation. They are outside the build and are unchanged.

`Graph D` represents a finite relation by a list of pairs. Edge order and duplicates do not affect arrow membership. The input marker is the universal probe, and the output marker denotes failure. Every observed edge whose input belongs to A or is the probe must return a real member of B. The empty graph satisfies every arrow. No existence of an edge follows from membership.

`Graph.arrow_sub` proves that A → B is below C → E exactly when C ⊑ A and B ⊑ E. A singleton error edge witnesses a domain violation. A singleton probe edge witnesses a codomain violation, even for an empty domain. This is the unary graph clause parameterized by D. The [new static domain](ProofSTT/Algebra/Static/Domain.lean) instantiates this clause recursively. Multi-arity, gradual and BDD algorithms remain outside the experiment.

### Executable closures

`Val` contains atoms, the empty list, cons cells, closures and list recursors. Here `Val.nil` is the empty list `[]`. The Elixir atom `nil` would be `Val.atom "nil"`. The primitive `ifNil` tests only for the empty list. This one carrier supports arbitrary Boolean combinations, lists of functions, functions consuming functions and self-application. A dependent arrow has the following meaning.

```text
f ∈ dep A B   iff   callable(f) and
                      for every x ∈ A, some y satisfies f x ⇓ y and y ∈ B(x)
```

The same y must satisfy all applicable postconditions, by determinism. The theorem `overload` turns an intersection of dependent arrows into one dependent arrow on the union of their domains with conditional postconditions. This also explains why two inconsistent results on an inhabited overlap cannot be implemented.

`Graph.samples_iff` and `arr_graph` give an exact bridge for ordinary arrows under a specified sampling policy. A real argument may be paired with an actual result. An error edge is available precisely when no result exists. Probe edges are separately constrained by the proposed codomain. Quantifying over **all** such finite samples enforces existence as well as result safety. An error observation is a semantic fact, never inferred from exhausting a finite budget. Samples depend on the codomain. The bridge does not preserve all graph inclusions in reverse. In particular, all empty-domain runtime arrows coincide, while graph arrows retain the codomain distinction through the probe.

[Transfer.lean](ProofSTT/Transfer.lean) isolates a useful direction of inference. If an intersection of graph arrows implies one target graph arrow, then every callable satisfying the corresponding runtime contracts satisfies the target runtime contract. The proof restricts to observations on real inputs so one sample can be used across several different codomains. For an empty intersection, callability is an explicit premise. The example `Graph.Test.combined` uses the graph checker on the two classes nil and non-nil. The resulting proof is a legal subsumption premise in `Typing`. This transfer theorem does not grant unrestricted transfer through complement.

### Mathematical functions

A `Space` packages an ambient carrier and its admissibility predicate. Its elements are members with proofs. The general dependent product uses actual members as arguments, so no result is required in a potentially empty fiber outside the domain. Different fibers can have different carriers and universe levels. The simpler `Ty.pi` gives a shared function carrier when all inputs have one ambient output carrier and a total ambient function is available.

`Realization.dep_iff` characterizes a dependent closure by callability and existence of a mathematical section that it realizes. `unique` uses determinism, `restrict` proves compatibility with domain narrowing, and `mapId` instantiates the construction. Extraction chooses witnesses noncomputably. The executable content is the original closure. Equality of raw closures is structural, while two different closures can realize the same section.

`Realization.not_surjective` constructs a mathematical section that no closure realizes. At input x the section returns a different atom if x applied to itself returns nil, and nil otherwise. This prevents treating the runtime carrier as if it contained its own full mathematical function space.

## Programs, proofs and recursion

`Cmd.run` is a call-by-value evaluator indexed by a depth budget. A successful answer persists at every larger budget. `Runs` means success at some depth, and `Has` requires a successful result satisfying a postcondition. A single unsuccessful run distinguishes neither divergence nor a stuck program. `Typing.sound` proves total correctness, with no global evaluation bound. The proof of `Programs.omega_no_result` separately covers **every** budget.

`Proof Γ p` is an indexed tree of natural-deduction rules. Hypotheses, elimination rules, quantification over values and predicates, existential witnesses, equality transport, Boolean membership, refinement and fixed-point induction are explicit constructors. The binders use Lean functions. `Proof.sound` interprets every constructor in any valid context. Its closed corollary excludes an inhabitant of `Proof [] absurd` relative to Lean. The subtyping and image rules accept semantic proof obligations checked by Lean. The full proof language therefore relies on Lean elaboration and is richer than the JSON fragment. `Typing.sub` consumes an inclusion proof, and `Typing.certify` turns termination and membership into an existential proposition.

Two recursion principles have different obligations.

* For monotone F, μF is the intersection of all predicates closed under F. The development proves folding, unfolding, leastness and induction. For a property P, the induction step is F(μF ∩ P) ⊑ P. This supports lists and index-dependent tree schemas.
* For a guarded operator, membership at x may consult recursive membership only at lower ranks. Well-founded recursion gives a unique fixed point, even when recursive occurrences are negative. The example of even-length lists uses negation on the tail and separately requires a proper list. On operators satisfying both conditions the constructions agree. Unguarded X = ¬X has no solution on a nonempty carrier.

`Schema` uses a least fixed point over index/tree pairs. The data are well-founded trees with a label-dependent set of child positions. Elimination into data uses structural recursion on the underlying tree, avoiding extraction of data from a propositional membership proof. The typed expression example evaluates a numeric expression to a natural and a flag expression to a Boolean. Its conditional is indexed by the result type. A numeric literal belongs to the complement of the flag type.

The universe of codes for level u lives at level u+1. Dependent function introduction, application, pairing, projections, equality elimination J and indexed tree elimination have checked computation laws. These are semantic constructions in Lean. There is no syntactic translation of all Lean declarations, normalization proof for a new dependent kernel, or claim to implement arbitrary inductive families, quotients or tactics independently.

## Mixed mathematical proofs

[Judgment Γ p](ProofSTT/Deduction.lean) uses a list of propositions as its context and an inductive proof tree to justify p. This supports statements where a single fixed D in Formula D would be inconvenient. The statement and its terms are shallow Lean expressions. The proof steps are constructors. `Judgment.sound` checks that all rules preserve validity. Its corollary `Judgment.consistent` rules out a closed derivation of False relative to Lean. The shorthand `Math.D` uses the same universe level for the source and target. The two-level judgment can also quantify over families A → Type v for A : Type u.

The rules distinguish equality elimination over a dependent motive, equality of mathematical functions by extensionality, and equality of predicates by pointwise logical equivalence. Extensional equality of mathematical functions does not identify runtime closure representations. Mutual inclusion gives predicate equality and hence substitution into any predicate on semantic types. The system can use successful program or subtyping certificates directly as premises.

[Declarations](ProofSTT/Declarations.lean) associate two interpretations with a schema. Labels, side conditions, positions and child indices are fixed before introducing the recursive reference. Recursion occurs positively, once per child position. The data interpretation retains the tree. The propositional interpretation is a least predicate on indices. Induction has one obligation per label with both the recursive premises and induction hypotheses available. Classical choice is used when recovering witness trees from mere inhabitation of all child fibers. Concrete uses include [vectors and paths](ProofSTT/Inductive.lean).

[Recursion](ProofSTT/Recursion.lean) builds functions with a natural-valued rank. Each recursive call takes a proof tree for strict decrease. The induced well-founded fixed point has an unfolding rule. A separate bounded evaluator starts with rank plus one. Its zero case is unreachable, so even dependent result types need no default element. Correctness follows by induction on the bound. The general well-founded induction rule accepts an explicit Lean well-foundedness witness.

[Quotient rules](ProofSTT/Quotients.lean) use Lean's Quot as their model. A relation step justifies equality of classes. The lifting API consumes a closed proof tree that the proposed function sends related representatives to equal results. Induction on representatives gives extensionality of lifts. This is a relative model using Lean's quotient principle.

## Decision procedures and certificates

`BExpr.check` examines every Boolean valuation of n atoms. It is complete for validity under all interpretations. A failed check can still describe a true inclusion in a particular model where atoms are correlated.

`Graph.check` decides Boolean combinations of n fixed graph arrows given a finite set of representative edges. Its correctness theorem requires `Covers`. Every possible edge must agree with some representative on all n tests. For each of the 2^n subsets of positive requirements, the algorithm takes the largest graph of representatives satisfying them. For the subset consisting of exactly the tests a graph passes, this construction preserves every failure too, since an offending edge has an equivalent representative. Thus every realizable truth vector is checked. The example covers infinitely many naturals with two representatives. Neither algorithm is intended as a production optimizer.

`Request.sound` proves the shared contract of the four certificate formats after decoding.

* `program` checks a derivation against a separate expression and type. `Deriv.reconstruct` yields a typing derivation for any model of the free type parameters and any matching environment. The CLI starts with an empty environment. Variables are zero-based, innermost first. In a list recursion step the first three variables are the recursive result, head and tail. A dependent Pi binds the argument singleton as type parameter zero in the body. Older parameters shift by one. The portable specialization rule supports syntactic singletons built from atoms, nil and cons. The portable list recursor uses a constant result type. Lean's full rule permits a dependent motive.
* `inclusion` checks explicit proofs of semantic subtyping, including contravariant domain reasoning and list induction. For Pi subtyping the codomain certificate is checked under the argument singleton, with the same binding convention as in program checking. Every successful certificate works for every interpretation of the parameters. The available rules are sufficient conditions. For instance, there is no complete search for inclusions between dependent programs.
* `deduction` checks natural deduction over quantified propositions, inclusion claims and typing claims. `Deduction.reconstruct` turns acceptance into inhabitation of the mixed proof judgment. The context can supply inclusions for function variance and program subsumption. In particular, a local proof assumption can justify a widening that cannot be established unconditionally.
* `equation` checks universally quantified natural-number identities by congruence, symmetry, transitivity, defining equations for addition and multiplication, and induction. An induction discards the ambient hypothesis, which could depend on the variable being changed. Only the step receives the induction hypothesis. The soundness proof uses the same semantic Peano operator as the natural-deduction proof.

### Binding and quantification in JSON

[Code](ProofSTT/Code.lean) binds a predicate in `all` and `ex`. These denote intersection and union over every predicate on Val. Introduction of `all` checks one erased expression with the existing context shifted under a fresh parameter. Termination for any one instance supplies a value and determinism shows that this value satisfies all other instances. Elimination substitutes a type expression. Existential elimination shifts the result type to prevent a local witness from escaping.

A [family](ProofSTT/FamilyCode.lean) F is represented by a predicate R such that R (cons x y) means F x y. The code `fiber R S` takes the union of the fibers over indices in S. At {x} this is F x. Every family admits such a representation. Quantifying over R therefore covers every value-indexed type family when R is used through its fibers. Applying this encoding to arbitrary higher-kinded constructors is outside the portable fragment.

[Sentence](ProofSTT/Propositions.lean) has separate namespaces for proposition and type parameters. `all` and `ex` bind propositions, while `types` and `existsType` bind semantic types in a proposition. A formula substituted beneath a type binder must shift its free type parameters even if the substitution targets a proposition variable. The denotation lemmas verify both substitution operations. The mathematical and portable views are exercised together in [the capability tests](tests/Capabilities.lean).

The JSON examples are produced from the constructor definitions by Lean's JSON instances. The parser, generated machine code and system I/O are outside the proof of `Request.sound`. Input size and resource use are unbounded in this local prototype. For a trusted workflow, recheck the concrete certificate by reduction in Lean, as in `mapChecked` and `assoc_checked`. The axiom audit allows only Lean's standard propositional extensionality, choice and quotient soundness.

## Consequences for an Elixir implementation

`sub_encodes` reduces arbitrary propositions to unrestricted semantic inclusion. More concretely, `no_runtime_decider` rules out a total in-language procedure for even the query {f} ⊑ ({f} → {nil}) on all callable f. The proof builds a closure which feeds its argument to the proposed tester and reverses the nil answer. This is a theorem about the defined machine and the specified encoding of answers. It does not rule out decidability of the static Elixir fragment.

A practical integration could retain the existing static solver for its supported types, emit inclusion or program certificates for additional claims, and request proof terms for unresolved obligations. A translation would still need to relate actual Elixir evaluation, failures, effects and type descriptors to this model. The standalone Elixir verifier checks proof data about the modeled language. It makes no claim about arbitrary BEAM execution or compiler integration.
