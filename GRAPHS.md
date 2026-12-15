# When do graph and closure arrows agree?

[The forward comparison](CLOSURES.md#finite-graphs) transfers many graph inclusions to closures. This page addresses the **reverse** direction for Boolean combinations of arrows. The comparison permits repeated inputs, failure edges and the universal input probe in the graph model. A closure has none of the probe inputs and has deterministic execution.

## A sharp answer for numerical inputs

Fix a finite list S of allowed input types. Form arbitrary Boolean combinations of arrows A → B with A drawn from S. The result types can vary independently and the same A can occur repeatedly. If all the input types consist of unary numerals, the two models validate exactly the same inclusions in this fragment if and only if

1. Every domain in S is inhabited.
2. For each A in S, deleting the union of **any** subcollection of S from A leaves either the empty set or an infinite set.

[Trace.Canonical.numeric](ProofSTT/Foundation/Trace/Exact.lean) proves this for [canonical nested finite relations](ProofSTT/Foundation/Static/Canonical.lean) and closures. Inputs and outputs are closed data expressions. These may use products, Booleans, full type quantification and positive recursive data. The Boolean formula itself may use conjunction, disjunction, negation and top. Both sides include noncallable data. [Trace.numeric](ProofSTT/Foundation/Trace/Boolean.lean) gives the comparison on the function sort with graph endpoints taken from the **same runtime carrier**, allowing arbitrary semantic codomains.

| Allowed domains | Agreement for every inclusion | Reason |
| --- | --- | --- |
| ℕ alone | Yes | One infinite domain |
| One singleton alone | No | The graph may return two different results at its only input |
| ℕ and the positive numerals | No | The difference consists of just zero |
| ℕ and the even numerals | Yes | The evens and the remaining odds are both infinite |
| All values as a single domain | No | The numerical restriction matters, as the example below shows |

Every domain need only admit a way to recognize **each point on the union of the domains**. Under that hypothesis [the same criterion](ProofSTT/Foundation/Trace/Separated.lean) holds. The tests can do anything outside the union. [Trace.test](ProofSTT/Foundation/Trace/Numbers.lean) constructs such a closure for each numeral by testing for the empty list and traversing tails.

## General criterion without a recognizability assumption

Select a finite sequence of input markers, with one marker per row. A marker is a value or the universal probe. Give the rows distinct numerical labels. A marker is accepted by A if the value belongs to A or if the marker is the probe.

[Trace.Routable](ProofSTT/Foundation/Trace/Routing.lean) means that for every such sequence a single closure can implement the following specification simultaneously on every A in S.

* It never fails on A. It may diverge.
* Its successful range on A is **exactly** the set of labels for rows whose markers are accepted by A.

[Trace.Canonical.exact](ProofSTT/Foundation/Trace/Exact.lean) and [Trace.exact](ProofSTT/Foundation/Trace/Boolean.lean) show that this condition is necessary and sufficient for agreement on all the inclusions above, even for domains with no point recognizers. It is a semantic characterization. It does not decide the general subtyping problem.

### Why the test is sufficient

For the forward direction, one closure and n tests have a [simultaneous finite sample](ProofSTT/Foundation/Trace.lean) of at most n edges. For the reverse direction, use a closure returning the labels and compose it with an [executable decoder](ProofSTT/Foundation/Trace/Dispatch.lean). The decoder reads a finite table, returning a captured value or raising an error as directed by the corresponding graph row. An omitted label contributes no observation. Each arrow test sees the same truth value as in the original graph. The matching closure may depend on the entire batch of tests. No claim is made that it implements the graph as an input-to-output relation.

### Why the test is necessary

A finite truth assignment to arrows can be described by a conjunction of the true tests and the negations of the false ones. If the assignment has no representative, inclusion of that formula in ⊥ separates the models. [Trace.profile](ProofSTT/Foundation/Trace/Profile.lean) formalizes this argument. For each A use a positive arrow to the allowed labels, and exclude an arrow to the complement of each required label. These [finite tests](ProofSTT/Foundation/Trace/FiniteTests.lean) use only numeral literals built from products, finite unions and negation as result types. This is why the converse applies even to the earlier syntax.

For the comparison between carriers, [Trace.Canonical.bridge](ProofSTT/Foundation/Trace/Canonical.lean) transports the inputs and results of each relation using a bijection on leaves and the recursive interpretation of pairs. Ordering and duplicate removal preserve the answers. In particular a graph containing a probe with error output fails every ordinary arrow test, even ⊥ → ⊥. That all-false assignment also accounts for noncallable data.

### Why numerical domains simplify the criterion

A row can be placed at an input of A only if that input lies outside every domain rejecting the row. Repeating the row with distinct labels requires arbitrarily many such inputs. A probe requires an input in every A. These are precisely the two set conditions above. Conversely, [Rich.serve](ProofSTT/Foundation/Trace/Separated.lean) selects fresh inputs and builds a finite cascade of point recognizers that returns the required labels and diverges elsewhere. This is an existence proof. Selecting witnesses in an arbitrary semantic subset need not be computable.

## Three deterministic edges that no closure can match

Let U contain every runtime value. Consider

```text
(U → ℕ) ⊆ (U → ¬{0}) ∪ (U → ¬{1}) ∪ (U → ¬{2})
```

[Trace.Canonical.gap](ProofSTT/Foundation/Trace/Limits.lean) proves the inclusion for closures and refutes it for canonical finite relations. The counterexample has just the edges 0 ↦ 0, 1 ↦ 1 and 2 ↦ 2. There are no probes, repeated inputs or errors.

In this machine every non-`[]` value is below an atom in the [contextual preorder](BEHAVIOR.md). If a safe program succeeds on such a value, it must succeed at the atom, and the two results are related in that order. Distinct numerals are incomparable. Hence the atom and `[]` together account for every numeral returned by such a program. [Routable.escapes](ProofSTT/Foundation/Trace/Regions.lean) generalizes this argument to any finite collection of contextual upper bounds.

The formal regressions are in [tests/Trace.lean](tests/Trace.lean). The argument depends on the specified machine observations. Adding further tests to the programming language can change the set of realizable profiles.
