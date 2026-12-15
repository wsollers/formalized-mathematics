# Cross-book notation

Use the same Lean expression wherever two books mean the same thing.
Keep each book's printed notation, numbering and hypotheses traceable
through its declarations and representation notes. A reader should be able
to follow a symbol from the printed page to a Lean term and find the same
concept in another book.

| Meaning | Shared Lean expression | Source detail to check |
|---|---|---|
| Set inclusion | `A ⊆ B` | Some authors use ⊂ for ordinary inclusion. Use `A ⊂ B` in Lean only when proper inclusion is intended. |
| Real interval with endpoints a and b | `Set.Icc a b`, `Set.Ioo a b`, `Set.Ioc a b`, `Set.Ico a b` | Read the endpoints in order and check which ones belong. |
| Sequence u converges to L | `Filter.Tendsto u Filter.atTop (𝓝 L)` | Preserve the index type. Abbott uses `ℕ+` in Chapter 2. |
| A sequence is Cauchy | `CauchySeq u` | Retain an explicit ε-definition when the book develops it. Link the two formulations. |
| Limit at a real point a | `𝓝 a`, `𝓝[≠] a`, `𝓝[<] a`, `𝓝[>] a` as the source filter | Distinguish ordinary, punctured, left and right limits. For a domain restriction, record the set as well. |

## An example across three books

Abbott's `theorem_2_6_2` already says that a convergent sequence is
Cauchy using `Tendsto` and `CauchySeq` for `a : ℕ+ → ℝ`. Rudin writes out
the metric ε-condition for `u : ℕ → X`; `helper_cauchy_iff` identifies
it with `CauchySeq u`. A reader can search for one shared predicate and
still see each author's index convention and generality.
[Abbott](Abbott/UnderstandingAnalysis/Chapter02/CauchySequences.lean) · [Rudin](Rudin/PrinciplesOfMathematicalAnalysis/Chapter03/CauchySequences.lean)

Bartle and Sherbert allow the distance to be a parameter. Their
`convergenceBridge` specializes it to `dist` and relates
`ConvergesIn dist u x` to `Tendsto u atTop (𝓝 x)` under a
`PseudoMetricSpace` instance. That hypothesis belongs in the comparison.
[Bartle and Sherbert](Bartle/RealAnalysis/Chapter11/Metrics.lean)

## Reviewing a new convention

1. Look up the printed definition and search nearby Lean modules, another
   book on the topic and the pinned Mathlib for the existing representation.
   Record any differences in domain, index origin, endpoints or assumptions.
   [Librarian instructions](LIBRARIAN.md)
2. Reuse the existing expression when it fits. If the printed notation
   helps readers follow a derivation, give it local notation or a named
   scope that readers explicitly open. Keep author-specific declarations
   in their book namespace.
3. When a book needs its own definition, document the printed symbol,
   intended meaning, Lean declaration and source span in its
   `REPRESENTATION.md`. Where the meanings coincide, prove an equality or
   equivalence under the precise hypotheses. Where only one implication
   holds, state that direction.
4. In review, compare one public theorem using the convention with its
   counterpart in another book. Check that their imports can coexist and
   compile the comparison lemma with the pinned toolchain. A green build
   checks the Lean statements; the source comparison checks the interpretation.
   Add a row above when a convention recurs across books.
