# Do the Lean formalizations read differently across books?

Review the books in `formalized-mathematics` and answer this question for
someone who reads and maintains their Lean proofs. Which books feel similar,
which feel different, and what concrete choices create that impression?
Pay particular attention to where Bruckner fits. Allow for the possibility
that variation within a book is as large as variation between books.

This is a read-only review. Return the comparison in chat. Leave the files,
Git history and working tree unchanged. Treat previous author prompts as
historical context. Base the findings on the current Lean source.

## Choose comparable examples

Record the revision reviewed. Inventory the book directories and check each
book's progress and representation notes where available. Include Abbott,
Bruckner, Halmos, Kaplansky, Landau and Rudin. Check Prawitz for substantive
proofs before including it. Identify any scaffold separately.

Start with these comparisons. Read the statements and proofs side by side.

| Topic | Starting files |
|---|---|
| Cauchy sequences | `Abbott/UnderstandingAnalysis/Chapter02/CauchySequences.lean`, `Bruckner/ElementaryRealAnalysis/Chapter02/Cauchy.lean`, `Rudin/PrinciplesOfMathematicalAnalysis/Chapter03/CauchySequences.lean`, `Kaplansky/SetTheoryAndMetricSpaces/Section5_1/Completeness.lean` |
| Set inclusion and equality | `Halmos/NaiveSetTheory/Section01/Basic.lean`, `Kaplansky/SetTheoryAndMetricSpaces/Section1_1/Inclusion.lean`, `Bruckner/ElementaryRealAnalysis/AppendixA/SetsIntervals.lean` |
| Positive integers and induction | `Landau/FoundationsOfAnalysis/ChapterI/Basic.lean`, `Bruckner/ElementaryRealAnalysis/Chapter01/Induction.lean` |

For each substantive book, also sample a later chapter or section and a
longer proof or exercise. Include ordinary definitions and short proofs.
Check whether the patterns from the starting files persist. Look for
counterexamples within each book before generalizing. Exclude import-only
modules, generated coverage data and build wrappers from the proof sample.

## What to examine

- Can a reader find a printed result, identify its hypotheses and reuse it?
  Compare numbering, aliases, namespaces, file organization and source notes.
- How does each book translate a definition into Lean? Compare direct
  Mathlib reuse, local definitions, equivalence lemmas, generality, index
  types and explicit treatment of edge cases.
- How much of the argument can the reader see? Compare structured steps,
  tactic scripts, term proofs, automation, helper lemmas and comments.
  Trace one shared result, such as why convergence implies the Cauchy
  property, from its statement to the proof in multiple books.
- Which differences follow from the source material, representation choices
  or stage of verification? Which remain when the mathematics is comparable?
  Keep stylistic judgments separate from correctness and source coverage.

## Deliver the review

Lead with a short verdict. Follow it with a table giving each book's
characteristic choices, a representative declaration and any important
exception. Then show two or three side-by-side comparisons with repository
paths, line numbers and declaration names for both sides. Explain what a
reader would notice and why it matters for understanding or reuse.

Close with the strongest shared conventions, the differences worth preserving
and any inconsistencies that actually hinder readers. Describe sample limits
and confidence. If you give counts, state the sample and denominator and
count aliases separately from proofs. Avoid guessing authorship or inferring
how the code was generated.
