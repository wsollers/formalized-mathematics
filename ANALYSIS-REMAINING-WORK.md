# Remaining work on the four analysis books

Snapshot: [15 December 2026, `9417142`][snapshot]. All four books have been
read through their final mathematical units. The snapshot records draft
coverage before compilation. The global [Lake build][lake] includes all 863
Lean modules under the four book directories through their author roots.
[GitHub Actions][ci] runs that build on each push. A passing build verifies
the statements as formalized. The issue records below track which original
readings still need a proof, a source check, or a comparison of hypotheses.

**Start the proof work with Zorich §5.3.** Its endpoint Taylor result and
coefficient uniqueness argument support several later exercises. For
source recovery, start with Bartle and Sherbert's damaged scan on PDF
pages 328 and 344.

| Author and progress notes | Written | Reused | Open | Main issue |
|---|---:|---:|---:|---|
| [Tao][tao] | 2,701 | 83 | 55 | One converse still lacks a proof from the stated assumption. |
| [Zorich][zorich] | 3,246 | 212 | 348 | Most missing arguments are in differential calculus. Some applications lack model assumptions. |
| [Bridger][bridger] | 2,684 | 216 | 202 | Fourier convergence and the distinction between classical existence and constructive data. |
| [Bartle and Sherbert][bartle] | 3,593 | 116 | 102 | Disputed readings and two scan defects; no separate missing proof identified. |
| **Total** | **12,224** | **627** | **707** | **13,558 source records** |

An open record means the **original reading** has not been established.
It may be false, ambiguous, missing a hypothesis, or genuinely unproved.
A counterexample to one proof step need not refute the theorem. A correction
can solve a different problem. Do not count the 707 records as missing proofs
or as errors by the authors.

## Tao — isolate the assumption in Exercise 8.4.3

[PDF 219, Chapter 8 source][choice] · [Issue records][tao-issues]

Of 55 open originals, 54 have separate corrections. The remaining one,
`exercise_8_4_3_converse`, asks whether the existence of a reverse injection
for every surjection suffices to derive choice.

For a surjection `g : B → A`, an injection `f : A → B` need not satisfy
`g (f a) = a`. For example, take `g` to be the identity on Booleans and
`f` to be negation. This refutes the proposed selection step, **not**
the implication. `SectionsGiveChoice` uses the stronger
assumption that every surjection has a right inverse.

**Next:** Check the intended reading against the exercise and its hint.
Keep the section result separate. For the literal converse, first specify
the choice-free base theory and the exact partition principle. A derivation
must obtain a selection from that principle without invoking `ProductChoice`,
ambient choice or a choice-dependent maximality theorem. If the argument
cannot be justified in that base, leave the converse open.

## Zorich — prioritize reusable arguments

[Chapter and appendix notes][zorich] · [Issue records][zorich-issues] · [Source IDs and files][zorich-manifest]

Of 348 open records, 217 have both an obstruction and a correction, five
have only an obstruction, and one has only a correction. Of the other 125,
three have later drafts. **122 records lack such a follow-up**, not
necessarily 122 distinct theorems.

### Reconcile three existing drafts before writing new proofs

| Earlier ID | Later draft | What to check |
|---|---|---|
| `p282_l59` | [`problem_c_2_2_a`][dual] | Attainment on the nonnegative ray, including zero and nonpositive slopes. |
| `exercise_8_6_4_c` | [`p614_l35_patch`][coordinates] | The given differentials come last. Account for the coordinate order and the exercise's restriction on using the rank theorem. |
| `p540_l33` | [`p614_l36`][coordinates] | Match the regular zero set, differentiability order and ambient cube charts. Full row rank is not the deficient-rank case. |

Cross-link the original and later IDs. Record any remaining difference in
hypotheses or conclusion rather than marking a broader statement proved.

### Work through the 122 records

| Scope | Records | What to do |
|---|---:|---|
| Chapter 5, §§5.2–5.3 | 41 | In [Taylor.lean][taylor], use `p200_l13` to recover coefficients successively on a punctured accumulating domain (`proposition_5_3_3`). Prove the one-sided vanishing estimate `lemma_5_3_2`, then `proposition_5_3_4` without assuming a continuous highest derivative. Revisit the log-cosine examples, interpolation with multiplicities and finite differences. |
| Chapter 5, §§5.4–5.6 | 31 | Separate reverse inequalities and equality cases from sign charts and divergent-denominator limits. For complex series prove the radius and termwise differentiation claims. For motion problems state the physical data, time change and collision exclusions before deriving an orbit. |
| Chapter 5, §5.7 and Chapter 6 | 18 | Complete the rational decomposition, coefficient system and substitutions on intervals excluding poles. For `p390_l48` and `p403_l43`, define the class of elementary primitives and prove a differential-algebraic obstruction. A series expansion or a special elliptic parameter does not prove non-elementarity. |
| Chapter 8 | 20 | For [`theorem_8_6_2`][rank], select an invertible minor, permute input and output coordinates independently and assemble the two local charts. Reuse one spherical determinant argument for `p522_l11` and `exercise_8_6_1`. Separate the two modeling questions on PDF 470: overflow needs rim height; settling needs a particle and boundary-flow model. |
| Chapters 1–3 | 12 | Specify the base axioms and models for independence and the construction of the reals. Separate nonsolvability by radicals, transcendence and geometric constructibility. One prime-counting asymptotic proof can serve `p157_l45` and `example_3_2_36`; divergence alone cannot. |

For `p073_l15`, compare [Tao's draft for π][pi] as a proof strategy,
not a checked dependency. The two references to the transcendence of
`e` (`p124_l55` and `p253_l45`) also need only one proof.

To reproduce these counts, select Zorich issue records with neither a
`counterexample` nor a `correction`, then set aside the three IDs above.
Also review the **linked** partial answers, especially `exercise_5_7_1_a`,
`exercise_5_7_4_b` and `exercise_5_7_5_j`: an invalid printed case does not
settle the remaining integration constructions.

## Bridger — distinguish convergence, computation and decisions

[Chapter 8 notes][bridger] · [Issue records][bridger-issues]

**Fourier convergence.** `p301_l46` (PDF 301) needs Carleson's theorem:
the ordinary symmetric Fourier partial sums of square-integrable periodic
data converge almost everywhere. Abel convergence is a different limit;
[divergence at one point][divergence] is compatible with the claim. Identify
a proof for the exact periodic setting, match the period, measure,
coefficient normalization and symmetric truncation to the book, then
deduce the continuous case. Keep it open until those steps are supplied.

**Constructive qualifications.** The other 201 records have links, but some
links give only conditional results or reductions:

- `p066_l12_constructive` and `p169_l16`: distinguish an algorithm that
  supplies a weak sign from a classical disjunction. State any required
  sign witness explicitly. Failure to find one does not prove nonmembership.
- `p176_l68_value`: retain both branches for `π + e` unless its rationality
  is established. Likewise, keep the Goldbach examples as reductions, not
  decisions. Neither reduction proves undecidability.

## Bartle and Sherbert — recover the source and check corrections

[Chapter 11 notes][bartle] · [Issue records and exclusions][bartle-issues]

All 102 open readings have a separate obstruction and correction. No
independent unfinished argument was identified. **Recover a clean third
edition** and compare these passages before revising the reconstruction:

| PDF (printed) | Defect | What to compare |
|---|---|---|
| 328 (316) | The scan resumes mid-proof. | Check the endpoint cuts in [`p328_l04` and `p328_l07`][components] against the missing transition and Exercises 19–22. |
| 344 (332) | Overprinting obscures the transition. | Check the compact-space cover criterion [`p344_l05`][metric] against the original passage, §11.2 and Hint 11.4.11. |

For ambiguous hypotheses, read adjacent parts together. For instance,
`theorem_4_2_4_b` needs the numerator limit from part (a). Keep the
standalone reading and the corrected quotient law distinct. Update the
exclusion notes only when the replacement source resolves the ambiguity.

## When to treat a result as a reference

1. Look up the ID in the book's `coverage/issues.json` and
   `coverage/manifest.json`. Compare the source span, Lean statement,
   assumptions and requested proof method. Record exactly what changed.
2. Keep a false original open. Link its witness and separately named
   correction. For a genuine proof gap, supply the original conclusion
   under the original hypotheses and update the import list and progress
   notes. Do not count a second source occurrence as a second proof.
3. All four author roots are now [default Lake targets][lake]. Check the
   [GitHub build][ci] for the revision under review, repair compilation
   failures and audit the assumptions of each comparison theorem before
   using it as a reference.

[snapshot]: https://github.com/wsollers/formalized-mathematics/commit/941714225e766dbc2ff8d550f54306cbaa37ac01
[tao]: Tao/Analysis1/PROGRESS.md
[tao-issues]: Tao/Analysis1/coverage/issues.json
[choice]: Tao/Analysis1/Chapter08/Choice.lean
[pi]: Tao/Analysis1/Chapter05/Pi.lean
[zorich]: Zorich/MathematicalAnalysis1/PROGRESS.md
[zorich-issues]: Zorich/MathematicalAnalysis1/coverage/issues.json
[zorich-manifest]: Zorich/MathematicalAnalysis1/coverage/manifest.json
[dual]: Zorich/MathematicalAnalysis1/AppendixC/Examples.lean
[coordinates]: Zorich/MathematicalAnalysis1/AppendixF/Coordinates.lean
[taylor]: Zorich/MathematicalAnalysis1/Chapter05/Taylor.lean
[rank]: Zorich/MathematicalAnalysis1/Chapter08/Rank.lean
[bridger]: Bridger/RealAnalysisConstructive/PROGRESS.md
[bridger-issues]: Bridger/RealAnalysisConstructive/coverage/issues.json
[divergence]: Bridger/RealAnalysisConstructive/Chapter08/Divergence.lean
[bartle]: Bartle/RealAnalysis/PROGRESS.md
[bartle-issues]: Bartle/RealAnalysis/coverage/issues.json
[components]: Bartle/RealAnalysis/Chapter11/Components.lean
[metric]: Bartle/RealAnalysis/Chapter11/MetricTopology.lean
[lake]: lakefile.toml
[ci]: https://github.com/wsollers/formalized-mathematics/actions/workflows/lean.yml
