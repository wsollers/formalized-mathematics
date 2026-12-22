# Ordered Sets — first pass

Through Appendix B, PDF 399. **Not verified.** No Lean, Lake or local build was run. Only CI can establish elaboration and compilation. This is a partial formalization; the source inventory is not a claim that every exercise, proof or prose statement has been resolved.

1,933 indexed rows: 307 implemented (uncompiled definitions and proof scripts), 99 referenced, 1,527 open. There are 368 distinct source declarations, including 154 theorem scripts, each with a direct readable alias. Multiple rows can refer to the same declaration. Of 814 exercise and subpart rows, 768 are open.

| Ch. | PDF | Decls. | Implemented | Referenced | Open | Included | Major gaps |
|---|---|---:|---:|---:|---:|---|---|
| 1 | 18–38 | 57 | 43 | 20 | 73 | Order types, deck multiplicities and intersection obstructions | Reconstruction, diagram witnesses and Kelly counting |
| 2 | 39–67 | 41 | 32 | 11 | 136 | Chains, antichain extensions and empty order obstructions | Dilworth, Ramsey thresholds, Dedekind recurrence and fences |
| 3 | 68–91 | 30 | 27 | 3 | 84 | Bounds, deck variants and the abian–brown theorem | Deck recovery and iterative chain constructions |
| 4 | 92–126 | 28 | 28 | 6 | 179 | Retractions, collapsibility and fixed point inheritance | Dismantling, cores and infinite reductions |
| 5 | 127–167 | 23 | 20 | 6 | 158 | Binary networks and local consistency | Algorithm correctness, complexity and clique recovery |
| 6 | 168–184 | 20 | 12 | 8 | 87 | Graph maps, clique invariants and graph retractions | Cycle criterion, graph bounds and directed constructions |
| 7 | 185–209 | 18 | 15 | 5 | 92 | Lexicographic sums and autonomous blocks | Canonical decomposition, comparability invariance and reductions |
| 8 | 210–237 | 33 | 27 | 7 | 133 | Lattice fixed points and density of principal cuts | Davis converse, completion structure and representation |
| 9 | 238–264 | 23 | 22 | 5 | 113 | Face lattices, simplicial maps and realizations | Deletion criteria, affine extensions and acyclicity |
| 10 | 265–287 | 14 | 13 | 3 | 104 | Order extensions, realizers and dimension | Extension counts, extremal dimension bounds and critical pairs |
| 11 | 288–304 | 11 | 10 | 1 | 68 | Interval representations and nested filters | Converse representation, collapsibility and reconstruction |
| 12 | 305–340 | 21 | 16 | 10 | 135 | Products, evaluation and refinement | Fixed-point product theorem and refinement proof |
| 13 | 341–364 | 11 | 11 | 0 | 68 | Normalized gradings and exponential series | Counting identities and asymptotic estimates |
| A | 365–381 | 17 | 12 | 5 | 38 | Integral cycles, homology and simplex paths | Simplicial chain functor, trace and deletion arguments |
| B | 382–399 | 21 | 19 | 9 | 59 | Discrete morse matchings, straightenings and hits | Gradient characterization, collapse equivalence and hit counting |

[Manifest](coverage/manifest.json) · [Open items and exclusions](coverage/issues.json) · [Model choices](REPRESENTATION.md) · [Source coordinates](SOURCE.md)

Next source audit: PDF 18, line 3, then Example 1.2(1) on PDF 19, line 27. Review grouped prose and introductory spans against rendered pages; some figure transcriptions, exact subpart boundaries, hints and dependencies still need reconciliation. Retain the original gaps alongside corrected readings and counterexamples.
