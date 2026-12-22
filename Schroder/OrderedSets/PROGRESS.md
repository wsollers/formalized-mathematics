# Ordered Sets — first pass

Through Chapter 5, PDF 167. **Not verified.** No Lean, Lake or local build was run. Only CI can establish elaboration and compilation. This is a partial formalization; the source inventory is not a claim that every exercise, proof or prose statement has been resolved.

826 indexed rows: 150 implemented (uncompiled definitions and proof scripts), 46 referenced, 630 open. There are 179 distinct source declarations, including 84 theorem scripts, each with a direct readable alias. Multiple rows can refer to the same declaration. Of 340 exercise and subpart rows, 311 are open.

| Ch. | PDF | Decls. | Implemented | Referenced | Open | Included | Major gaps |
|---|---|---:|---:|---:|---:|---|---|
| 1 | 18–38 | 57 | 43 | 20 | 73 | Order types, deck multiplicities and intersection obstructions | Reconstruction, diagram witnesses and Kelly counting |
| 2 | 39–67 | 41 | 32 | 11 | 136 | Chains, antichain extensions and empty order obstructions | Dilworth, Ramsey thresholds, Dedekind recurrence and fences |
| 3 | 68–91 | 30 | 27 | 3 | 84 | Bounds, deck variants and the abian–brown theorem | Deck recovery and iterative chain constructions |
| 4 | 92–126 | 28 | 28 | 6 | 179 | Retractions, collapsibility and fixed point inheritance | Dismantling, cores and infinite reductions |
| 5 | 127–167 | 23 | 20 | 6 | 158 | Binary networks and local consistency | Algorithm correctness, complexity and clique recovery |

[Manifest](coverage/manifest.json) · [Open items and exclusions](coverage/issues.json) · [Model choices](REPRESENTATION.md) · [Source coordinates](SOURCE.md)

Next source pass: Chapter 6, PDF 168.
