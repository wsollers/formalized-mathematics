## Kinsey-001, round 1

- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (number line ends in 1, PDF p. 2). The corrected second printing was unavailable for direct comparison.
- Evidence:
  - Definition 3.14 (§3.2, printed p. 43, PDF p. 49) tests connectedness by separation into two disjoint nonempty open sets. Definition 3.22 (§3.3, printed p. 46, PDF p. 52) defines Hausdorff separation by disjoint open neighborhoods of distinct points.
  - The strongest candidate for a restriction is §5.3 (printed p. 97, PDF p. 103). Kinsey represents all spaces by finite complexes there, immediately before defining Euler characteristic. Definition 6.14 (§6.2, printed p. 131, PDF p. 137) defines homology for a directed complex.
  - Chapter 9 opens by assuming that spaces are “at least Hausdorff” (§9.1, printed p. 184, PDF p. 190). The comparison in §9.2 (printed p. 197, PDF p. 203) explicitly distinguishes the book’s cellular homology from singular homology and says homotopy groups are defined for any T₂ space. I found no restriction to surfaces or complexes in the preface (printed pp. v–vi, PDF pp. 3–4) or the openings of §§9.1–9.2 (printed pp. 184, 190, PDF pp. 190, 196) that would carry the §5.3 convention into the change-of-basepoint theorem.
  - Definitions 9.6–9.7 (§9.2, printed p. 190, PDF p. 196) define paths and homotopies with fixed endpoints. Definitions 9.12–9.13 (printed p. 195, PDF p. 201) build the fundamental group from loops based at a specified point. Theorem 9.15 (printed pp. 195–196, PDF pp. 201–202) assumes connectedness and immediately chooses a path between the two basepoints. The isomorphism uses that path in both directions.
  - Definition 9.16 (printed p. 196, PDF p. 202) keeps the basepoint explicit. Theorem 9.17 (printed p. 197, PDF p. 203) again assumes connectedness and identifies H₁(X) with the abelianization of π₁(X), omitting the basepoint. The next item, Conjecture 9.18 (printed p. 198, PDF p. 204), uses this unbased notation for a compact connected 3-manifold without boundary.
  - In §10.2 (printed p. 209, PDF p. 215), joining every pair of points by a path is a sufficient test for connectedness. This passage gives no converse.
- Searches with no result: “path connected”, “path-connected”, “pathwise”, “arcwise”, “arc-connected”, “path component”, “joined by a path”, “connected by paths”, “connected by arcs”, “locally connected”. Searches for “9.15” and “9.17” found only the statements. I found no official correction in a search for `Kinsey "Topology of Surfaces" "errata" Springer corrections Kinsey 9.15`.
- Page image checked: yes (PDF pp. 190, 201, 203).
- My reading: The planar spiral and limiting circle satisfy the Hausdorff assumption, so it cannot supply the missing path in 9.15. For 9.15 it suffices that the two points lie in the same path component, and for 9.17 with singular homology the appropriate hypothesis is path-connectedness of X.

## Kinsey-003, round 1
- Answer: unclear
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Chapter 4 introduces a combinatorial approach (p. 55, PDF 61). Definition 4.2 (p. 57, PDF 63) explicitly makes a complex finite. Definition 4.9 (p. 73, PDF 79) calls a triangulation a 2-complex and refers back to 4.2. On those definitions the list is finite.
  - After citing Radó for compact surfaces, Kinsey assumes triangulated structures and states the equivalence of compactness and finiteness of the triangulation (Theorem 4.12, p. 77, PDF 83). Figure 4.44 then gives an infinite simplicial complex on a punctured disc immediately before the finite list in Theorem 4.13 (p. 78, PDF 84).
  - Theorem 4.14, Step 1 (p. 79, PDF 85), uses compactness to obtain a finite list before applying 4.13 to reorder it. The proof of 4.13 itself starts with an arbitrary first triangle (p. 78, PDF 84).
- Searches with no result: “all surfaces are compact”, “only compact surfaces”, “compact surface unless”. Searching “4.13” found no application to a noncompact surface.
- Page image checked: yes
- My reading: Finiteness is explicit in 4.2 and inherited by 4.9, but the adjacent example broadens the terminology. Stating 4.13 for compact surfaces and applying the earlier-neighbor condition only after the first triangle would match the actual use.

## Kinsey-004, round 1
- Answer: unclear
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Definition 3.22 (p. 46, PDF 52) gives Hausdorff separation. Definition 4.5 (§4.2, p. 64, PDF 70) requires it, then discusses locally disc-like spaces that fail it. The paragraph continues on p. 65 (PDF 71) with “We will not deal with such spaces in this text.” This directly addresses a torus with a doubled point.
  - Definition 4.6 (p. 66, PDF 72) allows disc and half-disc neighborhoods without repeating separation. The earlier Euclidean subspace discussion concerns complexes (§4.1, p. 61, PDF 67). The explicit Euclidean restriction in §2.1 (p. 7, PDF 13) is chapter-specific.
  - Section 4.5 and Definition 4.16 (pp. 86–87, PDF 92–93) describe triangulated surfaces with boundary. The proof of Theorem 4.17 (p. 87, PDF 93) starts with a simplicial complex for the surface.
- Searches with no result: “all spaces are Hausdorff”, “Hausdorff manifold”, “non-Hausdorff”. The hits for “Hausdorff” in Chapter 4 are on pp. 64–65 (PDF 70–71).
- Page image checked: yes
- My reading: The prose on p. 65 excludes the proposed example from the intended discussion. Its antecedent covers locally disc-like spaces, leaving the extension to half-disc charts implicit, so I would clarify 4.6.

## Kinsey-005, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - At the opening of §5.5 (p. 109, PDF 115), countries are polygons, borders are edges, and vertices are placed where “three or more countries meet”. Kinsey also excludes disconnected countries. This supplies a reason for counting at least three corners at a map junction.
  - The converse restriction on arbitrary complexes is missing. Definition 4.2 (p. 57, PDF 63) requires face closure and disjoint cell interiors. The Type 3 operation (Fig. 5.27, p. 106, PDF 112) inserts a vertex inside an edge. Table 5.2 on that page gives the sphere one face, one edge and two vertices.
  - Lemma 5.20 (p. 110, PDF 116) assumes a bound over all complexes. Lemma 5.21 (p. 111, PDF 117) asserts 2e/f ≤ 6(1 − χ(S)/f) for any complex and uses 3v ≤ 2e. Theorems 5.22, 5.23 and 5.25 (pp. 112–114, PDF 118–120) use the lemmas for coloring maps. Definition 5.24 (p. 113, PDF 119) gives the Heawood number.
- Searches with no result: In §5.5, “degree two”, “valence”, “two-sided”, “one-sided”, “two edges”.
- Page image checked: yes
- My reading: Substituting the sphere from Table 5.2 into 5.21 gives the false inequality 2 ≤ −6. The map convention helps explain the proof, but the general bound fails and its use requires checking that the maps retained during induction satisfy the junction condition.

## Kinsey-006, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Definition 2.5 (p. 11, PDF 17) defines boundedness by containment in a disc. The unit-sphere formula follows Exercise 2.34 (p. 32, PDF 38). Example 6.18 (pp. 133–134, PDF 139–140) explicitly defines S⁰ as the two endpoints of the one-ball [−1,1]. The calculation continues with H₀(S⁰) on p. 135 (PDF 141).
  - Section 10.1 (p. 199, PDF 205) studies higher-dimensional analogues. Section 10.2 starts in the plane (p. 208, PDF 214). Immediately before Theorem 10.15 (p. 210, PDF 216) Kinsey says the planar result generalizes “to higher dimensions”. The theorem itself gives no lower bound on n.
  - The next two results are the planar and generalized Schoenflies theorems (10.16–10.17, p. 211, PDF 217). The bounded and unbounded regions discussed between them are planar.
- Searches with no result: “0-sphere”, “zero-dimensional sphere”. The successful wording was “0-dimensional sphere”. Searching “10.15” found no later theorem citation, only figure references.
- Page image checked: yes
- My reading: The prose makes the intended range plausible, but the book explicitly allows S⁰. Taking n = 1 leaves three intervals, two unbounded, so write n ≥ 2.

## Kinsey-007, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - In §11.1 (p. 224, PDF 230), Kinsey explicitly invokes continuity of second derivatives to equate the mixed partials of a potential. Definition 11.11 (§11.2, p. 233, PDF 239) defines smoothness by continuous partial derivatives of all orders.
  - Section 11.4 introduces the results without proofs. Definition 11.20 (pp. 241–242, PDF 247–248) asks for differentiable coefficients. Definition 11.21 (p. 242, PDF 248) forms the differential from first derivatives. Theorem 11.23(1) on that page applies d twice. Exercise 11.25 (p. 243, PDF 249) asks for the cases k = 0 and k = 1 with ℓ = 1.
  - Definition 11.24 (p. 244, PDF 250) makes the manifold smooth and treats d as mapping forms to forms. Definitions 11.28–11.29 (p. 245, PDF 251) use this operation for closed and exact forms.
- Searches with no result: “mixed partial”, “twice continuously differentiable”, “infinitely differentiable”, and in Chapter 11 “as often as”. The equality on p. 224 is displayed symbolically.
- Page image checked: yes
- My reading: For the 0-form x|x| the coefficient of dx in its differential is 2|x|, which is not differentiable at zero. Smooth coefficients make repeated application well-defined and justify the mixed-partial cancellation.

## Kinsey-016, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Definitions 4.1–4.2 (pp. 56–57, PDF 62–63) require all faces of a cell to belong to the complex. Definition 4.3 (p. 58, PDF 64) distinguishes the set of cells from its realization.
  - The image of Definition 4.4 and its note (p. 58, PDF 64) shows exactly k-cells, calls the resulting set a k-complex, and starts the union at k = 1. Exercise 4.1 (p. 59, PDF 65) explicitly asks for k = 0, 1, 2, 3 on two examples.
  - The index entry ‘skeleton’ (p. 261, PDF 267) points to p. 58. The later chain group Cₖ(K) in Definition 6.5 (p. 120, PDF 126) is a different object.
- Searches with no result: “at most k”, “lower skeleton”. Searching “skeleton” found only the definition and note, Exercise 4.1 and the index. I found no decisive later use of “K_k” or “Kₖ” in the OCR, which handles subscripts poorly.
- Page image checked: yes
- My reading: For k between zero and the dimension of K, taking all cells of dimension at most k restores face closure and makes the union work in positive dimension. Starting at zero also covers a complex consisting only of vertices.

## Kinsey-017, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Definitions 5.2–5.3 (§5.2, pp. 91–92, PDF 97–98) give graphs a 1-complex structure and define trees by absence of cycles. Exercise 5.2 and Table 5.1 (p. 92, PDF 98) count six ‘topologically different’ trees on six vertices.
  - The proof of Theorem 5.7 (pp. 95–96, PDF 101–102) explicitly interprets graph equivalence as homeomorphism of realizations. Endpoints and branching must match, but the other vertices need not. Figures 5.9–5.11 illustrate common subdivision and insertion of a vertex inside an edge.
- Searches with no result: “isomorphic graphs”, “graph isomorphism”, “same graph”.
- Page image checked: yes
- My reading: Subdivide one arm of a three-arm star twice, or two arms once each. The six-vertex graphs have different arm lengths but homeomorphic realizations, so counting up to graph isomorphism would fit the table.

## Kinsey-018, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Definition 4.1 (p. 56, PDF 62) imposes the open-disc condition on the interior and describes a 1-cell by a segment with endpoint faces. Section 4.1 (pp. 59–61, PDF 65–67) distinguishes edges and vertices in the original polygons from their images after identification.
  - The paragraph before Definition 6.1 (§6.1, p. 117, PDF 123) prints [0,1] and uses its endpoints to orient an edge. Figure 6.2 on that page applies the convention to a torus. Definition 6.1 (p. 118, PDF 124) assigns directions to edges.
  - Kinsey explicitly calls the torus edges 1-cells forming loops and computes both boundaries as P − P (§6.1, p. 123, PDF 129, referring to Fig. 6.11 on p. 124, PDF 130).
- Searches with no result: “open cell”, “before identification”. Hits for “before gluing” supplied no general convention restricting edges to the source segments.
- Page image checked: yes
- My reading: The interval gives a natural parametrization before gluing. Identifying its endpoints makes the loop edge a circle, so the homeomorphism claim needs that qualification.

## Kinsey-019, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Definitions 7.1(a–b) (§7.1, p. 146, PDF 152) require continuity and cell images of no greater dimension. The paragraph after Fig. 7.10 (p. 151, PDF 157) defines a simplicial function as a cellular function between simplicial complexes. Its argument identifies the image simplex by its vertices.
  - Definition 7.2 (p. 148, PDF 154) specifies a map on chains. The proof of Theorem 7.5 (p. 152, PDF 158) uses the vertex description for image simplices in computing that map.
  - The proof of Theorem 8.11 (§8.2, p. 178, PDF 184) again assigns vertices and specifies the image simplex by listing their images. The barycentric subdivisions of §8.1 (pp. 170–172, PDF 176–178) subdivide the domain.
- Searches with no result: On pp. 145–183 (PDF 151–189), “extend linearly”, “linear”, “affine”, “barycentric coordinates”.
- Page image checked: yes
- My reading: The chain calculation explains the emphasis on image cells. As point maps, t and t² on the unit interval satisfy the printed conditions and agree on the vertices, so uniqueness needs an affine extension rule.

## Kinsey-020, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Definitions 7.1(a–b) (p. 146, PDF 152) require a continuous map taking each cell onto a cell of equal or smaller dimension. The directed version assigns a sign. Definition 7.2 (p. 148, PDF 154) gives the signed image cell in equal dimension, zero for a collapse, and extends by addition with integer coefficients.
  - Lemma 7.6(a–b) (pp. 152–153, PDF 158–159) and Theorem 7.8 (p. 155, PDF 161) treat simplicial functions. Definition 7.11 (p. 156, PDF 162) requires commutation with the boundary for a chain function.
  - The extension on pp. 156–157 (PDF 162–163) triangulates cells and uses orientation signs. It does not require the map to be simplicial on the subdivisions. Example 7.12 (pp. 157–158, PDF 163–164) uses a cylinder collapsing to a circle. The earlier Klein bottle computation (§6.1, Fig. 6.12, p. 124, PDF 130) illustrates a face boundary with coefficient two.
- Searches with no result: In Chapters 7–8, “one-to-one”, “multiplicity”, “degree”.
- Page image checked: yes
- My reading: In the proposed quotient-disc example, squaring descends because antipodal boundary points have the same square. The source face boundary maps to twice the target edge up to sign, whereas the assigned target face has boundary once around it, so the printed chain rule fails.

## Kinsey-023, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Exercise 6.1 (p. 120, PDF 126) asks for a proof of Theorem 6.4, the addition laws for arbitrary chains. The sphere in Fig. 6.5 comes after Definition 6.5, outside the exercise.
  - Exercise 6.2 (p. 123, PDF 129) supplies the Klein bottle complex in Fig. 6.9 and asks for boundaries. Definitions 6.8–6.9 (p. 124, PDF 130) introduce cycles and boundaries. Exercise 6.6 (p. 125, PDF 131) prints 6.1 and asks for the two groups in dimensions 0, 1 and 2.
  - Comparison references are consistent. The disc and circle mentioned in Example 6.18 (p. 134, PDF 140) occur in Exercise 6.10(3) and (6) (p. 136, PDF 142). The references to Exercises 6.4 and 6.5 on p. 142 (PDF 148) match the kernel and image calculations on p. 124 (PDF 130).
- Searches with no result: After Exercise 6.6, no further exact references to “Exercise 6.1”, “Exercise 6.2”, “Exercise 6.6” or “Figure 6.9” as standalone numbers.
- Page image checked: yes
- My reading: The printed reference fails. Exercise 6.2 is a plausible continuation of the boundary computation, but I found no confirmation of that target or evidence of a systematic numbering shift.

## Kinsey-027, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Definition 11.1 (§11.1, p. 221, PDF 227) requires continuity and calls zeros critical points. The opening of p. 222 (PDF 228) restricts the discussion to isolated critical points.
  - The text after Figs. 11.3–11.4 (p. 222, PDF 228) invokes existence and uniqueness for the differential equation at every nonzero point. The continuation (p. 223, PDF 229) calls the solution paths flows.
  - Continuous derivatives enter a separate test for a potential (p. 224, PDF 230). Even on a smooth manifold, Definition 11.14 (§11.3, p. 235, PDF 241) asks only for a continuous tangent field.
- Searches with no result: “Lipschitz”, “smooth vector field”, “differentiable vector field”.
- Page image checked: yes
- My reading: The continuous field v(x,y) = (1, 2√|y|) has no zeros, so it satisfies the isolated-critical-point restriction. Both (t, 0) and (t, t|t|) solve the equation through the origin, giving distinct paths.

## Kinsey-029, round 1
- Answer: book already covers it
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2).
- Evidence:
  - Section 8.2 introduces approximation on p. 174 (PDF 180). Definition 8.7 there gives the open star of a vertex. The paragraph on p. 175 (PDF 181) seeks a criterion for a good approximation and describes vertex closeness qualitatively, without a mesh hypothesis.
  - Definition 8.8 (p. 176, PDF 182) requires the image under f of each entire vertex star to lie in the star of the corresponding g-vertex. Figure 8.6 and its discussion (pp. 176–177, PDF 182–183) bend the edges between prescribed vertex images and show why the proposed vertex assignment fails the star test.
  - Exercise 8.6 and Definition 8.9 (p. 177, PDF 183) introduce subdivision of the example and mesh. Lemma 8.10 and the proof of Theorem 8.11 (p. 178, PDF 184) use shrinking mesh and containment in inverse images of stars.
- Searches with no result: In §8.2, “uniformly close”, “vertex values”, “sufficiently fine”, “informal”. The wording used on p. 177 is “small enough”.
- Page image checked: yes
- My reading: I read p. 175 as motivation because the next definition strengthens the test and the example immediately illustrates the danger. Vertex agreement alone gives no uniform bound, but the proof uses whole stars, so I would leave this out of the errata.

## Kinsey-053, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, 1993, first edition, first printing (PDF p. 2). I could not verify the passage in the [corrected second printing listed for 1997](https://www.kriso.lv/topology-surfaces-1st-ed-1993-corr-db-9780387941028.html).
- Evidence:
  - §4.2, Figs. 4.28–29, printed pp. 70–71 (PDF 76–77). The last line ends with “identified in” above a blank lower margin. The next page starts by directing the reader to Fig. 4.29, then discusses the projective plane. The break is visible on the page images themselves.
  - §4.1, Figs. 4.10–14, printed pp. 60–62 (PDF 66–68), describes edge and vertex neighborhoods and the arrow convention for gluing. Def. 4.5, printed pp. 64–65 (PDF 70–71), requires Hausdorff separation and local open discs for a surface. Compactness and connectedness are not part of that definition.
  - §4.3, Def. 4.11 and Figs. 4.40–43, printed pp. 76–77 (PDF 82–83), distinguishes the pairing condition on edges from the requirement that triangles around each vertex form one cycle. This matters if extra vertex identifications are allowed.
  - §4.4, Thm. 4.14, Steps 1–3 and 5, printed pp. 79–81, 83 (PDF 85–87, 89). Starting from a compact connected surface, Kinsey pairs each outer edge with exactly one other edge. She treats both relative directions and explicitly handles adjacent opposing and adjacent twisted pairs. On p. 81 the prose and captions interchange the references to Figs. 4.48 and 4.49. Exercise 4.17, printed p. 86 (PDF 92), asks for identification of surfaces from boundary labels. None of these passages supplies the missing ending.
- Searches with no result: In the book, “even number of edges”, “even number of sides”, “edge pairing”, “paired edges” and “pairwise identification”. After p. 71, “even-sided”, “Figure 4.28” and “edges identified in” gave no repetition. Web searches for “any even-sided polygon with the edges identified” and “Kinsey Topology of Surfaces errata page 70” yielded no verified completion or official correction.
- Page image checked: yes
- My reading: The break is genuine in this copy, but I cannot establish the missing words or rule out a stronger claim. For a single polygonal disc with only the identifications induced by matching distinct edges in pairs, either direction and adjacency are compatible with a compact connected surface without boundary, since each vertex class joins the corner sectors in one cycle and the quotient preserves compactness and connectedness.

## Kinsey-056, round 1
- Answer: supports the objection
- Source: L. Christine Kinsey, *Topology of Surfaces*, Springer-Verlag, first edition, first printing, 1993 (PDF p. 2). I could not verify a later printing or an official correction to this lemma.
- Evidence:
  - Def. 3.14 (p. 43, PDF 49) defines connectedness by the absence of a separation. Defs. 4.2–4.3 (pp. 57–58, PDF 63–64) require a finite cell structure with faces included and disjoint cell interiors. Def. 4.5 (p. 64, PDF 70) requires local open discs and Hausdorff separation for a surface. Neither definition of complex or surface imposes connectedness.
  - The strongest contrary indication is the broad summary of the classification in §5.1 (p. 90, PDF 96). But Thm. 4.13 (p. 78, PDF 84) tests connectedness of a surface by ordering triangles, and Thms. 4.14, 5.13, 5.14 and 5.17 explicitly require connectedness (pp. 79, 105, 107–108, PDF 85, 111, 113–114). The assumption about all surfaces on p. 77 (§4.3, PDF 83) concerns triangulations.
  - §5.4, Thm. 5.13, operations 2 and 3 (Figs. 5.26–27, pp. 105–106, PDF 111–112), explicitly allows adding an interior vertex joined to a boundary vertex or subdividing an edge. Each adds one edge without adding a face. Fig. 4.6 (p. 58, PDF 64) even represents a sphere by one face with its boundary collapsed to a point.
  - §5.5 (Fig. 5.28, p. 109, PDF 115) requires connected countries and places vertices where at least three countries meet. It does not impose connectedness on the whole surface. Lemma 5.20 (p. 110, PDF 116) quantifies over all complexes. Its proof contracts one face and invokes induction on the smaller complex (Fig. 5.29, p. 111, PDF 117). Lemma 5.21 there expressly uses at least three incident polygons to get 3v ≤ 2e.
  - Table 5.2 (p. 106, PDF 112) gives χ = 0 for the torus and 2 for the sphere. Thm. 5.22 and Fig. 5.30 (p. 112, PDF 118) give seven mutually bordering torus countries. The printed proofs of Thms. 5.22–23 (pp. 112–113, PDF 118–119) cite both lemmas for sufficiency. Thm. 5.25 (p. 114, PDF 120) explicitly requires a compact connected surface without boundary.
- Searches with no result: Through p. 110, “surfaces are connected”, “we consider only”, “connected surfaces only”, “connected spaces only”, “assumed to be connected”, “always connected” and “connected by definition”. I found no blanket convention in the preface (pp. v–vi, PDF 3–4), chapter openings or §§5.4–5.5.
- Page image checked: yes
- My reading: For unrestricted complexes, even repeated edge subdivision alone makes 2e/f unbounded at fixed positive f. Under the three-corner rule, summing Euler counts on the torus and sphere gives 2e/f ≤ 6−12/f < 6, yet adding a tetrahedral sphere map to Fig. 5.30 leaves seven colors necessary, so the bound must be tested component by component.
