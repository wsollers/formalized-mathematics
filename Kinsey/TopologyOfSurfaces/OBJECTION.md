# Objections: Kinsey, Topology of Surfaces

Places where the printed book appears to be wrong, or to rely on something it
does not say. Entries marked `waiting` need a search of the full text; entries
marked `closed` have a verdict and need no reply.

- Answers go in `REPLY.md`, headed `## Kinsey-NNN, round N`. This file is not
  edited by the responder.
- IDs are permanent. They record the order of discovery, not page order.
- Pages are given as printed page, then PDF page (PDF = printed + 6).
- Confirmed problems are written up in page order in `errata.tex`.

## Kinsey-001: Connected used where path-connected is needed
- Status: closed
- Round: 1
- Where: Theorem 9.15, printed p. 195, PDF p. 201
- Also affects: Theorem 9.17 and the remark after it, printed p. 197, PDF p. 203
- Book says: For a connected topological space, the fundamental group does not depend on the basepoint (9.15), and its abelianization is the first homology group (9.17).
- Why we doubt it: The proof of 9.15 begins by choosing a path between the two basepoints. Definition 3.14 (p. 43, PDF 49) defines connected by open sets, which does not guarantee such a path. A spiral together with its limiting circle is connected, but has a trivial fundamental group at one basepoint and a nontrivial one at another.
- Please search for: Any definition of "path-connected", "pathwise connected" or "arcwise connected"; any statement that spaces in Chapter 9 are path-connected, locally path-connected, surfaces or complexes; any later redefinition of "connected"; later uses of 9.15 or 9.17 and the spaces they are applied to.
- What would change our mind: A standing assumption covering Chapter 9 that makes connected spaces path-connected.
- Verdict: error. The reply found no definition of path-connected and no assumption that supplies one. The strongest candidate is Section 5.3 (p. 97, PDF 103), where all spaces are represented by finite complexes, and a connected complex is path-connected. That does not carry into Chapter 9, which assumes only that spaces are "at least Hausdorff" (p. 184, PDF 190) and says homotopy groups are defined for "any T2 space" (p. 197, PDF 203); the spiral with its limiting circle is Hausdorff. So 9.15 is false as printed. Theorem 9.17 also says "connected topological space" and fails for the same example. The remark that first homology tells us nothing beyond the fundamental group fails with it: at a point of the spiral the fundamental group is trivial, as for a single point, but the first homology group is not zero. Neither is refuted for complexes, the only spaces for which the book defines homology (p. 197, PDF 203). For path-connected spaces all three are proved, 9.17 with singular homology. Checked against our scan, which is also the first printing.

## Kinsey-002: The empty set counts as connected
- Status: closed
- Round: 1
- Where: Definition 3.14, printed p. 43, PDF p. 49
- Also affects: Exercise 3.11 (p. 43, PDF 49); Theorem 4.14 (p. 79, PDF 85); Theorem 4.17 (p. 87, PDF 93); Theorem 5.14 (p. 107, PDF 113); Theorem 5.17 (p. 108, PDF 114); Theorem 6.20 (p. 136, PDF 142); the remark on surfaces with trivial first homology (p. 198, PDF 204)
- Book says: A space is connected if it cannot be written as a union of two non-empty disjoint open sets.
- Why we doubt it: The empty set passes this test. It is not a one-point set (3.11), it is not a sphere or a connected sum (4.14), with or without discs removed (4.17), it has the characteristic, orientability and number of boundary circles of the torus (5.14, 5.17), and its first and second homology groups are zero (6.20 and p. 198).
- Please search for: Nothing needed.
- What would change our mind: A statement that spaces or surfaces are non-empty.
- Verdict: edge case. Exercise 3.12 says any subset of an indiscrete space is connected, so the empty set is allowed by the book's own usage. The seven results need "non-empty".

## Kinsey-003: Ordering the triangles of a surface needs compactness
- Status: closed
- Round: 1
- Where: Theorem 4.13, printed p. 78, PDF p. 84
- Also affects: none
- Book says: A surface is connected if and only if a triangulation can be arranged in an order T1, ..., Tn with each new triangle meeting an earlier one along an edge.
- Why we doubt it: The list is finite, so the surface must be compact. The plane is a connected surface with no finite triangulation. The same page discusses an infinite complex on a noncompact surface, so "surface" does not seem to mean "compact surface".
- Please search for: Whether "surface" is ever said to mean "compact surface"; whether "triangulation" or "triangulated surface" is said to be finite; the wording around Theorem 4.12 and Definitions 4.2 and 4.9; later uses of 4.13 for noncompact surfaces.
- What would change our mind: A convention in Chapter 4 that surfaces, or triangulations, are compact or finite.
- Verdict: unstated assumption. Definition 4.2 (p. 57, PDF 63) makes complexes finite, but p. 78 (PDF 84) also describes an infinite complex on a noncompact surface, and the proof of 4.14 (p. 79, PDF 85) uses compactness to get a finite triangulation before it applies 4.13. So 4.13 is meant for compact surfaces and does not say so. The rule about meeting an earlier triangle also cannot apply to the first triangle.

## Kinsey-004: Surfaces with boundary are not required to be Hausdorff
- Status: closed
- Round: 1
- Where: Theorem 4.17, printed p. 87, PDF p. 93; Definition 4.6, printed p. 66, PDF p. 72
- Also affects: none
- Book says: A manifold with boundary is a topological space in which every point has a neighborhood of one of two kinds (4.6). Compact connected surfaces with boundary are then classified (4.17).
- Why we doubt it: Definition 4.5 (p. 64, PDF 70), for manifolds without boundary, asks for a Hausdorff condition. Definition 4.6 does not repeat it. Without it, a torus with a doubled point satisfies the hypotheses of 4.17 but is not on the list.
- Please search for: Every use of "Hausdorff"; any sentence saying that manifolds with boundary satisfy the same conditions as in 4.5; any standing assumption that all spaces in Chapter 4 are Hausdorff or are subsets of Euclidean space.
- What would change our mind: A Hausdorff or subset-of-Euclidean-space assumption that covers Definition 4.6.
- Verdict: our misreading. Right after Definition 4.5, p. 65 (PDF 71) says that non-Hausdorff spaces will not be dealt with in this text. That covers Definition 4.6 and Theorem 4.17. Our example is kept only to show why the assumption matters. The empty surface is still an exception to 4.17 and is now listed under Kinsey-002.

## Kinsey-005: The average-side bound fails for some complexes
- Status: closed
- Round: 1
- Where: Lemma 5.21, printed p. 111, PDF p. 117
- Also affects: Lemma 5.20 (p. 110, PDF 116), see also Kinsey-056, and possibly the results depending on Definition 5.24 (p. 113, PDF 119)
- Book says: The bound holds for any complex K on the surface S. The proof says each vertex is formed by gluing at least three polygons together.
- Why we doubt it: That is not true of every complex. The sphere made by gluing the two halves of a disc's rim together has two vertices, one edge and one face, and breaks the bound.
- Please search for: The definition of a "map" on a surface in Chapter 5; any rule that vertices of a map have at least three edges or polygons, or that vertices of degree two are removed; whether 5.20 and 5.21 are meant only for complexes that come from maps; any condition on two-sided or one-sided regions.
- What would change our mind: A definition of map or complex in Chapter 5 that requires at least three edges at every vertex.
- Verdict: error. Table 5.2 (p. 106, PDF 112) itself lists a sphere with one face, one edge and two vertices, which breaks the bound. The condition that three or more countries meet at each vertex appears only for maps, on p. 109 (PDF 115), and the lemma says any complex. Lemma 5.20 needs the same condition, and also a connected surface (Kinsey-056).

## Kinsey-006: Separation by a sphere fails in dimension one
- Status: closed
- Round: 1
- Where: Theorem 10.15, printed p. 210, PDF p. 216
- Also affects: none
- Book says: If S in n-space is equivalent to the (n-1)-sphere, its complement has two components, one bounded and one unbounded.
- Why we doubt it: For n = 1 the sphere is two points, and removing two points from the line leaves three pieces, two of them unbounded.
- Please search for: Any statement in Section 10.1 or later that n is at least 2; how the (n-1)-sphere is defined and whether the 0-sphere is ever allowed; later uses of 10.15.
- What would change our mind: A condition n >= 2 that applies to this theorem.
- Verdict: edge case. Example 6.18 (pp. 133-134, PDF 139-140) uses the 0-sphere as two points, and the theorem gives no lower bound on n. The sentence before it says "higher dimensions", so n >= 2 was probably meant. Proved for n >= 2 (theorem_10_15_corrected).

## Kinsey-007: The second exterior derivative needs twice-differentiable functions
- Status: closed
- Round: 1
- Where: Theorem 11.23(1), printed p. 242, PDF p. 248
- Also affects: the corresponding parts of Exercise 11.25(1) and (2), printed p. 243, PDF p. 249; the integral theorems, Theorem 11.27 (p. 244, PDF 250) and the circulation and divergence theorems (p. 245, PDF 251), where d(omega) must be integrable
- Book says: d(d(omega)) = 0 for every form. Definition 11.20 (p. 241, PDF 247) asks only that the coefficients be differentiable functions.
- Why we doubt it: The first derivative of a differentiable function need not be differentiable, so the second d may not exist. Equality of mixed partial derivatives also needs more than one derivative.
- Please search for: Any statement in Chapter 11 that "differentiable" means smooth, infinitely differentiable, or as often as needed; any mention of equality of mixed partial derivatives; the wording around Definition 11.24 (p. 244, PDF 250), which says "smooth manifold".
- What would change our mind: A convention that differentiable means at least twice continuously differentiable.
- Verdict: unstated assumption. Definition 11.20 (p. 241, PDF 247) asks only for differentiable coefficients, and we found no convention that differentiable means more. Page 224 (PDF 230) shows that the author knows mixed partial derivatives need continuity. Twice continuously differentiable coefficients are enough. For the integral theorems on pp. 244-245, coefficients that are continuously differentiable near the region are enough; these are now proved with that condition.

## Kinsey-008: Wrong variable in Green's Theorem
- Status: closed
- Round: 1
- Where: Theorem 11.27, printed p. 244, PDF p. 250
- Also affects: none
- Book says: The double integral contains the x-derivative of P.
- Why we doubt it: Green's Theorem needs the y-derivative of P. With P = y and Q = 0 on the unit square, the line integral is -1 but the printed double integral is 0.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. Misprint: the next display on the same page uses the y-derivative. The corrected theorem is proved for regions between one outer and finitely many inner piecewise smooth simple closed curves.

## Kinsey-009: Shifted index in the chain homotopy formula
- Status: closed
- Round: 1
- Where: Lemma 8.17, printed p. 182, PDF p. 188
- Also affects: none
- Book says: The formula for k-cells uses G with index k+1 followed by the boundary, plus G with index k after the boundary.
- Why we doubt it: Those maps act on (k+1)-cells, not k-cells.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. Misprint: the proof of Theorem 8.18 on the same page uses the indices k and k-1, which are right.

## Kinsey-010: Last step of the proof of Theorem 8.18
- Status: closed
- Round: 1
- Where: End of the proof of Theorem 8.18, printed p. 182, PDF p. 188
- Also affects: none; the theorem itself is correct and proved
- Book says: The two images of any k-cell are homologous, and so are the two images of any chain.
- Why we doubt it: This is true only for cycles. For the identity of an interval and the map shrinking it to its left end, the two images of the edge do not differ by a boundary.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. The boundary term vanishes only when the chain is a cycle, which is the only case the theorem needs.

## Kinsey-011: Wrong dimension in the definition of boundary
- Status: closed
- Round: 1
- Where: Definition 6.6, printed p. 121, PDF p. 127
- Also affects: none
- Book says: The boundary of a k-cell is the k-chain consisting of its (k-1)-cells.
- Why we doubt it: A combination of (k-1)-cells is a (k-1)-chain.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. Misprint: Exercise 6.4 (p. 124, PDF 130) has the boundary going from k-chains to (k-1)-chains.

## Kinsey-012: Wrong dimension for the ball in the index construction
- Status: closed
- Round: 1
- Where: Definition 11.5, printed p. 227, PDF p. 233
- Also affects: the setting of Theorem 11.6 on the same page; that theorem is proved with the right dimension
- Book says: A region in (n+1)-space equivalent to the n-dimensional ball, with boundary the n-sphere.
- Why we doubt it: The n-sphere is the boundary of the (n+1)-ball.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. Misprint: Exercise 11.10 on the same page says (n+1)-ball.

## Kinsey-013: The halving line or plane is not unique
- Status: closed
- Round: 1
- Where: Proof of Theorem 2.36, printed p. 35, PDF p. 41
- Also affects: proof of Theorem 10.13, printed p. 207, PDF p. 213; both theorems are correct and proved
- Book says: Choose a halving position for A in each direction; the resulting function is continuous and behaves well when the direction is reversed.
- Why we doubt it: Theorem 2.36 (p. 34, PDF 40) says the sets need not be connected, and so does the text before 10.13 (p. 206, PDF 212). If A is in two separated pieces of equal size, a whole interval of positions may halve it, and an arbitrary choice need not be continuous or match under reversal.
- Please search for: Nothing needed.
- What would change our mind: A rule for choosing the position, such as the middle of the interval.
- Verdict: error. Gap in both proofs: no rule for choosing is given. Taking the middle of the interval of halving positions repairs the argument.

## Kinsey-014: Distance to a closed set is not the same at opposite points
- Status: closed
- Round: 1
- Where: Proof of Corollary 10.11, printed p. 206, PDF p. 212
- Also affects: none; the corollary itself is correct and proved
- Book says: Since f_i is a distance function, f_i(y) = f_i(-y) for any point y.
- Why we doubt it: If the closed set is one point, that point has distance 0 and its opposite has distance 2.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. The sentence is false and not needed: the proof goes on to get one suitable y from Corollary 10.10.

## Kinsey-015: Wrong endpoints for the second homotopy
- Status: closed
- Round: 1
- Where: Proof of Theorem 9.10, printed p. 193, PDF p. 199
- Also affects: none; the theorem itself is correct and proved
- Book says: The homotopy g between the second pair of paths satisfies g_t(0) = x and g_t(1) = y, the same endpoints as the homotopy f between the first pair.
- Why we doubt it: The second path starts where the first one ends, so g_t(0) must be y, and g_t(1) is a third point z.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. Misprint copied from the line for f.

## Kinsey-016: The k-skeleton leaves out lower-dimensional cells
- Status: closed
- Round: 1
- Where: Note on the k-skeleton, near Definition 4.4, printed p. 58, PDF p. 64
- Also affects: none known
- Book says: K_k is the set of k-cells of K. K_k is a k-complex, and K is the union of K_1, ..., K_n.
- Why we doubt it: A complex must contain the faces of its cells, so a set of edges without their endpoints is not a complex. The union also starts at 1 and so leaves out the vertices.
- Please search for: Every later use of "skeleton" or K_k, and whether it means cells of dimension exactly k or at most k; any correction to the union starting at 1.
- What would change our mind: Nothing would make the printed note true as it stands, but later uses would tell us which repair the author intended.
- Verdict: error. The next sentence of the book needs each skeleton to be a complex, which requires cells of dimension at most k, and the union has to start at 0.

## Kinsey-017: What the tree table counts
- Status: closed
- Round: 1
- Where: Table 5.1, printed p. 92, PDF p. 98
- Also affects: none known
- Book says: The table gives the numbers of topologically different trees for each number of vertices: 1, 1, 1, 2, 3, 6, 11, 23.
- Why we doubt it: These are the numbers of different trees as graphs. Two different six-vertex trees can be the same topological space, because a vertex in the middle of an edge is invisible to topology. So there are fewer than six topological types with six vertices.
- Please search for: What "topologically different", "topologically equivalent", "isomorphic" or "the same graph" means in Chapter 5; whether a vertex of degree two counts as part of the structure; the wording of Exercise 5.2.
- What would change our mind: A definition under which topologically equivalent graphs must have matching vertices.
- Verdict: error. The proof of Theorem 5.7 (p. 95, PDF 101) uses topological equivalence to mean homeomorphism. The numbers in the table count trees up to graph isomorphism. With six vertices there are fewer than six topological types.

## Kinsey-018: Loop edges are not intervals
- Status: closed
- Round: 1
- Where: Text before Definition 6.1, printed p. 117, PDF p. 123
- Also affects: none known
- Book says: An edge is by definition homeomorphic to [0,1].
- Why we doubt it: The torus example next to it has edges whose two ends are the same point. Such an edge is a circle, which is not homeomorphic to an interval.
- Please search for: The definition of a cell and of a 1-cell in Chapter 4; any distinction between an edge before gluing and after gluing; whether "cell" means the open cell; any remark about loops.
- What would change our mind: A definition that makes "edge" mean the edge before gluing.
- Verdict: error. The torus edges are called 1-cells and form loops (p. 123, PDF 129). An edge is the image of an interval whose two ends may be glued together. The orientation argument still works.

## Kinsey-019: Vertex values alone do not determine a simplicial function
- Status: closed
- Round: 1
- Where: Text on simplicial functions, printed p. 151, PDF p. 157
- Also affects: none known
- Book says: It suffices to determine what the function does to each of the vertices.
- Why we doubt it: This needs the function to be linear on each simplex. On [0,1], the maps x and x squared agree at both vertices and send the edge onto the edge, but they are different functions.
- Please search for: Whether a simplicial function is required to be linear or affine on each simplex; "extend linearly" or "barycentric" in Chapters 7 and 8; whether the sentence is only about the effect on chains.
- What would change our mind: A definition with linearity built in, or wording that limits the sentence to chains.
- Verdict: unstated assumption. Neither Definition 7.1 (p. 146, PDF 152) nor p. 151 (PDF 157) asks for linearity on simplices. The vertex values fix the image simplex and the effect on chains, which is all that the later proofs use.

## Kinsey-020: Are all cellular functions chain functions?
- Status: closed
- Round: 1
- Where: Text after Definition 7.11, printed pp. 156-157, PDF pp. 162-163
- Also affects: the claim there that Theorem 7.8 holds for all cellular functions
- Book says: For triangulable cell complexes, each cell is a sum of simplices with signs, and cellular functions are easily seen to be chain functions.
- Why we doubt it: A cell may cover its image more than once. The projective plane, made from a disc by gluing opposite rim points, maps onto an ordinary disc by squaring complex numbers. Each cell goes onto one cell and the rim edge is not repeated, but the boundary of the first disc is twice its edge and the boundary of the second is once its edge. No choice of signs +1 or -1 makes the boundary formula work.
- Please search for: The exact definition of a cellular function; whether it must be one-to-one on the inside of each cell or may send a cell to a lower-dimensional one; how f(C) is defined for a chain C; any mention of degree or multiplicity; later uses of this claim.
- What would change our mind: A definition requiring cellular functions to be one-to-one on the inside of each cell, or to be simplicial after subdivision.
- Verdict: error. Definitions 7.1 and 7.2 (pp. 146 and 148, PDF 152 and 154) do not ask for injectivity and do not record multiplicity. The claim holds when the function is simplicial on a subdivision and the image assigned to each cell agrees with the image of its simplices.

## Kinsey-021: Mesh of a subdivided equilateral triangle
- Status: closed
- Round: 1
- Where: Exercise 8.7, printed p. 177, PDF p. 183
- Also affects: none known
- Book says: For an equilateral triangle, the mesh of the first subdivision is 2/3 of the original mesh.
- Why we doubt it: With side 1, the longest new edge goes from a vertex to the center and has length 1/sqrt(3), about 0.577, not 0.667.
- Please search for: Nothing needed.
- What would change our mind: A different definition of mesh from Definition 8.9 on the same page.
- Verdict: error. The center is 2/3 of the way along the median, but the median is shorter than the side. The right factor is 1/sqrt(3).

## Kinsey-022: Overall sign of the triangulated prism
- Status: closed
- Round: 1
- Where: Displays for the prism on a 2-simplex and on an n-simplex, printed p. 179, PDF p. 185
- Also affects: Exercise 8.8(2), printed p. 180, PDF p. 186
- Book says: The prism on a 2-simplex is a sum of three tetrahedra with signs +, -, +, and in general the k-th term has sign (-1)^k. Exercise 8.8(2) asks for boundary = top - bottom - sides.
- Why we doubt it: With those signs the top triangle appears with coefficient -1, so the boundary has the bottom and top the wrong way round.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. All signs in the two displays must be reversed. The display for the prism on an edge, on the same page, already has the right signs and disagrees with the general formula for n = 1.

## Kinsey-023: Exercise 6.6 points to an exercise with no complex
- Status: closed
- Round: 1
- Where: Exercise 6.6, printed p. 125, PDF p. 131
- Also affects: none
- Book says: Find the cycles and boundaries for the complex of Exercise 6.1.
- Why we doubt it: Exercise 6.1 (p. 120, PDF 126) only says to prove Theorem 6.4. It contains no complex. Exercise 6.2 does, so it is probably the one meant.
- Please search for: Other references to Exercises 6.1, 6.2 or 6.6, especially in Section 6.2 or any hints or solutions; any other wrong exercise references that suggest the exercises were renumbered.
- What would change our mind: A later passage showing which complex is meant.
- Verdict: error. Exercise 6.1 (p. 120, PDF 126) asks for a proof of Theorem 6.4 and has no complex. The Klein bottle complex of Exercise 6.2, Figure 6.9 (p. 123, PDF 129), is the likely target, but nothing in the book confirms it.

## Kinsey-024: Open rectangles written with closed bounds
- Status: closed
- Round: 1
- Where: Formula for the rectangular neighborhoods, printed p. 39, PDF p. 45
- Also affects: Exercise 3.6, printed p. 40, PDF p. 46
- Book says: The neighborhood is called an open rectangle, but its formula uses "less than or equal to".
- Why we doubt it: A rectangle that includes its edges is not open, so these sets do not give the usual topology asked for in Exercise 3.6.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. Misprint: the text says "open rectangle", so strict inequalities are meant.

## Kinsey-025: Index set of the cover of (0,1)
- Status: closed
- Round: 1
- Where: Example after Exercise 3.15, printed p. 44, PDF p. 50
- Also affects: none; (0,1) is still not compact
- Book says: The intervals (1/n, 1), for n in Z, cover (0,1) and have no finite subcover.
- Why we doubt it: For n = 0 the interval is undefined, and for n = -1 the single interval (-1, 1) already covers (0,1).
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. The index n must run over the positive integers.

## Kinsey-026: Two definitions of independent that are not equivalent
- Status: closed
- Round: 1
- Where: Definition A.5(2), printed pp. 250-251, PDF pp. 256-257
- Also affects: none; the results that follow work with the second form
- Book says: A set is independent if no element is a combination of the others; another way of saying this is that only zero coefficients give a zero sum.
- Why we doubt it: In the group with two elements, the set holding only the nonzero element a passes the first test but fails the second, since 2a = 0. In the integers, {2, 3} does the same: neither is a multiple of the other, but 3*2 - 2*3 = 0.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. The second form is the one the book needs: p. 251 says the basis of Z/2 has no elements, but under the first form {a} would be a basis too, with a different number of elements.

## Kinsey-027: Exactly one flow line through each point
- Status: closed
- Round: 1
- Where: Text after Figures 11.3 and 11.4, printed p. 222, PDF p. 228
- Also affects: none known
- Book says: By the existence and uniqueness theorems there is exactly one path through each point where the vector field is not zero.
- Why we doubt it: Definition 11.1 (p. 221, PDF 227) asks only that a vector field be continuous. That gives existence but not uniqueness: a continuous field that is never zero can have two different flow lines through one point.
- Please search for: Any statement in Chapter 11 that vector fields are differentiable or smooth, or that only such fields are considered; the exact conditions attached to the existence and uniqueness theorems.
- What would change our mind: A standing assumption that vector fields are differentiable with continuous derivatives.
- Verdict: unstated assumption. Definition 11.1 (p. 221, PDF 227) asks only for continuity, and we found no smoothness convention in the chapter. Continuous derivatives are enough.

## Kinsey-028: Sign in the caption of Figure 11.4
- Status: closed
- Round: 1
- Where: Caption of Figure 11.4, printed p. 222, PDF p. 228
- Also affects: none
- Book says: Figure 11.4 is the phase portrait of (x^2 - 1, 2xy).
- Why we doubt it: Page 223 (PDF 229) says Figure 11.4 shows the field of Figure 11.2, which is (1 - x^2, 2xy).
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. Misprint: the arrows on the central axis point right between x = -1 and x = 1, which matches 1 - x^2.

## Kinsey-029: Closeness at vertices does not give closeness everywhere
- Status: closed
- Round: 1
- Where: Text leading to simplicial approximation, printed p. 175, PDF p. 181
- Also affects: none known
- Book says: f will be reasonably close to g if f(v) is close to g(v) for each vertex v.
- Why we doubt it: A continuous f can agree with g at every vertex and still be far from it in the middle of an edge.
- Please search for: Whether the sentence assumes a fine subdivision or small mesh; whether the passage is described as informal; whether any later proof uses it in this form.
- What would change our mind: Context saying the simplices are small enough, or that this is only motivation. In the second case we would drop it from the errata.
- Verdict: our misreading. The sentence is motivation. Definition 8.8 (p. 176, PDF 182) then replaces it with an exact condition on stars, and no proof uses the informal sentence. Our ledger now records what it does say: closeness at the vertices is enough when f varies little on each simplex.

## Kinsey-030: Similar figures can have equal lengths
- Status: closed
- Round: 1
- Where: Text on similarity, printed p. 4, PDF p. 10
- Also affects: none
- Book says: Similar figures will not have equal lengths.
- Why we doubt it: A similarity may have scale factor 1. Congruent figures are similar and have equal lengths.
- Please search for: Nothing needed.
- What would change our mind: A convention that similar figures must have different sizes.
- Verdict: error. "Will not" should be "need not". Lengths differ exactly when the scale factor is not 1.

## Kinsey-031: The zero vector has no direction
- Status: closed
- Round: 1
- Where: Radial map of the open ball, printed p. 25, PDF p. 31
- Also affects: none
- Book says: The direction of x is x divided by its length, for x in the open unit ball.
- Why we doubt it: At x = 0 the formula divides by zero, and the ball contains 0.
- Please search for: Nothing needed.
- What would change our mind: A sentence excluding x = 0 from the formula.
- Verdict: edge case. Use the formula for x not 0. The map itself is defined separately at 0, so the result is unaffected.

## Kinsey-032: The closed bounded example is the subset, not the whole space
- Status: closed
- Round: 1
- Where: Example after the Heine-Borel discussion, printed p. 45, PDF p. 51
- Also affects: none
- Book says: The space of finite sequences is given as the closed and bounded space that is not compact.
- Why we doubt it: The whole space is not bounded. The set that is closed, bounded and not compact is the subset A of coordinate vectors.
- Please search for: Nothing needed.
- What would change our mind: A reading in which the sentence refers to A.
- Verdict: error. The sentence should name the subset A.

## Kinsey-033: Two open sets in the finite-complement topology
- Status: closed
- Round: 1
- Where: Finite-complement topology, printed p. 46, PDF p. 52
- Also affects: none
- Book says: Any two open sets have infinitely many elements in common.
- Why we doubt it: The empty set is open and has no elements in common with anything.
- Please search for: Nothing needed.
- What would change our mind: A convention that open sets in this passage are non-empty.
- Verdict: edge case. Say "any two non-empty open sets". The argument on the page uses only non-empty ones.

## Kinsey-034: Vertex and edge counts for Figure 5.2(a)
- Status: closed
- Round: 1
- Where: Text describing Figure 5.2(a), printed p. 92, PDF p. 98
- Also affects: none
- Book says: Figure 5.2(a) has v = 7 and e = 6.
- Why we doubt it: The drawing has eight spokes, so v = 9 and e = 8.
- Please search for: Nothing needed.
- What would change our mind: A different drawing in another printing.
- Verdict: error. The counts do not match the drawing. The conclusion v - e = 1 holds for both. The counts given for Figure 5.2(d) are right.

## Kinsey-035: A cycle need not be one loop
- Status: closed
- Round: 1
- Where: Text on 1-cycles, printed p. 130, PDF p. 136 (discussion starts on printed p. 128, PDF p. 134)
- Also affects: none
- Book says: If the boundary of a 1-chain C is zero, then C must form a loop.
- Why we doubt it: Two separate loops added together also have zero boundary, and they do not form one loop.
- Please search for: Nothing needed.
- What would change our mind: A statement that C is a single path of edges.
- Verdict: error. C is a sum of loops, possibly in different places. We proved that the 1-cycles are exactly the sums of closed walks.

## Kinsey-036: Order three needs a 2-chain, not one 2-cell
- Status: closed
- Round: 1
- Where: Text on torsion, printed p. 140, PDF p. 146
- Also affects: none
- Book says: If 3a is zero in homology, there must be a 2-cell whose boundary is 3a.
- Why we doubt it: By definition 3a must be the boundary of a 2-chain. That chain may be a combination of several cells, none of which has boundary 3a.
- Please search for: Nothing needed.
- What would change our mind: A convention that the complex has only one 2-cell.
- Verdict: error. "2-cell" should be "2-chain".

## Kinsey-037: A continuous function from a connected space must be onto for this argument
- Status: closed
- Round: 1
- Where: Text before the definition of cellular functions, printed p. 146, PDF p. 152
- Also affects: none
- Book says: A continuous function cannot send a connected space to a disconnected one.
- Why we doubt it: A constant function into a disconnected space is continuous. Only the image must be connected.
- Please search for: Nothing needed.
- What would change our mind: The word "onto" in the sentence or just before it.
- Verdict: error. The function must be onto.

## Kinsey-038: Caption of Figure 7.7 calls a discontinuous function cellular
- Status: closed
- Round: 1
- Where: Caption of Figure 7.7, printed p. 147, PDF p. 153
- Also affects: none
- Book says: The caption calls the function shown a cellular function.
- Why we doubt it: The function is not continuous, and Definition 7.1 requires continuity. Page 148 (PDF 154) says such functions are not permitted.
- Please search for: Nothing needed.
- What would change our mind: A wider meaning of "cellular" in the caption.
- Verdict: error. The caption should say that the function is not cellular. The text on p. 148 is right.

## Kinsey-039: The empty space covers everything
- Status: closed
- Round: 1
- Where: Text after Definition 7.15, printed pp. 162-163, PDF pp. 168-169
- Also affects: none
- Book says: The base of a covering space has the quotient topology from the covering map.
- Why we doubt it: The definition does not exclude an empty covering space. That map is not onto, so it is not a quotient map.
- Please search for: Nothing needed.
- What would change our mind: A convention that every point has at least one sheet over it.
- Verdict: edge case. Require the covering space to be non-empty. The map is then onto, because the base is connected.

## Kinsey-040: The only 0-cycle
- Status: closed
- Round: 1
- Where: Homology of the projective plane, printed p. 166, PDF p. 172
- Also affects: none
- Book says: The only 0-cycle in L is R.
- Why we doubt it: Every integer multiple of R is also a 0-cycle.
- Please search for: Nothing needed.
- What would change our mind: A convention that only generators are listed.
- Verdict: error. R is the only vertex, and it generates the 0-cycles.

## Kinsey-041: Probability that a vertex lands on a vertex
- Status: closed
- Round: 1
- Where: Text before simplicial approximation, printed p. 174, PDF p. 180
- Also affects: none
- Book says: The probability is zero that a vertex v lands exactly on a vertex.
- Why we doubt it: No probability is defined. If the image of v always lands on one endpoint, the probability is one.
- Please search for: Nothing needed.
- What would change our mind: A description of how the function is chosen.
- Verdict: unstated assumption. The claim holds when no single point is hit with positive probability, because a complex has at most countably many vertices here. Nothing later depends on it.

## Kinsey-042: Continuity in each variable separately
- Status: closed
- Round: 1
- Where: Definition 9.1(3), printed p. 184, PDF p. 190
- Also affects: none
- Book says: The functions f_t are to be continuous in x and continuous in t.
- Why we doubt it: Separate continuity in each variable does not give a continuous F on X x I, which the next paragraph uses.
- Please search for: Nothing needed.
- What would change our mind: A statement that the two conditions mean joint continuity.
- Verdict: error. Ask that F(x,t) = f_t(x) be continuous on X x I.

## Kinsey-043: Homology of spheres and balls in degree zero
- Status: closed
- Round: 1
- Where: Text before the retraction argument, printed pp. 199-200, PDF pp. 205-206
- Also affects: none
- Book says: H_n(S^n) is infinite cyclic and H_n(B^(n+1)) is zero.
- Why we doubt it: For n = 0 the sphere is two points and the ball is an interval. The groups then have ranks two and one.
- Please search for: Nothing needed.
- What would change our mind: A restriction to n at least 1, or the use of reduced homology.
- Verdict: edge case. Take n at least 1. The case n = 0 follows from connectedness.

## Kinsey-044: The ray may meet the sphere twice
- Status: closed
- Round: 1
- Where: Construction in the proof of the Brouwer theorem, printed p. 200, PDF p. 206
- Also affects: none
- Book says: The ray from f(x) through x meets the sphere in a unique point.
- Why we doubt it: If f(x) is on the sphere, the ray starts at a point of the sphere and usually meets it again.
- Please search for: Nothing needed.
- What would change our mind: A statement that the starting point is not counted.
- Verdict: edge case. Take the last point of the ray on the sphere, which is at or beyond x. It is unique and the proof then works.

## Kinsey-045: Going round the circle and back
- Status: closed
- Round: 1
- Where: Proof of the antipodal theorem, printed p. 205, PDF p. 211
- Also affects: none
- Book says: A loop that goes all the way around the circle is a nonzero multiple of the generator.
- Why we doubt it: A loop can go once around and then back. It covers the circle but is zero in homology.
- Please search for: Nothing needed.
- What would change our mind: Words saying that the loop never turns back.
- Verdict: error in the proof only. What works is that the endpoints of the half loop are opposite, so its total turning is an odd multiple of a half circle. The theorem is correct.

## Kinsey-046: A contour line can be more than one flow line
- Status: closed
- Round: 1
- Where: Text on potential functions, printed p. 223, PDF p. 229
- Also affects: none
- Book says: The contour lines of the height function are the flow lines.
- Why we doubt it: A contour can have several separate pieces, or branches that cross where the gradient is zero. Neither is one flow line.
- Please search for: Nothing needed.
- What would change our mind: A restriction to connected contours with nonzero gradient.
- Verdict: error. Each flow line stays in one contour, and for a height with continuous second derivatives every contour is a union of flow lines.

## Kinsey-047: The height function must be differentiable
- Status: closed
- Round: 1
- Where: Islands, printed pp. 231-232, PDF pp. 237-238
- Also affects: the results on p. 232 that use this field: Exercise 11.15, the index of peaks, pits and passes, the count after it, and Exercise 11.17. They are proved with this condition.
- Book says: A continuous height function h gives the vector field (dh/dy, -dh/dx), which is tangent to the coast.
- Why we doubt it: A continuous function need not have derivatives, and if they are both zero at a point of the coast the vector is zero there.
- Please search for: Nothing needed.
- What would change our mind: A standing assumption that h is smooth.
- Verdict: unstated assumption. Ask for continuous first derivatives that are not both zero on the coast.

## Kinsey-048: Base point of the circle parameter
- Status: closed
- Round: 1
- Where: Example after the definition of a smooth map, printed p. 234, PDF p. 240
- Also affects: none
- Book says: A small interval around 1 is used for the map t -> (cos(pi t), sin(pi t)) at the point (1,0).
- Why we doubt it: At t = 1 the map gives (-1,0). The point (1,0) comes from t = 0.
- Please search for: Nothing needed.
- What would change our mind: A different formula for the map.
- Verdict: error. Use an interval around 0.

## Kinsey-049: Changing the order of integration
- Status: closed
- Round: 1
- Where: Text after Theorem 11.22, printed p. 242, PDF p. 248
- Also affects: none
- Book says: Changing the order of a double integral gives the opposite orientation.
- Why we doubt it: For a continuous function the two iterated integrals are equal. No sign appears.
- Please search for: Nothing needed.
- What would change our mind: A statement that "order" means the order of dx and dy in the form.
- Verdict: error. The sign changes when dx and dy are exchanged in the form, not when the order of integration changes.

## Kinsey-050: The boundary does not record how cells are glued
- Status: closed
- Round: 1
- Where: Text on the boundary of a 2-cell, printed p. 128, PDF p. 134
- Also affects: none
- Book says: The boundary tells how the cells are glued together.
- Why we doubt it: Different gluing words can have the same boundary sum.
- Please search for: Nothing needed.
- What would change our mind: A reading of the sentence as motivation.
- Verdict: our misreading. The sentence is motivation and no later argument recovers the gluing from the boundary. Our ledger now records what the boundary does tell: how many more times each edge is followed forwards than backwards.

## Kinsey-051: Not very many homomorphisms
- Status: closed
- Round: 1
- Where: Text on homomorphisms, printed p. 161, PDF p. 167
- Also affects: none
- Book says: There are not very many different homomorphisms of finitely generated abelian groups.
- Why we doubt it: There are infinitely many homomorphisms from the integers to the integers.
- Please search for: Nothing needed.
- What would change our mind: A reading of the sentence as informal.
- Verdict: our misreading. The sentence is informal and does not claim a finite number. Our ledger now records a precise version: the group of homomorphisms is itself finitely generated.

## Kinsey-052: Solving for the contour lines
- Status: closed
- Round: 1
- Where: Contours of Figure 11.5, printed p. 224, PDF p. 230
- Also affects: none
- Book says: The other contour lines are found by dividing by 1 - x^2.
- Why we doubt it: Division loses the lines x = 1 and x = -1 of the zero contour.
- Please search for: Nothing needed.
- What would change our mind: The zero contour being treated separately.
- Verdict: our misreading. The sentence before treats the zero contour, so this one is about k not 0, where nothing is lost. Our ledger now records that case.

## Kinsey-053: A sentence about even-sided polygons breaks off
- Status: closed
- Round: 1
- Where: text after Figure 4.28, printed p. 70, PDF p. 76, last line; continues at the top of printed p. 71, PDF p. 77
- Also affects: none
- Book says: "Indeed, any even-sided polygon with the edges identified in" and then, on the next page, a new paragraph on Figure 4.29.
- Why we doubt it: The end of the sentence is missing from our scan. It probably says that identifying the edges in pairs gives a surface. We can prove that, but we do not want to guess the wording.
- Please search for: the full sentence; any condition on the pairs (direction, adjacency); any later place that refers back to this remark.
- What would change our mind: a source with the complete sentence. If it says more than "a surface" or "a compact connected surface", we need to prove that too.
- Verdict: error. The sentence is incomplete in the first printing, and the reply found no other source with the missing words. The lower margin of p. 70 is blank, so nothing is cut off by the scan. We prove the likely content, that such a polygon gives a compact connected surface (polygon_surface), but the record of the sentence stays open because we cannot say what it claims.

## Kinsey-054: References to the pictures of opposing and twisted pairs are swapped
- Status: closed
- Round: 1
- Where: text before Step 3 and captions of Figures 4.48 and 4.49, printed p. 81, PDF p. 87
- Also affects: none
- Book says: A twisted pair is shown in Fig. 4.48 and an opposing pair in Fig. 4.49. The captions say "Opposing pair" for 4.48 and "Twisted pair" for 4.49.
- Why we doubt it: The text and the captions contradict each other. The Home PC noticed this in its reply to Kinsey-053.
- Please search for: Nothing needed.
- What would change our mind: Nothing; both are on the same page.
- Verdict: error. The two references in the text are swapped. The definitions by direction are clear, so no statement changes.

## Kinsey-055: Printed lists with a chord between boundary vertices
- Status: closed
- Round: 1
- Where: Exercise 4.21, lists (1), (2) and (4), printed p. 89, PDF p. 95
- Also affects: Exercise 5.14, printed p. 108, PDF p. 114, which uses the same lists
- Book says: "Classify the following surfaces with boundary." Definition 4.16(3), printed p. 87, PDF p. 93, forbids an edge off the boundary with both ends on it.
- Why we doubt it: Lists (1), (2) and (4) have such edges: DI and EI in list (1), for example AD in list (2), for example BH in list (4). As printed they are not triangulated surfaces with boundary in the sense of Definition 4.16. List (3) has no such edge.
- Please search for: Nothing needed.
- What would change our mind: A passage that lets a list be subdivided before the definition is applied.
- Verdict: our misreading. The text after Figure 4.59 (p. 87) says that triangles may have to be divided to satisfy condition (3), and the proof of Theorem 4.17 starts with that step. Exercise 4.21 refers to "the entire process of Theorem 4.17", so its lists are the input and need not satisfy (3) yet. The question is about the surface, which subdividing does not change. Our proofs of both exercises do not use condition (3) and stand. Our note said that all four lists fail it; that was wrong for list (3) and is corrected.

## Kinsey-056: The average number of sides on a surface in two pieces
- Status: closed
- Round: 1
- Where: Lemma 5.20, printed p. 110, PDF p. 116
- Also affects: none. Theorems 5.22 and 5.23 are about connected surfaces and are proved without this lemma.
- Book says: If 2e/f < N "for all complexes K on S, then N colors are enough".
- Why we doubt it: First, a side with a free end can be drawn into a country as often as one likes. This raises e and leaves f alone, so on a nonempty surface no N satisfies the hypothesis and the lemma says nothing. Second, if at least three corners must meet at each vertex, as for the maps on p. 109 (PDF 115), the hypothesis can hold, but the lemma fails for a torus with a separate sphere. There 2e/f < 6 for every such map, because each map must also cover the sphere, yet the seven hexagons on the torus need seven colors. Definition 4.5 (p. 64, PDF 70) does not ask for a connected surface, and Theorems 4.14 and 5.14 name connectedness as a separate assumption. The induction step on p. 111 (PDF 117) shrinks a country to a point; if the country fills a whole piece of S, that piece is lost.
- Please search for: Anything up to p. 110 (PDF 116) that makes "surface" mean "connected surface" by convention; "we assume" or "we consider only" connected surfaces or spaces; "all surfaces are"; "connected" near "surface" or "complex"; any limit in sections 5.4 and 5.5 on which surfaces carry maps or complexes, or on how many countries meet at a vertex.
- What would change our mind: A statement before Lemma 5.20 that surfaces are connected, or that maps are drawn only on connected surfaces.
- Verdict: error. The Home PC searched the text up to p. 110 (PDF 116), with the preface, the chapter openings and sections 5.4 and 5.5, and found no convention that surfaces are connected. The cited pages agree with our scan. Theorem 4.13 (p. 78, PDF 84) asks when a surface is connected, and its proof treats the case "If S is not connected". The closest thing to a convention is the summary on p. 90 (PDF 96), that all surfaces fall into three types. It recalls Theorem 4.14, which names connectedness, and it leaves out compactness in the same way, so it is a short form and not a convention. Page 109 (PDF 115) asks for connected countries, not a connected surface. With a connected surface and the vertex condition of Kinsey-005 the lemma is proved.

## Kinsey-057: The outer ring of the punctured disc
- Status: closed
- Round: 1
- Where: Figure 4.44 and the text before it, printed p. 78, PDF p. 84
- Also affects: none
- Book says: An infinite simplicial complex on D²(0,1), "where the rings have radius 1, 1/2, 1/3, 1/4, …". The text calls the punctured disc D²(0,1) − {0} a noncompact surface.
- Why we doubt it: D²(x,r) is the set of points at distance less than r from x, "not including the perimeter" (p. 8, PDF 14). The ring of radius 1 is the perimeter, so its corners and sides are not in the space.
- Please search for: Nothing needed.
- What would change our mind: A definition of D²(x,r) that includes the perimeter.
- Verdict: error. Page 8 (PDF 14) defines the notation D²(x,r) with a strict inequality and says in words that the perimeter is left out. Definition 4.1 (p. 56, PDF 62) uses the strict inequality again for the n-disc. With the perimeter added the printed rings do triangulate the space, but then it has a boundary and is not a surface in the sense of Definition 4.5. For the open disc the rings must also continue outward, for example with radii 2/3, 3/4, 4/5, …. The point of the figure, an infinite complex on a noncompact surface, stands.

## Kinsey-058: What is removed with the tubes
- Status: closed
- Round: 1
- Where: Proof of Theorem 11.10 and Figure 11.15, printed p. 231, PDF p. 237
- Also affects: none. Theorem 11.10 is right, and our proof does not use this step.
- Book says: In higher dimensions D′ is D without the boundaries of the solid tubes and without the discs D_i, "which is homeomorphic to the n-ball".
- Why we doubt it: If only the boundary of a tube is removed, its inside stays in D′ as a separate piece. So D′ is disconnected as soon as there is one zero.
- Please search for: Nothing needed.
- What would change our mind: A reading of the formula in which the inside of the tubes is removed too.
- Verdict: error. Misprint: the figure and the next paragraph, where the tubes are part of the boundary of D′, show that the whole tubes are meant. With the tubes and the discs removed and the closure taken, D′ is a closed ball. The claim for dimension 2 on the same page, with edges, is right as printed.

## Kinsey-059: Quarter-balls at the corners of the cube
- Status: closed
- Round: 1
- Where: text after Figure 10.21, printed p. 217, PDF p. 223
- Also affects: none. The boundary of the neighborhood is a projective plane, as the book says.
- Book says: A neighborhood of the point P made from P₁, P₂, P₃, P₄ "is built from four 1/4-balls".
- Why we doubt it: The four points are corners of the cube. A small ball around a corner meets the cube in an eighth of a ball.
- Please search for: Nothing needed.
- What would change our mind: Nothing; it follows from the shape of a cube.
- Verdict: error. Misprint for 1/8-balls. The page before (p. 216, PDF 222) says "eight 1/8-balls" for the corners of the same cube. The four triangles in Figure 10.21 are right.

## Kinsey-060: Labels of the sectors in Figure 11.12
- Status: closed
- Round: 1
- Where: Figure 11.12, printed p. 229, PDF p. 235
- Also affects: none. Theorem 11.9 and Exercise 11.12 use the right names.
- Book says: The labels under the three drawings read, from left to right, "parabolic sector", "hyperbolic sector", "elliptic sector".
- Why we doubt it: The middle drawing shows loops that leave the point and return to it, which is the elliptic type. The right one shows lines that pass the point, which is the hyperbolic type.
- Please search for: Nothing needed.
- What would change our mind: Nothing; the caption of the same figure lists them in the order parabolic, elliptic, hyperbolic.
- Verdict: error. Misprint: the two labels are exchanged. The caption is right, and so are the signs in Theorem 11.9 with these names: a dipole has two elliptic sectors and index 2, a saddle point has four hyperbolic ones and index −1.

## Kinsey-061: Finitely many sectors in Theorem 11.9
- Status: closed
- Round: 1
- Where: Theorem 11.9 (Poincaré-Bendixson), printed p. 229, PDF p. 235
- Also affects: none. Exercise 11.12 (5), printed p. 230, PDF p. 236, already has the condition.
- Book says: For an isolated critical point that is not a center or a focus, the index is 1+(e−h)/2, where e and h count the elliptic and hyperbolic sectors.
- Why we doubt it: The statement takes for granted that the point is surrounded by finitely many sectors of the three types. Being isolated does not say so, and without it e and h need not be finite numbers.
- Please search for: Nothing needed.
- What would change our mind: Nothing; the exercise that proves the theorem states the condition.
- Verdict: unstated assumption. Exercise 11.12 (5) asks for the proof when the point "has a finite number of sectors of these three types". We prove the theorem with that condition.
