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
- Also affects: Theorem 9.17, printed p. 197, PDF p. 203
- Book says: For a connected topological space, the fundamental group does not depend on the basepoint (9.15), and its abelianization is the first homology group (9.17).
- Why we doubt it: The proof of 9.15 begins by choosing a path between the two basepoints. Definition 3.14 (p. 43, PDF 49) defines connected by open sets, which does not guarantee such a path. A spiral together with its limiting circle is connected, but has a trivial fundamental group at one basepoint and a nontrivial one at another.
- Please search for: Any definition of "path-connected", "pathwise connected" or "arcwise connected"; any statement that spaces in Chapter 9 are path-connected, locally path-connected, surfaces or complexes; any later redefinition of "connected"; later uses of 9.15 or 9.17 and the spaces they are applied to.
- What would change our mind: A standing assumption covering Chapter 9 that makes connected spaces path-connected.
- Verdict: error. The reply found no definition of path-connected and no assumption that supplies one. The strongest candidate is Section 5.3 (p. 97, PDF 103), where all spaces are represented by finite complexes, and a connected complex is path-connected. That does not carry into Chapter 9, which assumes only that spaces are "at least Hausdorff" (p. 184, PDF 190) and says homotopy groups are defined for "any T2 space" (p. 197, PDF 203); the spiral with its limiting circle is Hausdorff. So 9.15 is false as printed. Theorem 9.17 also says "connected topological space" and fails for the same example. It is not refuted for complexes, the only spaces for which the book defines homology (p. 197, PDF 203). Checked against our scan, which is also the first printing.

## Kinsey-002: The empty set counts as connected
- Status: closed
- Round: 1
- Where: Definition 3.14, printed p. 43, PDF p. 49
- Also affects: Exercise 3.11 (p. 43, PDF 49); Theorem 4.14 (p. 79, PDF 85); Theorem 4.17 (p. 87, PDF 93); Theorem 6.20 (p. 136, PDF 142)
- Book says: A space is connected if it cannot be written as a union of two non-empty disjoint open sets.
- Why we doubt it: The empty set passes this test. It is not a one-point set (3.11), it is not a sphere or a connected sum (4.14), with or without discs removed (4.17), and its second homology group is zero (6.20).
- Please search for: Nothing needed.
- What would change our mind: A statement that spaces or surfaces are non-empty.
- Verdict: edge case. Exercise 3.12 says any subset of an indiscrete space is connected, so the empty set is allowed by the book's own usage. The four results need "non-empty".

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
- Also affects: possibly Lemma 5.20 (p. 110, PDF 116) and the results depending on Definition 5.24 (p. 113, PDF 119)
- Book says: The bound holds for any complex K on the surface S. The proof says each vertex is formed by gluing at least three polygons together.
- Why we doubt it: That is not true of every complex. The sphere made by gluing the two halves of a disc's rim together has two vertices, one edge and one face, and breaks the bound.
- Please search for: The definition of a "map" on a surface in Chapter 5; any rule that vertices of a map have at least three edges or polygons, or that vertices of degree two are removed; whether 5.20 and 5.21 are meant only for complexes that come from maps; any condition on two-sided or one-sided regions.
- What would change our mind: A definition of map or complex in Chapter 5 that requires at least three edges at every vertex.
- Verdict: error. Table 5.2 (p. 106, PDF 112) itself lists a sphere with one face, one edge and two vertices, which breaks the bound. The condition that three or more countries meet at each vertex appears only for maps, on p. 109 (PDF 115), and the lemma says any complex. Lemma 5.20 has a separate gap and stays open.

## Kinsey-006: Separation by a sphere fails in dimension one
- Status: closed
- Round: 1
- Where: Theorem 10.15, printed p. 210, PDF p. 216
- Also affects: none
- Book says: If S in n-space is equivalent to the (n-1)-sphere, its complement has two components, one bounded and one unbounded.
- Why we doubt it: For n = 1 the sphere is two points, and removing two points from the line leaves three pieces, two of them unbounded.
- Please search for: Any statement in Section 10.1 or later that n is at least 2; how the (n-1)-sphere is defined and whether the 0-sphere is ever allowed; later uses of 10.15.
- What would change our mind: A condition n >= 2 that applies to this theorem.
- Verdict: edge case. Example 6.18 (pp. 133-134, PDF 139-140) uses the 0-sphere as two points, and the theorem gives no lower bound on n. The sentence before it says "higher dimensions", so n >= 2 was probably meant.

## Kinsey-007: The second exterior derivative needs twice-differentiable functions
- Status: closed
- Round: 1
- Where: Theorem 11.23(1), printed p. 242, PDF p. 248
- Also affects: the corresponding parts of Exercise 11.25(1) and (2), printed p. 243, PDF p. 249
- Book says: d(d(omega)) = 0 for every form. Definition 11.20 (p. 241, PDF 247) asks only that the coefficients be differentiable functions.
- Why we doubt it: The first derivative of a differentiable function need not be differentiable, so the second d may not exist. Equality of mixed partial derivatives also needs more than one derivative.
- Please search for: Any statement in Chapter 11 that "differentiable" means smooth, infinitely differentiable, or as often as needed; any mention of equality of mixed partial derivatives; the wording around Definition 11.24 (p. 244, PDF 250), which says "smooth manifold".
- What would change our mind: A convention that differentiable means at least twice continuously differentiable.
- Verdict: unstated assumption. Definition 11.20 (p. 241, PDF 247) asks only for differentiable coefficients, and we found no convention that differentiable means more. Page 224 (PDF 230) shows that the author knows mixed partial derivatives need continuity. Twice continuously differentiable coefficients are enough.

## Kinsey-008: Wrong variable in Green's Theorem
- Status: closed
- Round: 1
- Where: Theorem 11.27, printed p. 244, PDF p. 250
- Also affects: none
- Book says: The double integral contains the x-derivative of P.
- Why we doubt it: Green's Theorem needs the y-derivative of P. With P = y and Q = 0 on the unit square, the line integral is -1 but the printed double integral is 0.
- Please search for: Nothing needed.
- What would change our mind: Nothing likely.
- Verdict: error. Misprint: the next display on the same page uses the y-derivative.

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
