# Objections: Laures and Szymik, A Basic Course in Topology

Places where the printed book appears to be wrong, or to rely on something it
does not say. Entries marked `waiting` need a search of the full text; entries
marked `closed` have a verdict and need no reply.

- Answers go in `REPLY.md`, headed `## Laures-NNN, round N`. This file is not
  edited by the responder.
- IDs are permanent. This first batch was numbered in page order; later entries
  need not be.
- Pages are given as printed page, then PDF page. The PDF page is 5 to 11 more
  than the printed page.
- Confirmed problems are written up in page order in `errata.tex`, with the
  corrected statement and the Lean names.

## Laures-001: Distance on the unit circle
- Status: closed
- Round: 1
- Where: Exercise 4, printed p. 5, PDF p. 16
- Also affects: none
- Book says: The French railway metric induces the discrete metric on the unit circle S^1.
- Why we doubt it: Two distinct points of the circle are at distance 2: either they are opposite, or the distance is |x|+|y|=2. In the discrete metric of Example 1.1.2 it would be 1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that the metric induces the discrete topology, or that it is twice the discrete metric. Scope: This sentence of the exercise only.

## Laures-002: Basis for the order topology
- Status: closed
- Round: 1
- Where: Exercise 12, printed pp. 9-10, PDF pp. 20-21
- Also affects: none
- Book says: In a linearly ordered set, the unions of the intervals a<x<b, together with the sets k<x and x<g for a smallest element k and a largest element g, form a topology.
- Why we doubt it: In a set with one element k=g, all these sets are empty. The whole space is then not a union of them.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use all sets a<x and x<b as a subbasis. Scope: The definition in this exercise. It only goes wrong for a set with one element.

## Laures-003: The empty space is not connected
- Status: closed
- Round: 1
- Where: Theorem 3.1.2, printed p. 41, PDF p. 50
- Also affects: Example 3.1.3, printed p. 42, PDF p. 51; Corollary 3.1.6, printed p. 43, PDF p. 52; Exercise 52, printed p. 46, PDF p. 55; Exercise 53, printed p. 46, PDF p. 55; Theorem 6.2.2, printed p. 105, PDF p. 113
- Book says: Connectedness is characterised by maps or subsets, every interval is connected, unions of connected subspaces that meet pairwise are connected, and every path-connected space is connected.
- Why we doubt it: Definition 3.1.1 (p. 41) requires a connected space to be non-empty. The empty set satisfies the other conditions, and it is an interval as defined in Example 3.1.3.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the space, the interval or the family is not empty. Scope: These six statements, for the empty set only.

## Laures-004: Splitting a function with Urysohn functions
- Status: closed
- Round: 1
- Where: Text after Definition 3.2.3, printed p. 48, PDF p. 57
- Also affects: The same paragraph, finitely many sets, printed p. 48, PDF p. 57
- Book says: For a real function g on X=U union V, the formula g=fg+(1-f)g decomposes g into continuous functions. The same works for finitely many open sets.
- Why we doubt it: If g is not continuous, the two parts cannot both be continuous. For finitely many sets the functions needed exist if the space is normal, but not in every space.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that g is continuous, and for finitely many sets that X is normal. Scope: These two remarks only.

## Laures-005: Distance to an empty set
- Status: closed
- Round: 1
- Where: Example 3.2.4, printed p. 48, PDF p. 57
- Also affects: none
- Book says: For any two disjoint closed subsets A and B of a metric space, f=d_A/(d_A+d_B) is a Urysohn function.
- Why we doubt it: If A or B is empty, the infimum that defines its distance function is taken over the empty set.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that A and B are not empty. Otherwise use a constant function. Scope: The formula only. The Urysohn function exists in every case.

## Laures-006: Point outside the closed set
- Status: closed
- Round: 1
- Where: Supplement on Regularity, completely regular spaces, printed pp. 52-53, PDF pp. 61-62
- Also affects: The same paragraph, subspaces of a cube, printed p. 53, PDF p. 62
- Book says: In a completely regular space, for every point x and every closed subset A there is a continuous f with f(x)=0 that is constant 1 on A.
- Why we doubt it: This is impossible if x is in A. Read literally, no non-empty space would qualify.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Require that x is not in A. Scope: The definition, and the two statements that use it: that such spaces need not be normal, and that they are the subspaces of cubes.

## Laures-007: Lebesgue number in the compactness proof
- Status: closed
- Round: 1
- Where: Proof of the theorem on compact metric spaces, printed p. 59, PDF p. 67
- Also affects: none
- Book says: If f(x) >= delta for all x, then delta is a Lebesgue number, because some U has distance at least delta from x to its complement.
- Why we doubt it: The value f(x) is a supremum and need not be attained. Every U may give a distance below delta.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use delta/2. Scope: This step only. The theorem is correct.

## Laures-008: Products with an empty factor
- Status: closed
- Round: 1
- Where: Exercise 70, printed p. 63, PDF p. 71
- Also affects: Exercise 75, each factor, printed p. 63, PDF p. 71; Exercise 75, almost all factors, printed p. 63, PDF p. 71
- Book says: If a product is sequentially compact, so is each factor. If it is locally compact, then each factor is, and almost all factors are compact.
- Why we doubt it: If one factor is empty, the product is empty and has both properties. Nothing follows about the other factors.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the factors are not empty. Scope: The direction from the product to the factors in both exercises.

## Laures-009: Extension to a compactum
- Status: closed
- Round: 1
- Where: Stone-Cech compactification, universal property, printed p. 71, PDF p. 79
- Also affects: none
- Book says: A continuous map into a compactum extends uniquely to the compactification.
- Why we doubt it: For a compact space that is not Hausdorff, such as an indiscrete pair, the extension need not be unique.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. The book uses compactum for a compact Hausdorff space, and for these the extension is unique. The statement is proved in that form.

## Laures-010: Argument of the convergent sequence
- Status: closed
- Round: 1
- Where: Section 4.5, proof for first countable spaces, printed p. 79, PDF p. 87
- Also affects: none
- Book says: The map s from {0} union {1/n} to X with s(n)=a_n and s(0)=a is continuous.
- Why we doubt it: The points of the source are 1/n, not n. Read literally, only s(1)=a_1 is given.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. It should be s(1/n)=a_n. Scope: Misprint in this line. The proof is correct.

## Laures-011: Which space is locally compact
- Status: closed
- Round: 1
- Where: Example 4.5.7, printed p. 81, PDF p. 89
- Also affects: none
- Book says: Because X is locally compact, the adjoint map can be combined with a continuous map from a compact space K to X.
- Why we doubt it: The example only assumes that X is a k-space, and such a space need not be locally compact.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Delete the reason. The composition exists for every X. Local compactness of Y is used for the adjoint. Scope: This reason only. The result is correct.

## Laures-012: Points that cannot be separated
- Status: closed
- Round: 1
- Where: Proof of the theorem on weak Hausdorff spaces, part (a), printed p. 83, PDF p. 91
- Also affects: none
- Book says: If two different points of X cannot be separated by neighbourhoods, there is an injective continuous map to X from a non-discrete space with two points.
- Why we doubt it: In a T_1 space that is not Hausdorff, some points have no disjoint neighbourhoods, but every subspace with two points is discrete.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume instead that one of the two points lies in every neighbourhood of the other. This is the failure of T_1, which is what part (a) needs. Scope: This step only. Part (a) is correct.

## Laures-013: Dimension of the projective space
- Status: closed
- Round: 1
- Where: Homogeneous coordinates, printed p. 93, PDF p. 101
- Also affects: none
- Book says: Two points (z_1,...,z_n) and (z_1',...,z_n') describe the same point in CP^n if they differ by a factor in U(1).
- Why we doubt it: With n coordinates the projective space is CP^{n-1}, as the next sentence of the book says.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace CP^n by CP^{n-1}. Scope: Misprint in this sentence.

## Laures-014: Number of linear factors
- Status: closed
- Round: 1
- Where: Symmetric products, formula for the coefficients, printed p. 95, PDF p. 103
- Also affects: none
- Book says: The coefficients c_0,...,c_n of a form of degree n are given by the product of a_ix+b_iy for i from 0 to n.
- Why we doubt it: This product has n+1 factors, so its degree is n+1. A point of the nth symmetric product has only n entries.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Let i run from 1 to n, in the formula and in the list of entries. Scope: The displayed formulas. The homeomorphism with CP^n is a separate claim, which is correct and is proved (p103_l17).

## Laures-015: Symmetric products of the real projective line
- Status: closed
- Round: 1
- Where: Warning after the symmetric products, printed p. 95, PDF p. 103
- Also affects: none
- Book says: The symmetric product SP^n(RP^1) is not homeomorphic to RP^n.
- Why we doubt it: For n=1 both spaces are RP^1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume n >= 2. Scope: This sentence only.

## Laures-016: Convexity of the empty set
- Status: closed
- Round: 1
- Where: Convex subspaces, printed p. 115, PDF p. 123
- Also affects: none
- Book says: All convex subspaces of R^n are contractible.
- Why we doubt it: The empty set is convex, but it has no point to contract to.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the subspace is not empty. Scope: This sentence only.

## Laures-017: Null-homotopic maps from the empty space
- Status: closed
- Round: 1
- Where: Exercise 102, printed p. 116, PDF p. 124
- Also affects: none
- Book says: Any two null-homotopic maps from X to Y are homotopic if and only if Y is path-connected.
- Why we doubt it: If X is empty there is only one map, for every Y.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that X is not empty. Scope: The direction that concludes that Y is path-connected.

## Laures-018: Image of a compact-open set
- Status: closed
- Round: 1
- Where: Proof about the angle map, last step, printed p. 123, PDF p. 131
- Also affects: none
- Book says: With p the exponential map, p_*M(K,U)=M(K,p(U)) because of the initial conditions.
- Why we doubt it: If K does not contain the base point, a lifted map can send K to another sheet over p(U). For K={-1} the initial conditions do not prevent this.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Prove that the inverse is continuous by lifting a continuous family of paths. Scope: This step only. The map is a homeomorphism, as stated.

## Laures-019: Translations of the torus
- Status: closed
- Round: 1
- Where: Supplement, The Automorphism Group of the Torus, printed p. 151, PDF p. 158
- Also affects: none
- Book says: The homomorphism (x,y) -> (gx,hy) maps (1,1) to (g,h).
- Why we doubt it: A homomorphism sends (1,1) to (1,1). This map is a homomorphism only if g=h=1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Call it a homeomorphism. Scope: This word only. The argument needs only a homeomorphism.

## Laures-020: Powers with a negative exponent
- Status: closed
- Round: 1
- Where: Examples 8.1.3, printed p. 156, PDF p. 163
- Also affects: none
- Book says: For n!= 0, each fibre of z -> z^n on the circle has n elements, and arcs shorter than 2 pi/n are trivialising.
- Why we doubt it: For negative n both numbers are negative.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace n by |n| in both places. Scope: This sentence, for negative n.

## Laures-021: Neighbourhood for a composite covering
- Status: closed
- Round: 1
- Where: Proof of Theorem 8.1.5, last sentence, printed p. 157, PDF p. 164
- Also affects: none
- Book says: The map f is trivial over V' and p is trivial over f^{-1}(V'). Thus fp is trivial over V.
- Why we doubt it: The argument gives this only over the smaller set V'.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace the last V by V'. Scope: Misprint in this sentence. The theorem is correct.

## Laures-022: Derivatives and smoothness of a Riemann surface
- Status: closed
- Round: 1
- Where: Riemann surfaces, condition on the derivatives, printed p. 161, PDF p. 168
- Also affects: none
- Book says: To be a smooth surface, the zero set of r may have no point where both partial derivatives of r vanish.
- Why we doubt it: This condition is not necessary. The equation y^2=0 describes a line, but both derivatives vanish on it.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that it is enough if the derivatives do not both vanish. Scope: This sentence only.

## Laures-023: Covering from a Riemann surface
- Status: closed
- Round: 1
- Where: Riemann surfaces, the projection as a covering, printed p. 161, PDF p. 168
- Also affects: none
- Book says: On the points of the curve with dr/dy!= 0, the first projection is a covering of its image.
- Why we doubt it: For y(xy-1)=0 this derivative is never zero on the curve. There are two points over each x!= 0 and one over x=0, where the second branch goes to infinity. The fibre size of a covering is locally constant.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. For a polynomial, remove whole fibres: those over the x where the degree in y drops, and those over the x with a multiple root. The projection is a covering over the remaining x. Scope: This sentence only. The general remark on branched coverings is not affected.

## Laures-024: Number of morphisms between circle coverings
- Status: closed
- Round: 1
- Where: Example 8.5.4, printed p. 175, PDF p. 182
- Also affects: none
- Book says: A morphism e_m -> e_n exists if and only if m is a multiple of n, and there are exactly n when n >= 0.
- Why we doubt it: For n=0 and m=0 the morphisms are the translations of R by integers. There are infinitely many of them, not 0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The condition should be n >= 1. Scope: The count for n=0 only.

## Laures-025: Local path-connectedness of the base
- Status: closed
- Round: 1
- Where: Proof of Theorem 8.5.6, printed p. 176, PDF p. 183
- Also affects: none
- Book says: If X is locally path-connected, then so is B.
- Why we doubt it: The book allows fibres to be empty (Examples 8.1.3). A covering that is not surjective says nothing about the part of B outside its image.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Treat points with an empty fibre separately. At the other points choose a small neighbourhood through a lift. Scope: This step only. The theorem is correct.

## Laures-026: Coverings of a simply connected space
- Status: closed
- Round: 1
- Where: Remark 8.5.10, printed p. 177, PDF p. 184
- Also affects: none
- Book says: X is simply connected if and only if it has no non-trivial coverings.
- Why we doubt it: Two copies of X form a covering of X that is not a homeomorphism, even if X is simply connected.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. We took trivial to mean a homeomorphism. In the book (Examples 9.1.3, p. 185, PDF p. 192) a trivial map is a product with a discrete fibre, and two copies of X are trivial. With this meaning the remark is correct, and we prove it for non-empty X.

## Laures-027: Changing a trivialisation
- Status: closed
- Round: 1
- Where: Text on maps into Aut(F), printed p. 185, PDF p. 192
- Also affects: none
- Book says: If F is locally compact, any continuous map B -> Aut(F) can be used to modify trivialisations.
- Why we doubt it: The modified trivialisation must be a homeomorphism. Its inverse uses the inverse maps, and these must also depend continuously on the point of B. The book does not say this about Aut(F).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the inverse maps also form a continuous family, for example by choosing the topology on Aut(F) so that inversion is continuous. Scope: This converse only. We have no example where the added condition fails.

## Laures-028: Lens spaces for zero
- Status: closed
- Round: 1
- Where: Example 9.3.4, printed p. 195, PDF p. 202
- Also affects: Remark after Exercise 126, printed p. 154, PDF p. 161
- Book says: For an integer m, the numbers exp(2 pi i p_j/m) define a free action of Z/m on S^3.
- Why we doubt it: The formula divides by m, so it makes no sense for m=0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume m!= 0. Scope: The case m=0 only. The remark after Exercise 126 calls every gluing of two solid tori a lens space. When the entry a is 0, the glued space has an infinite fundamental group, so it is not a lens space for any m!= 0. For a!= 0 the remark is proved, with weights b and 1.

## Laures-029: Ambient space of the tautological bundle
- Status: closed
- Round: 1
- Where: Example 9.4.2, printed p. 197, PDF p. 204
- Also affects: none
- Book says: The tautological bundle consists of the pairs (V,v) in G_k(R^n) x R^k with v in V.
- Why we doubt it: Here V is a subspace of R^n, so v must be a vector in R^n.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace R^k by R^n. Scope: Misprint in this display.

## Laures-030: Moebius strip as a line bundle
- Status: closed
- Round: 1
- Where: Example 9.4.2, last sentences, printed p. 197, PDF p. 204
- Also affects: none
- Book says: For k=1 and n=1, the vectors of length at most 1 in the tautological bundle form the Möbius strip.
- Why we doubt it: There is only one line in R^1. The bundle is then a single interval.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. It should be k=1 and n=2. Scope: Misprint in this sentence.

## Laures-031: Target of the lifting inclusion
- Status: closed
- Round: 1
- Where: Remark 9.5.2, printed p. 199, PDF p. 206
- Also affects: none
- Book says: A map is a fibration if and only if it has the lifting property for the inclusions of {0} x I^{n-1} union I x boundary of I^{n-1} in {0} x I^{n-1}.
- Why we doubt it: The first set is not contained in the second. It includes the sides, where the first coordinate is not 0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The larger set should be I x I^{n-1}. Scope: Misprint in this remark.

## Laures-032: Product of presheaves
- Status: closed
- Round: 1
- Where: Products of presheaves, printed p. 209, PDF p. 215
- Also affects: none
- Book says: (product M_lambda)(U)=product(M(U_lambda)).
- Why we doubt it: The family consists of presheaves M_lambda, and there is only one open set U.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The right-hand side should be product(M_lambda(U)). Scope: Misprint in this display.

## Laures-033: Category of the restricted sheaves
- Status: closed
- Round: 1
- Where: Exercise 164, printed p. 210, PDF p. 216
- Also affects: none
- Book says: The presheaf sends U to the morphisms in Sh(X) from M|U to N|U.
- Why we doubt it: The restrictions M|U and N|U are sheaves on U, not on X.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace Sh(X) by Sh(U). Scope: Misprint in this display.

## Laures-034: Stalks of the skyscraper sheaf
- Status: closed
- Round: 1
- Where: Example 10.2.3, stalks equal to M, printed p. 211, PDF p. 217
- Also affects: Example 10.2.3, all other stalks, printed p. 211, PDF p. 217
- Book says: The stalk is M at y and at the points in every open neighbourhood of y. All other stalks are singletons.
- Why we doubt it: The direction is reversed. In the space with points y and z whose open sets are the empty set, {z} and the whole space, z is in every neighbourhood of y. But its neighbourhood {z} misses y, so its stalk is a singleton.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The stalk is M at the points whose every neighbourhood contains y, which are the points in the closure of {y}. All other stalks are singletons. Scope: These two sentences. For Hausdorff spaces nothing changes.

## Laures-035: Two local sections that agree at a point
- Status: closed
- Round: 1
- Where: Proof that a sheaf is the sheaf of sections of its etale space, printed pp. 212-213, PDF pp. 218-219
- Also affects: none
- Book says: For each x choose (s_x,U_x) with s(x)=[s_x,U_x]. If z is in U_x intersect U_y, then [s_y,U_y]=s(z)=[s_x,U_x].
- Why we doubt it: The choice only controls s at x. At another point z of U_x the section s can differ from s_x.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Since s is continuous, it agrees with s_x near x. Make U_x small enough first. Scope: This step only. The map is an isomorphism, as stated.

## Laures-036: Order of the functors in the co-unit
- Status: closed
- Round: 1
- Where: Exercise 167, printed p. 214, PDF p. 220
- Also affects: none
- Book says: There is a natural transformation eps: RL -> id_D.
- Why we doubt it: The unit on the same line goes from id_C to RL, so RL is a functor from C to C. It cannot be compared with the identity of D.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace RL by LR in the co-unit. Scope: Misprint in this formula.

## Laures-037: Category in the sheafification theorem
- Status: closed
- Round: 1
- Where: Theorem 10.3.2 and the start of its proof, printed p. 214, PDF p. 220
- Also affects: none
- Book says: The morphisms in Sh(X) from the sheafification of M to N correspond to the morphisms in Sh(X) from M to N.
- Why we doubt it: M is only a presheaf, so it is not an object of Sh(X). The proof also calls M -> N a morphism of sheaves.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The second set of morphisms should be in Pr(X), and the proof should say morphism of presheaves. Scope: Misprint in the display and in the first line of the proof.

## Laures-038: Second component of a pulled-back section
- Status: closed
- Round: 1
- Where: Proof that pullback is left adjoint to direct image, printed p. 216, PDF p. 222
- Also affects: none
- Book says: A section of f^*f_*M over U is a continuous map to X x_Y |f_*M|. Its second component is a section of M over U.
- Why we doubt it: The second component has values in the stalks of f_*M at points of Y, not in the stalks of M at points of X.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Compose it with the natural map from the stalk of f_*M at f(x) to the stalk of M at x. Scope: This step only. The co-unit exists as stated.

## Laures-039: Faces of maximal simplices
- Status: closed
- Round: 1
- Where: Products of simplices, extending chains, printed p. 228, PDF p. 233
- Also affects: none
- Book says: For k < n+m, every k-simplex is the boundary of a non-degenerate (m+n)-simplex.
- Why we doubt it: The boundary of an (m+n)-simplex is not a single simplex. If k < m+n-1, the dimensions do not fit either. A degenerate simplex is not a face of a non-degenerate one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that every non-degenerate k-simplex is a face of a non-degenerate (m+n)-simplex. Scope: This sentence only.

## Laures-040: Number of extensions of a chain
- Status: closed
- Round: 1
- Where: Products of simplices, two extensions, printed p. 228, PDF p. 233
- Also affects: none
- Book says: There are exactly two such extensions of a chain to two (m+n)-simplices that intersect in the present side.
- Why we doubt it: This depends on the missing point. If the path goes straight on there, or the point is the first or the last one, there is only one extension.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. If one point is missing, there are exactly two extensions when both coordinates increase across the gap. On the outer boundary there is only one. Scope: This sentence only.

## Laures-041: Definition of a horn
- Status: closed
- Round: 1
- Where: Kan Fibrations, definition of the horn, printed p. 231, PDF p. 236
- Also affects: none
- Book says: The m-simplices of the rth horn are the order-preserving maps [m] -> [n] for which r is not in the image.
- Why we doubt it: These maps form the side opposite to the vertex r. That is the side which the next sentence removes.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Require that some vertex other than r is not in the image. Scope: The definition. Its later uses follow the geometric description.

## Laures-042: Dimension of the horn in a cube
- Status: closed
- Round: 1
- Where: Kan Fibrations, comparison with cubes, printed pp. 231-232, PDF pp. 236-237
- Also affects: none
- Book says: The inclusion of the realised horn in Delta^n is homeomorphic to {0} x I^n contained in I^n.
- Why we doubt it: The set {0} x I^n has one dimension too many. For n=1 the horn is a point, not an interval.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. It should be {0} x I^{n-1} contained in I^n. Scope: Misprint in this sentence. Its only use is the next claim, that f is a Serre fibration if and only if Sing(f) is a Kan fibration. We proved that claim another way (p236_l35). Not yet proved. The fix is what the dimensions require, but we have not proved the homeomorphism of pairs.

## Laures-043: Mapping space from a simplicial set
- Status: closed
- Round: 1
- Where: Simplicial mapping spaces, printed p. 232, PDF p. 237
- Also affects: none
- Book says: The simplicial set of maps can be realised. For locally compact sources this yields the old mapping space.
- Why we doubt it: The realisation is a CW complex. For the source a point and the target a sine space it is not even homotopy equivalent to the mapping space.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The simplicial set is the singular complex of the mapping space. Compare the two before realisation. Scope: This sentence only.

## Laures-044: Free groups taken twice
- Status: closed
- Round: 1
- Where: Chain complex of a simplicial abelian group, printed p. 234, PDF p. 239
- Also affects: none
- Book says: A simplicial abelian group A gives the complex with groups Z[A_n] and boundary the alternating sum of the maps Z[d^i].
- Why we doubt it: The groups A_n are already abelian. For A=0 this complex has the group Z in each degree, so it is not zero, although an equivalence must preserve zero.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use A_n and the maps d^i themselves. For the equivalence with chain complexes, pass to the normalised complex. Scope: This construction. The equivalence of categories is correct.

## Laures-045: Thickening a point by the empty set
- Status: closed
- Round: 1
- Where: Classifying spaces of covers, printed p. 237, PDF p. 242
- Also affects: none
- Book says: The realisation of BR_k, with U^{n+1} in degree n, is contractible.
- Why we doubt it: If U is empty, so is the realisation.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that U is not empty. Scope: This sentence only.

## Laures-046: Nerve of a cover
- Status: closed
- Round: 1
- Where: Classifying space of the category of a cover, printed p. 237, PDF p. 242
- Also affects: none
- Book says: Let U be the category of the non-empty U_I with finite I and their inclusions. Then BU_n is the set of tuples (i_0,...,i_n) whose sets have a common point.
- Why we doubt it: A simplex of this category is a chain of inclusions, not a tuple of indices. If one set is listed twice, there are two tuples of length one but only one object.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Define the simplicial set directly by the tuples. If the category is used instead, leave out the empty I; otherwise the whole space is a largest object. Scope: The displayed isomorphism. The comparison with X that follows is quoted by the book from elsewhere, and we have not proved it.
