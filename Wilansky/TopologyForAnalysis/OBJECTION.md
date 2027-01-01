# Objections: Wilansky, Topology for Analysis

Places where the printed book appears to be wrong, or to rely on something it
does not say. Entries marked `waiting` need a search of the full text; entries
marked `closed` have a verdict and need no reply.

- Answers go in `REPLY.md`, headed `## Wilansky-NNN, round N`. This file is not
  edited by the responder.
- IDs are permanent. This first batch was numbered in page order; later entries
  need not be.
- Pages are given as printed page, then PDF page. The PDF page is 20 more than
  the printed page.
- Confirmed problems are written up in page order in `errata.tex`, with the
  corrected statement and the Lean names.

## Wilansky-001: Images of an empty intersection
- Status: closed
- Round: 1
- Where: Sec. 1.1, Problem 2(c), printed p. 4, PDF p. 24
- Also affects: none
- Book says: If f is one-to-one, the image of an intersection is the intersection of the images.
- Why we doubt it: For an empty family, with the intersection taken to be the whole set, the two sides are f[X] and Y. These differ unless f is onto.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the family is not empty. Scope: This part of the problem only.

## Wilansky-002: Supremum of the empty set
- Status: closed
- Round: 1
- Where: Sec. 1.2, properties of R, printed p. 5, PDF p. 25
- Also affects: none
- Book says: Every bounded set of real numbers has a least upper bound.
- Why we doubt it: Every real number is an upper bound of the empty set, so there is no least one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the set is not empty. It is then enough that it is bounded above. Scope: This sentence only.

## Wilansky-003: Sets with one element
- Status: closed
- Round: 1
- Where: Sec. 1.2, Problem 204, printed p. 7, PDF p. 27
- Also affects: none
- Book says: The sets S x S and S can be put into one-to-one correspondence if and only if S is infinite or empty.
- Why we doubt it: They can also be put into one-to-one correspondence when S has exactly one element.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Say that S is infinite or has at most one element. Scope: This problem only.

## Wilansky-004: Intervals with reversed endpoints
- Status: closed
- Round: 1
- Where: Sec. 1.2, Problem 206, printed p. 7, PDF p. 27
- Also affects: none
- Book says: A closed interval is not the union of a disjoint countable family, with more than one member, of closed intervals.
- Why we doubt it: If [a,b] with a > b counts as an interval, it is empty and can be added to any family.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. An interval is meant to have its endpoints in order, and the problem is about nonempty pieces.

## Wilansky-005: Natural metric of the integers
- Status: closed
- Round: 1
- Where: Sec. 2.4, remark on Z, printed p. 18, PDF p. 38
- Also affects: none
- Book says: The natural metric of Z is the discrete metric.
- Why we doubt it: The natural metric gives d(0,2)=2, while the discrete metric gives 1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that both metrics give the same topology, the discrete one. Scope: This sentence only.

## Wilansky-006: Distance to the empty set
- Status: closed
- Round: 1
- Where: Sec. 2.5, Example 1, printed p. 19, PDF p. 39
- Also affects: none
- Book says: A point x is in the closure of S if and only if d(x,S)=0.
- Why we doubt it: The distance to the empty set is not defined as a real number. If it is given the value 0, the statement fails.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that S is not empty, or give the empty set infinite distance. Scope: This example, when S is empty.

## Wilansky-007: The empty space
- Status: closed
- Round: 1
- Where: Sec. 2.5, Problem 202, printed p. 21, PDF p. 41
- Also affects: Sec. 3.3, Problem 1, printed p. 37, PDF p. 57; Sec. 4.1, Problem 102, printed p. 50, PDF p. 70; Sec. 4.2, remark before Theorem 4.2.11, printed p. 55, PDF p. 75; Sec. 4.2, Problem 105, printed p. 59, PDF p. 79; Sec. 6.5, Problem 103, printed p. 107, PDF p. 127; Sec. 6.6, Problem 206, printed p. 113, PDF p. 133; Sec. 7.3, Problem 215(b), printed p. 133, PDF p. 153; Sec. 8.3, Problem 207, printed p. 151, PDF p. 171; Sec. 8.6, introduction, printed p. 160, PDF p. 180
- Book says: Statements about "a space" or "a set" that need at least one point, for example that a finite T0 space has an isolated point, or that a realcompactification is never empty.
- Why we doubt it: Each of them fails when the space is empty.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. Section 2.1, Example 8 (printed p. 11, PDF p. 31) says that the author is always thinking of a nonempty set and that some statements may not hold for the empty space. The Lean statements now assume a nonempty space.

## Wilansky-008: Either coordinate rational
- Status: closed
- Round: 1
- Where: Sec. 2.6, Problem 201(b), printed p. 25, PDF p. 45
- Also affects: none
- Book says: The set of points of the plane with either x or y in Q is zero-dimensional.
- Why we doubt it: If both coordinates may be rational, the set contains a line, so it is not zero-dimensional.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. Here "either ... or" means exactly one of the two. That version is proved.

## Wilansky-009: Indiscrete order on one point
- Status: closed
- Round: 1
- Where: Sec. 3.3, Problem 3(b), printed p. 37, PDF p. 57
- Also affects: none
- Book says: The indiscrete order is not antisymmetric.
- Why we doubt it: On a set with one point it is antisymmetric.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the set has at least two points. Scope: This sentence only.

## Wilansky-010: Adjacent words in alphabetical order
- Status: closed
- Round: 1
- Where: Sec. 3.3, Problem 107, printed p. 38, PDF p. 58
- Also affects: none
- Book says: Between any two words that do not both end in A there is another word.
- Why we doubt it: The words B and BA do not both end in A, but BA comes directly after B.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Exclude the case in which the second word is the first one followed by A. Scope: The stated condition.

## Wilansky-011: Upper bound in the index set of a filterbase
- Status: closed
- Round: 1
- Where: Sec. 3.4, net of a filterbase, printed p. 41, PDF p. 61
- Also affects: none
- Book says: For delta_1=(x_1,S_1) and delta_2=(x_2,S_2) the pair (x,S_1 intersect S_2) is a common upper bound.
- Why we doubt it: The index set uses only members of the filterbase, and S_1 intersect S_2 need not be one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Choose a member S of the filterbase inside S_1 intersect S_2 and a point x of S. Use the pair (x,S). Scope: This step only. The index set is directed, as claimed.

## Wilansky-012: Topology with added singletons
- Status: closed
- Round: 1
- Where: Sec. 3.5, Problem 103(d), printed p. 44, PDF p. 64
- Also affects: Sec. 3.5, Problem 103(e), printed p. 44, PDF p. 64; Sec. 3.5, Problem 103(f), printed p. 44, PDF p. 64
- Book says: The real line gets the Euclidean topology together with all singletons outside [0,1]. Then, for the sequences x_n=1/n, y_n=1 and z_n=1/2+1/n, the sequences x_n+y_n, -x_n and 2z_n do not converge to 1, 0 and 1.
- Why we doubt it: The points 0 and 1 keep their Euclidean neighborhoods. All three sequences still converge to these values.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Make the interval [0,1] open as well. Scope: The last three claims of the problem. The first three hold in both topologies.

## Wilansky-013: Setting the radius equal to one
- Status: closed
- Round: 1
- Where: Sec. 3.5, Problem 203(b), printed p. 45, PDF p. 65
- Also affects: none
- Book says: The criteria for continuity of multiplication by scalars stay correct if the radius eps is replaced by 1 everywhere.
- Why we doubt it: Convergence of products at zero gives some radius, not the radius 1. Take the topology on C whose least neighborhood of 0 is the unit disc with one further point z added. The products converge, but tz leaves this set for some t with |t|<1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume also that multiplication by each fixed scalar is continuous at 0. Scope: The direction from the product law to radius one.

## Wilansky-014: Test for the T0 axiom
- Status: closed
- Round: 1
- Where: Sec. 4.1, Problem 1, printed p. 49, PDF p. 69
- Also affects: none
- Book says: X is a T_0 space if and only if, for each pair x, y, whenever the complement of {x} is not a neighborhood of y, the complement of {y} is not a neighborhood of x.
- Why we doubt it: The condition says that the closure relation between points is symmetric. Two points with the indiscrete topology satisfy it.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take x != y and delete the last "not": the complement of {y} is a neighborhood of x. Scope: The stated condition.

## Wilansky-015: Nonregular topology on one point
- Status: closed
- Round: 1
- Where: Sec. 4.1, Problem 8(c), printed p. 49, PDF p. 69
- Also affects: none
- Book says: If the nonempty closed sets are those that contain a fixed point x, the space is not regular.
- Why we doubt it: If x is the only point, the space is regular.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that there is a second point. Scope: The word "not regular".

## Wilansky-016: Normal spaces from clopen pieces
- Status: closed
- Round: 1
- Where: Sec. 4.1, Problem 123, printed p. 51, PDF p. 71
- Also affects: none
- Book says: A space is normal if it is the union of subsets that are open, closed and normal.
- Why we doubt it: The separating sets chosen in two overlapping pieces need not fit together. The Lean proof builds a space that is not normal although each point has a neighborhood that is open, closed and normal.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the pieces are disjoint. Scope: This problem. Its use in Table 22 is for disjoint pieces and is correct.

## Wilansky-017: Supremum of an empty family of functions
- Status: closed
- Round: 1
- Where: Sec. 4.2, Problem 202, printed p. 60, PDF p. 80
- Also affects: none
- Book says: If u(x)=sup{g(x):g in Phi} for a family Phi of continuous real functions, then u is lower semicontinuous.
- Why we doubt it: For the empty family u=-infinity, which is not an allowed value.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that Phi is not empty. Scope: This problem only. Rechecked after the spot check, which found the scope unclear: Example 8 (Sec. 2.1, printed p. 11, PDF p. 31) is about the set X that carries the topology. On the same page, Example 7 takes a collection of open sets and treats the case of an empty union separately, so a family is not assumed to be nonempty there. Problem 202 states no such condition either. The entry stays, as a boundary case and not as a mistake in the argument.

## Wilansky-018: Extending from a dense subspace
- Status: closed
- Round: 1
- Where: Sec. 4.2, Problem 203, printed p. 60, PDF p. 80
- Also affects: none
- Book says: If Y is regular and f is not continuous, then for each dense subspace D there is a point x not in D such that f restricted to D union {x} is not continuous.
- Why we doubt it: If D=X, there is no point outside D.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that D != X. Scope: This problem only.

## Wilansky-019: Spaces with all permutations continuous
- Status: closed
- Round: 1
- Where: Sec. 4.2, Problem 206(e), printed p. 60, PDF p. 80
- Also affects: none
- Book says: Every permutation of X is continuous if and only if X has a co-alpha topology.
- Why we doubt it: Every permutation of an indiscrete space is continuous. With two points, this is not a co-alpha topology, because the singletons are not closed.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Allow the indiscrete topology as well. Scope: The direction from permutations to the topology. The corrected statement is proved (`problem_4_2_206_e_corrected`).

## Wilansky-020: Separating an empty set by distances
- Status: closed
- Round: 1
- Where: Sec. 4.3, every semimetric space is normal, printed p. 62, PDF p. 82
- Also affects: none
- Book says: For disjoint closed sets A and B the function d(x,A)/(d(x,A)+d(x,B)) separates them, because the denominator is never zero.
- Why we doubt it: If A or B is empty, the distance to it is not defined.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that both sets are nonempty. If one is empty, a constant function separates them. Scope: This step only. The theorem is correct.

## Wilansky-021: Values interchanged in a hint
- Status: closed
- Round: 1
- Where: Sec. 4.3, Problem 6, printed p. 63, PDF p. 83
- Also affects: none
- Book says: For x in the open set N take f(x)=0 and f=1 outside N. Then x in (f>0) contained in N.
- Why we doubt it: Since f(x)=0, the point x is not in (f>0).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take f(x)=1 and f=0 outside N. Scope: The hint only. The problem is correct.

## Wilansky-022: Target of a map in a hint
- Status: closed
- Round: 1
- Where: Sec. 4.3, Problem 104, printed p. 63, PDF p. 83
- Also affects: none
- Book says: With D={1/n}, X=D union {0} and Y=D\{1}, define f:X -> Y by f(0)=f(1)=0 and f(x)=x otherwise.
- Why we doubt it: The value 0 is not in Y.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take Y=X\{1}. Scope: The hint only. The conclusion of the problem is correct.

## Wilansky-023: Maps from a cofinite space
- Status: closed
- Round: 1
- Where: Sec. 5.1, Problem 208, printed p. 68, PDF p. 88
- Also affects: none
- Book says: A continuous map from an infinite cofinite space X to a T_1 space Y is constant, or X and Y are homeomorphic.
- Why we doubt it: The inclusion of N in R, both with the cofinite topology, is continuous and not constant. The two spaces have different cardinality.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that f is onto, as the hint does. Scope: This problem only.

## Wilansky-024: Cardinal arithmetic in the separability test
- Status: closed
- Round: 1
- Where: Sec. 5.3, Example 3, printed pp. 78-79, PDF pp. 98-99
- Also affects: Sec. 8.5, Problem 203, printed p. 160, PDF p. 180; Appendix, Table 22, printed p. 350, PDF p. 370
- Book says: In a separable normal space every closed discrete set is countable.
- Why we doubt it: The proof shows that a closed discrete set F satisfies 2^|F| <= 2^{aleph_0}. This does not make F countable unless 2^{aleph_0}<2^{aleph_1}, which the usual axioms of set theory do not decide.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume 2^{aleph_0}<2^{aleph_1}. The continuum hypothesis is enough. Scope: The three places where the result is stated. What the proof gives without the assumption is 2^|F| <= 2^{aleph_0}.

## Wilansky-025: Minimum on an empty compact set
- Status: closed
- Round: 1
- Where: Sec. 5.4, Problem 107, printed p. 87, PDF p. 107
- Also affects: none
- Book says: A lower semicontinuous function assumes a minimum value on every compact set.
- Why we doubt it: The empty set is compact and has no values.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the compact set is not empty. Scope: This problem only.

## Wilansky-026: Weight of a single point
- Status: closed
- Round: 1
- Where: Sec. 5.4, Problem 208(b), printed p. 88, PDF p. 108
- Also affects: none
- Book says: In a regular T_1 space, if x has a compact neighborhood, then ch x=w(x).
- Why we doubt it: In a space with one point the empty collection of open sets has intersection {x}, so w(x)=0. A local base has at least one member, so ch x=1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the space has at least two points. Scope: The equality only.

## Wilansky-027: Coordinates that determine an open set
- Status: closed
- Round: 1
- Where: Sec. 6.4, remark after Theorem 6.4.4, printed p. 99, PDF p. 119
- Also affects: none
- Book says: Let B be the finite set of factors onto which G does not project fully. If x in G, then G contains every y with y_beta=x_beta for beta in B.
- Why we doubt it: In a product of infinitely many two-point discrete spaces, let G be the set of x with x_0=x_1. It is open and closed and projects onto each factor, so B is empty. But G is not the whole product.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take x in the interior of G, and let B be the finite set of coordinates restricted by a basic neighborhood of x inside G. Scope: This remark only. Theorem 6.4.4 is correct.

## Wilansky-028: Convergence of decimal digits
- Status: closed
- Round: 1
- Where: Sec. 6.4, Problem 101, printed p. 101, PDF p. 121
- Also affects: none
- Book says: If a sequence of numbers converges, the nth digit of its terms is eventually equal to the nth digit of the limit.
- Why we doubt it: The numbers 0.09, 0.099, 0.0999 and so on converge to 0.1. Their first digit is always 0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Exclude limits whose decimal expansion ends at the digit in question or earlier. Scope: This comparison only. The problem is not affected.

## Wilansky-029: Perfect nowhere dense sets
- Status: closed
- Round: 1
- Where: Sec. 6.4, Problem 202, printed p. 102, PDF p. 122
- Also affects: none
- Book says: Every two nowhere dense perfect bounded sets in R are homeomorphic.
- Why we doubt it: The empty set is one of these sets, and it is not homeomorphic to the Cantor set.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that both sets are nonempty. Scope: This problem, when one set is empty. The corrected statement is proved (`problem_6_4_202_corrected`).

## Wilansky-030: Closed maps that are not onto
- Status: closed
- Round: 1
- Where: Sec. 6.5, Problem 212(b), printed p. 109, PDF p. 129
- Also affects: none
- Book says: Every closed map is pseudo-open.
- Why we doubt it: The inclusion of a single point in the real line is closed. Its image contains no neighborhood of the point.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the map is onto. Scope: The claim for closed maps. Open maps need no change.

## Wilansky-031: Sequential compactness of infinite subsets
- Status: closed
- Round: 1
- Where: Sec. 7.1, Problem 12, printed p. 125, PDF p. 145
- Also affects: none
- Book says: A set S is sequentially compact if and only if every infinite subset contains a convergent sequence.
- Why we doubt it: A constant sequence converges, so every set satisfies this condition.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Ask for a sequence of distinct points that converges to a point of S. Scope: The stated condition.

## Wilansky-032: Closest point of a compact set
- Status: closed
- Round: 1
- Where: Sec. 7.2, Problem 6, printed p. 129, PDF p. 149
- Also affects: none
- Book says: A compact set S has a closest point to each x not in S.
- Why we doubt it: The empty set is compact and has no points.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that S is not empty. Scope: This problem only.

## Wilansky-033: Continuous convergence from uniform convergence
- Status: closed
- Round: 1
- Where: Sec. 7.2, Problem 202(b), printed p. 130, PDF p. 150
- Also affects: none
- Book says: If f_delta -> f uniformly, then f_delta -> f continuously.
- Why we doubt it: Let every f_delta be the same discontinuous function f. The convergence is uniform, but f(x_delta) need not converge to f(x).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that f is continuous. Scope: The case of uniform convergence. The case of an equicontinuous net is correct.

## Wilansky-034: Finiteness as a property of finite character
- Status: closed
- Round: 1
- Where: Sec. 7.3, Problem 103(c), printed p. 132, PDF p. 152
- Also affects: none
- Book says: The property "finite" is not of finite character.
- Why we doubt it: If X itself is finite, all its subsets are finite and the property is of finite character.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that X is infinite. Scope: This sentence only.

## Wilansky-035: A set that is not measurable
- Status: closed
- Round: 1
- Where: Sec. 7.3, Problem 205, printed p. 133, PDF p. 153
- Also affects: none
- Book says: If A has one member from each coset of Q in R, then A intersect [0,1] is not measurable.
- Why we doubt it: The members of A can all be chosen in [2,3]. Then A intersect [0,1] is empty.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Choose A inside [0,1]. For every choice, A itself is not measurable. Scope: This sentence only.

## Wilansky-036: Empty families of topologies and empty factors
- Status: closed
- Round: 1
- Where: Sec. 7.3, Problem 213, printed p. 133, PDF p. 153
- Also affects: Sec. 7.4, Problem 108, printed p. 136, PDF p. 156
- Book says: A join of a chain of topologies keeps a map almost open, and a product is locally compact only if each factor is.
- Why we doubt it: The first fails for the empty chain, and the second when one factor is empty.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. The book forms the supremum of a nonempty collection of topologies only (printed p. 89, PDF p. 109) and products of nonempty factors only (printed p. 96, PDF p. 116).

## Wilansky-037: Two compactifications with one added point
- Status: closed
- Round: 1
- Where: Sec. 8.1, Problem 107, printed p. 141, PDF p. 161
- Also affects: none
- Book says: To get two different T_1 compactifications of a T_1 space by adding one point, let X be cofinite and compare X^+ with X union {a} in the cofinite topology.
- Why we doubt it: A cofinite space is already compact. In X^+ the new point is isolated, so X is not dense and X^+ is not a compactification.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use the real line with its usual topology as the set of old points. The interval [0,1] is closed in one extension and not in the other. Scope: The hint only. The problem is correct.

## Wilansky-038: Topology of the no-point compactification
- Status: closed
- Round: 1
- Where: Sec. 8.1, Problem 121, printed p. 143, PDF p. 163
- Also affects: Sec. 8.4, introduction, printed p. 152, PDF p. 172
- Book says: If X is a T_1 space, the no-point compactification of X at x has a smaller topology. The space is not a topological subspace of it, but is continuously embedded in it.
- Why we doubt it: Add a point x to R with its cofinite extension topology. A compact set such as [0,1] is closed in the rest of the space but not in the whole space, so the new topology is not smaller. If X is compact and Hausdorff, the two topologies are equal, so X is a topological subspace.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that compact sets in X are closed. Then the new topology is smaller, but it may be equal to the old one. In every case only the neighborhoods of x can change. Scope: Both statements.

## Wilansky-039: Connected one-point compactifications
- Status: closed
- Round: 1
- Where: Sec. 8.1, Problem 127, printed p. 143, PDF p. 163
- Also affects: none
- Book says: X^+ is connected if and only if X has no compact open subsets.
- Why we doubt it: Apart from the empty set, let the open sets of N be those that contain 0. Then {0} is compact and open, but N^+ is connected.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Say that X has no nonempty compact subset that is both open and closed. If compact sets are closed, the printed form is correct for nonempty subsets. Scope: This problem. Its use for the rational numbers is correct.

## Wilansky-040: Sequences that escape to infinity
- Status: closed
- Round: 1
- Where: Sec. 8.1, Problem 130, printed p. 143, PDF p. 163
- Also affects: none
- Book says: If X is a subspace of a hemicompact space Y and is not relatively compact, then infinity is a sequential limit point of X in X^+.
- Why we doubt it: In the topology on N whose nonempty open sets are those that contain 0, the closure of {0} is the whole space, which is not compact. But X={0} has only one point, and infinity is isolated in X^+.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that Y is Hausdorff. It is enough that points with different closures have disjoint neighborhoods. Scope: This problem only.

## Wilansky-041: Evaluation map into a square
- Status: closed
- Round: 1
- Where: Sec. 8.2, Problem 101, printed p. 145, PDF p. 165
- Also affects: none
- Book says: With f_k(x)=x/(k+x^2) for k=1,2, the evaluation map goes from R to I^2.
- Why we doubt it: The value f_1(-1)=-1/2 is not in I=[0,1].
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Add 1/2 to both functions. Scope: The target square. The map is one-to-one and not a homeomorphism, as claimed.

## Wilansky-042: Image of the evaluation map
- Status: closed
- Round: 1
- Where: Sec. 8.2, Problem 101, printed p. 145, PDF p. 165
- Also affects: none
- Book says: The same map carries R onto a simple closed curve.
- Why we doubt it: The image passes through the origin at x=0 and also approaches it as x -> infinity and as x -> -infinity. Removing the origin leaves two separate parts, while a simple closed curve without one point is connected.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that the image is a figure 8 (two tangent circles, up to homeomorphism). Scope: The words "simple closed curve". The corrected statement is proved (`problem_8_2_101_simple_corrected`).

## Wilansky-043: Normal spaces in which points need not be closed
- Status: closed
- Round: 1
- Where: Sec. 8.5, Problem 103, printed p. 158, PDF p. 178
- Also affects: Sec. 10.2, remark on finite families, printed p. 192, PDF p. 212; Sec. 14.7, Example 3, printed p. 324, PDF p. 344; Appendix, Table 7, printed p. 339, PDF p. 359
- Book says: A normal space is countably compact if and only if it is pseudocompact. Later places use this, or the closed copy of an infinite discrete space on which it rests.
- Why we doubt it: In this book a normal space need not be T_1. On N let the open sets be the initial segments. Any two nonempty closed sets meet, so the space is normal, and every real continuous function is constant. But the space is not countably compact.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is also T_1. Scope: All four places.

## Wilansky-044: Products and the Stone-Čech compactification
- Status: closed
- Round: 1
- Where: Sec. 8.5, Problem 105, printed pp. 158-159, PDF pp. 178-179
- Also affects: Appendix, Table 24, printed p. 353, PDF p. 373
- Book says: The compactifications beta X x beta Y and beta(X x Y) are equivalent if and only if X x Y is pseudocompact (I. Glicksberg).
- Why we doubt it: Let X have one point and let Y be an infinite discrete space. The two compactifications are equivalent, but X x Y is not pseudocompact.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that both factors are infinite. Scope: Both places, when one factor is finite. Glicksberg's theorem for infinite factors is not proved here, so the records stay open.

## Wilansky-045: Absolute retract with one point
- Status: closed
- Round: 1
- Where: Sec. 8.5, Problem 116, printed pp. 159-160, PDF pp. 179-180
- Also affects: none
- Book says: Let Y be a metric space that is an absolute retract. Every continuous map from a semimetric space X to Y is uniformly continuous if and only if X is u-semimetric.
- Why we doubt it: A space with one point is an absolute retract, and every map into it is uniformly continuous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that Y has at least two points. Scope: This problem only.

## Wilansky-046: Absolute retracts that are not T1
- Status: closed
- Round: 1
- Where: Sec. 8.5, Problem 201, printed p. 160, PDF p. 180
- Also affects: none
- Book says: A normal space A is an absolute retract if and only if maps from closed subspaces of normal spaces into A can be extended.
- Why we doubt it: The definition tests A only inside T_4 spaces. A normal space that is not T_1 has no copy inside one, so it passes the test without a condition. The Lean example has four points and lacks the extension property.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that A is T_4. Scope: The direction from absolute retracts to extension. The corrected statement is proved (`problem_8_5_201_corrected`).

## Wilansky-047: Empty zero-sets outside the space
- Status: closed
- Round: 1
- Where: Sec. 8.6, consequence of the preceding theorem, printed p. 161, PDF p. 181
- Also affects: Sec. 8.6, Problem 121, printed p. 165, PDF p. 185
- Book says: The set vX\X includes no zero-set of vX. Also, X is pseudocompact if and only if beta X\X has no subset that is a zero-set of beta X.
- Why we doubt it: The constant function 1 has an empty zero-set, and the empty set is a subset of every set.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Say "no nonempty zero-set" in both places. Scope: These two sentences.

## Wilansky-048: Empty intersection of realcompact subspaces
- Status: closed
- Round: 1
- Where: Sec. 8.6, Problem 109, printed p. 164, PDF p. 184
- Also affects: none
- Book says: Every intersection of realcompact subspaces of a Tychonoff space Y is realcompact.
- Why we doubt it: The intersection of no subspaces is Y itself, which need not be realcompact.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that there is at least one subspace. Scope: This problem only.

## Wilansky-049: Diameter of an interval
- Status: closed
- Round: 1
- Where: Sec. 9.1, Example 1, printed p. 168, PDF p. 188
- Also affects: none
- Book says: The diameter of (n/(n+1),1) is 1/n.
- Why we doubt it: For n=1 the interval is (1/2,1), with diameter 1/2.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The diameter is 1/(n+1). Scope: This value only. The filterbase is Cauchy.

## Wilansky-050: First member of an image filterbase
- Status: closed
- Round: 1
- Where: Sec. 9.1, Example 1, printed p. 168, PDF p. 188
- Also affects: none
- Book says: The image of the filterbase is {(n,infinity):n=2,3,...}.
- Why we doubt it: For n=1 the set (1/2,1) is mapped onto (1,infinity), which is missing from the list.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Start the list at n=1. Scope: This list only. The filter it generates is the same.

## Wilansky-051: Closed and bounded sets in a complete space
- Status: closed
- Round: 1
- Where: Sec. 9.1, Problem 103, note, printed pp. 171-172, PDF pp. 191-192
- Also affects: none
- Book says: In a complete BTB space a subset is complete if and only if it is closed and bounded.
- Why we doubt it: The real line is complete and BTB. It is a complete subset of itself but is not bounded.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace "complete" by "compact": a subset is compact if and only if it is closed and bounded. Scope: This note only.

## Wilansky-052: Busemann's theorem
- Status: closed
- Round: 1
- Where: Sec. 9.1, Problem 103, note, printed p. 172, PDF p. 192
- Also affects: none
- Book says: Every locally compact separable space has an equivalent metric in which the sets just described are exactly the closed bounded ones.
- Why we doubt it: Two points with the indiscrete topology form a locally compact separable space, and no metric gives this topology.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is metrizable. With the change in the preceding entry, the metric makes the compact sets exactly the closed bounded ones. Scope: This sentence only.

## Wilansky-053: Fixed points in semimetric spaces
- Status: closed
- Round: 1
- Where: Sec. 9.1, Problem 112, printed p. 172, PDF p. 192
- Also affects: none
- Book says: If X is a complete semimetric space and d(fx,fy) <= t d(x,y) with 0<t<1, then f has a fixed point.
- Why we doubt it: Interchange two points at distance 0. The condition holds, but no point is fixed.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that X is a nonempty metric space. In a semimetric space there is a point with d(fx,x)=0. Scope: This problem only.

## Wilansky-054: Complete and Čech-complete metric spaces
- Status: closed
- Round: 1
- Where: Sec. 9.1, Problem 208, printed p. 174, PDF p. 194
- Also affects: Appendix, Table 4, printed p. 336, PDF p. 356
- Book says: A metric space is complete if and only if it is Čech-complete. Table 4 repeats this for semimetric spaces.
- Why we doubt it: The interval (-1,1) with the usual metric is Čech-complete because it is locally compact. It is not complete.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that X has an equivalent complete metric if and only if it is Čech-complete. Scope: The direction from Čech-complete to complete.

## Wilansky-055: Locally compact spaces and complete metrics
- Status: closed
- Round: 1
- Where: Sec. 9.2, Problem 101, printed p. 177, PDF p. 197
- Also affects: none
- Book says: A locally complete metric space has an equivalent complete metric. "The same is true for a locally compact space."
- Why we doubt it: A locally compact space need not have any metric for its topology.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. The second sentence continues the first, so the space is still a metric space. That version is proved.

## Wilansky-056: Open image in a completion
- Status: closed
- Round: 1
- Where: Sec. 9.2, Problem 102, printed p. 177, PDF p. 197
- Also affects: none
- Book says: A space is locally complete if and only if it is an open subset of its completion.
- Why we doubt it: In a semimetric completion there can be a point outside the space at distance 0 from a point inside. Then the space is not open, although it may be complete.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the completion is a metric space. Scope: The direction from locally complete to open. The other direction is correct for semimetric spaces.

## Wilansky-057: Open sets that are dense from some index on
- Status: closed
- Round: 1
- Where: Sec. 9.3, Problem 5, printed p. 181, PDF p. 201
- Also affects: none
- Book says: If G_n are nonempty open sets in a Baire space and G_n is dense for all large n, then the intersection of the G_n is not empty.
- Why we doubt it: The sets G_1=(0,1) and G_2=(2,3) are disjoint, so the intersection is empty.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the finitely many G_n before the dense ones have a common point. Scope: This problem only.

## Wilansky-058: Countable connected spaces
- Status: closed
- Round: 1
- Where: Sec. 9.3, Problem 104, printed p. 181, PDF p. 201
- Also affects: none
- Book says: A countable connected T_1 space is of first category in itself.
- Why we doubt it: A space with one point is countable, connected and T_1, and it is of second category.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the space has at least two points. Scope: This problem only.

## Wilansky-059: Regular spaces in which points need not be closed
- Status: closed
- Round: 1
- Where: Sec. 9.3, Problem 105, printed p. 181, PDF p. 201
- Also affects: Sec. 14.1, Problem 108, printed p. 303, PDF p. 323
- Book says: A countably infinite locally compact regular space has infinitely many isolated points. In a regular space, sequential convergence is trivial if and only if every compact subset is finite or uncountable.
- Why we doubt it: In this book a regular space need not be T_1. An indiscrete space is regular. If it is countably infinite it is locally compact and has no isolated point. If it has two points all subsets are finite, but every sequence converges.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is also T_1. Scope: Both problems. In the second one the Hausdorff case is correct.

## Wilansky-060: Empty perfect set
- Status: closed
- Round: 1
- Where: Sec. 9.3, Problem 111, printed p. 182, PDF p. 202
- Also affects: none
- Book says: A perfect set in a complete metric space is not countable.
- Why we doubt it: The empty set is perfect and countable.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the set is not empty. Scope: This problem only.

## Wilansky-061: A residual set in the cube
- Status: closed
- Round: 1
- Where: Sec. 9.3, Problem 119, printed p. 183, PDF p. 203
- Also affects: none
- Book says: In [0,1]^omega the set of x with x_n=1 for at least one n is residual.
- Why we doubt it: For each n the set of x with x_n=1 is closed and has empty interior. So the whole set is of first category.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take the set of x with sup x_n=1. The sets [0,a]^omega in the hint prove that it is residual. Scope: The set S in this problem.

## Wilansky-062: Multiples that miss an open set
- Status: closed
- Round: 1
- Where: Sec. 9.3, Problem 202, printed p. 183, PDF p. 203
- Also affects: none
- Book says: If G is an unbounded open set in R and A_n is the set of x with kx not in G for all k>n, then each A_n is nowhere dense.
- Why we doubt it: For G=(0,infinity) every A_n contains all negative numbers.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that G is unbounded in both directions. Scope: The claim about A_n. There is still a number that is in no A_n.

## Wilansky-063: Empty cells in a disc
- Status: closed
- Round: 1
- Where: Sec. 9.3, Problem 203, printed p. 183, PDF p. 203
- Also affects: none
- Book says: If N_n are disjoint cells in a disc D whose union G is dense in D, then D\G is not homogeneous.
- Why we doubt it: The book allows an empty cell (p. 13, PDF 33). If N_1 is the interior of D and the other cells are empty, D\G is a circle, which is homogeneous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that all the cells are nonempty. Scope: This problem, when some cells are empty. The corrected statement is not proved yet, so the record stays open. The missing step is a fact about connected sets in the plane.

## Wilansky-064: Category in a larger topology
- Status: closed
- Round: 1
- Where: Sec. 9.3, Problem 204(g), printed p. 183, PDF p. 203
- Also affects: none
- Book says: Let T contained in T'. If X is countable and of category II for T, and T' is a T_1 topology, then X is of category II for T'.
- Why we doubt it: On Q let T be indiscrete and let T' be the usual topology. Then Q is of category II for T and of category I for T'.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that T is a T_1 topology. Then T' is one too. Scope: Part (g) only.

## Wilansky-065: Metrizable one-point compactification
- Status: closed
- Round: 1
- Where: Sec. 10.1, Problem 203, printed p. 189, PDF p. 209
- Also affects: none
- Book says: If X^+ is metrizable, it is an h-completion of X.
- Why we doubt it: If X is compact, the added point is isolated. Then X is not dense in X^+.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that X is not compact. Scope: The first sentence of the problem.

## Wilansky-066: Families of single points
- Status: closed
- Round: 1
- Where: Sec. 10.2, remark on Examples 1 and 2, printed p. 190, PDF p. 210
- Also affects: none
- Book says: Neither of the families in Examples 1 and 2 is locally finite.
- Why we doubt it: Example 2 is about an arbitrary family of single points. A family with one member is locally finite.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The family in Example 2 is locally finite if and only if the set of its points has no omega-accumulation point. Scope: The remark about Example 2. Example 1 is correct.

## Wilansky-067: Where a family of intervals is not locally finite
- Status: closed
- Round: 1
- Where: Sec. 10.2, Example 5, printed p. 193, PDF p. 213
- Also affects: none
- Book says: The intervals (k-1/n,k+1/n) with k,n=1,2,... are not a locally finite family, since every neighborhood of 0 meets infinitely many of the intervals (-1/n,1/n).
- Why we doubt it: These intervals have k=0 and are not in the family.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use the point 1 and the intervals (1-1/n,1+1/n). Scope: The reason only. The family is not locally finite.

## Wilansky-068: Comparing topologies on closed pieces
- Status: closed
- Round: 1
- Where: Sec. 10.2, Problem 9, printed p. 195, PDF p. 215
- Also affects: none
- Book says: If, on each member of a locally finite family of closed sets of (X,T), the relative topology of T is larger than that of T', then T contains T'.
- Why we doubt it: The family may be empty or leave out some points. Then nothing is known there.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the family covers X. Scope: This problem only.

## Wilansky-069: Regular closed subsets of pseudocompact spaces
- Status: closed
- Round: 1
- Where: Sec. 10.2, Problem 108, printed p. 195, PDF p. 215
- Also affects: none
- Book says: If X is pseudocompact and Y is the closure of its interior, then Y is pseudocompact.
- Why we doubt it: The proof uses Theorem 10.2.5, which needs complete regularity. The Lean example is a space in which one point forces every real continuous function to be constant. Without that point there is a regular closed set with an unbounded continuous function.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that X is completely regular. Scope: This problem only.

## Wilansky-070: Order of the neighborhoods of a point
- Status: closed
- Round: 1
- Where: Sec. 10.2, Problem 119, printed p. 196, PDF p. 216
- Also affects: none
- Book says: The neighborhood system of a point x in a T_1 space is well ordered under inclusion if and only if x is isolated.
- Why we doubt it: In a discrete space with three points x, y, z the neighborhoods {x,y} and {x,z} of x cannot be compared.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that there is a least neighborhood of x if and only if x is isolated. Scope: This problem only.

## Wilansky-071: Bases from refinements
- Status: closed
- Round: 1
- Where: Sec. 10.2, Problem 121, printed p. 196, PDF p. 216
- Also affects: none
- Book says: For each n let B_n be a refinement of the cover by all balls of radius 1/n. Then the union of the B_n is a base.
- Why we doubt it: A refinement as defined on p. 196 (PDF 216) need not consist of open sets. In R let each B_n consist of all single points.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that each B_n is an open refinement. Scope: This problem only.

## Wilansky-072: Endpoint of a deleted segment
- Status: closed
- Round: 1
- Where: Sec. 11.1, Example 3, printed p. 205, PDF p. 225
- Also affects: none
- Book says: The expanded set V o U is the square without the points (0,y) with 5/8<y <= 1.
- Why we doubt it: The point (0,5/8) is also missing. It has distance 1/8 from the nearest allowed point, and V uses distances less than 1/8.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The missing points are those with 5/8 <= y <= 1. Scope: This set only. The conclusion of the example is not affected.

## Wilansky-073: A power with a negative base
- Status: closed
- Round: 1
- Where: Sec. 11.2, Problem 10, printed p. 212, PDF p. 232
- Also affects: none
- Book says: The hint gives the retraction of the plane onto the line as a power of x whose exponent depends on y.
- Why we doubt it: At the point (-1,1/2) this asks for the power 3/2 of -1, which is not a real number.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use a polynomial in x and y that is x for y=0 and x^2 for y=1. Scope: The hint only. The problem is correct.

## Wilansky-074: Absolute value of a left-invariant semimetric
- Status: closed
- Round: 1
- Where: Sec. 12.2, remark before Example 8, printed p. 244, PDF p. 264
- Also affects: none
- Book says: If d is a left-invariant semimetric on a group, then p(x)=d(x,e) is an absolute-value function.
- Why we doubt it: Left invariance does not give the axiom on conjugates. For permutations of N, let d(f,g) be 0 or 1 according to whether f(0)=g(0). A permutation that fixes 0 has p=0, but some of its conjugates have p=1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that d makes the group a topological group. Scope: This step only. The formula for d in terms of D is correct.

## Wilansky-075: Logarithm as an absolute value
- Status: closed
- Round: 1
- Where: Sec. 12.3, Problem 8, printed p. 265, PDF p. 285
- Also affects: none
- Book says: On R\{0} the function with p(x)=|log x| for x>0 and p(x)=1 for x<0 is an absolute-value function.
- Why we doubt it: For x=-1 and y=-e^3 the sum is p(x)+p(y)=2, but p(xy)=3.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take p(x)=min(1,|log x|) for x>0. Scope: The triangle inequality. The topology is the Euclidean one in both cases.

## Wilansky-076: Topological groups that are not Hausdorff
- Status: closed
- Round: 1
- Where: Sec. 12.3, Problem 108, printed p. 266, PDF p. 286
- Also affects: Appendix, Table 3, printed p. 335, PDF p. 355; Appendix, Table 7, printed p. 339, PDF p. 359; Appendix, Table 9, printed p. 340, PDF p. 360
- Book says: A compact commutative group whose members all have finite order has a member of maximum order. The tables give three further results: a locally compact nondiscrete group is compact if all its real continuous functions are uniformly continuous; a normal nondiscrete locally bounded group with the same property is countably compact; and an extremally disconnected locally compact group is discrete.
- Why we doubt it: In this book compact groups need not be Hausdorff. The group Q/Z with the indiscrete topology is compact, but its orders are unbounded. An indiscrete group is extremally disconnected. The product of discrete Z and indiscrete Z refutes the other two.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the group is Hausdorff. Scope: All four places.

## Wilansky-077: Meet of two group topologies
- Status: closed
- Round: 1
- Where: Sec. 12.3, Problem 201, printed p. 266, PDF p. 286
- Also affects: Sec. 12.3, Problem 202, printed pp. 266-267, PDF pp. 286-287
- Book says: For group topologies T and T' the quotient topology under (x,y) -> xy is the largest group topology included in both. It is separated if and only if the diagonal is closed in the product of the two topologies.
- Why we doubt it: Both parts can fail if the group is not commutative. The Lean proofs give a group with a closed diagonal for which no Hausdorff group topology is included in both T and T'. In this case the quotient topology is not a group topology.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the group is commutative. Scope: Both problems.

## Wilansky-078: Maximal subspaces
- Status: closed
- Round: 1
- Where: Sec. 12.4, Problem 111, printed p. 275, PDF p. 295
- Also affects: the same problem, last condition, printed p. 275, PDF p. 295
- Book says: For a subspace S of L these are equivalent: S is maximal; L is the span of S and x for every x not in S; S=f^perp for some linear functional f on L.
- Why we doubt it: The whole space S=L satisfies the last two conditions. For the last one take f=0. But a maximal subspace is a proper one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Add S != L to the second condition and f != 0 to the third. Scope: These two conditions.

## Wilansky-079: Limit of a matrix transform
- Status: closed
- Round: 1
- Where: Sec. 12.4, Problem 120, printed p. 276, PDF p. 296
- Also affects: none
- Book says: If x_k -> l and A satisfies the three conditions, with column limits a_k and limit t of the row sums, then lim_n sum_k a_{nk}x_k=tl+sum_k a_kx_k.
- Why we doubt it: Let a_{n1}=1 for all n and let the other entries be 0. For the constant sequence 1 the limit is 1, but the formula gives 2.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The limit is tl+sum_k a_k(x_k-l). Scope: The formula only.

## Wilansky-080: An open set in the proof of joint continuity
- Status: closed
- Round: 1
- Where: Sec. 13.1, proof of Lemma 13.1.1, printed p. 280, PDF p. 300
- Also affects: none
- Book says: For a compact neighborhood N of s the set U=[N,G] x N is open.
- Why we doubt it: A compact neighborhood such as [-1,1] in R need not be open.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that U is a neighborhood of (g,s). Scope: This step only. The lemma is correct.

## Wilansky-081: Compact neighborhoods that are not small
- Status: closed
- Round: 1
- Where: Sec. 13.1, Problem 2, printed p. 281, PDF p. 301
- Also affects: none
- Book says: Lemma 13.1.1 holds for a set in which each point has a compact neighborhood.
- Why we doubt it: A point can have one compact neighborhood without having arbitrarily small ones. For the one-point compactification of Q and maps into the two-point space with one open point, evaluation is not jointly continuous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that Y is regular. Scope: This problem. Lemma 13.1.1 is correct.

## Wilansky-082: Dense set of constant functions
- Status: closed
- Round: 1
- Where: Sec. 13.1, Problem 102, printed p. 282, PDF p. 302
- Also affects: none
- Book says: For Phi={X} the constant functions are dense in the Phi open topology.
- Why we doubt it: The family F may consist of one function that is not constant.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that F contains all constant functions. Scope: This problem only.

## Wilansky-083: Joint continuity for discontinuous functions
- Status: closed
- Round: 1
- Where: Sec. 13.1, Problem 110, printed p. 282, PDF p. 302
- Also affects: Sec. 13.1, Problem 111, printed p. 282, PDF p. 302
- Book says: Each of the two problems describes a topology on a family F of functions and says that it is jointly continuous on X.
- Why we doubt it: If evaluation is jointly continuous, each member of F is continuous. So both claims fail if F has a discontinuous member. The preceding Problem 109 states this condition.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the members of F are continuous. Scope: Both problems.

## Wilansky-084: Hemicompact spaces without separation
- Status: closed
- Round: 1
- Where: Lemma 13.2.1, printed p. 285, PDF p. 305
- Also affects: Appendix, Table 1, printed p. 333, PDF p. 353; Appendix, Table 18, printed p. 346, PDF p. 366; Appendix, Table 28, printed p. 356, PDF p. 376
- Book says: If X is hemicompact, then C(X) with the compact open topology is metrizable. By the tables, C(X) is also a Baire space if X is a hemicompact k space, and every hemicompact space is Lindelöf and sigma-compact.
- Why we doubt it: The definition of hemicompact uses closed compact sets only. In a space that is not Hausdorff the empty set can be the only one. This happens for the product of Q and N with the initial segments as open sets. Then the condition says nothing about the other compact sets.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. For C(X), use a countable collection that is cofinal among all compact sets. For Lindelöf and sigma-compact, assume that the closure of each point lies in every open set around the point. Both conditions follow if X is Hausdorff. Scope: All four places.

## Wilansky-085: Open topology with the whole space as its only test
- Status: closed
- Round: 1
- Where: Sec. 13.2, Problem 2, printed p. 286, PDF p. 306
- Also affects: none
- Book says: In Example 1 the Phi open topology is equal to Phi convergence when Y has the Euclidean metric.
- Why we doubt it: Here Phi={X}. If f(x)=x and [X,G] contains f, then G contains every value of f. So it contains every value of the function 0 as well, and 0 is in each neighborhood of f. Uniform convergence separates the two functions.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that the two topologies differ for both metrics of Example 1. Scope: The first half of the problem. The second half is correct. The differences are proved. We know of no corrected form of the claimed equality, so the record stays open.

## Wilansky-086: Compact sets and equicontinuity
- Status: closed
- Round: 1
- Where: Sec. 13.3, Problem 5, printed p. 291, PDF p. 311
- Also affects: none
- Book says: If the sets of Phi cover X, a subset of C that is compact in the topology of Phi convergence is equicontinuous.
- Why we doubt it: Let Phi be the finite subsets of R. This gives pointwise convergence. A sequence of ever narrower tents of height 1 that converges to 0 at each point forms, with 0, a compact set that is not equicontinuous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that each point has a neighborhood in Phi. Scope: This problem only.

## Wilansky-087: Finite products of discrete spaces
- Status: closed
- Round: 1
- Where: Sec. 14.1, Problem 105, printed p. 303, PDF p. 323
- Also affects: none
- Book says: A countable product of discrete spaces, each with more than one point, is not extremally disconnected.
- Why we doubt it: In this book countable includes finite. A finite product of discrete spaces is discrete, so it is extremally disconnected.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that there are infinitely many factors. Scope: This problem only.

## Wilansky-088: The empty set in the category of sets
- Status: closed
- Round: 1
- Where: Sec. 14.3, Problem 1(c), printed p. 313, PDF p. 333
- Also affects: Sec. 14.3, Problem 1(e), printed p. 313, PDF p. 333
- Book says: In the category of sets every monic map has a left inverse, and every object is injective.
- Why we doubt it: The map from the empty set to a set with one point is monic. It has no left inverse, because there is no map back.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the domain of the map, or the injective object, is not empty. Scope: These two claims, for the empty set.

## Wilansky-089: A category with two objects
- Status: closed
- Round: 1
- Where: Sec. 14.3, Problem 4, printed p. 313, PDF p. 333
- Also affects: none
- Book says: With the listed maps between X={a,b} and Y={u,v,w}, the system is a category in which alpha is monic but not one-to-one.
- Why we doubt it: The composition of alpha with a constant map of Y is a constant map from Y to X, which is not in the list. So the system is not a category.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Add the two constant maps from Y to X. Scope: The list of maps. The conclusion is correct after the change.

## Wilansky-090: Two meanings of reversible
- Status: closed
- Round: 1
- Where: Sec. 14.3, Problem 102, printed p. 314, PDF p. 334
- Also affects: none
- Book says: For topological spaces, "not a proper subobject of itself by means of an epimorphism" agrees with reversible in the sense of Section 5.1, Problem 207.
- Why we doubt it: In the category of Hausdorff spaces an epimorphism need not be onto. The sum of R and a countable discrete space has a one-to-one continuous map onto a proper dense subset of itself. But every continuous permutation of it is a homeomorphism.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use the condition for maps that are one-to-one and onto. Scope: The comparison of the two definitions. With this change the two definitions are the same by wording, so there is no separate statement to prove. The record stays open.

## Wilansky-091: Banach spaces with maps of norm at most one
- Status: closed
- Round: 1
- Where: Sec. 14.3, Problem 201(c), printed p. 315, PDF p. 335
- Also affects: Sec. 14.3, Problem 202, printed p. 315, PDF p. 335
- Book says: In the category of Banach spaces and maps of norm at most one, alpha^* is epic if and only if alpha is monic. The category is balanced.
- Why we doubt it: On R the map x -> x/2 is monic and epic, but its inverse has norm 2. So the category is not balanced. Multiplication by the coordinate on C[0,1] is one-to-one, but the range of its adjoint is not dense, so the adjoint is not epic.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Keep only these parts: alpha^* is monic if and only if alpha is epic, and alpha is monic if alpha^* is epic. Scope: One direction of Problem 201 and all of Problem 202. The parts that remain are proved. The refuted parts have no corrected form, so the records stay open.

## Wilansky-092: Isolated points of an ordinal space
- Status: closed
- Round: 1
- Where: Sec. 14.5, Problem 103, printed p. 322, PDF p. 342
- Also affects: none
- Book says: A point a of W^* is isolated if and only if a=b+1 for some b.
- Why we doubt it: The first ordinal 0 is isolated and has no predecessor.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Say that a=0 or a=b+1 for some b. Scope: This problem only.

## Wilansky-093: Vector spaces that are not Hausdorff
- Status: closed
- Round: 1
- Where: Appendix, Table 2, printed p. 334, PDF p. 354
- Also affects: Appendix, Note 8, printed p. 366, PDF p. 386
- Book says: Each compact set in an infinite-dimensional topological vector space is nowhere dense. So such a space is of category I if it is sigma-compact.
- Why we doubt it: The indiscrete topology is allowed for vector spaces (Section 12.4). Then the whole space is compact and of category II.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is Hausdorff. Scope: Both places.

## Wilansky-094: Quotients of the real line
- Status: closed
- Round: 1
- Where: Appendix, Table 3, printed p. 335, PDF p. 355
- Also affects: none
- Book says: The quotient of (R,+) by a closed subgroup is compact.
- Why we doubt it: For the subgroup {0} the quotient is R, which is not compact.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the subgroup is not {0}. Scope: This table entry only.

## Wilansky-095: One-point compactification of a connected space
- Status: closed
- Round: 1
- Where: Appendix, Table 6, printed p. 338, PDF p. 358
- Also affects: none
- Book says: The one-point compactification of a connected space is connected.
- Why we doubt it: If the space is compact, the added point is isolated.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the space is not compact. Scope: This table entry only.

## Wilansky-096: Tests for countable compactness
- Status: closed
- Round: 1
- Where: Appendix, Table 7, pseudobounded sets, printed p. 339, PDF p. 359
- Also affects: Appendix, Table 7, countable closed sets, printed p. 339, PDF p. 359
- Book says: A pseudocompact space is countably compact if each closed pseudobounded set is pseudocompact. A space is countably compact if each countably infinite closed set is.
- Why we doubt it: The cited problems assume more. Pseudobounded sets are defined for Tychonoff spaces (p. 165, PDF 185), and Section 7.1, Problem 104 assumes T_1. The Lean examples are spaces without these properties that pass the tests and are not countably compact.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is Tychonoff in the first entry and T_1 in the second. Scope: Both table entries.

## Wilansky-097: Countable sum of compact spaces
- Status: closed
- Round: 1
- Where: Appendix, Table 7, printed p. 339, PDF p. 359
- Also affects: none
- Book says: Table 7 lists a countable sum of compact spaces as a condition that implies countably compact, and cites Proc. Amer. Math. Soc. 13 (1962), p. 37.
- Why we doubt it: The ordinary disjoint sum of countably many single points is an infinite discrete space. It is not countably compact.
- Please search for: What "sum" means in the tables, with or without the sign used in Table 7. Whether the paper in Proc. Amer. Math. Soc. 13 (1962), p. 37 is discussed elsewhere in the book, and what its theorem says. Whether a finite sum or a sum inside a given space is meant.
- What would change our mind: A definition of "sum" in the tables that excludes the infinite disjoint sum.
- Verdict: our misreading. The entry cites a paper by Kister on topological groups. The Home PC reply points to the matching construction (de Vries, pp. 4-5): inside a product of compact spaces, take the points that differ from a base point in at most countably many coordinates. That subspace is countably compact, and the proof works for any compact factors (`p359_l53`). A disjoint sum would make the entry plainly false, so we take the countably supported product to be meant. The book does not define "sum" in its tables, and we could not open p. 37 of the paper, so this rests on the citation and not on a printed definition.

## Wilansky-098: Functions in the definition of a k' space
- Status: closed
- Round: 1
- Where: Appendix, Table 16, printed p. 345, PDF p. 365
- Also affects: none
- Book says: Table 16 says that a Hausdorff k' space need not be a k space, citing Comfort. Note 11 defines a k' space: a function f defined on X must be continuous if its restrictions to all closed compact subsets are continuous.
- Why we doubt it: If f may take values in any space, a k' space is a k space, and the table entry is false. It makes sense if f is real-valued.
- Please search for: Whether "function" without a target means a real-valued function in this book. Other uses of k' space or of the title [Comfort(b)] in the references. Other uses of "a function f defined on X".
- What would change our mind: A convention that functions are real-valued, or a use of k' space that makes this clear.
- Verdict: unstated assumption. The functions in Note 11 must be real-valued. The book itself also uses "function" for maps into arbitrary spaces (Sec. 6.3, printed p. 94, PDF p. 114), and then every k' space is a k space (`p365_l17_counterexample`). The reply shows that Comfort works with the real-valued test. With real-valued functions the entry holds (`p365_l17_corrected`): the space of all real functions of a real variable passes the test and is not a k space. Comfort(b) itself was not seen.

## Wilansky-099: Nondiscrete pseudofinite spaces
- Status: closed
- Round: 1
- Where: Appendix, Table 16, printed p. 345, PDF p. 365
- Also affects: none
- Book says: A nondiscrete pseudofinite space is not a k space.
- Why we doubt it: A finite space that is not discrete, such as an indiscrete space with two points, is pseudofinite and a k space.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is T_1. Scope: This table entry only.

## Wilansky-100: Missing letter in Table 20
- Status: closed
- Round: 1
- Where: Appendix, Table 20, printed p. 348, PDF p. 368
- Also affects: none
- Book says: A finite union of open connected subspaces is locally connected.
- Why we doubt it: Every connected space is the union of one open connected subspace. The one-point compactification of Q is connected but not locally connected.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Read "locally connected" in the condition as well. An L is missing before the letter for connected. Any number of open pieces is allowed. Scope: This table entry only.

## Wilansky-101: Union of two metrizable subspaces
- Status: closed
- Round: 1
- Where: Appendix, Table 21, printed p. 349, PDF p. 369
- Also affects: none
- Book says: A compact Hausdorff space that is the union of two metrizable subspaces is metrizable.
- Why we doubt it: Let X be the one-point compactification of an uncountable discrete space. It is the union of the discrete space and one point, but it is not metrizable.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the two subspaces are also separable. Then countably many are allowed. Scope: This table entry only.

## Wilansky-102: Countable union of compact metrizable sets
- Status: closed
- Round: 1
- Where: Appendix, Table 21, printed p. 349, PDF p. 369
- Also affects: none
- Book says: A locally compact space that is the union of countably many compact metrizable sets is metrizable.
- Why we doubt it: The set N with the cofinite topology is locally compact and the union of its single points. It is not Hausdorff.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is Hausdorff. Scope: This table entry only.

## Wilansky-103: Topology associated with a hemicompact space
- Status: closed
- Round: 1
- Where: Appendix, Table 22, printed p. 350, PDF p. 370
- Also affects: none
- Book says: The k topology associated with a hemicompact space is normal.
- Why we doubt it: The set N with the cofinite topology is compact and T_1. Its associated k topology is the same, and it is not normal.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is Hausdorff. Scope: This table entry only. The corrected statement is proved (`p370_l89_corrected`).

## Wilansky-104: Preimage of a paracompact space
- Status: closed
- Round: 1
- Where: Appendix, Table 23, printed p. 351, PDF p. 371
- Also affects: none
- Book says: If a perfect map goes onto a paracompact space, its domain is paracompact.
- Why we doubt it: In this book a paracompact space is regular. Two points with one of them open map onto one point by a perfect map, but the domain is not regular.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the domain is regular. Scope: This table entry only.

## Wilansky-105: Neighborhoods of the diagonal
- Status: closed
- Round: 1
- Where: Appendix, Table 23, printed p. 351, PDF p. 371
- Also affects: none
- Book says: A space is paracompact if the neighborhoods of the diagonal form a uniformity and every open cover is even.
- Why we doubt it: Two points with one of them open satisfy both conditions but are not regular. The uniformity gives the indiscrete topology, not the original one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the uniformity gives the topology of the space. Scope: This table entry only.

## Wilansky-106: Simple extension by a dense set
- Status: closed
- Round: 1
- Where: Appendix, Table 27, printed p. 355, PDF p. 375
- Also affects: none
- Book says: The simple extension of a topology by a dense set is not regular.
- Why we doubt it: If the dense set is already open, the topology does not change.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the dense set is not open. Scope: This table entry only. Section 6.2 states the condition.

## Wilansky-107: Compact spaces with a G_delta diagonal
- Status: closed
- Round: 1
- Where: Appendix, Table 29, printed p. 357, PDF p. 377
- Also affects: none
- Book says: A compact space whose diagonal is a G_delta is second countable.
- Why we doubt it: The one-point compactification of Q is compact and countable, and its diagonal is a G_delta. It is not first countable. It is not Hausdorff.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the space is Hausdorff, as in the cited Section 6.7, Problem 209. Scope: This table entry only.

## Wilansky-108: Products with many factors
- Status: closed
- Round: 1
- Where: Appendix, Table 31, printed p. 359, PDF p. 379
- Also affects: none
- Book says: A product of more than c spaces that are not indiscrete is not separable.
- Why we doubt it: On N let the open sets be the initial segments. Every nonempty open set contains 0, so in any power of this space the point with all coordinates 0 is dense.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that more than c factors each have two disjoint nonempty open sets. Scope: This table entry only.

## Wilansky-109: Meaning of "weak" in a table entry
- Status: closed
- Round: 2
- Where: Appendix, Table 32, printed p. 360, PDF p. 380
- Also affects: none
- Book says: Table 32 says that a countably compact Tychonoff space with a property printed as "weak" and the capital letter Sigma is sequentially compact. It cites Mathematical Reviews 20 #2681. The key gives Sigma as separable.
- Why we doubt it: With plain separability the entry is false: the Stone-Cech compactification of the integers is compact and separable but not sequentially compact. We do not know what "weak" adds.
- Please search for: Any explanation of the word "weak" in the key or the notes to the tables. Other uses of Mathematical Reviews 20 #2681. Definitions of a weakly separable space, or of countably many real functions that separate points.
- What would change our mind: A definition of the property. If it means that countably many continuous real functions separate points, the entry is already proved.
- Round 2 question: Which paper is reviewed as Mathematical Reviews 20 #2681 (1959), and what does it assume in its theorem on sequential compactness? A zbMATH entry, a citation in a later paper or book, or a list of papers on countably compact and sequentially compact spaces from 1957 to 1959 would help. We need the hypothesis that the table shortens to "weak Sigma". Table 31 (printed p. 359, PDF p. 379) uses the same words for a locally convex space that is separable in its weak topology; does the paper concern such spaces, for example weakly countably compact sets?
- Verdict: unstated assumption. The book never defines "weak" separability for a topological space, and with plain separability the entry is false. Two rounds of searching did not identify the reviewed paper, so we do not know which condition the book means. Three readings were considered. If it means first countable, as the round 2 reply reports for two papers of that period, the entry is true by Theorem 7.1.3 but repeats the row above it. If it means countably many separating continuous real functions, the entry is proved. If it means a weak topology, as in Table 31, the row lacks the vector space it needs. We do not choose between them, so the record stays open.

## Wilansky-110: Locally peripherally compact spaces
- Status: closed
- Round: 1
- Where: Appendix, Table 42, printed p. 365, PDF p. 385
- Also affects: none
- Book says: Table 42 says that a totally disconnected locally peripherally compact space is zero-dimensional, and cites Flachsmeyer, p. 152.
- Why we doubt it: The space in Note 28 has one limit point doubled. It is totally disconnected and has a base of open sets with compact boundary, but no base of sets that are open and closed. It is not Hausdorff.
- Please search for: The definition of locally peripherally compact (LpK in the tables), and whether it includes Hausdorff. Other uses of [Flachsmeyer]. Any sentence that gives a general separation assumption for Table 42.
- What would change our mind: A definition of LpK, or an assumption for the table, that includes Hausdorff.
- Verdict: unstated assumption. The cited theorem (Flachsmeyer, p. 152, Satz 1), which we checked, is for Hausdorff spaces and asks that any two points can be separated by a set that is open and closed. The book defines totally disconnected by one-point components (printed p. 73, PDF p. 93), which is weaker, and does not ask for Hausdorff here. Under the condition of the cited theorem the entry is proved (`p385_l49_corrected`); that condition already implies Hausdorff. We have not decided whether adding Hausdorff alone to the book's own definition would be enough.

## Wilansky-111: Functions with finite dimensional range
- Status: closed
- Round: 1
- Where: Appendix, Table 42, printed p. 365, PDF p. 385
- Also affects: none
- Book says: Table 42 says that a compact Hausdorff space X is zero-dimensional if C(X) has a dense set of functions with FD range, citing Flachsmeyer. The key gives FD as finite dimensional and f as finite.
- Why we doubt it: Every real function has values in a space of dimension one, so the condition says nothing. The interval [0,1] is compact and Hausdorff but not zero-dimensional. The entry is correct if the functions take only finitely many values.
- Please search for: Other uses of FD in the tables. Whether C(X) has real values in the tables. Other uses of [Flachsmeyer].
- What would change our mind: A use of FD that means finitely many values. The entry with that meaning is already proved.
- Verdict: error. The cited theorem (Flachsmeyer, p. 153, Satz 3), which we checked, asks for a dense set of functions with only finitely many values. The key uses f for finite and FD for finite dimensional, so the entry should read "f range". With finite range it is proved (`p385_l61_corrected`).

## Wilansky-112: Barreled spaces of continuous functions
- Status: closed
- Round: 1
- Where: Appendix, Note 4, printed p. 366, PDF p. 386
- Also affects: none
- Book says: Note 4 says that if X is realcompact, C(X) is bornological and need not be barreled, by the Nachbin-Shirota theorem, and hence need not be complete.
- Why we doubt it: With the compact open topology, C(X) is barreled for every realcompact Tychonoff space X. We have a proof of this.
- Please search for: What the tables say about C(X) barreled, and which condition on X they give. Which topology C(X) has in the notes and tables. The table entry that refers to Note 4. Whether "bornological" and "barreled" are defined in the book.
- What would change our mind: A different topology on C(X) in this note, or a table entry that shows that two words were interchanged.
- Verdict: error. For realcompact X, C(X) with the compact open topology is both bornological and barreled (`p386_l15_a_corrected`). The reply found no other topology in the note or in Table 4. The last part of the note, that C(X) need not be complete, is true, but it does not follow from the sentence before it; Table 4 has the example (`p356_l75`).

## Wilansky-113: Presentation of k spaces
- Status: closed
- Round: 1
- Where: Appendix, Note 14, printed p. 366, PDF p. 386
- Also affects: none
- Book says: Every k space is a quotient of a locally compact Hausdorff space.
- Why we doubt it: A quotient of a locally compact Hausdorff space has the property that its open subspaces are k spaces. Add to the real line with the cocountable topology one point whose only neighborhood is the whole space. This space is compact, hence a k space, but the real line in it is an open subspace that is not one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the k space is Hausdorff. Scope: This step of the note.
