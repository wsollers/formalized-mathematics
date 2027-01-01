# Objections: Copson, Metric Spaces

Places where the printed book appears to be wrong, or to rely on something it
does not say. Entries marked `waiting` need a search of the full text; entries
marked `closed` have a verdict and need no reply.

- Answers go in `REPLY.md`, headed `## Copson-NNN, round N`. This file is not
  edited by the responder.
- IDs are permanent. This first batch was numbered in page order; later entries
  need not be.
- Pages are given as printed page, then PDF page. The PDF page is 4, 5 or 6
  more than the printed page, because the scan repeats two pages and omits
  p. 63.
- Confirmed problems are written up in page order in `errata.tex`, with the
  corrected statement and the Lean names.

## Copson-001: Break in the text between pages 3 and 4
- Status: closed
- Round: 1
- Where: Uniform limits and integration, Chapter 1, printed pp. 3-4, PDF pp. 7-8
- Also affects: none
- Book says: Page 3 ends with a display for the error in an integral. Our next page begins in the middle of a discussion of Fourier series.
- Why we doubt it: The two pages do not join. Either some lines are missing from our scan or we have misread the order.
- Please search for: The words that follow the last display on p. 3; the first full sentence on p. 4; where Fourier series are first mentioned; whether your copy has text between these two places.
- What would change our mind: The missing sentence or sentences. We would then add any mathematical statement in them to our list.
- Verdict: our misreading. The book has no gap: the lower part of p. 3 is missing from our scan. The Home PC found it in the publisher's excerpt (ISBN 978-0-521-35732-6, p. 3), and we checked the image of that page. It defines convergence in mean of order 2, says that uniform convergence implies it, and gives nt/(1+n²t²) on [0,1] as a sequence that converges in this sense but not uniformly. All of this is now on our list and proved. The rest of the page describes the history of the subject.

## Copson-002: Both inclusions are the same
- Status: closed
- Round: 1
- Where: Equality of sets, Section 3, printed p. 6, PDF p. 10
- Also affects: none
- Book says: A=B if and only if A contained in B and B contains A.
- Why we doubt it: The two inclusions say the same thing, so a proper subset satisfies both.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The second inclusion should be B contained in A. Scope: Misprint in this sentence.

## Copson-003: Proper inclusion where equality is possible
- Status: closed
- Round: 1
- Where: Rule (iv) for complements, Section 4, printed p. 6, PDF p. 10
- Also affects: Exercise 8 of Chapter 6, second part, printed p. 84, PDF p. 89; Extension by continuity, Section 65, printed p. 100, PDF p. 105
- Book says: B' properly contained in A' when A contained in B; A properly contained in U and B properly contained in V for disjoint open sets; the closure of the sphere of half the radius is a proper subset of the full sphere.
- Why we doubt it: The book defines the proper inclusion sign as proper inclusion. In each place the two sets can be equal.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace the proper inclusion sign by contained in. Scope: These three places. Nothing else uses strictness.

## Copson-004: Union printed for intersection in the associative law
- Status: closed
- Round: 1
- Where: Law (f), Section 7, printed p. 9, PDF p. 13
- Also affects: none
- Book says: (A meet B) union C=A meet (B meet C).
- Why we doubt it: If A and B are empty and C is not, the left side is C and the right side is empty.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The left side should be (A meet B) meet C. Scope: Misprint in this law.

## Copson-005: Union printed for intersection in the complement proof
- Status: closed
- Round: 1
- Where: Derivation by complements, Section 7, printed p. 10, PDF p. 14
- Also affects: none
- Book says: (A union B)' union C'=(A meet C)' union (B meet C)'.
- Why we doubt it: Take A and C to be the whole space and B empty. The left side is empty and the right side is not.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The middle sign on the right should be an intersection. Scope: Misprint in this display.

## Copson-006: Relations on the empty set
- Status: closed
- Round: 1
- Where: Graph of a relation, Section 9, printed p. 11, PDF p. 15
- Also affects: none
- Book says: The graph of a relation in which every element is related to something is not empty.
- Why we doubt it: On the empty set the graph is empty.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the set is not empty. Scope: This remark only.

## Copson-007: Strict upper bounds have no least member
- Status: closed
- Round: 1
- Where: Upper bounds, Section 11, printed p. 14, PDF p. 18
- Also affects: none
- Book says: k is an upper bound of a set if x < k for every member x, and the upper bounds have a least member, the supremum.
- Why we doubt it: The set {0} has no least strict upper bound.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Define upper bounds by x <= k. Scope: The definition only. The later text uses the weak form.

## Copson-008: The diagonal decimal can be zero
- Status: closed
- Round: 1
- Where: Uncountability of (0,1), Section 12, printed p. 16, PDF p. 20
- Also affects: none
- Book says: The diagonal number, built by changing each diagonal digit, lies in (0,1) and is not in the list.
- Why we doubt it: With the printed digit rule every digit can be 0. The number is then 0, which is not in (0,1).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use the digit 1 in place of 0. Scope: The digit rule only. The theorem is correct.

## Copson-009: Division by a zero distance
- Status: closed
- Round: 1
- Where: A bounded metric, Section 15, printed p. 23, PDF p. 27
- Also affects: none
- Book says: The proof of the triangle inequality divides by the distances.
- Why we doubt it: A distance may be zero.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Treat zero distances separately. Scope: The proof only. The result is correct.

## Copson-010: Distances involving the empty set
- Status: closed
- Round: 1
- Where: Diameter of a set, Section 16, printed p. 23, PDF p. 27
- Also affects: Distance between sets, Section 17, printed pp. 23-24, PDF pp. 27-28; Closure by distance, Section 24, printed p. 34, PDF p. 38; Exercise 10 of Chapter 3, second part, printed p. 43, PDF p. 49
- Book says: The diameter of a set is a supremum and the distance between two sets is an infimum. A point a is in the closure of A if and only if d(a,A)=0. In Exercise 10 each of two disjoint closed sets lies in the region nearer to it.
- Why we doubt it: For an empty set the supremum or infimum is taken over no numbers, and no real value fits. The later statements then have no meaning, or fail if the distance is set to 0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the sets are not empty. Scope: These four places.

## Copson-011: Equality when the second sequence is zero
- Status: closed
- Round: 1
- Where: Holder's inequality, Section 19, printed p. 27, PDF p. 31
- Also affects: Minkowski's inequality, Section 20, printed p. 28, PDF p. 32
- Book says: Equality holds if and only if the first sequence (of powers, in Holder's case) is a constant multiple of the second.
- Why we doubt it: If the second sequence is zero and the first is not, equality holds but the first is not a multiple of the second.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the second sequence is not zero, or say that one of the two is a multiple of the other. Scope: The equality cases only. Both inequalities are correct.

## Copson-012: A bar missing over B
- Status: closed
- Round: 1
- Where: Closure of a union, Section 24, printed p. 36, PDF p. 42
- Also affects: none
- Book says: The closure of (A union B) is contained in (cl A) union B, without a bar over the last B.
- Why we doubt it: Without the bar this is false when B is not closed.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. The line just before says that c belongs to (cl A) union (cl B), with both bars, and this line only draws the conclusion. Our scan loses thin strokes, so the bar was most likely lost with them. We now record the statement with both bars, which is proved.

## Copson-013: Products with an empty factor
- Status: closed
- Round: 1
- Where: Exercise 21 of Chapter 3, last part, printed p. 45, PDF p. 51
- Also affects: Exercise 12 of Chapter 4, third part, printed p. 61, PDF p. 67
- Book says: A product A x B is closed only if A and B are closed; a product space is complete only if both factors are complete.
- Why we doubt it: If one factor is empty the product is empty, so it is closed and complete whatever the other factor is.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the factors are not empty. The Lean versions list the empty case as a separate alternative. Scope: The two exercises.

## Copson-014: First point of the sequence
- Status: closed
- Round: 1
- Where: Sequences and accumulation points, Section 30, printed pp. 46-47, PDF pp. 52-53
- Also affects: none
- Book says: Any point a_1 of A may start the sequence; each later point is chosen closer to the accumulation point a than the one before.
- Why we doubt it: If a_1=a the next distance would have to be less than zero.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Choose a_1 != a. Scope: The construction only. The result is correct.

## Copson-015: First term outside the space
- Status: closed
- Round: 1
- Where: Cauchy sequence in (0,1), Section 32, printed p. 48, PDF p. 54
- Also affects: none
- Book says: {1/n} is a Cauchy sequence in the space (0,1).
- Why we doubt it: The first term, 1, is not in the space.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Start at n=2. Scope: This example only.

## Copson-016: Nests are required to shrink strictly
- Status: closed
- Round: 1
- Where: Cantor's theorem, Section 34, printed p. 50, PDF p. 56
- Also affects: Baire's theorem, Section 35, printed p. 51, PDF p. 57
- Book says: A nest is a sequence of closed spheres, each a proper subset of the one before (defined on p. 49). Both proofs say that the spheres they construct form a nest.
- Why we doubt it: The proofs show only that each sphere is contained in the one before. Different radii can give the same set of points, and a one-point space has no proper nest.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Drop "proper" from the definition of a nest. Scope: The definition and these two proofs. Both theorems are correct.

## Copson-017: The empty space in Baire's theorem
- Status: closed
- Round: 1
- Where: Baire's theorem, Section 35, printed p. 51, PDF p. 57
- Also affects: none
- Book says: Every complete metric space is of the second category.
- Why we doubt it: The definition of a metric space (p. 21) allows the empty space. It is complete and of the first category.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the space is not empty. Scope: This theorem only.

## Copson-018: Approximation within one fixed distance
- Status: closed
- Round: 1
- Where: Completion, Section 36, printed p. 55, PDF p. 61
- Also affects: Completion, conclusion, Section 36, printed p. 55, PDF p. 61
- Book says: With eps fixed, points a_n are chosen within eps of the terms of a Cauchy sequence. Then {a_n} is called a Cauchy sequence, and its limit is called the limit of the given sequence.
- Why we doubt it: The estimates hold only for that one eps. They do not make {a_n} a Cauchy sequence.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Choose a_n within 1/n of the nth term. Scope: The proof only. The theorem is correct.

## Copson-019: Closure missing in the hint
- Status: closed
- Round: 1
- Where: Exercise 10 of Chapter 4, hint, printed p. 60, PDF p. 66
- Also affects: none
- Book says: Consider the intersection over n of the unions over r >= n of F_r.
- Why we doubt it: This set can be empty. For example, let F_r={1/r} in [0,1]. No closure bar is visible in our scan, which does lose some thin strokes.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take the closure of each union before intersecting. Scope: The hint only. The exercise is correct.

## Copson-020: Separation of a subspace by closed sets
- Status: closed
- Round: 1
- Where: Criterion for connected sets, Section 41, printed p. 64, PDF p. 69
- Also affects: none
- Book says: A subspace A of M is disconnected if and only if it can be covered by two disjoint closed sets of M, each of which meets A. The proof on p. 65 uses the same step.
- Why we doubt it: Let A be the real line without 0. It is disconnected. Two closed sets that cover A also cover the whole line, which is connected, so they cannot be disjoint.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that A is closed, or require only that the two sets do not meet inside A. Scope: The closed version. The version with open sets is correct, and so is the result on p. 65.

## Copson-021: Components of the empty set
- Status: closed
- Round: 1
- Where: Components, Section 43, printed p. 67, PDF p. 72
- Also affects: none
- Book says: A connected set has just one component, the set itself.
- Why we doubt it: The empty set is connected by the book's definition, but it has no component.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the set is not empty. Scope: This remark only.

## Copson-022: Half-open intervals with equal endpoints
- Status: closed
- Round: 1
- Where: Intervals, Section 44, printed p. 68, PDF p. 73
- Also affects: none
- Book says: (a,b] and [a,b) are neither open nor closed.
- Why we doubt it: For a=b they are empty, so they are both open and closed.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume a < b. Scope: This remark only.

## Copson-023: Increasing and decreasing endpoints
- Status: closed
- Round: 1
- Where: Repeated bisection, Section 45, printed p. 69, PDF p. 74
- Also affects: Repeated bisection, upper endpoints, Section 45, printed p. 69, PDF p. 74
- Book says: The left endpoints form an increasing sequence and the right endpoints a decreasing sequence.
- Why we doubt it: One endpoint stays where it is at each step, so neither sequence need be strictly monotone.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. The book writes "strictly" when it means it (pp. 49 and 50, PDF pp. 55 and 56). Without that word, increasing and decreasing are weak, and both statements are true and proved.

## Copson-024: The whole line is left out
- Status: closed
- Round: 1
- Where: Open sets on the line, Section 46, printed p. 70, PDF p. 75
- Also affects: none
- Book says: A component of an open set of real numbers has the form (a,b), (-infinity,b) or (a,infinity).
- Why we doubt it: The component of the whole line is the whole line.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Add (-infinity,infinity) to the list. Scope: This list only.

## Copson-025: Spheres need not be nested
- Status: closed
- Round: 1
- Where: Sequences in totally bounded spaces, Section 50, printed p. 77, PDF p. 82
- Also affects: none
- Book says: Each new sphere N_k, of smaller radius, is taken inside the previous sphere N_(k-1).
- Why we doubt it: The spheres come from a finite cover of the space. The one that contains infinitely many terms need not lie inside N_(k-1).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Do not nest the spheres. It is enough that each sequence is a subsequence of the one before. Scope: The proof only. The theorem is correct.

## Copson-026: A choice made for one value of epsilon
- Status: closed
- Round: 1
- Where: Arzela's theorem, Section 55, printed p. 83, PDF p. 88
- Also affects: none
- Book says: A subsequence chosen with one subdivision of the interval is a Cauchy sequence.
- Why we doubt it: The subdivision, and so the subsequence, was chosen for one eps. Another eps may need a different subsequence.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Repeat the choice for values of eps that tend to 0 and take the diagonal sequence. Scope: The proof only. The theorem is correct.

## Copson-027: Extra pi in the Fourier kernel
- Status: closed
- Round: 1
- Where: Fourier coefficients, Section 58, printed p. 88, PDF p. 93
- Also affects: The inverse mapping, Section 58, printed p. 89, PDF p. 94; Equality of distances, Section 58, printed p. 89, PDF p. 94
- Book says: The Fourier coefficients on [-pi, pi] are written with the kernels exp(n pi i t) and exp(-n pi i t).
- Why we doubt it: These functions have period 2, not 2 pi. With them two different functions can have the same coefficients, so the mapping is not one-to-one and does not preserve distance.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Write exp(n i t) and exp(-n i t). Scope: The kernels. With the usual ones the statements are correct. Changed after the spot check: this entry also said that the mapping is not onto. That relied on a lower limit pi in the odd integral, where our scan shows no minus sign. The scan loses other small marks on the same page, so we now read the limit as -pi and no longer make that claim.

## Copson-028: Completeness is not a topological property
- Status: closed
- Round: 1
- Where: Topological properties, Section 60, printed p. 92, PDF p. 97
- Also affects: none
- Book says: Completeness is listed among the properties that depend only on the open sets.
- Why we doubt it: The real line is complete and homeomorphic to (-1,1), which is not complete.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Delete completeness from the list. It is preserved when the mapping and its inverse are uniformly continuous. Scope: This list only.

## Copson-029: Comparison of a bounded metric
- Status: closed
- Round: 1
- Where: Equivalent metrics, Section 61, printed p. 93, PDF p. 98
- Also affects: none
- Book says: A metric and its bounded version do not satisfy the two-sided comparison of the previous paragraph.
- Why we doubt it: If the first metric is already bounded they do satisfy it.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that the first metric is unbounded. Scope: This remark only.

## Copson-030: Limits that leave out the point itself
- Status: closed
- Round: 1
- Where: Extension of a mapping, Section 65, printed p. 99, PDF p. 104
- Also affects: Continuity of the extension, Section 65, printed p. 100, PDF p. 105; Values on A, Section 65, printed p. 100, PDF p. 105
- Book says: A mapping f defined on a dense set A extends continuously to X if and only if f(x) has a limit as x tends to each point a of X.
- Why we doubt it: The book's limit leaves out x=a (p. 90, repeated on p. 99). Changing f at one point of A leaves its limit there alone, so the limit need not equal f(a) and the extension need not be continuous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Let x tend to a through all of A, including x=a when a is in A. Scope: The theorem and its proof.

## Copson-031: Strict inequality for a distance
- Status: closed
- Round: 1
- Where: Uniform convergence, Section 67, printed p. 103, PDF p. 108
- Also affects: none
- Book says: 0 < M_n < eps, where M_n is the distance from f_n to f.
- Why we doubt it: M_n=0 when f_n=f.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Replace 0 < M_n by 0 <= M_n. Scope: This display only.

## Copson-032: Bounds on an empty compact set
- Status: closed
- Round: 1
- Where: Continuous functions on compact sets, Section 67, printed p. 104, PDF p. 109
- Also affects: none
- Book says: A real function continuous on a compact set attains its supremum and infimum.
- Why we doubt it: The empty set is compact, and a function on it has no values.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the set is not empty. Scope: This statement only.

## Copson-033: A zero bound in the extension lemma
- Status: closed
- Round: 1
- Where: Extension of real functions, Section 68, printed p. 106, PDF p. 111
- Also affects: none
- Book says: If |f| <= M on the closed set there is a continuous g with |g| < M/3 outside it.
- Why we doubt it: If M=0 nothing is less than M/3 in absolute value.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume M > 0. If M=0 take g=0. Scope: The lemma only. The theorem is correct.

## Copson-034: Where the test function must be continuous
- Status: closed
- Round: 1
- Where: Exercise 15 of Chapter 7, second part, printed p. 109, PDF p. 114
- Also affects: none
- Book says: A subset A is connected if every function that is continuous on the whole space and takes only the values +1 and -1 on A is constant on A.
- Why we doubt it: The real line without 0 is disconnected. A function continuous on the whole line with values +1 and -1 off 0 is still constant.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The function should be continuous on A only. Scope: The second part of the exercise.

## Copson-035: Nonempty closed sets in a compact space
- Status: closed
- Round: 1
- Where: Exercise 16 of Chapter 7, second part, printed p. 109, PDF p. 114
- Also affects: none
- Book says: A decreasing sequence of closed subsets of a compact space has a nonempty intersection.
- Why we doubt it: This fails if the sets are empty.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that each set is not empty. Scope: This part of the exercise only.

## Copson-036: Differences from a fixed term
- Status: closed
- Round: 1
- Where: Exercise 18 of Chapter 7, printed p. 110, PDF p. 115
- Also affects: none
- Book says: With l_n = k_n - k_(n_0), where n_0 depends on eps, the sequence {a_(l_n)} converges to a_0.
- Why we doubt it: For a fixed n_0 the distances only become less than eps. They need not tend to zero, for example for the rotation of a circle by one radian.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use l_n = k_(n+1) - k_n. Scope: This step only. The conclusion of the exercise is correct.

## Copson-037: The two fixed points may coincide
- Status: closed
- Round: 1
- Where: Bilinear mappings, Section 70, printed p. 111, PDF p. 116
- Also affects: none
- Book says: The mapping (az+b)/(cz+d) of the extended plane has two fixed points.
- Why we doubt it: The mapping z+1 fixes only the point at infinity, and the identity fixes every point. If c != 0 the quadratic equation for the fixed points may have a double root.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume c != 0 and say "two fixed points, which may coincide". Scope: This example only.

## Copson-038: Limit of an iteration
- Status: closed
- Round: 1
- Where: Solution by iteration, Section 71, printed p. 112, PDF p. 117
- Also affects: none
- Book says: If the sequence a_(n+1) = f(a_n) converges, its limit is a root of x=f(x).
- Why we doubt it: This can fail if f is not continuous at the limit.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Assume that f is continuous. Scope: This sentence only.

## Copson-039: Mean value formula
- Status: closed
- Round: 1
- Where: Solution by iteration, Section 71, printed p. 112, PDF p. 117
- Also affects: none
- Book says: f(x_1)-f(x_2)=f'(xi)(x_2-x_2).
- Why we doubt it: The right side is zero as printed. Changing one subscript to get x_2-x_1 would give the wrong sign.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The last factor should be x_1-x_2. Scope: Misprint in this display.

## Copson-040: Strict error bound
- Status: closed
- Round: 1
- Where: Contraction mappings, Section 72, printed p. 113, PDF p. 118
- Also affects: none
- Book says: The distance rho(a_m,a_n) is strictly less than the bound obtained from the geometric series.
- Why we doubt it: If a_2=a_1 both sides are zero.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Replace < by <=. Scope: This display only.

## Copson-041: The image of the fixed point may leave the sphere
- Status: closed
- Round: 1
- Where: A power of f is a contraction, Section 73, printed p. 115, PDF p. 120
- Also affects: none
- Book says: If a power g of f is a contraction on the sphere N_0 with fixed point alpha, then f(alpha) is also a fixed point of g, and so f(alpha) = alpha.
- Why we doubt it: The fixed point of g is unique only in N_0. If f(alpha) lies outside N_0 the argument stops, and f may have no fixed point in N_0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that f(alpha) lies in N_0, for example that f maps N_0 into itself. Scope: The local form. When g is a contraction on the whole space nothing is missing.

## Copson-042: The interval about the first approximation
- Status: closed
- Round: 1
- Where: Newton's method, Section 74, printed p. 116, PDF p. 121
- Also affects: none
- Book says: Under bounds that hold on [a,b], the approximations converge to a root within delta of x_0.
- Why we doubt it: The interval of radius delta about x_0 may reach outside [a,b], where nothing is assumed. For x-2 on [0,1] there is no root in [a,b] at all.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the interval about x_0 lies in [a,b]. Scope: This result only.

## Copson-043: The condition for a contraction
- Status: closed
- Round: 1
- Where: Systems of linear equations, Section 75, printed p. 118, PDF p. 123
- Also affects: none
- Book says: The condition seems to read: sum |a_rs|^2 - k^2 < 1.
- Why we doubt it: With a minus sign the condition does not give a contraction. The one-dimensional identity satisfies it with k = 1/2.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. The scan has lost one stroke of an equals sign. The condition is: sum |a_rs|^2 = k^2 < 1. That is what the rest of the argument uses, and it is proved.

## Copson-044: Strict estimates for equal points
- Status: closed
- Round: 1
- Where: Condition on f, Section 77, printed p. 122, PDF p. 127
- Also affects: Systems of equations, Section 78, printed p. 124, PDF p. 129; Systems of equations, next line, Section 78, printed p. 124, PDF p. 129
- Book says: The Lipschitz condition on f, and two integral estimates built from it, have strict signs.
- Why we doubt it: When the two points, or the two curves, are equal, both sides are zero.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Replace < by <=. Scope: These estimates. The theorems are correct.

## Copson-045: A as a subspace of C1[0,1]
- Status: closed
- Round: 1
- Where: Boundary value problem, Section 79, printed p. 126, PDF p. 131
- Also affects: none
- Book says: The functions that vanish at 0, with metric sup |x1' - x2'|, form a subspace of the complete metric space C1[0,1].
- Why we doubt it: We took C1[0,1] to have the metric sup |x1 - x2|, which is different.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. Page 57 (PDF 63) gives C1[a,b] the metric |x(a) - y(a)| + sup |x' - y'|. For functions that vanish at 0 the first term is zero, so the two metrics agree. This is now proved.

## Copson-046: The bound on lambda is not enough
- Status: closed
- Round: 1
- Where: Boundary value problem, Section 79, printed p. 127, PDF p. 132
- Also affects: none
- Book says: With |lambda| < 2 delta/M and the contraction bound, the theorem on p. 114 applies.
- Why we doubt it: That theorem needs rho(0,f(0)) < delta (1-k). The bound gives only that f maps the sphere of radius delta into itself.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Since |lambda| M/2 < delta, a smaller closed sphere is also mapped into itself. Apply the contraction theorem there. Scope: This step only. The conclusion is correct.

## Copson-047: Wrong second boundary condition
- Status: closed
- Round: 1
- Where: Boundary value problem, Section 79, printed p. 127, PDF p. 132
- Also affects: none
- Book says: The conditions x(0)=c_0, x'(0)=c_1 are reduced to zero boundary values.
- Why we doubt it: The problem has conditions at 0 and at 1. A condition on x'(0) does not control x(1).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The second condition should be x(1)=c_1. Then replace x by x-c_0-(c_1-c_0)t. Scope: This remark only.

## Copson-048: A sufficient condition called necessary
- Status: closed
- Round: 1
- Where: Volterra's equation, Section 81, printed p. 130, PDF p. 135
- Also affects: none
- Book says: The mapping is a contraction only for sufficiently small |lambda|.
- Why we doubt it: If the kernel is zero it is a contraction for every lambda.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that it is a contraction if |lambda| is sufficiently small. Scope: This sentence only.

## Copson-049: Upper limit in the iterated mapping
- Status: closed
- Round: 1
- Where: Volterra's equation, Section 81, printed p. 130, PDF p. 135
- Also affects: none
- Book says: The sum in the formula for y^(n)(s) has integrals from a to b.
- Why we doubt it: The iterated kernels are integrated only up to s. For the kernel 1 on [0,1] the printed formula gives a wrong value at s=0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The integrals should run from a to s, as on p. 131. Scope: Misprint in this display.

## Copson-050: Wrong letter in the factorial
- Status: closed
- Round: 1
- Where: Bound for the iterated kernels, Section 81, printed p. 130, PDF p. 135
- Also affects: none
- Book says: |K_r(s,t)| <= M^r(s-t)^(r-1)/(n-1)!.
- Why we doubt it: The bound must depend on r. With n=3 it fails already for r=1 and K=M=1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The denominator should be (r-1)!. Scope: Misprint in this display.

## Copson-051: A zero contraction constant
- Status: closed
- Round: 1
- Where: Volterra's equation, Section 81, printed p. 131, PDF p. 136
- Also affects: Inverse functions, Section 82, printed p. 133, PDF p. 138
- Book says: The contraction constant k lies strictly between 0 and 1.
- Why we doubt it: On p. 131 it is 0 when lambda = 0. On p. 133 it is 0 when the two bounds m and M are equal.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Replace 0 < k by 0 <= k, or exclude these cases. Scope: These two lines. The theorems are correct.

## Copson-052: Continuity claimed on too large a set
- Status: closed
- Round: 1
- Where: Inverse functions, Section 82, printed p. 133, PDF p. 138
- Also affects: none
- Book says: The mapping f(x,t) built from F is continuous on X x T, where X is the whole real line.
- Why we doubt it: The conditions on F hold only for |x-a| < delta. Outside that interval F may be discontinuous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Restrict x to |x-a| < delta. Scope: This sentence only. The theorem is local.

## Copson-053: Strict estimates in the implicit function theorem
- Status: closed
- Round: 1
- Where: Implicit functions, Section 82, printed p. 135, PDF p. 140
- Also affects: none
- Book says: The estimates for the components and for the whole vector are written with <.
- Why we doubt it: For x=x' both sides are zero.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume x != x', or replace < by <=. Scope: These two lines. The theorem is correct.

## Copson-054: Missing condition on the second point
- Status: closed
- Round: 1
- Where: Implicit functions, Section 82, printed p. 135, PDF p. 140
- Also affects: none
- Book says: The contraction estimate for x and x' is said to hold when |x| < delta.
- Why we doubt it: Nothing is then known about x', and the estimate can fail if x' is far away.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Also assume |x'| < delta. Scope: Omission in this line. The theorem is correct.

## Copson-055: Intermediate points need not vary continuously
- Status: closed
- Round: 1
- Where: Differentiability of the implicit function, Section 82, printed p. 136, PDF p. 141
- Also affects: none
- Book says: The coefficients, which are derivatives taken at mean value points, are called continuous functions of the increments.
- Why we doubt it: The mean value theorem gives some point for each increment. The choice need not be continuous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say only that the coefficients tend to their values at the base point, which is all that is used. Scope: This step only. The result is correct.

## Copson-056: Missing exponent in the norm
- Status: closed
- Round: 1
- Where: Sequence spaces, Section 83, printed p. 139, PDF p. 144
- Also affects: none
- Book says: The norm is (sum |x_n|)^(1/p).
- Why we doubt it: The sum can diverge for a sequence in the space, and the expression does not scale like a norm.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The norm should be (sum |x_n|^p)^(1/p). Scope: Misprint in this display.

## Copson-057: Complex inner products need complex scalars
- Status: closed
- Round: 1
- Where: Schwarz's inequality, Section 84, printed p. 140, PDF p. 145
- Also affects: Equality in Schwarz's inequality, Section 84, printed p. 140, PDF p. 145; Triangle inequality, Section 84, printed p. 140, PDF p. 145
- Book says: X is any vector space with a complex valued product <x,y>. Then |<x,y>|^2 <= <x,x><y,y>, with equality only for dependent x and y.
- Why we doubt it: Vector spaces may have real scalars (examples on p. 138). Over real scalars with complex values the axioms control only the real part of the product, and the inequality can fail.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Take complex scalars, or real scalars with a real valued product. Scope: The inequality, its equality case and one step in the proof of the triangle inequality. The triangle inequality itself is correct.

## Copson-058: Interval of length zero
- Status: closed
- Round: 1
- Where: Inner product by an integral, Section 84, printed p. 140, PDF p. 145
- Also affects: none
- Book says: The integral of x(t) times the conjugate of y(t) over [a,b] is an inner product on the continuous functions.
- Why we doubt it: If a=b every integral is zero, but not every function is.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume a < b. Scope: This example only.
