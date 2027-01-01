# Objections: Shirali and Vasudeva, Metric Spaces

Places where the printed book appears to be wrong, or to rely on something it
does not say. Entries marked `waiting` need a search of the full text; entries
marked `closed` have a verdict and need no reply.

- Answers go in `REPLY.md`, headed `## Vasudeva-NNN, round N`. This file is not
  edited by the responder.
- IDs are permanent. They record the order of discovery, not page order.
- Pages are given as printed page, then PDF page (PDF = printed + 7).
- Confirmed problems are written up in page order in `errata.tex`, with the
  corrected statement and the Lean names.

## Vasudeva-001: Image of an intersection
- Status: closed
- Round: 1
- Where: Images and intersections, Section 0.1, printed p. 3, PDF p. 10
- Also affects: none
- Book says: The image of an intersection of sets equals the intersection of their images.
- Why we doubt it: Only one inclusion holds. A constant map sends two disjoint one-point sets to the same point, so the images meet although the sets do not.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace equality by contained in , or assume that f is one-to-one. Scope: This formula only.

## Vasudeva-002: Empty blocks in a partition
- Status: closed
- Round: 1
- Where: Equivalence classes and partitions, Section 0.2, printed p. 4, PDF p. 11
- Also affects: none
- Book says: If a pairwise disjoint family partitions X, the equivalence classes of the induced relation are precisely the members of the family.
- Why we doubt it: A member of the family may be empty, but an equivalence class never is.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Require the members to be nonempty, or say that the classes are the nonempty members. Scope: This remark only.

## Vasudeva-003: Wrong endpoint in the triangle inequality
- Status: closed
- Round: 1
- Where: Triangle inequality, Section 0.3, printed p. 5, PDF p. 12
- Also affects: none
- Book says: |x-y| <= |x-z|+|z-x|.
- Why we doubt it: For z=x the right side is zero, whatever y is.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The last term should be |z-y|. Scope: Misprint in this display only.

## Vasudeva-004: Parameter in the kernel estimate
- Status: closed
- Round: 1
- Where: Proof of Proposition 0.8.4, printed p. 13, PDF p. 20
- Also affects: none
- Book says: sqrt(n)(1-delta^2)^n=sqrt(n)/(1+b)^n <= b^{-1}/sqrt(n), where 1-delta^2=1/b.
- Why we doubt it: The display needs 1-delta^2=1/(1+b). With 1/b the first equality is false.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace 1/b by 1/(1+b). Scope: Misprint in the proof. The proposition is correct.

## Vasudeva-005: Tail estimate for a Cauchy sequence
- Status: closed
- Round: 1
- Where: Proof of Proposition 0.11.1, printed p. 19, PDF p. 26
- Also affects: none
- Book says: From |x_n-x_m|<2alpha it is concluded that alpha-|x_n-x_m|>alpha.
- Why we doubt it: Subtracting a nonnegative number from alpha cannot give more than alpha. The bound 2alpha is also too weak for the later estimate (0.4).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take the tail so that |x_n-x_m|<alpha/2; then alpha-|x_n-x_m|>alpha/2. Scope: The proof only. The proposition is correct.

## Vasudeva-006: Strict triangle inequality
- Status: closed
- Round: 1
- Where: Proof of Theorem 0.11.5, printed p. 21, PDF p. 28
- Also affects: none
- Book says: |xi_n-x_n+x_n-xi|<|xi_n-x_n|+|x_n-xi|.
- Why we doubt it: The two sides can be equal, for example when all the terms are zero.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace the first < by <= . The final bound by eps is still strict. Scope: Misprint in the proof. The theorem is correct.

## Vasudeva-007: An upper bound is said to lie in the set
- Status: closed
- Round: 1
- Where: Proof of Theorem 0.11.6, printed p. 21, PDF p. 28
- Also affects: none
- Book says: For an upper bound b of A: a+m/n >= b in A.
- Why we doubt it: An upper bound need not belong to the set.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Delete "in A". Only the inequality is used. Scope: Misprint in the proof. The theorem is correct.

## Vasudeva-008: A lower grid point equal to the largest element
- Status: closed
- Round: 1
- Where: Proof of Theorem 0.11.6, printed p. 22, PDF p. 29
- Also affects: none
- Book says: x_n<x for some x in A, where x_n is one grid step below the least upper bound on the grid.
- Why we doubt it: If a is the largest element of A then x_n=a, and no element of A is larger.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace x_n<x by x_n <= x. The argument continues, because eta<x_n. Scope: The proof only. The theorem is correct.

## Vasudeva-009: Are one-point intervals allowed?
- Status: closed
- Round: 1
- Where: Example 1.2.2(x), printed p. 33, PDF p. 40
- Also affects: Example 2.1.18(vi), printed p. 70, PDF p. 77; Example 3.6.13(ii), printed p. 130, PDF p. 137
- Book says: The integral of |f - g| is a metric on the continuous functions on [a,b] (1.2.2); every point of an interval is a limit point of it (2.1.18); a sequence does not converge uniformly in any interval of R (3.6.13).
- Why we doubt it: All three fail for a one-point interval [a,a]. Theorem 4.1.4 (p. 158, PDF 165) says the connected subsets of R are exactly the intervals, and p. 157 (PDF 164) says one-point sets are connected, so that theorem counts a one-point set as an interval.
- Please search for: Any definition of "interval"; "a < b" next to [a,b]; "degenerate", "non-degenerate" or "nondegenerate" interval; "of positive length"; whether Chapter 1 or Section 2.1 fixes a convention.
- What would change our mind: A statement that intervals have more than one point, at least for Chapters 1 to 3.
- Verdict: edge case. Section 2.1 (p. 75, PDF 82) says that a one-point set is "a closed interval with identical endpoints", so the three statements do cover [a,a] and fail there. Assume a < b. Scope: These three statements. Checked on our scan after the reply of round 1.

## Vasudeva-010: Division by a zero distance
- Status: closed
- Round: 1
- Where: Proof of Proposition 1.2.3, printed p. 35, PDF p. 42
- Also affects: none
- Book says: t/(1+t) is rewritten as 1/(1+1/t) with t a distance or a sum of distances.
- Why we doubt it: The distance may be zero.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Treat zero distance separately, or use that t/(1+t) is increasing. Scope: The proof only. The proposition is correct.

## Vasudeva-011: Pointwise convergence and metrics
- Status: closed
- Round: 1
- Where: Remark after Examples 1.3.5, printed p. 44, PDF p. 51
- Also affects: none
- Book says: Pointwise convergence on [a,b] cannot be described by any metric on a "nontrivial class of functions" (citing Dugundji, p. 273).
- Why we doubt it: "Nontrivial" is not defined. On the constant functions, which form an infinite class, pointwise convergence is described by |f(a) - g(a)|. The claim is true for all continuous functions on [a,b] when a < b.
- Please search for: What Dugundji, *Topology*, p. 273 states and for which class of functions; any other use of "nontrivial class"; whether the book later names the class it means (for example C[a,b]).
- What would change our mind: A precise class of functions for which the claim is made.
- Verdict: error. The claim is too broad: it fails for the constant functions, and also for the affine functions, where |f(a) - g(a)| + |f(b) - g(b)| describes pointwise convergence. The book does not name a class; the text around it is about C[a,b]. State the claim for all continuous functions on [a,b] with a < b. Dugundji p. 273 was not checked. Scope: This remark only.

## Vasudeva-012: Counterexample needs two coordinates
- Status: closed
- Round: 1
- Where: Exercise 1.6.2, hint, printed p. 58, PDF p. 65
- Also affects: none
- Book says: d_p with 0<p<1 is not a metric on C^n; the hint uses the points (1,1,0,...), (0,1,0,...) and 0.
- Why we doubt it: These points need n >= 2. For n=1 the formula is the usual distance, which is a metric.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume n >= 2. Scope: The hint and the answer to this exercise.

## Vasudeva-013: Zero is on the wrong side of the jump
- Status: closed
- Round: 1
- Where: Exercise 1.6.6, hint to (b), printed p. 59, PDF p. 66
- Also affects: none
- Book says: The metric of 6(a) comes from f(x)=x for x<0 and f(x)=x+1 for x >= 0.
- Why we doubt it: In 6(a) the extra 1 is added when exactly one point is strictly positive, so zero belongs with the negative numbers. The printed f gives distance 2 between -1 and 0; 6(a) gives 1.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use f(x)=x for x <= 0 and f(x)=x+1 for x>0. Scope: The hint only.

## Vasudeva-014: Empty traces in a subspace base
- Status: closed
- Round: 1
- Where: Second countability of subspaces, after Examples 2.3.7, printed p. 83, PDF p. 90
- Also affects: none
- Book says: The intersections of the sets of a base with a subspace form a base for the subspace.
- Why we doubt it: An intersection can be empty, and Definition 2.3.4 requires the members of a base to be nonempty.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Discard the empty intersections. Scope: This remark only. Subspaces of second countable spaces are second countable.

## Vasudeva-015: Density test for the wrong set
- Status: closed
- Round: 1
- Where: Remark after Definition 2.3.12, printed p. 85, PDF p. 92
- Also affects: none
- Book says: A subset of X_0 is dense if and only if X_0^c has empty interior.
- Why we doubt it: The condition does not mention the subset. For X_0=R it would make the empty set dense.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Delete "of": the subset X_0 is dense if and only if X_0^c has empty interior. Scope: Misprint in this remark only.

## Vasudeva-016: Interior points at the ends of the interval
- Status: closed
- Round: 1
- Where: Proof of Theorem 2.4.7, printed p. 91, PDF p. 98
- Also affects: none
- Book says: For x_0 in the interior of a subset of [0,1] there is eps>0 with [x_0-eps,x_0+eps] inside the subset.
- Why we doubt it: The interior is taken in [0,1], so x_0 may be 0 or 1, and then no such interval lies in [0,1].
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Intersect the interval with [0,1] and use one-sided derivatives at the ends. Scope: The proof only. The theorem is correct.

## Vasudeva-017: Right-hand derivative at the right endpoint
- Status: closed
- Round: 1
- Where: Generic non-differentiability, Section 2.4, printed p. 92, PDF p. 99
- Also affects: none
- Book says: A is the set of f in C[0,1] having a finite right-hand derivative at some x in [0,1], tested by all h>0 with x+h in [0,1].
- Why we doubt it: At x=1 there is no such h, so the condition holds for every function and A is the whole space. It is then not of category I.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Take x in [0,1). The sets E_n on the same page already do this. Scope: The definition of A. The conclusion is correct with this change.

## Vasudeva-018: A parallelogram is called a rectangle
- Status: closed
- Round: 1
- Where: Proof that E_n is nowhere dense, Section 2.4, printed p. 93, PDF p. 100
- Also affects: none
- Book says: The points (x_{k-1},f(x_{k-1}) +/- (1/2)eps) and (x_k,f(x_k) +/- (1/2)eps) are the vertices of a rectangle.
- Why we doubt it: They form a parallelogram. It is a rectangle only if f(x_{k-1})=f(x_k).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace "rectangle" by "parallelogram"in both places. Scope: The wording of the proof. The sawtooth function can still be drawn inside.

## Vasudeva-019: Strict bound for an oscillation
- Status: closed
- Round: 1
- Where: Proof of Proposition 2.4.12, printed p. 96, PDF p. 103
- Also affects: none
- Book says: If f(a)-eps/2<f(x)<f(a)+eps/2 on I, then sup f - inf f on I <eps.
- Why we doubt it: The supremum and infimum may equal the two bounds, which gives eps exactly.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace <eps by <= eps in the two conclusions. Scope: The proof only. The proposition is correct.

## Vasudeva-020: Oscillation at a discontinuity
- Status: closed
- Round: 1
- Where: Proof of Proposition 2.4.12, printed p. 96, PDF p. 103
- Also affects: none
- Book says: If every interval I about a contains x with |f(x)-f(a)| >= eps, then sup f - inf f on I >= 2eps.
- Why we doubt it: The values may differ from f(a) on one side only. A function with a single jump of height 1 has oscillation 1, not 2.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace 2eps by eps. Scope: The proof only. The proposition is correct.

## Vasudeva-021: Two points that may coincide
- Status: closed
- Round: 1
- Where: Exercise 2.5.3, printed p. 98, PDF p. 105
- Also affects: Exercise 4.4.4, printed p. 168, PDF p. 175
- Book says: Any two points x, y have disjoint open balls about them (2.5.3). A space is totally disconnected if each pair of points is separated by a disconnection (4.4.4).
- Why we doubt it: For x=y both are impossible. The hints use d(x,y)>0 and x<y.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Say "distinct points". Scope: The wording of these two exercises.

## Vasudeva-022: Middle thirds on the negative axis
- Status: closed
- Round: 1
- Where: Exercise 2.5.16, hint, printed p. 101, PDF p. 108
- Also affects: none
- Book says: Every interval (a,b) contains an interval of the form (2.3), where k and m are positive integers.
- Why we doubt it: With k positive, every interval (2.3) lies to the right of zero. An interval (a,b) of negative numbers contains none.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Let k be any integer, or take (a,b) contained in (0,1), which is all that the exercise needs. Scope: The hint only.

## Vasudeva-023: Complement of an open set
- Status: closed
- Round: 1
- Where: Exercise 2.5.19, hint, printed p. 101, PDF p. 108
- Also affects: none
- Book says: A is open if and only if A^c is open.
- Why we doubt it: The complement of an open set is closed.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace the second "open" by "closed". Scope: Misprint in the hint.

## Vasudeva-024: A ball inside an empty set
- Status: closed
- Round: 1
- Where: Exercise 2.5.21, printed p. 102, PDF p. 109
- Also affects: none
- Book says: E is nowhere dense if and only if for every open subset G there is a ball contained in G\E.
- Why we doubt it: For G empty there is no such ball.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Take G nonempty. Scope: This exercise.

## Vasudeva-025: Image of a preimage
- Status: closed
- Round: 1
- Where: Proof that (ii) implies (iii), Section 3.1, printed p. 107, PDF p. 114
- Also affects: none
- Book says: f(f^{-1}(cl B))=cl B.
- Why we doubt it: The left side contains only values of f, and the closure of B may contain other points.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace = by contained in , which is what the proof needs. Scope: The proof only. The theorem is correct.

## Vasudeva-026: One-sided limits at the ends of the interval
- Status: closed
- Round: 1
- Where: Example 3.2.5(iii), printed p. 111, PDF p. 118
- Also affects: none
- Book says: The limits of f and of its restriction to the irrationals do not exist at rational points of [0,1].
- Why we doubt it: At 0 and 1 only one side is available, and the limit from that side exists.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Say "rational points of (0,1)". Scope: This example. Its conclusion is correct, since one interior rational point is enough.

## Vasudeva-027: An isometry need not be onto
- Status: closed
- Round: 1
- Where: Remark after Example 3.5.3, printed p. 120, PDF p. 127
- Also affects: Exercise 3.8.18, printed p. 148, PDF p. 155
- Book says: An isometry is necessarily a homeomorphism; an isometry between X_1 and X_2 is a homeomorphism between them.
- Why we doubt it: Definition 1.5.2, p. 55 (PDF 62), allows an isometry that is not onto, and Exercise 3.8.16 uses one. The inclusion of (0,infinity) in R is an isometry but not a homeomorphism onto R.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Add "onto", or say that it is a homeomorphism onto its image. Scope: These two statements.

## Vasudeva-028: Cutoff for uniform convergence
- Status: closed
- Round: 1
- Where: Example 3.6.4, printed p. 126, PDF p. 133
- Also affects: none
- Book says: If n_0 >= (cot eps)/alpha, then |f_n(x)-f(x)|<eps for all n >= n_0 and x >= alpha.
- Why we doubt it: If (cot eps)/alpha is an integer, taking n=n_0 and x=alpha gives equality.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take n_0>(cot eps)/alpha, as in the sentence before. For eps >= pi/2 nothing needs proof. Scope: This estimate. The convergence is uniform as claimed.

## Vasudeva-029: Strict inequality between equal points
- Status: closed
- Round: 1
- Where: Remark 3.7.5, printed p. 134, PDF p. 141
- Also affects: Exercise 3.8.7, hint, printed p. 145, PDF p. 152; Exercise 5.6.14, hint, printed p. 197, PDF p. 204
- Book says: d(Tx,Ty)<d(x,y) for all x,y (3.7.5); |f(x)-f(y)|<|x-y| for x,y>0 (3.8.7); d(T^{n+1}x_0,x)<d(T^nx_0,x) for the fixed point x (5.6.14).
- Why we doubt it: Each fails when the two points are equal, since both sides are zero. In 5.6.14 this happens once the iterates reach x.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Require distinct points in the first two and use <= in the third. Exercise 5.6.13 does say x != y. Scope: The wording of these three places. Their conclusions are correct.

## Vasudeva-030: Picard radius for the zero function
- Status: closed
- Round: 1
- Where: Theorem 3.7.12, printed p. 139, PDF p. 146
- Also affects: none
- Book says: delta =min {a,b/K} with K=sup|f|.
- Why we doubt it: If f is identically zero then K=0 and b/K is undefined.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Take delta =a when K=0. Scope: The formula for delta.

## Vasudeva-031: Domain of the circle map
- Status: closed
- Round: 1
- Where: Exercise 3.8.9, printed pp. 145-146, PDF pp. 152-153
- Also affects: none
- Book says: X=[0,2pi ], with f(t)=e^{it} for 0 <= t<2pi one-to-one and onto the unit circle.
- Why we doubt it: The function is not defined at 2pi . If it is extended by the same formula, it is not one-to-one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take X=[0,2pi ). Scope: Misprint in this exercise.

## Vasudeva-032: Open or closed injections
- Status: closed
- Round: 1
- Where: Exercise 3.8.11, printed p. 146, PDF p. 153
- Also affects: none
- Book says: A one-to-one function from X_1 to X_2 is a homeomorphism if and only if it is continuous and either open or closed.
- Why we doubt it: Page 3 (PDF 10) defines one-to-one without onto. The inclusion of (0,infinity) in R is one-to-one, continuous and open, but not onto.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume that the function is one-to-one and onto. Scope: This exercise.

## Vasudeva-033: Missing root in the shift isometry
- Status: closed
- Round: 1
- Where: Exercise 3.8.16, hint, printed p. 148, PDF p. 155
- Also affects: none
- Book says: d(phi(x),phi(y))=sum |x_i-y_i|^p=d(x,y).
- Why we doubt it: The distance in l_p is the p-th root of this sum.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Put the sum to the power 1/p. Scope: Misprint in the hint.

## Vasudeva-034: Negative bound on an empty set
- Status: closed
- Round: 1
- Where: Exercise 3.8.22, printed p. 150, PDF p. 157
- Also affects: none
- Book says: If |f(x)| <= M on the closed set F, then the extension satisfies |f^*(x)| <= M on R.
- Why we doubt it: If F is empty, the hypothesis holds for negative M, but the conclusion cannot.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume M >= 0 or F nonempty. Scope: This exercise.

## Vasudeva-035: The empty set is a proper subset
- Status: closed
- Round: 1
- Where: Theorem 4.1.3(iv), printed pp. 157-158, PDF pp. 164-165
- Also affects: none
- Book says: X is disconnected if and only if a proper subset of X is both open and closed.
- Why we doubt it: Page 2 (PDF 9) calls Y contained in X proper when Y != X, so the empty set is proper. It is open and closed in every space.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Say "nonempty proper subset". Scope: Part (iv) of this theorem.

## Vasudeva-036: Union of an empty family
- Status: closed
- Round: 1
- Where: Theorem 4.1.16, printed p. 161, PDF p. 168
- Also affects: none
- Book says: The union of a family of connected sets with nonempty intersection is connected.
- Why we doubt it: If the family is empty, its intersection in X is all of X, while its union is the empty set.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Take the family nonempty. This matters only if the empty set is not counted as connected. Scope: This theorem.

## Vasudeva-037: Balls in the fan must be small
- Status: closed
- Round: 1
- Where: Example 4.2.2(iii), printed p. 164, PDF p. 171
- Also affects: none
- Book says: For a=(3/4,0), S(a,r) meet Y meets a ray from (0,0) in a set that is open and closed in S(a,r) meet Y.
- Why we doubt it: No bound on r is given. A ball containing (0,0) meets the rays in pieces joined at that point, and these are not open.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take r<3/4, so that the ball does not contain the origin. Scope: This argument. The space is not locally connected, as claimed.

## Vasudeva-038: A net with no points
- Status: closed
- Round: 1
- Where: Example 5.1.9(i), printed p. 174, PDF p. 181
- Also affects: none
- Book says: For an integer n>(b-a)/eps, the n-1 interior division points form an eps-net.
- Why we doubt it: If b-a<eps, then n=1 is allowed and there are no interior points.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Take n >= 2 as well. Scope: This example.

## Vasudeva-039: Bolzano-Weierstrass property
- Status: closed
- Round: 1
- Where: Opening of Section 5.2, printed p. 178, PDF p. 185
- Also affects: none
- Book says: Every bounded point set in R has at least one limit point.
- Why we doubt it: A finite set is bounded and has no limit points.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say "every bounded infinite point set". Scope: This sentence. The sequence version given next is correct.

## Vasudeva-040: Extreme values of the empty set
- Status: closed
- Round: 1
- Where: Proposition 5.3.4, printed p. 183, PDF p. 190
- Also affects: none
- Book says: If K contained in R is closed and bounded, then sup K and inf K are in K.
- Why we doubt it: The empty set is closed and bounded.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Take K nonempty. Scope: This proposition.

## Vasudeva-041: Distance to a set replaced by distance to a point
- Status: closed
- Round: 1
- Where: Proof of Proposition 5.4.3, printed p. 185, PDF p. 192
- Also affects: none
- Book says: For z in A: d(y,A) <= d(y,x)+d(x,z)<r-d(x,A)+d(x,A)=r.
- Why we doubt it: The last step replaces d(x,z) by d(x,A), which may be smaller.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take the infimum over z first: d(y,A) <= d(y,x)+d(x,A)<r. Scope: The proof only. The proposition is correct.

## Vasudeva-042: Distance to an empty complement
- Status: closed
- Round: 1
- Where: Proof of Theorem 5.4.4, printed p. 186, PDF p. 193
- Also affects: none
- Book says: x -> d(x,X\U) is a strictly positive continuous function on K.
- Why we doubt it: The set U may be all of X, and then the distance to its complement is not defined.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. If U=X, any r>0 will do. Otherwise argue as printed. Scope: The proof only. The theorem is correct.

## Vasudeva-043: Intervals with equal endpoints
- Status: closed
- Round: 1
- Where: Proof of Theorem 5.5.5, printed p. 190, PDF p. 197
- Also affects: none
- Book says: union_i(x_i-delta,x_i-delta) contains [0,1].
- Why we doubt it: These intervals are empty.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The right endpoint should be x_i+delta, as in the line before. Scope: Misprint in the proof.

## Vasudeva-044: Net points outside the set
- Status: closed
- Round: 1
- Where: Proof of Theorem 5.5.6, printed p. 193, PDF p. 200
- Also affects: none
- Book says: The truncated points y^{(j)}=(u_1,...,u_N,0,0,...) form an eps-net for Y.
- Why we doubt it: Definition 5.1.7, p. 173 (PDF 180), requires the points of a net to lie in the space, and Definition 5.1.8 applies it to Y itself. Truncated points need not be in Y.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Each truncated point is the head of some point of Y. Use those points, with smaller tolerances. Scope: The proof only. The theorem is correct.

## Vasudeva-045: Distance between two functions
- Status: closed
- Round: 1
- Where: Exercise 5.6.9, printed p. 196, PDF p. 203
- Also affects: none
- Book says: d(f,g)=sup{|f(s)-f(t)|:0 <= t <= 1}.
- Why we doubt it: The right side does not contain g, and s is not specified.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace |f(s)-f(t)| by |f(t)-g(t)|. Scope: Misprint in this exercise.

## Vasudeva-046: Order of the points in the mean value theorem
- Status: closed
- Round: 1
- Where: Exercise 5.6.19, hint, printed p. 198, PDF p. 205
- Also affects: none
- Book says: For y != x there is xi with x<xi<y.
- Why we doubt it: This is impossible when y<x.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume x<y, or say that xi lies between x and y. Scope: The hint only.

## Vasudeva-047: Product form of a finite intersection
- Status: closed
- Round: 1
- Where: Finite intersections of cylinders, Section 6.1, printed p. 202, PDF p. 209
- Also affects: none
- Book says: <A_{i_1}> meet ... meet <A_{i_n} >= product_{j=1}^n(A_{i_j} x product{X_i:i != i_1,...,i_n}).
- Why we doubt it: The product over the free coordinates is repeated n times.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Move it outside: (product_{j=1}^nA_{i_j}) x product{X_i:i != i_1,...,i_n}. Scope: This display only.

## Vasudeva-048: Preimage placed in the wrong space
- Status: closed
- Round: 1
- Where: Proof of Proposition 6.2.10, printed p. 207, PDF p. 214
- Also affects: none
- Book says: f^{-1}(G_i x product_{j != i}X_j) is open in product_{j=1}^nX_j.
- Why we doubt it: A preimage under f is a subset of the domain of f, not of the product.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. It is open in the domain. Scope: Misprint in the proof.

## Vasudeva-049: Repeated index in a minimum
- Status: closed
- Round: 1
- Where: Proof of Proposition 6.2.12, printed p. 208, PDF p. 215
- Also affects: none
- Book says: delta =min {delta_1,delta_1,...,delta_n}.
- Why we doubt it: This leaves out delta_2.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The second entry should be delta_2. Scope: Misprint in the proof.

## Vasudeva-050: Second strict inequality
- Status: closed
- Round: 1
- Where: Proof of Proposition 6.3.2, printed p. 210, PDF p. 217
- Also affects: none
- Book says: d_n(y_n,x_n)+d_n(x_n,x_n^{(1)})<r+d_n(x_n,x_n^{(1)})<r_1.
- Why we doubt it: The definition of r as a minimum allows equality in the second step.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace the second < by <= . The combined inequality is still strict. Scope: The proof only. The proposition is correct.

## Vasudeva-051: Connected infinite products without a bound on the metrics
- Status: closed
- Round: 1
- Where: Exercise 6.5.6, remark, printed p. 216, PDF p. 223
- Also affects: none
- Book says: A product of connected spaces (X_i, d_i), i = 1, 2, ..., is connected under d(x,y) = sum of 2^-n d_n(x_n, y_n).
- Why we doubt it: The sum can diverge, for example when every factor is R. Section 6.3 (p. 208, PDF 215) assumes that each d_n(X_n) <= 1, but the exercise does not repeat this.
- Please search for: Whether the bound in Section 6.3 is stated as a standing assumption for the rest of Chapter 6; whether the other exercises on infinite products in Section 6.5 rely on it without saying so; any remark that a metric may be replaced by a bounded one here.
- What would change our mind: Wording that carries the bound into the exercises. We would then treat the remark as correct.
- Verdict: unstated assumption. The distance is the one defined by (6.1) in Section 6.3 (p. 208, PDF 215), which assumes d_n(X_n) <= 1, and the exercises follow that section. The remark introduces its own spaces and does not repeat the bound, so a reader who takes it as written gets a divergent sum for R x R x .... Add the bound. The reply of round 1 left this open; nothing in the book contradicts the reading. Scope: This remark only.
