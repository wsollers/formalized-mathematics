# Objections: Ó Searcóid, Metric Spaces

Places where the printed book appears to be wrong, or to rely on something it
does not say. Entries marked `waiting` need a search of the full text; entries
marked `closed` have a verdict and need no reply.

- Answers go in `REPLY.md`, headed `## OSearcoid-NNN, round N`. This file is
  not edited by the responder.
- IDs are permanent. This first batch was numbered in page order; later entries
  need not be.
- Pages are given as printed page, then PDF page. The PDF page is 16 to 19 more
  than the printed page.
- Confirmed problems are written up in page order in `errata.tex`, with the
  corrected statement and the Lean names.

## OSearcoid-001: Two absolute values on the rationals
- Status: closed
- Round: 1
- Where: Example 1.7.7, printed p. 17, PDF p. 36
- Also affects: none
- Book says: The function x -> |x|_p is another norm on Q, regarded as a vector space over itself.
- Why we doubt it: With the usual absolute value on the scalars, multiplying by p would have to multiply the norm by p. It divides it by p.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use |x|_p for the scalars as well. Scope: This example only.

## OSearcoid-002: Empty basis
- Status: closed
- Round: 1
- Where: Question 1.7.10, printed p. 18, PDF p. 37
- Also affects: Proof of Theorem 13.5.4, printed p. 240, PDF p. 256
- Book says: A norm is defined as the largest modulus of a coefficient in a basis. Later, the set of norms of the basis vectors has a maximum element.
- Why we doubt it: The zero space has an empty basis, so there is nothing to take the maximum of.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Take the maximum to be 0 in the first case. In the second, treat the zero space separately. Scope: These two places. Theorem 13.5.4 is correct.

## OSearcoid-003: Distance between sets in a one-point space
- Status: closed
- Round: 1
- Where: Example 2.7.4, printed p. 30, PDF p. 49
- Also affects: none
- Book says: dist is not a metric on the non-empty subsets of X, because the triangle inequality fails and distinct subsets can be zero distance apart.
- Why we doubt it: If X has only one point it has only one non-empty subset, and dist is a metric.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that X has at least two points. Scope: This remark only.

## OSearcoid-004: Nearest point of an empty set
- Status: closed
- Round: 1
- Where: Proof of Theorem 3.3.1, printed p. 39, PDF p. 58
- Also affects: none
- Book says: If F != X is finite and x is not in F, some member of F is at distance dist(x,F) from x.
- Why we doubt it: If F is empty there is no such member.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Treat the empty set separately. Its boundary is empty. Scope: The proof only. The theorem is correct.

## OSearcoid-005: Intervals with one point
- Status: closed
- Round: 1
- Where: Question 3.7.4, printed p. 48, PDF p. 67
- Also affects: none
- Book says: If A includes an interval and its complement includes another, then A has neither empty interior nor closure equal to R.
- Why we doubt it: The book counts [a,a] as an interval. The set {0} and its complement both include intervals of this kind, but {0} has empty interior.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Say non-degenerate intervals. Scope: This remark only.

## OSearcoid-006: Domain of the graph
- Status: closed
- Round: 1
- Where: Q 3.4, printed p. 50, PDF p. 69
- Also affects: none
- Book says: The set of points (x,sin(1/x)) with x in R+ is the graph of the function defined on R\{0}.
- Why we doubt it: It is only the half of that graph with positive x.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The function should be defined on R+. Scope: The wording of the exercise. Its conclusion is correct for the displayed set.

## OSearcoid-007: Distance to an empty set
- Status: closed
- Round: 1
- Where: Proof of Theorem 4.5.1, printed p. 63, PDF p. 81
- Also affects: Example 5.2.6, printed p. 77, PDF p. 94; Proof of Theorem 12.1.3, (x) implies (i), printed p. 207, PDF p. 223; Answer to Q 5.9, printed p. 283, PDF p. 299
- Book says: The distance from a point to the complement of an open set (or, in Q 5.9, to the other closed set) is used as a positive real number.
- Why we doubt it: If the open set is the whole space, or the other closed set is empty, the distance is infinite.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. In the first place use any positive real number below all the distances. In the others treat this case separately. Scope: These four places. All the results are correct.

## OSearcoid-008: Projections of a dense set with an empty factor
- Status: closed
- Round: 1
- Where: Q 4.24, printed p. 69, PDF p. 87
- Also affects: none
- Book says: If S is dense in a product, then each projection of S is dense in its factor.
- Why we doubt it: If one factor is empty the product is empty. The empty set is then dense in the product, but its projection is not dense in a non-empty factor.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the factors are not empty. Scope: The first part of the exercise only.

## OSearcoid-009: Radius of a ball about the origin
- Status: closed
- Round: 1
- Where: Example 5.1.5, printed p. 72, PDF p. 89
- Also affects: none
- Book says: The ball of radius 2 about (0,0) is the set where x_1^2+x_2^2 < 4.
- Why we doubt it: In the metric of 1.1.15 each point other than the origin is one unit further from the origin than its Euclidean distance.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The condition should be x_1^2+x_2^2 < 1. Scope: This display only.

## OSearcoid-010: Pointwise bounds do not give a strict uniform bound
- Status: closed
- Round: 1
- Where: Example 5.1.6, printed p. 72, PDF p. 89
- Also affects: Example 5.4.6, printed p. 80, PDF p. 97
- Book says: In the supremum metric, the open ball of radius r about f is the set of g with |f(x)-g(x)| < r for all x.
- Why we doubt it: The functions need not be continuous. The differences can all be less than r and still have supremum r, and then g is not in the ball.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace the condition by sup|f(x)-g(x)| < r. Scope: The description of the ball, and the same step in Example 5.4.6. The ball is still convex.

## OSearcoid-011: Balls that reach down to zero
- Status: closed
- Round: 1
- Where: Example 5.3.2, balls of the usual metric, printed p. 78, PDF p. 95
- Also affects: Example 5.3.2, comparison with the inverse metric, printed p. 78, PDF p. 95
- Book says: The open balls of R+ with the usual metric are the intervals (a,b) with a,b in R+, and each is also a ball of the inverse metric.
- Why we doubt it: The ball of radius 1 about 1 is (0,2). It is not in the list, and it is not a ball of the inverse metric, whose balls all have a positive left endpoint.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Allow a=0 in the list. The second statement is correct for a>0. Scope: This example. The two metrics still have the same open sets.

## OSearcoid-012: Empty set in the zero space
- Status: closed
- Round: 1
- Where: Question 5.4.7, printed p. 80, PDF p. 97
- Also affects: none
- Book says: A subset of a real linear space that is convex and balanced and meets each ray in the stated way is the open unit ball of a norm.
- Why we doubt it: In the zero space there are no rays to test, so the empty set passes. It is not a unit ball.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the set is not empty. Scope: The zero space only.

## OSearcoid-013: Balls balanced only about the origin
- Status: closed
- Round: 1
- Where: Summary of Chapter 5, printed p. 81, PDF p. 98
- Also affects: none
- Book says: Balls in normed linear spaces are all convex and balanced.
- Why we doubt it: Balanced is defined as symmetric about 0 (p. 80). A ball about another point need not be.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that each ball is symmetric about its own centre. Scope: This sentence only. The text on p. 80 speaks of unit balls about 0.

## OSearcoid-014: Wrong letter in a tail
- Status: closed
- Round: 1
- Where: Example 6.3.5, printed p. 87, PDF p. 104
- Also affects: none
- Book says: The mth tail of the sequence x_n=-n is {-m: m <= n}.
- Why we doubt it: The set should list the values -n, not the single value -m.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The set should be {-n: m <= n}. Scope: Misprint in this display.

## OSearcoid-015: Integral over a single point
- Status: closed
- Round: 1
- Where: Example 6.8.6, printed p. 96, PDF p. 113
- Also affects: none
- Book says: The integral over [1/p^2,1] is zero, so g(t)=1/sqrt(t) on that interval, for each p in N.
- Why we doubt it: For p=1 the interval is the single point 1. Every integral over it is zero, so nothing follows about g(1).
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Use p >= 2. The value at 1 is then covered as well. Scope: This step only. The example is correct.

## OSearcoid-016: Balls of radius zero
- Status: closed
- Round: 1
- Where: Proof of Theorem 7.8.2, printed p. 114, PDF p. 131
- Also affects: none
- Book says: A set of diameter D is covered by finitely many balls of radius D/4.
- Why we doubt it: The sequence may take only one value on the chosen index set. Then D=0, and balls must have positive radius.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. If D=0, keep the whole index set. Scope: The proof only. The theorem is correct.

## OSearcoid-017: Decreasing printed for increasing
- Status: closed
- Round: 1
- Where: Question 8.1.3, printed p. 127, PDF p. 144
- Also affects: none
- Book says: The function eps -> sup S_(z,eps) is decreasing, since sup S_(z,mu) <= sup S_(z,eps) when mu < eps.
- Why we doubt it: The inequality says that the function is increasing.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace decreasing by increasing. Scope: This word only.

## OSearcoid-018: Zero tolerance included
- Status: closed
- Round: 1
- Where: Question 8.1.3, last example, printed p. 128, PDF p. 145
- Also affects: none
- Book says: The stated ratio holds for each eps in [0,1/2^(n+1)].
- Why we doubt it: The set S_(z,eps) and the ratio are defined only for eps>0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. The interval should be open at 0. Scope: This line only.

## OSearcoid-019: Continuity of the outer function
- Status: closed
- Round: 1
- Where: Example 8.5.2, printed pp. 136-137, PDF pp. 153-154
- Also affects: none
- Book says: If g o f is continuous, then the restriction of g to the range of f is continuous.
- Why we doubt it: Let f be the identity from R with the discrete metric to R with the usual metric. Then g o f is continuous for every g.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume also that f is a quotient map onto its range (a subset of the range is open whenever its inverse image is open). Scope: This sentence. The example after it is correct.

## OSearcoid-020: Closed domain and closed range
- Status: closed
- Round: 1
- Where: Q 8.8, printed p. 145, PDF p. 162
- Also affects: none
- Book says: Every continuous real function with domain S has closed range if and only if S is closed in R.
- Why we doubt it: The set R is closed, but the exponential function on it has range (0,infinity), which is not closed.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace closed range by closed graph. The printed answer (p. 286) proves that statement. Scope: The exercise. Its other direction is correct as printed.

## OSearcoid-021: Strict bound on a diameter
- Status: closed
- Round: 1
- Where: Proof of Theorem 9.2.1(i), printed p. 151, PDF p. 168
- Also affects: none
- Book says: If e(f(a),f(b)) < eps whenever d(a,b) < delta, and B has diameter less than delta, then f(B) has diameter less than eps.
- Why we doubt it: The diameter is a supremum. It can equal eps when all the distances are less than eps.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The diameter is at most eps. Start with eps/2 if a strict bound is wanted. Scope: The proof only. The theorem is correct.

## OSearcoid-022: Image of the whole space
- Status: closed
- Round: 1
- Where: Proof of Theorem 9.2.1(iii), printed p. 151, PDF p. 168
- Also affects: none
- Book says: The sequence is arbitrary in f(X), so f(X) is compact.
- Why we doubt it: The sequence was chosen in f(S), where S is the compact subset. The space X need not be compact.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace f(X) by f(S) three times. Scope: Misprint in the last lines of the proof. The theorem is correct.

## OSearcoid-023: Signed slopes
- Status: closed
- Round: 1
- Where: Proof of Theorem 9.5.1, printed p. 157, PDF p. 174
- Also affects: none
- Book says: If f' is not bounded, then for each r>0 some slope (f(b)-f(a))/(b-a) is greater than r.
- Why we doubt it: The derivative may be unbounded only below. Then all the slopes can be negative.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use the absolute value of the slope. Scope: The proof only. The theorem is correct.

## OSearcoid-024: Bounded derivative on initial intervals
- Status: closed
- Round: 1
- Where: Example 9.5.2, printed p. 157, PDF p. 174
- Also affects: none
- Book says: The derivative is bounded only on intervals [0,a] with 0 < a < 1.
- Why we doubt it: It is also bounded on intervals such as [1/4,1/2].
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. The sentence goes on to say that the derivative is not bounded on [0,1). "Only" contrasts these intervals with [0,1) and does not exclude smaller ones. Both halves are proved.

## OSearcoid-025: Distance of a set from itself
- Status: closed
- Round: 1
- Where: Theorem 9.7.1 and its proof, printed p. 158, PDF p. 175
- Also affects: none
- Book says: dist(A,B)>0 for all A,B in the finite collection. The set of these distances and of the numbers gamma_A has a minimum in R+.
- Why we doubt it: The distance from A to itself is 0, so the condition cannot hold for a non-empty collection. For the empty collection there is no minimum.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take only A != B. If the collection is empty there is nothing to prove. Scope: The condition in the theorem and one line of the proof.

## OSearcoid-026: Equal points in a strict inequality
- Status: closed
- Round: 1
- Where: Question 9.9.3, strict factor, printed p. 161, PDF p. 178
- Also affects: Question 9.9.3, the example, printed p. 161, PDF p. 178
- Book says: There is k<1 with d(f(x),f(y))<k d(x,y), and x -> x^2/2 satisfies d(f(a),f(b))<d(a,b) for all a,b.
- Why we doubt it: If the two points are equal, both sides are 0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the points are distinct. Scope: This question only. Its answer is correct.

## OSearcoid-027: Continuity only on the bounded subset
- Status: closed
- Round: 1
- Where: Summary of Chapter 9, printed p. 162, PDF p. 179
- Also affects: none
- Book says: Every continuous function defined on a bounded subset of a space with the nearest-point property is uniformly continuous.
- Why we doubt it: The tangent function is continuous on the bounded interval (-pi/2, pi/2) but not uniformly continuous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The function must be continuous on the whole space, as in Theorem 9.1.5. Scope: This sentence only. Theorem 9.1.5 is correct.

## OSearcoid-028: Intersection of an empty collection of complete sets
- Status: closed
- Round: 1
- Where: Theorem 10.4.1(i), printed p. 169, PDF p. 185
- Also affects: Introduction to Section 12.4, printed p. 211, PDF p. 227
- Book says: The intersection of a collection of complete subsets is complete. Compactness is preserved under arbitrary intersections.
- Why we doubt it: If the collection is empty and its intersection is the whole space, this can fail.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. Section B.11 (pp. 261-262, PDF pp. 277-278) defines intersections only for non-empty collections and says that no meaning is given to an empty one. The statements are proved for non-empty collections.

## OSearcoid-029: Union sign in the fern function
- Status: closed
- Round: 1
- Where: Section 10.11, Barnsley's fern, printed p. 183, PDF p. 199
- Also affects: none
- Book says: The function takes a set A to the collection of four sets { {M_i a + C_i : a in A} : i in N_4 }.
- Why we doubt it: The value would be a collection of sets, not a set, so the function could not be repeated.
- Please search for: Nothing needed.
- What would change our mind: Nothing needed.
- Verdict: our misreading. The page image shows a union sign in front of the collection. Our text copy had lost it. The function with the union is the one we prove things about.

## OSearcoid-030: Baire's theorem in the empty space
- Status: closed
- Round: 1
- Where: Introduction to Section 10.11, printed pp. 183-184, PDF pp. 199-200
- Also affects: Question 10.11.6, printed p. 186, PDF p. 202
- Book says: In a complete metric space every countable intersection of dense open subsets is non-empty. No countable complete metric space lacks isolated points.
- Why we doubt it: The book allows the empty metric space. It is complete and countable, its only subset is empty, and it has no isolated points.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the space is not empty. Scope: These two statements. Theorem 10.11.3 says dense, which is correct.

## OSearcoid-031: Isometric copies in a product
- Status: closed
- Round: 1
- Where: Proof of Theorem 11.4.4, printed p. 196, PDF p. 212
- Also affects: none
- Book says: The slice X_(j,a) is an isometric copy of X_j.
- Why we doubt it: A product metric need only give the product topology. It may, for example, double all distances.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The slice is homeomorphic to X_j, and that is enough. Scope: The proof only. The theorem is correct.

## OSearcoid-032: Components of the empty space
- Status: closed
- Round: 1
- Where: Example 11.5.2, discrete spaces, printed p. 197, PDF p. 213
- Also affects: Example 11.5.2, arbitrary spaces, printed p. 197, PDF p. 213; Example 11.6.2, printed p. 198, PDF p. 214
- Book says: The connected components of a discrete space are its singleton subsets. In any space, a component with more or fewer than one point is uncountable. Discrete spaces are totally disconnected.
- Why we doubt it: By the definitions, the empty space has one component, the empty set. It is countable and not a singleton.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the space is not empty. Scope: These three statements, for the empty space only.

## OSearcoid-033: Not every compact pathwise connected space is the image of a path
- Status: closed
- Round: 1
- Where: Example 11.8.7, the claim, printed p. 201, PDF p. 217
- Also affects: Example 11.8.7, the extension, printed p. 201, PDF p. 217
- Book says: Every pathwise connected compact metric space is the image of some path. A continuous map from the Cantor set is extended over the gaps by joining paths, and the result is easily seen to be continuous.
- Why we doubt it: The comb, a segment with teeth of length 1 at 0 and at each 1/n, is compact and pathwise connected but is not the image of a path. The chosen joining paths can stay large while the gaps shrink, and then the extension is not continuous.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Assume also that the space is locally pathwise connected, and choose short joining paths for nearby points. Scope: The general claim and its proof. The square is still the image of a path.

## OSearcoid-034: Finite intersections in the empty space
- Status: closed
- Round: 1
- Where: Introduction to Section 12.1, printed p. 205, PDF p. 221
- Also affects: none
- Book says: A collection has the finite intersection property if and only if the complements of its members include no finite cover of the space.
- Why we doubt it: In the empty space the empty collection covers the space, so the condition fails for every collection. Under Definition 12.1.2 the empty collection has the property.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the space is not empty. Scope: This sentence, for the empty space only.

## OSearcoid-035: The supremum need not be attained
- Status: closed
- Round: 1
- Where: Proof of Theorem 12.1.3, the radius, printed p. 207, PDF p. 223
- Also affects: none
- Book says: The function u, a supremum of distances, has minimum r>0, so each ball of radius r is included in a member of the cover.
- Why we doubt it: At a point where u=r the supremum may not be attained. Then no single member of the cover need include the ball.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use a smaller radius, for example r/2. Scope: The proof only. The theorem is correct.

## OSearcoid-036: The subsequence depends on epsilon
- Status: closed
- Round: 1
- Where: Proof of Theorem 12.8.1, printed p. 216, PDF p. 232
- Also affects: none
- Book says: After a subsequence has been found for one eps: since eps is arbitrary, the subsequence is Cauchy.
- Why we doubt it: The subsequence was chosen after eps, and another eps may need another one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Take further subsequences for eps=1,1/2,1/3,... and use the diagonal. The Lean proof avoids subsequences. Scope: The proof only. The theorem is correct.

## OSearcoid-037: The reverse inequality is not proved
- Status: closed
- Round: 1
- Where: Proof of Theorem 12.9.7, printed pp. 219-220, PDF pp. 235-236
- Also affects: none
- Book says: The reverse inequality is shown as follows. The argument ends with: the length of g up to t is at most tL.
- Why we doubt it: This is the inequality already proved, not its reverse.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Start with a partition for f and send its points forward by alpha. This shows that the length of g up to t is at least tL. Scope: The proof only. The theorem is correct.

## OSearcoid-038: Endpoints included by mistake
- Status: closed
- Round: 1
- Where: Proof of Theorem 12.11.1, printed p. 223, PDF p. 239
- Also affects: none
- Book says: f does not attain its maximum at w. Since w is arbitrary in [0,1], the maximum is at 0 or 1.
- Why we doubt it: The argument takes w strictly between 0 and 1. If it held at the endpoints there would be no maximum.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. It should be (0,1). Scope: Misprint in the proof. The theorem is correct.

## OSearcoid-039: The empty open set
- Status: closed
- Round: 1
- Where: Question 13.1.11, printed p. 231, PDF p. 247
- Also affects: none
- Book says: S meets V, where V is an arbitrary open set.
- Why we doubt it: A dense set does not meet the empty open set.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that V is not empty. Scope: This step only. The conclusion is correct.

## OSearcoid-040: The sum can be infinite
- Status: closed
- Round: 1
- Where: Example 13.1.13, printed p. 232, PDF p. 248
- Also affects: none
- Book says: A complete metric on the irrationals is |a-b| plus the sum over n of 2^(-n) |1/(a-q_n) - 1/(b-q_n)|.
- Why we doubt it: For every enumeration of Q there are irrationals so close to infinitely many q_n that the sum is infinite.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace each difference t in the sum by t/(1+t), as in the answer to Q 13.2 (p. 291). Scope: The displayed metric only. The irrationals do have an equivalent complete metric.

## OSearcoid-041: A chain with one empty member
- Status: closed
- Round: 1
- Where: Section B.15, printed p. 266, PDF p. 282
- Also affects: none
- Book says: Every member of a chained collection is necessarily non-empty.
- Why we doubt it: The collection whose only member is the empty set satisfies the definition.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume that the collection has at least two members. Scope: This remark only.

## OSearcoid-042: Cardinality of the continuous functions
- Status: closed
- Round: 1
- Where: Section B.17, after Theorem B.17.4, printed p. 268, PDF p. 284
- Also affects: none
- Book says: The collection of continuous functions on [0,1] is of a greater cardinality than R.
- Why we doubt it: A continuous real function is determined by its values at rational points, so there are only as many of them as real numbers.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The two cardinalities are equal. The collection of all real functions on [0,1] is of greater cardinality. Scope: This remark only.

## OSearcoid-043: Polynomials of degree zero
- Status: closed
- Round: 1
- Where: Example B.20.11, printed p. 275, PDF p. 291
- Also affects: none
- Book says: The polynomials of degree at most n are not closed under multiplication.
- Why we doubt it: For n=0 they are the constants, which are closed under multiplication.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume n>0. Scope: This remark only.

## OSearcoid-044: Polynomials and all sequences
- Status: closed
- Round: 1
- Where: Example B.21.4, printed p. 276, PDF p. 292
- Also affects: none
- Book says: The space of polynomials is isomorphic to the space of all real sequences.
- Why we doubt it: A polynomial has only finitely many non-zero coefficients. The space of all sequences has no countable basis, but the space of polynomials has one.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use the sequences with only finitely many non-zero terms. Scope: This example only.

## OSearcoid-045: Point outside the set
- Status: closed
- Round: 1
- Where: Answer to Q 2.10, printed p. 281, PDF p. 297
- Also affects: none
- Book says: With S=(R+ x {1}) union ({1} x R+) and the point (0,0), the converse fails.
- Why we doubt it: Q 2.10 (p. 34) requires the point to be in S, and (0,0) is not.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Add (0,0) to S. Its coordinates are still accumulation points of the projections, and the rest of S is at distance 1 from it. Scope: The example in the answer. The exercise is correct.

## OSearcoid-046: Midpoints outside the Cantor set
- Status: closed
- Round: 1
- Where: Answer to Q 3.9, printed p. 281, PDF p. 297
- Also affects: none
- Book says: The midpoint (a+b)/2 is in the Cantor set if and only if it has the form k/3^n with k not divisible by 3.
- Why we doubt it: The points 2/9 and 2/3 are in the Cantor set. Their midpoint 4/9 has this form but is not in the Cantor set.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The midpoints that are in the Cantor set are exactly the members of that set of this form. Scope: The last step of the answer. The exercise is correct.

## OSearcoid-047: Wrong space in the trace
- Status: closed
- Round: 1
- Where: Answer to Q 4.13, printed p. 282, PDF p. 298
- Also affects: none
- Book says: U is open in Z if and only if U=V intersect X, where V is open in X.
- Why we doubt it: Since V intersect X=V, this would make every open subset of Z open in X.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. It should be U=V intersect Z. Scope: Misprint in the answer. The exercise is correct.

## OSearcoid-048: Missing condition near the limit point
- Status: closed
- Round: 1
- Where: Answer to Q 8.1, printed p. 286, PDF p. 302
- Also affects: none
- Book says: For each x in the domain other than z, e(f(x),y) < eps and e(f(x),w) < eps.
- Why we doubt it: This holds only for x within delta of z. The delta just chosen is not used.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Add the condition d(x,z) < delta. Such points exist because z is an accumulation point. Scope: Omission in the answer. The exercise is correct.

## OSearcoid-049: Increment zero
- Status: closed
- Round: 1
- Where: Answer to Q 8.24, choice of the index, printed p. 287, PDF p. 303
- Also affects: none
- Book says: For h in (-delta, delta) there is m with |f_m(z)-g(z)| < eps|h|/4.
- Why we doubt it: For h=0 this asks for a number less than 0.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Assume h != 0. The final estimate is trivial for h=0. Scope: This step only. The exercise is correct.

## OSearcoid-050: Missing absolute value in the supremum
- Status: closed
- Round: 1
- Where: Answer to Q 8.24, the derivatives, printed p. 287, PDF p. 303
- Also affects: none
- Book says: sup{f_m'(x)-p(x)} < eps/4.
- Why we doubt it: This bounds the difference only from above. The next step needs a bound on its absolute value.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. It should be sup{|f_m'(x)-p(x)|} < eps/4. Scope: Misprint in the answer. The exercise is correct.

## OSearcoid-051: A member of an empty family
- Status: closed
- Round: 1
- Where: Answer to Q 9.10, printed p. 287, PDF p. 303
- Also affects: none
- Book says: Let h be a member of S.
- Why we doubt it: The family S may be empty.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. An empty family is bounded, so assume that S is not empty here. Scope: This step only. The exercise is correct.

## OSearcoid-052: Division by a vector
- Status: closed
- Round: 1
- Where: Answer to Q 9.11, printed p. 288, PDF p. 304
- Also affects: none
- Book says: f(rx/f(x))=r for each r>0.
- Why we doubt it: The values of f are vectors in a normed space, so f(x) is not a number and r is not a value of f.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use f(rx/||f(x)||), which has norm r. Scope: This step only. The exercise is correct.

## OSearcoid-053: Intersections compared instead of unions
- Status: closed
- Round: 1
- Where: Answer to Q 10.8, (ii) implies (iii), printed p. 288, PDF p. 304
- Also affects: none
- Book says: intersection of D has dense complement and intersection of C contained in intersection of D, so intersection of C has empty interior.
- Why we doubt it: Condition (iii) is about the union of C, and the line before is about the union of D. For the empty collection the intersection also has no meaning.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Replace the intersections by unions. Scope: Misprint in the answer. The exercise is correct.

## OSearcoid-054: Missing square root in a diameter
- Status: closed
- Round: 1
- Where: Answer to Q 10.16, printed p. 289, PDF p. 305
- Also affects: none
- Book says: ||b-a||^2 <= 8 s delta + 4 delta^2, and thus the diameter is at most 8 s delta + 4 delta^2.
- Why we doubt it: The first bound is for the square of the distance.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. The diameter is at most the square root of 8 s delta + 4 delta^2. This also tends to 0. Scope: This step only. The exercise is correct.

## OSearcoid-055: The path is unbounded
- Status: closed
- Round: 1
- Where: Answer to Q 11.9, pathwise connected, printed p. 289, PDF p. 305
- Also affects: none
- Book says: The path {x: x_2=x_1^2} is included in S.
- Why we doubt it: A path is the image of [0,1] and so is bounded. The whole parabola is not.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Say that the parabola is a pathwise connected subset of S. Scope: This word only. The exercise is correct.

## OSearcoid-056: Segment of length zero
- Status: closed
- Round: 1
- Where: Answer to Q 11.9, not polygonally connected, printed p. 290, PDF p. 306
- Also affects: none
- Book says: No line segment in S has an endpoint at (0,0).
- Why we doubt it: The segment from (0,0) to itself is in S.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: edge case. Say non-degenerate line segment. Scope: This sentence only. The exercise is correct.

## OSearcoid-057: Index sets reversed
- Status: closed
- Round: 1
- Where: Answer to Q 12.24, the sums, printed p. 290, PDF p. 306
- Also affects: Answer to Q 12.24, the set I, printed p. 290, PDF p. 306; Answer to Q 12.24, the set J, printed p. 290, PDF p. 306
- Book says: If I intersect J is empty, then f(w) is the sum of |x_i|^p over i not in J. Also J is not empty because I is not the whole index set.
- Why we doubt it: On p. 222, I is the set of i with x_i != y_i and J the set with wx_i+(1-w)y_i != 0. The terms in f(w) that are not zero are those with i in J. The vectors can differ in every coordinate, and J can be empty. The answer reads as if I and J were the complements of these sets.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Sum over J. The set I is not empty because x != y. For i in I, i is not in J and one of x_i,y_i is not zero. Scope: The answer only. The exercise is correct.

## OSearcoid-058: One function does not bound the metric
- Status: closed
- Round: 1
- Where: Answer to Q 13.2, printed p. 291, PDF p. 307
- Also affects: none
- Book says: e(a,b) <= d(a,b)+|f_m(a)-f_m(b)|, so e is equivalent to d.
- Why we doubt it: The metric e contains a term for every m. If f_m(a)=f_m(b) for one m, the other terms can still be positive.
- Please search for: Nothing needed.
- What would change our mind: Different wording at this place in another printing.
- Verdict: error. Use the whole sum. It converges uniformly, so it is continuous. Scope: This step only. The exercise is correct.

## OSearcoid-059: The added point may lie outside S
- Status: closed
- Round: 1
- Where: Proof of Theorem 7.8.2, (iii) implies (i), printed p. 115, PDF p. 132
- Also affects: none
- Book says: The relation pairs a finite F in S with F and one more point z with dist(z,F)>r. Its domain is all finite subsets of S, so it includes the range.
- Why we doubt it: Nothing says that z is in S. If z is outside S, the larger set is not a subset of S, so the range is not inside the domain.
- Please search for: Nothing needed. The Home PC raised this in the spot check (`SPOTCHECK-REPLY.md`, Other findings).
- What would change our mind: Different wording at this place in another printing.
- Verdict: unstated assumption. Require z in S. Such a z exists, because no finite collection of balls of S of radius r covers S. Scope: The proof only. The theorem is correct.
