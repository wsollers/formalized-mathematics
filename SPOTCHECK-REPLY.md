# Independent spot check

20 of 20 comparisons complete.

## Copson-027

- Own reading: On C[−π,π] with the sup metric the sequence lies in c₀. Each coefficient is an integral of x(t) times a weight, divided by 2π. The weights for indices 0, 2n−1 and 2n (n ≥ 1) are respectively 1, exp(−nπit) and exp(nπit). The limits are −π to π except that the odd lower limit looks like π in this scan. Passing to square-integrable functions modulo equality almost everywhere with normalized L² distance, the book claims an isometry onto ℓ². Parseval gives distance preservation and Riesz–Fischer supplies a unique preimage, without a separate inverse series formula.
- Already seen our verdict: no
- Result: agree
- Evidence: Copson, Metric Spaces (CUP, 1968), §58, pp. 88–89 (PDF 93–94).
- Why: Even granting symmetric limits, x(t) = 1 gives x₀ = 1 and x₂ = sin(π²)/π² ≠ 0, so the image norm exceeds 1. The period-two weights also annihilate the difference of indicators of [0,1] and [2,3], so those kernels cannot give the stated inverse.

## Copson-041

- Own reading: The preceding local theorem in a complete space permits maps from the open sphere N₀ = N(a,δ) into X. Here g = fⁿ contracts there with 0 < k < 1 and ρ(a,g(a)) < δ(1−k), though f need not contract. From the unique g-fixed point α there, the text infers a unique f-fixed point by applying g to f(α). I found no requirement that f(α) stay in N₀. Section 73 starts below this argument.
- Already seen our verdict: no
- Result: agree
- Evidence: Copson, Metric Spaces (CUP, 1968), §72, pp. 113–115 (PDF 118–120).
- Why: On a two-point discrete metric space let f swap the points and take a singleton ball. Its square contracts on that ball with zero displacement of the center, yet f has no fixed point. I checked the local theorem and the following paragraph for a self-map requirement.

## Copson-058

- Own reading: For continuous complex functions on a closed real interval [a,b], integrating x(t) times the conjugate of y(t) from a to b is presented as an inner product, linear in x, with its induced norm. The earlier interval convention permits coincident endpoints.
- Already seen our verdict: no
- Result: agree
- Evidence: Copson, Metric Spaces (CUP, 1968), §44, p. 68 (PDF 73) and §84, pp. 139–140 (PDF 144–145).
- Why: Section 44 explicitly calls [a,a] a closed interval. On it the constant one function is nonzero and has zero squared norm, violating axiom (iv).

## Kinsey-008

- Own reading: For a plane region R the printed identity is ∮∂R (P dx + Q dy) = ∬R (∂Q/∂x − ∂P/∂x) dx dy. The preceding treatment of forms and Stokes supplies differentiability and the induced boundary orientation. The theorem adds no explicit boundary regularity condition. Its next calculation uses ∂P/∂y.
- Already seen our verdict: yes
- Result: agree
- Evidence: Kinsey, Topology of Surfaces (Springer, 1993, first printing), Def. 11.20, pp. 241–242 (PDF 247–248) and Thms. 11.26–27, p. 244 (PDF 250).
- Why: The dy ∧ dx term in d(P dx) contributes −∂P/∂y in the usual orientation. The next display confirms this, and P = y, Q = 0 on the positively oriented unit square gives −1 against the printed zero.

## Kinsey-014

- Own reading: For a closed cover of S² by A₁, A₂, A₃, the first two functions measure distance to a nearest point of Aᵢ. They are continuous, nonnegative and vanish precisely on Aᵢ. The proof claims equality at every antipodal pair. Applying 10.10 to the pair of functions gives one common pair, which suffices. A zero puts both points in the corresponding set, otherwise both lie in A₃.
- Already seen our verdict: yes
- Result: agree
- Evidence: Kinsey, Topology of Surfaces (Springer, 1993, first printing), Cors. 10.10–11, p. 206 (PDF 212).
- Why: Take A₁ to be a singleton and the other two sets closed hemispheres covering the sphere. The first distance vanishes at the singleton but is positive at its antipode. Corollary 10.10 supplies the existential equality needed later.

## Laures-034

- Own reading: For arbitrary Y, y ∈ Y and a set M, sections are M on opens containing y and a singleton elsewhere. The example gives M for x in every neighborhood of y and a singleton otherwise. Germs at x instead test whether y lies in every neighborhood of x.
- Already seen our verdict: no
- Result: agree
- Evidence: Laures and Szymik, A Basic Course in Topology (Springer, 2025), Def. 10.2.1 and Ex. 10.2.3, pp. 210–211 (PDF 216–217).
- Why: On Y = {y,z} with only {z} nontrivial open, z belongs to every neighborhood of y. Restriction to {z} identifies all germs there even for two-element M. The correct locus is the closure of {y}, which reduces to {y} in a T₁ space.

## Laures-038

- Own reading: For f:X → Y and M on X, a section over U is a continuous map U → X ×_Y |f_*M| over U. Its second component maps to |f_*M| over f restricted to U. The proof treats this as yielding a section of M on U. One must still send a germ represented on V about f(u) to the germ at u of its representative on f⁻¹V.
- Already seen our verdict: no
- Result: agree
- Evidence: Laures and Szymik, A Basic Course in Topology (Springer, 2025), §10.3 and Thm. 10.3.6, pp. 215–216 (PDF 221–222).
- Why: For a two-point discrete X mapping to a point, the direct-image stalk holds a whole pair of section values. At either point one still has to project to its own value. In general the local representatives restrict compatibly, giving the claimed counit.

## OSearcoid-016

- Own reading: An internal finite cover gives an ambient one. Given a sequence and infinite J ⊆ ℕ, cover its values Ξ(J) by finitely many balls of radius diam(Ξ(J))/4. One captures the terms indexed by an infinite K ⊆ J. Dependent choice nests infinite Iₙ with diameters at least halving. Taking the least unused index in each gives increasing indices with Cauchy tails. Zero diameter needs separate treatment. Conversely, failure of an internal r-cover leads to adjoining z at distance > r from finite F ⊂ S. The displayed relation leaves z unrestricted, though the separated sequence must stay in S.
- Already seen our verdict: no
- Result: agree
- Evidence: Ó Searcóid, Metric Spaces (Springer, 2007), Def. 5.1.1 and Ex. 5.1.2, pp. 71–72 (PDF 88–89) and Thm. 7.8.2, pp. 114–115 (PDF 131–132).
- Why: Example 5.1.2 excludes degenerate closed intervals as balls. A constant subsequence makes the requested radius zero, but taking K = J then satisfies the diameter inequality directly.

## OSearcoid-027

- Own reading: The summary assumes the ambient space has the nearest-point property and the function is continuous on a bounded subset. It concludes uniform continuity there. The earlier theorem starts with a function continuous on the whole space and restricts it to bounded subsets.
- Already seen our verdict: no
- Result: agree
- Evidence: Ó Searcóid, Metric Spaces (Springer, 2007), 7.11.3, p. 120 (PDF 137), Thm. 9.1.5, p. 148 (PDF 165) and Ch. 9 summary, p. 162 (PDF 179).
- Why: On (0,1) in ℝ, x ↦ 1/x takes 1/n and 1/(n+1) to values one apart for n ≥ 2. The inputs get arbitrarily close, and the function lacks the ambient continuity used in 9.1.5.

## OSearcoid-036

- Own reading: For nonempty X and S ⊆ B(X,Y) with a totally bounded family of bounded evaluations, total boundedness of S is equated with that of every evaluation image. Uniform continuity gives necessity. For sufficiency the proof fixes ε, chooses a finite ε/3-net of evaluations, then takes a sequence and extracts successive subsequences Cauchy at these points. A common tail index gives sup distance at most ε to that term. It infers Cauchyness as ε varies, though the subsequence depends on ε.
- Already seen our verdict: no
- Result: agree
- Evidence: Ó Searcóid, Metric Spaces (Springer, 2007), Thm. 12.8.1, p. 216 (PDF 232) and Thm. 7.8.2, pp. 114–115 (PDF 131–132).
- Why: The estimate controls one scale for each selected subsequence. Iterating on nested subsequences at scales 1/n and taking the diagonal leaves a tail inside each earlier selection, giving a single Cauchy subsequence.

## OSearcoid-040

- Own reading: On the irrationals, with (qₙ) enumerating the rationals, the proposed distance is |a−b| + Σₙ 2⁻ⁿ |1/(a−qₙ) − 1/(b−qₙ)|. It is claimed to be complete and equivalent to ordinary distance. The reciprocal differences are unbounded and the weights alone do not ensure finiteness.
- Already seen our verdict: no
- Result: agree
- Evidence: Ó Searcóid, Metric Spaces (Springer, 2007), Ex. 13.1.13, pp. 231–232 (PDF 247–248).
- Why: For any enumeration, start in (0,1) and successively choose nested nonempty closed intervals of positive length, each inside the previous interior, avoiding the first j rationals at step j and within 2^(−n−2) of a newly chosen qₙ there with increasing n. A common point a is irrational and, for fixed irrational b > 2, the selected summands exceed 1. The solution to Q 13.2, p. 291 (PDF 307), bounds each difference t by using t/(1+t) with reciprocal distances.

## Vasudeva-022

- Own reading: P is the residual set in [0,1] after removal of middle thirds. The hint introduces positive integers k,m for the gaps ((3k+1)/3ᵐ,(3k+2)/3ᵐ) in (2.3), all disjoint from P. It then introduces (α,β) without a location restriction and claims it contains such a gap whenever 3⁻ᵐ < (β−α)/6. The intended k must be chosen after m and the interval.
- Already seen our verdict: no
- Result: agree
- Evidence: Shirali and Vasudeva, Metric Spaces (Springer, 2006), Ex. 2.1.40, p. 76 (PDF 83) and Exercise 2.5.16, p. 101 (PDF 108).
- Why: For (−2,−1) the length condition holds for m = 2, but every allowed gap is positive. Restricting attention to intervals inside (0,1) suffices to rule out interior of P, since the grid spacing is only 3·3⁻ᵐ.

## Vasudeva-027

- Own reading: An isometry preserves distances into the target. The book separately requires an onto isometry for spaces to be isometric. The remark says every isometry is a homeomorphism and rejects the converse. The exercise asks for a homeomorphism between the two given spaces and asks about the converse. Its hint uses an inverse on the target, though injectivity supplies one only on the image.
- Already seen our verdict: no
- Result: agree
- Evidence: Shirali and Vasudeva, Metric Spaces (Springer, 2006), Defs. 1.5.2 and 3.5.1, pp. 55, 119 (PDF 62, 126), after Ex. 3.5.3, p. 120 (PDF 127) and Exercise 3.8.18, pp. 148–149 (PDF 155–156).
- Why: The inclusion of a singleton into a two-point metric space preserves all distances but has no inverse on the target. In contrast, its inverse on the image is an isometry, exactly what the argument establishes.

## Vasudeva-038

- Own reading: With a < b and ε > 0 the example takes an integer n > (b−a)/ε and uses a+(j−1)(b−a)/n for j = 2,…,n. It says these interior points meet an endpoint of each subinterval and form a finite ε-net, proving total boundedness. This requires n ≥ 2. Singleton intervals, allowed earlier, can use their sole point.
- Already seen our verdict: no
- Result: agree
- Evidence: Shirali and Vasudeva, Metric Spaces (Springer, 2006), §2.1, p. 75 (PDF 82), Defs. 5.1.7–8 and Ex. 5.1.9(i), pp. 173–174 (PDF 180–181).
- Why: For [0,1] and ε = 2 the stated inequality permits n = 1. The index range is empty and covers no point. For n ≥ 2 each piece has an interior division point as an endpoint.

## Wilansky-017

- Own reading: For a family Φ of continuous real functions the pointwise supremum u is asserted lower semicontinuous. No local nonemptiness or boundedness condition appears. Problem 201 allows +∞ but excludes −∞. The general nonemptiness remark occurs in a discussion of underlying spaces, so its application to Φ is plausible but uncertain.
- Already seen our verdict: no
- Result: unclear
- Evidence: Wilansky, Topology for Analysis (Xerox College Publishing, 1970), §1.1, p. 3 (PDF 23), §2.1, p. 11 (PDF 31) and §4.2, Problems 201–202, p. 60 (PDF 80).
- Why: For nonempty Φ, each sublevel set is an intersection of closed sets, even if u reaches +∞. The empty supremum is outside the stated range, but §2.1 may already exclude this case. Searches for “nonempty family”, “empty family” and “families are nonempty” found no explicit rule settling the scope.

## Wilansky-028

- Own reading: The problem on products of discrete spaces compares coordinatewise eventual equality with ordinary numerical convergence. It says each fixed decimal digit eventually equals that of the limit, switching from n to m mid-sentence. No exception for terminating decimals is stated.
- Already seen our verdict: no
- Result: agree
- Evidence: Wilansky, Topology for Analysis (Xerox College Publishing, 1970), §6.4, Problem 101, p. 101 (PDF 121) and §1, p. 6 (PDF 26).
- Why: Take 0.5 + (−1)ⁿ·10^(−n−2). Its tenths digit alternates between 4 and 5 regardless of how the limit is written. The zero preference on p. 6 is local, and I found no exception under “terminating decimal”.

## Wilansky-046

- Own reading: An absolute retract is a retract of every T₄ space in which it occurs as a closed copy. For normal A the problem equates this with extension of every continuous map into A from a closed subset of any normal space. The hint glues X to A along the map and invokes a retraction from the normal quotient. Here normality alone does not include the T₁ condition in T₄.
- Already seen our verdict: no
- Result: agree
- Evidence: Wilansky, Topology for Analysis (Xerox College Publishing, 1970), §4.1, p. 49 (PDF 69) and §8.5, Problems 111, 114, 201, pp. 159–160 (PDF 179–180).
- Why: The disjoint sum of an indiscrete pair and an isolated point is normal and cannot embed in a T₄ space, so the retract test is vacuous. Mapping the two endpoints of [0,1] to different components cannot extend continuously. Even with T₄ target, merely proving the glued space normal would still leave the T₁ issue for general normal X.

## Wilansky-073

- Own reading: The exercise asks for a retraction of the plane onto the real axis that fails uniform continuity. The printed hint gives r(x,y) = x^(1+|y|), which fixes the axis but lacks a real value for some negative bases.
- Already seen our verdict: no
- Result: agree
- Evidence: Wilansky, Topology for Analysis (Xerox College Publishing, 1970), §11.2, Problem 10, p. 212 (PDF 232) and §4.2, pp. 56–57 (PDF 76–77).
- Why: At (−1,1/2) the exponent is 3/2. Searches for “signed power” and “negative base” yielded no special convention. The map x(1+y) fixes the axis and fails uniform continuity on the pairs (n,0), (n,1/n).

## Wilansky-084

- Own reading: Hemicompact means having a countable cofinal family among compact closed subsets. Problem 112 adds T₁ for σ-compactness and 113 discusses dropping closedness under separation hypotheses. The lemma assumes hemicompactness alone and claims compact-open C(X) is metrizable, using a cobase for all compact sets. Table 1 lists C(X) for hemicompact k-spaces as Baire. Tables 18 and 28 give Lindelöfness and σ-compactness from hemicompactness. I found no blanket separation assumption in the preface.
- Already seen our verdict: no
- Result: agree
- Evidence: Wilansky, Topology for Analysis (Xerox College Publishing, 1970), Preface, pp. vii–viii (PDF 11–12), §8.1, Problems 110–113, 115 and 119, p. 142 (PDF 162), §13.1, p. 279 (PDF 299), Lemma 13.2.1, p. 285 (PDF 305) Appendix introduction, p. 329 (PDF 349) and Tables 1, 18, 28, pp. 333, 346, 356 (PDF 353, 366, 376).
- Why: For D × ℕ with initial segments open in ℕ, no nonempty closed set is compact, since its projection contains a tail and has no finite initial-segment cover. Real maps are constant on fibers, so projection and a constant-height section identify the compact-open space with Cₖ(D). Uncountable discrete D gives neither covering property and nonmetrizable ℝᴰ, while D = ℚ gives a first-countable k-space with non-Baire Cₖ(ℚ), as detailed below.

## Wilansky-085

- Own reading: For X = [0,∞), Y = ℝ, F = Y^X and Φ = {X}, d₁ is ordinary distance and d₂ measures distance after y ↦ y/(1+|y|). The maps x ↦ x(1+1/n) converge uniformly to the identity only for d₂. Problem 2 says the Φ-open topology agrees with Φ-convergence for d₁ alone. Its subbasic tests only see the whole image.
- Already seen our verdict: no
- Result: agree
- Evidence: Wilansky, Topology for Analysis (Xerox College Publishing, 1970), §13.1, pp. 278–279 (PDF 298–299), §13.2, pp. 283–284 (PDF 303–304), Example 1 and Problem 2, pp. 285–286 (PDF 305–306).
- Why: The identity and x ↦ 2x have identical ranges, so every Φ-open test treats them alike. The two uniform topologies each separate them already by their values at 1. The example distinguishes the uniform topologies but gives no equality with the Φ-open one.

### Details for Wilansky’s Table 1

In Cₖ(ℚ), the sets of functions bounded in absolute value by m on (−1/n,1/n) ∩ ℚ, for positive integers m,n, are closed by point evaluations and cover the space by continuity at zero. Each has empty interior. A basic neighborhood controls only a finite union of compact sets, which cannot contain a rational interval since its image in ℝ is closed and contains no irrationals. A continuous bump at a rational point of the interval outside that union breaks the bound without leaving the neighborhood. For the discrete example, compact subsets are finite, so a countable list of basic neighborhoods in ℝᴰ misses a coordinate and cannot be a local base. I found no general separation convention under “all spaces are Hausdorff” or “all spaces are assumed”.

## Other findings

- Copson, §58, p. 88 (PDF 93). I cannot distinguish a lost minus sign from a printing error at the odd lower limit. Equal limits would kill every odd coefficient. With symmetric limits in complex L², the objection’s additional claim about failure of surjectivity needs qualification. The period-two system on [−1,1] realizes any ℓ² sequence by Fourier synthesis with the normalization adjusted by π, followed by zero extension. The extra π still destroys injectivity and isometry.

- Laures and Szymik, Exercise 167, pp. 213–214 (PDF 219–220). The counit is printed with source RL. The displayed adjunction and both triangle identities require LR as the endofunctor of D.
- Ó Searcóid, Thm. 7.8.2, p. 115 (PDF 132). In the converse, explicitly require z ∈ S. Otherwise adjoining an outside point can take the range of the relation outside its stated domain.
- Shirali and Vasudeva, Exercise 2.5.19, p. 101 (PDF 108). The hint equates openness of A with openness of its complement. The complement should be closed, which is what allows reduction to the closed case.
