# Regularity in Theorem 10.43(b′)

**The printed C² conclusion is false.** [PrintedVectorPotentialConverseRefuted](Chapter10/StripConclusion.lean) proves its negation with both inverse hypotheses. The counterexample lives on all of ℝ³, with identity maps as the equivalence to a convex set. [DivergenceFreeC1Potential](Chapter10/Curl.lean) proves the C¹ conclusion under the hypotheses of the book. The valid C² scalar conclusion in part (a′) is unaffected.

## Reduction

Let $f$ be a C¹ real function on the plane. On all of $\mathbb R^3$ the field $(0,0,f(x,y))$ has zero divergence. A C² vector potential $G$ gives $u=G_2(x,y,0)$ and $v=-G_1(x,y,0)$ with $u_x+v_y=f$. See [PlanarDivergenceNecessary](Chapter10/PlanarObstruction.lean). We construct a single $f$ that precludes such a pair.

## Local obstruction

Let $Q$ be any nonempty open subset of the unit square. For each positive integer $n$ we construct a C¹ function $f_n$ supported compactly in $Q$, uniformly bounded together with its first derivatives. If $u_x+v_y=f_n$ on $Q$ for a global C² pair and the first and second partial derivatives of $u,v$ are bounded in absolute value by $B$ on $Q$, the construction forces
$$2n\le 1+7B.$$

Put $M=n^3$, $a=1/n$, $N=3M$, $\eta=1/(12M)$. The $N$ successive pairs $(t_i,b_i)$ are $M$ repetitions of
$$(a,1),\quad(-a,1),\quad(0,-2).$$
Every triple has $\sum b_i=\sum t_i b_i=0$ and $\sum t_i^2 b_i=2a^2$. The first two cancellations keep the gradient small. The last sum drives the lower bound.

### A change of averaging density

Write $\langle h\rangle_\rho=\int_Q h\rho$ for a nonnegative smooth probability density compactly supported in $Q$. Fix $|t|\le1$ and put $L=\partial_y-t\partial_x$. Choose a nonnegative C² periodic $K$ with mean 1 as below. For $\lambda>0$ set
$$K_\lambda(x,y)=K(\lambda(x+ty)),\qquad
Z=\int_Q\rho K_\lambda,\qquad \rho'=\rho K_\lambda/Z.$$
For sufficiently large $\lambda$, $Z>1/2$ and for **every** C¹ function $g$ whose absolute value and two first partials are bounded by $B$ on the support of $\rho$,
$$|\langle Lg\rangle_{\rho'}-\langle Lg\rangle_\rho|\le\eta B.$$
The choice of frequency is independent of $g$ and $B$.

Indeed, let $W$ be a bounded periodic primitive of $K-1$. For any compactly supported C¹ test function $h$,
$$\left|\int h(K_\lambda-1)\right|\le
\lambda^{-1}\|W\|_\infty\|\partial_x h\|_1.$$
Use $h=\rho$ to bound $|Z-1|$. Since $LK_\lambda=0$, integration by parts gives
$$\int (Lg)\rho(K_\lambda-1)=-\int g(L\rho)(K_\lambda-1).$$
The preceding estimate applies with $\|\partial_x h\|_1\le B(\|L\rho\|_1+\|\partial_x L\rho\|_1)$. Dividing by $Z$ and including the normalization error $|1/Z-1|\cdot 2B$ proves the claim. Only the already chosen density and slope enter the required frequency.

[HighFrequencyStripAveraging](Chapter10/StripAveraging.lean) uses the more general linear coordinate $\ell$ with $\ell(e)=1,\ell(t')=0$, where $e=(1,0)$ and $t'=(-t,1)$ here. Supply $W$ as above. The Lean estimate requires bounds $B$ for $|g|,|\partial_xg|$ and $2B$ for $|Lg|$ on the support. The mean value bound for $Lg$ follows from the two coordinate bounds and $|t|\le1$.

### The periodic profiles

The construction in [SeparatedPeriodicProfiles](Chapter10/StripProfile.lean) uses period $2\pi$. Compose a smooth nonnegative bump centered at 1 of outer radius $1/2$ with cosine and scale the result to mean 1. Its integral is positive since the unscaled function equals 1 at zero. This gives $K$. Let $W$ be the integral from zero of $K-1$. It is periodic by the zero mean. Take $H(s)=-W(s+\pi)$. On the closed support of $K$ one has $\cos s\ge 1/2$, so $K(s+\pi)$ vanishes on a neighborhood. Thus $H'=1$ on an open set $V$ containing that support. The functions $W,H,H'$ are bounded.

### The localized data

Use these profiles. Start with any smooth compactly supported probability density $\rho_0$ in $Q$ and $O_0=Q$. At step $i=1,\ldots,N$ choose a smooth cutoff $0\le\chi_i\le1$ compactly supported in $O_{i-1}$, equal to 1 on an open neighborhood $W_i$ of $\operatorname{supp}\rho_{i-1}$ contained in $O_{i-1}$. Set
$$s_i=\lambda_i(x+t_i y),\qquad
h_i=(b_i/\lambda_i)\chi_i H(s_i),\qquad
O_i=W_i\cap\{(x,y):s_i\in V\}.$$
Apply the change of density with $\rho=\rho_{i-1}$, $t=t_i$ and frequency $\lambda_i$ to get $\rho_i$. Its support is compactly contained in $O_i$, so the recursion continues. On $O_i$ the gradient of $h_i$ is exactly $b_i(1,t_i)$.

In addition to the averaging condition choose $\lambda_i$ so large that
* $\|h_i\|_\infty\le 1/N$ and each component of $(b_i/\lambda_i)H(s_i)\nabla\chi_i$ has absolute value at most 1.
* $|\langle \partial_x h_i\rangle_{\rho_j}|\le\eta/(2N)$ for every $0\le j<i$.

The second requirement follows from integration by parts with bound $\|h_i\|_\infty\|\partial_x\rho_j\|_1$. Only finitely many earlier densities occur, all fixed before the frequency is chosen.

[OneNestedStripStep](Chapter10/StripWave.lean) implements one such choice. [NestedStripConstruction](Chapter10/StripIteration.lean) applies it inductively, taking the open region at each stage to be the interior of the set where the accumulated derivative has the prescribed value, intersected with $Q$.

Let $f_n=\sum h_i$. Its absolute value is at most 1. At any point in the union of the supports of the cutoffs take the largest index $i$ whose cutoff support contains the point. All earlier gradients there are exactly the specified increments because the open sets are nested. Their sum has each component bounded by 2 by triple cancellation. The last term contributes at most $2\|H'\|_\infty+1$ per component. Away from that union the gradient vanishes. This proves the uniform C¹ bound, including at cutoff boundaries.

Writing $\Delta_i g=\langle g\rangle_{\rho_i}-\langle g\rangle_{\rho_{i-1}}$, we have
$$|\Delta_i(\partial_x f_n)-b_i|\le\eta.$$
Indeed, under $\rho_j$ the terms through $j$ sum to $\sum_{k\le j}b_k$ after differentiating in $x$. The remaining terms contribute at most $\eta/2$ in absolute value, also for $j=0$.

### The finite estimate

Suppose $u_x+v_y=f_n$ for C² functions $u,v$ with the bounds above. Set $U_j=\langle u_{yy}\rangle_{\rho_j}$. At step $i$, abbreviate $\Delta_i$ to $\Delta$ and $t_i,b_i$ to $t,b$. Put
$$A=\Delta u_{xx},\quad D=\Delta u_{xy},\quad
C=\Delta v_{xy},\quad V=\Delta v_{xx},\quad F=\Delta\partial_x f_n.$$
Then $F=A+C$, $|V|\le2B$ and $|U_j|\le B$. Applying the change of density to $u_y,u_x,v_x$ and using equality of mixed derivatives gives
$$|\Delta u_{yy}-tD|,\quad |D-tA|,\quad |C-tV|\ \le\eta B.$$
Each of these errors and $|F-b|$ is at most $e=(1+B)/(12M)$. Substitution, using $|t|\le1$, gives
$$U_i-U_{i-1}\ge t^2 b - 2B|t|^3 - 4e.$$
Consequently $2B\ge U_N-U_0\ge M(2a^2-4Ba^3-12e)=2n-4B-(1+B)$ as required. [PlanarStripObstruction](Chapter10/StripEstimate.lean) verifies the implication from these scalar constraints to $2n\le1+7B$. It indexes triples from zero.

[DivergenceTestFromChangingWeights](Chapter10/StripBridge.lean) uses just $a=u_x$, $b=u_y$, $c=v_x$, the compatibility $b_x=a_y$ and the identity $(f_n)_x=a_x+c_y$. These identities follow from equality of the mixed partials. Given any proposed bound $B\ge0$, [StripConclusion](Chapter10/StripConclusion.lean) chooses $n>1+7B$, so the inequality is impossible. The functions have a common bound $5+4C$ on their values and derivative norms, where $C$ bounds the periodic profiles.

## A single datum

For $i=0,1,\ldots$, let $r_i=2^{-i}$ and $Q_i=(r_{i+1},r_i)\times(-1,1)$. Choose the preceding local example $f_i^*$ in $Q_i$ for the proposed bound $i/r_i$. Put $f=\sum_i r_i f_i^*$. The common C¹ bounds and summability of the geometric series give a global C¹ function by Mathlib's `contDiff_tsum`. On $Q_i$ it agrees with $r_i f_i^*$ because the windows are disjoint. See [StripGluing](Chapter10/StripGluing.lean).

If a global C² pair had divergence $f$, compactness would bound $u_x,u_y,v_x$ and their first derivatives on $[-1,1]^2$ by a common number. Choose $i$ larger than that number. Dividing those three functions by $r_i$ gives compatible data bounded by $i/r_i$ on $Q_i$. Differentiating the local equality there gives exactly the identity excluded by the choice of $f_i^*$. [LocalObstructionsRefuteVectorPotential](Chapter10/StripReduction.lean) carries out this contradiction and applies the planar reduction. The argument proves nonexistence without imposing a gauge on the proposed vector potential.
