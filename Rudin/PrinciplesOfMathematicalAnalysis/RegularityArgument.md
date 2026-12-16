# Regularity in Theorem 10.43(b′)

**Status.** This is a proposed counterexample to the C² conclusion on printed page 281. The reduction to a planar divergence problem and the finite estimate below have Lean proofs. The smooth construction, averaging and passage to one C¹ datum are mathematical arguments here and still require Lean verification. The printed theorem stays unverified.

## Reduction

Let $f$ be a C¹ real function on the plane. On all of $\mathbb R^3$ the field $(0,0,f(x,y))$ has zero divergence. A C² vector potential $G$ gives $u=G_2(x,y,0)$ and $v=-G_1(x,y,0)$ with $u_x+v_y=f$. See [PlanarDivergenceNecessary](Chapter10/PlanarObstruction.lean). We construct a single $f$ that precludes such a pair.

## Local obstruction

Write $Q=(-1,1)^2$. For each positive integer $n$ we will construct a smooth $f_n$ supported compactly in $Q$, uniformly bounded together with its first derivatives. If $u_x+v_y=f_n$ on $Q$ and all second partial derivatives of $u,v$ are bounded in absolute value by $B$, the construction forces
$$2n\le 1+7B.$$

Put $M=n^3$, $a=1/n$, $N=3M$, $\eta=1/(12M)$. The $N$ successive pairs $(t_i,b_i)$ are $M$ repetitions of
$$(a,1),\quad(-a,1),\quad(0,-2).$$
Every triple has $\sum b_i=\sum t_i b_i=0$ and $\sum t_i^2 b_i=2a^2$. The first two cancellations keep the gradient small. The last sum drives the lower bound.

### A change of averaging density

Write $\langle h\rangle_\rho=\int_Q h\rho$ for a nonnegative smooth probability density compactly supported in $Q$. Fix $|t|\le1$ and put $L=\partial_y-t\partial_x$. Choose a smooth nonnegative 1-periodic $K$ with mean 1, supported modulo 1 inside $(-1/16,1/16)$. For $\lambda>0$ set
$$K_\lambda(x,y)=K(\lambda(x+ty)),\qquad
Z=\int_Q\rho K_\lambda,\qquad \rho'=\rho K_\lambda/Z.$$
For sufficiently large $\lambda$, $Z>1/2$ and for **every** C¹ function $g$ with both first partials bounded by $B$,
$$|\langle Lg\rangle_{\rho'}-\langle Lg\rangle_\rho|\le\eta B.$$
The choice of frequency is independent of $g$ and $B$.

Indeed, let $W$ be a bounded periodic primitive of $K-1$. For any compactly supported C¹ test function $h$,
$$\left|\int h(K_\lambda-1)\right|\le
\lambda^{-1}\|W\|_\infty\|\partial_x h\|_1.$$
Use $h=\rho$ to bound $|Z-1|$. Since $LK_\lambda=0$, integration by parts gives
$$\int (Lg)\rho(K_\lambda-1)=-\int (g-g(0))(L\rho)(K_\lambda-1).$$
The preceding estimate applies with $\|\partial_x h\|_1\le B(\|L\rho\|_1+2\|\partial_x L\rho\|_1)$, because $|g-g(0)|\le2B$ on $Q$. Dividing by $Z$ and including the normalization error $|1/Z-1|\cdot 2B$ proves the claim. Only the already chosen density and slope enter the required frequency.

### The smooth data

Take a smooth 1-periodic function $H$ equal to the coordinate $s$ on $|s|<1/8$ about 0 in a period. For example multiply $s$ by a smooth cutoff supported in $(-1/4,1/4)$ and extend periodically. Start with any smooth compactly supported probability density $\rho_0$ in $Q$ and $O_0=Q$. At step $i=1,\ldots,N$ choose a smooth cutoff $0\le\chi_i\le1$ compactly supported in $O_{i-1}$, equal to 1 on an open neighborhood $W_i$ of $\operatorname{supp}\rho_{i-1}$ contained in $O_{i-1}$. Set
$$s_i=\lambda_i(x+t_i y),\qquad
h_i=(b_i/\lambda_i)\chi_i H(s_i),\qquad
O_i=W_i\cap\{\operatorname{dist}(s_i,\mathbb Z)<1/8\}.$$
Apply the change of density with $\rho=\rho_{i-1}$, $t=t_i$ and frequency $\lambda_i$ to get $\rho_i$. Its support is compactly contained in $O_i$, so the recursion continues. On $O_i$ the gradient of $h_i$ is exactly $b_i(1,t_i)$.

In addition to the averaging condition choose $\lambda_i$ so large that
* $\|h_i\|_\infty\le 1/N$ and each component of $(b_i/\lambda_i)H(s_i)\nabla\chi_i$ has absolute value at most 1.
* $|\langle \partial_x h_i\rangle_{\rho_j}|\le\eta/(2N)$ for every $0\le j<i$.

The second requirement follows from integration by parts with bound $\|h_i\|_\infty\|\partial_x\rho_j\|_1$. Only finitely many earlier densities occur, all fixed before the frequency is chosen.

Let $f_n=\sum h_i$. Its absolute value is at most 1. At any point in the union of the supports of the cutoffs take the largest index $i$ whose cutoff support contains the point. All earlier gradients there are exactly the specified increments because the open sets are nested. Their sum has each component bounded by 2 by triple cancellation. The last term contributes at most $2\|H'\|_\infty+1$ per component. Away from that union the gradient vanishes. This proves the uniform C¹ bound, including at cutoff boundaries.

Writing $\Delta_i g=\langle g\rangle_{\rho_i}-\langle g\rangle_{\rho_{i-1}}$, we have
$$|\Delta_i(\partial_x f_n)-b_i|\le\eta.$$
Indeed, under $\rho_j$ the terms through $j$ sum to $\sum_{k\le j}b_k$ after differentiating in $x$. The remaining terms contribute at most $\eta/2$ in absolute value, also for $j=0$.

### The finite estimate

Suppose $u_x+v_y=f_n$ for C² functions $u,v$. Set $U_j=\langle u_{yy}\rangle_{\rho_j}$ and let $B$ bound all second partials. At step $i$, abbreviate $\Delta_i$ to $\Delta$ and $t_i,b_i$ to $t,b$. Put
$$A=\Delta u_{xx},\quad D=\Delta u_{xy},\quad
C=\Delta v_{xy},\quad V=\Delta v_{xx},\quad F=\Delta\partial_x f_n.$$
Then $F=A+C$, $|V|\le2B$ and $|U_j|\le B$. Applying the change of density to $u_y,u_x,v_x$ and using equality of mixed derivatives gives
$$|\Delta u_{yy}-tD|,\quad |D-tA|,\quad |C-tV|\ \le\eta B.$$
Each of these errors and $|F-b|$ is at most $e=(1+B)/(12M)$. Substitution, using $|t|\le1$, gives
$$U_i-U_{i-1}\ge t^2 b - 2B|t|^3 - 4e.$$
Consequently $2B\ge U_N-U_0\ge M(2a^2-4Ba^3-12e)=2n-4B-(1+B)$ as required. [PlanarStripObstruction](Chapter10/StripEstimate.lean) verifies the implication from these scalar constraints to $2n\le1+7B$. It indexes triples from zero.

## A single datum

For $k=1,2,\ldots$, put $c_k=(2^{-k},0)$ and $r_k=2^{-k-3}$. The closed squares $c_k+r_k\overline Q$ are pairwise disjoint and accumulate only at 0. On each open square define
$$f(z)=(r_k/k)\,f_{k^2}((z-c_k)/r_k)$$
and set $f=0$ elsewhere. The pieces vanish near their individual boundaries. The gradients are uniformly $O(1/k)$ on the $k$th square. There $|z|\ge7r_k$, so $|f(z)|/|z|\le1/(7k)$. Thus $f$ is differentiable at zero with zero derivative and is C¹ everywhere.

If a planar C² pair $u,v$ had divergence $f$, let $B_0$ bound their second partials on $[-1,1]^2$. On $Q$ put
$$u_k(w)=k\,u(c_k+r_kw)/r_k^2,\qquad
v_k(w)=k\,v(c_k+r_kw)/r_k^2.$$
Their divergence is $f_{k^2}$ and their second partials are bounded by $kB_0$. The local estimate would give $2k^2\le1+7kB_0$ for every $k$, a contradiction. This construction does not obstruct a C¹ potential.

## Formalization boundary

The remaining Lean work includes constructing the smooth functions and densities, proving the uniform integral estimates, connecting those estimates to the scalar hypotheses of the finite lemma, and verifying the countable gluing and rescaling argument. The note itself is not compiler evidence. Neither a C² potential nor its nonexistence is recorded as a verified source theorem.
