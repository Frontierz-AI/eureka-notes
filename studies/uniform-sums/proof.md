# A sharp density bound for sums of uniforms

Pau Garcia-Milà · Eureka Notes · [Preprint](https://doi.org/10.5281/zenodo.25242927) · [Reproduction](README.md#verification-and-provenance)

**Abstract.** Chaudhary and Khandelwal asked whether convex order characterizes the laws of sums of two standard uniform random variables when the density of the sum is bounded by two. We prove that it does. The main inequality concerns two finite ordered sets. At a maximizer the multipliers of the active pair constraints define a weighted graph. A bound on its degrees gives the inequality, from which a grid approximation yields a coupling with the prescribed sum law.

**Theorem 1.** Suppose $S$ has a Lebesgue density bounded by two almost everywhere. Let $U$ be uniform on $[0,1]$. Then

$$
S\ \le_{\mathrm{cx}}\ 2U
\quad\Longleftrightarrow\quad
S\ \overset{d}{=}\ X+Y
\quad\text{for some }X,Y\text{ each uniform on }[0,1].
$$

The implication from convex order to representability answers [Problem 5.1 of Chaudhary and Khandelwal](https://arxiv.org/pdf/2610.24197v2#page=20). The equivalence has been formalized in Lean and Mathlib 4.24.0.

## Sharpness

The following example is the reflection of [their Proposition 5.1](https://arxiv.org/pdf/2610.24197v2#page=17). Take $c\ge2$, $\delta=1/(2c)$ and $x=(2+\delta)/3$. Put density $c$ on $[x-\delta,x]$ and $[2x-\delta,2x]$. The mean is one. The support lies in $[1/2,3/2]$, so the law is below the equally weighted endpoints in convex order. Those endpoints are the two conditional means of $2U$ on either side of one.

Any attainable sum with distribution function $F$ satisfies $F(x)+F(2x)\le 2x$. A sum at most $x$ requires both variables at most $x$, and a sum at most $2x$ requires at least one. Here the left side is $3/2$, greater than $2x$ whenever $c\gt 2$.

![At the critical value the two intervals exhaust the region where the staircase exceeds the line.](figures/density.svg)

*Figure 1.* At $c=2$ the tail constraint is tight. The step function counts how many summands must be below $3/4$ at a given sum, away from the endpoints. It exceeds $(8-4s)/3$ in the interiors of the two occupied intervals.

## 1. A finite inequality

Let $I$ be a finite ordered set with first element $0$. Give its elements weights $\lambda_i$, positive for $i\gt 0$. The weight $\lambda_0$ may have either sign. Set

$$
c_i=\sum_{k\le i}\lambda_k,\qquad
x_0=0,\qquad 0\le x_i\le1,\qquad x_i\le x_k\quad(i<k).
$$

Let $J$ be a second finite ordered set. For $j\in J$ choose real numbers $D_j,b_j,z_j$. At density two the interval $(b_j-z_j,b_j)$ has mass $2z_j$. Its first moment is $z_j(2b_j-z_j)$. For $A\subseteq J$ write

$$
M_A=2\sum_{j\in A} z_j,\qquad
W_A=\sum_{j\in A} z_j(2b_j-z_j).
$$

**Theorem 2.** Suppose the following conditions hold.

1. The intervals are ordered and disjoint. Thus $0\le z_j\le b_j\le2$ and $b_h+z_j\le b_j$ for $h\lt j$.
2. We have $M_J=1$ and $W_A\ge M_A^2$ for every $A\subseteq J$.
3. For $x_i,x_k\lt 1$ the following implication holds at each $j$.

$$
D_j<c_i+c_k\quad\Longrightarrow\quad b_j\le x_i+x_k .
$$

Then the difference

$$
L=\sum_{i\in I}\lambda_i(1-x_i)-\sum_{j\in J} D_j z_j
$$

is nonpositive. This includes coincident $x_i$, intervals of length zero and equality in the subset constraints.

### Interpretation of the constraints

Write $V=2-S$. Consider consecutive cells $(a_j,b_j]$ of any partition of $[0,2]$. Moving the mass of each cell as far right as the density cap allows gives the intervals above, with $2z_j=\Pr(V\in(a_j,b_j])$. The second condition expresses a lower bound on the first moment of every part of a law in convex order. Section 6 proves it directly.

The third condition connects the two ordered sets. For example, take $x_i=i/n$ and cells with $b_j=(j+1)/n$. For $i,k\lt n$ with $i+k\le j$, we need $D_j\ge c_i+c_k$. Thus the relevant pairs are indexed by antidiagonals of a square array. Section 7 uses this observation to test arbitrary continuous functions.

## 2. Reduction at a maximum

Suppose $L\gt 0$. Choose a violation minimizing $|I|+|J|$. Fix the index sets, the weights and the $D_j$, then maximize $L$ over $x,b,z$. The feasible set is compact. In particular, when $D_j\lt c_i+c_k$, the pair constraint is the closed condition that $x_i=1$, $x_k=1$ or $b_j\le x_i+x_k$.

All $z_j$ are positive. Otherwise delete an empty interval. A last input at one may also be deleted. Merge two consecutive equal inputs by adding the later weight to the earlier one. At the retained index the new cumulative weight is the old later value, so every required constraint was already present. The objective stays fixed. Thus the inputs increase strictly, with $0\lt x_i\lt 1$ for $i\gt 0$.

The singleton moment constraint gives $b_j\ge5z_j/2\gt z_j\gt 0$. Hence $(0,0)$ forces $D_j\ge2\lambda_0$. With no positive index this would imply $L\le0$.

### A tight subset separates the problem

Suppose $W_A=M_A^2$ for a nonempty proper subset $A$. Put $p=M_A$, so $0\lt p\lt 1$. Apply the moment inequalities after removing one index from $A$ or adding one to it. Expansion gives

$$
 b_j\le 2p-3z_j/2\quad(j\in A),\qquad
 b_j\ge 2p+5z_j/2\quad(j\notin A).
$$

On $A$ use the new parameters $b_j/p,z_j/p$ and inputs $\min(x_i/p,1)$. On the complement use $(b_j-2p)/(1-p),z_j/(1-p)$ and inputs $(x_i-p)_+/(1-p)$. Keep every $\lambda_i$ and every retained $D_j$ unchanged. Each problem has total mass one.

On the first side the moment inequalities scale by $p^{-2}$. For any subset $B$ of the complement we have

$$
W_B\ge(p+M_B)^2-p^2=2pM_B+M_B^2 .
$$

This gives the second side after translation and rescaling. For a pair on the first side, any input clipped at one is exempt. For the other pairs the required inequality scales directly. On the second side clipping at zero can only increase the sum of the two rescaled inputs.

The original $L$ is $p$ times the first objective plus $1-p$ times the second. This follows for each input by splitting $1-x_i$ at $p$. Both new problems are smaller, a contradiction. Every nonempty proper subset therefore has strict slack.

## 3. Multipliers at the maximum

We must have $W_J=1$. Otherwise decrease each $x_i$ with $i\gt 0$ by $\varepsilon$ and every $b_j$ by $2\varepsilon$. All nonempty subset inequalities have slack and the left endpoints are positive. For a pair $(0,k)$ with $k\gt 0$, the right side $x_0+x_k$ decreases by only $\varepsilon$, while $b_j$ decreases by $2\varepsilon$. For two positive indices both sides decrease equally. This increases $L$. Removing one index from the tight full set now gives $b_j\le2-3z_j/2\lt 2$.

Consider directions $(u_i,v_j,r_j)$ of the variables $(x_i,b_j,z_j)$ with $u_0=0$ and $\sum_j r_j=0$. The derivatives of $L$ and $W_J/2$ are

$$
-\sum_i\lambda_i u_i-\sum_j D_j r_j,\qquad
\sum_j \big(z_j v_j+(b_j-z_j)r_j\big).
$$

There are two further kinds of active constraint. Their slack derivatives are

$$
\begin{aligned}
v_j-v_h-r_j &\quad(h<j,\ b_h+z_j=b_j),\\
u_i+u_k-v_j &\quad(k>0,\ D_j<c_i+c_k,\ b_j=x_i+x_k).
\end{aligned}
$$

The restriction $k\gt 0$ discards only duplicates and the impossible pair $(0,0)$. We allow both orders for two positive indices.

If all these derivatives, including the objective derivative, were strictly positive, a short step would improve the objective. The full moment is a quadratic polynomial along a line, so a strictly positive first derivative suffices. All inactive inequalities have slack.

### Normalization

By the theorem of alternatives there is a nonzero nonnegative linear combination of the displayed forms vanishing on the space of directions. Indeed their joint image is a linear subspace disjoint from the open positive orthant. A separating functional is nonnegative on that orthant and annihilates the image.

Put $u_i=4$ for $i\gt 0$, $v_j=1+b_j$ and $r_j=0$. All constraint derivatives are strictly positive in this direction. Thus the objective coefficient is positive and can be set to one. Write $\alpha$ for the moment multiplier, $\eta_{hj}$ for a spacing multiplier, and $\gamma_{ikj}$ for a pair multiplier. Set unused coefficients to zero.

Only one moment constraint enters this calculation. The preceding split is what removes the other subset constraints, even if the original partition had many tight subsets.

## 4. A graph on the input indices

Let $w_{ik}=\sum_j\gamma_{ikj}$ and $\Theta_j=\sum_{i,k}\gamma_{ikj}$. Give the ordered edge $(i,k)$ weight $w_{ik}$. Its contribution to degree is its weight at each end, twice at a loop. Write $a_j=\sum_h\eta_{hj}$ and $d_j=\sum_h\eta_{jh}$ for the incoming and outgoing spacing weights.

Equating coefficients of $u_i,v_j,r_j$ gives

$$
\deg(i)=\lambda_i\ (i>0),\qquad
\Theta_j=\alpha z_j+a_j-d_j,\qquad
-D_j+\alpha b_j-\beta=\alpha z_j+a_j .
$$

Here $\beta$ is common to all indices because $\sum_j r_j=0$ in the space of directions. The spacing weights satisfy $\sum a_j=\sum d_j$ and $\sum a_j^2=\sum d_j^2$. Since the lengths are positive, touching intervals are consecutive. Thus $\sum_j\Theta_j=\alpha/2$. The total degree, including both ends of each edge $(0,k)$, is $2\sum_j\Theta_j=\alpha$. Write

$$
R=\sum_{i>0}\lambda_i,\qquad s=\deg(0)=\alpha-R .
$$

In particular $\alpha\gt 0$. The pair constraints give $\sum_j b_j\Theta_j=\sum_i\lambda_i x_i$ since $x_0=0$.

### The quadratic identity

For each $j$ the last two coefficient equations give

$$
2(-D_j+\alpha b_j-\beta)\Theta_j-\Theta_j^2
=(\alpha z_j+a_j)^2-d_j^2 .
$$

Expand the right side as $2\alpha z_j(-D_j+\alpha b_j-\beta)-\alpha^2 z_j^2+a_j^2-d_j^2$. Sum over $j$, using $W_J=M_J=1$. The terms in $\beta$ cancel, leaving

$$
-2\alpha\sum_j D_j z_j
=2\sum_j(-D_j+\alpha b_j)\Theta_j-\sum_j\Theta_j^2-\alpha^2 .
$$

Set $\rho_{ikj}=c_i+c_k-D_j$. Summing $c_i+c_k$ over the weighted edges gives $\lambda_0s+\sum_{i\gt 0} c_i\lambda_i$. The latter sum satisfies $2\sum_{i\gt 0}c_i\lambda_i=2\lambda_0R+R^2+\sum_{i\gt 0}\lambda_i^2$ by expanding the square. Substitution gives

$$
2\alpha L=2\sum_{i,k,j}\rho_{ikj}\gamma_{ikj}-\sum_j\Theta_j^2
-\sum_{i>0}\lambda_i^2-s^2 .
$$

### A check at equality

In the two-band example at $c=2$, take one input of weight one at $3/4$ and $\lambda_0=0$. The right endpoints are $3/4,3/2$, the two lengths are $1/4$ and the costs are $0,1$. Then $L=0$. The edge $(0,1)$ and the loop $(1,1)$ each have weight $1/3$. They give the required degree one at the positive vertex, with $s=1/3$ and $\alpha=4/3$. No spacing constraint is tight.

## 5. The graph inequality

For $\gamma_{ikj}\gt 0$ we have $\rho_{ikj}\le\lambda_k$. Otherwise replacing $k$ by its predecessor retains the strict level inequality but decreases $x_i+x_k$ below $b_j$. For $i\gt 0$ the same argument gives $\rho_{ikj}\le\lambda_i$. At $i=0$ only the bound by $\lambda_k$ is used. Each ordered pair contributes to at most one bin since the $b_j$ are distinct. Thus $\sum_j\Theta_j^2\ge\sum_{i,k}w_{ik}^2$.

Put $A_i=w_{0i}$ for $i\gt 0$. From now on both indices in every sum are positive. We have $\sum_i A_i=s$ and $\lambda_i=A_i+\sum_k(w_{ik}+w_{ki})$. The identity in Section 4 bounds $2\alpha L+s^2$ above by

$$
\sum_{i,k}\big(2\min(\lambda_i,\lambda_k)w_{ik}-w_{ik}^2\big)
+\sum_i\big(2\lambda_i A_i-\lambda_i^2-A_i^2\big).
$$

**Lemma.** For any nonnegative edge and boundary weights with these degrees, this expression is at most $s^2$.

**Proof.** Choose $t\ge0$ so that $p_i=\max(0,\lambda_i-t)$ satisfies $\sum_i p_i=s$. Such a $t$ exists by continuity since $s\le\sum_i\lambda_i$. Put $B_i=\lambda_i-p_i$. For an edge of weight $w=w_{ik}$,

$$
2\min(\lambda_i,\lambda_k)w-w^2
\le(B_i+B_k)w+p_i p_k .
$$

Suppose $\lambda_i\le\lambda_k$. Then $B_i\le B_k$ and $p_i\le p_k$, so the difference of the right and left sides is at least $(w-p_i)^2$. Exchanging the endpoints covers the other order.

Sum over all ordered pairs, allowing zero weights. The right side sums to $s^2+\sum_i B_i(\lambda_i-A_i)$. After adding the boundary terms, the amount above $s^2$ is at most the sum of

$$
(\lambda_i+p_i)A_i-A_i^2-\lambda_i p_i
\le t(A_i-p_i)-(A_i-p_i)^2 .
$$

Here $\lambda_i\le t+p_i$ and $\lambda_i p_i=(t+p_i)p_i$. The linear terms sum to zero. This proves the lemma.

It follows that $2\alpha L\le0$, contradicting $\alpha\gt 0$ and $L\gt 0$. Theorem 2 is proved.

## 6. From a distribution to intervals

Convex order means $\mathbb E f(S)\le \mathbb E f(2U)$ for convex tests with finite expectations. It forces $\mathbb E S=1$ by the affine tests and $0\le S\le2$ almost surely by the distance to $[0,2]$. Set

$$
V=2-S,\qquad G(t)=\Pr(V\le t),\qquad H(t)=\mathbb E(t-V)_+ .
$$

Then $G(0)=H(0)=0$, $G(2)=H(2)=1$ and $H(t)\le t^2/4$ on $[0,2]$ by convex order. The density cap makes $G$ nondecreasing and $2$-Lipschitz. For $a\le b$ we have the strengthened tangent inequality

$$
H(b)\ge H(a)+(b-a)G(a)+\tfrac14(G(b)-G(a))^2 .
$$

Indeed $H(b)-H(a)$ is the integral of $G$ from $a$ to $b$. The excess over $G(a)$ dominates a triangle ending at $b$ with height $G(b)-G(a)$ and slope two.

### A bound for every subset of cells

Choose knots $0=y_0\le\cdots\le y_m=2$. In Theorem 2 take $J=\lbrace 0,\ldots,m-1\rbrace$, $b_j=y_{j+1}$ and $2z_j=G(b_j)-G(y_j)$. Then $z_j\le b_j-y_j$, and the masses sum to one. For fixed $t\in[0,2]$ define

$$
P_t(a)=H(v)+(t-v)G(v),\qquad v=\min(a,t).
$$

The function $P_t$ is nondecreasing. Up to $t$ this follows from the tangent inequality and monotonicity of $G$. Thereafter it is constant. For every cell,

$$
P_t(b_j)-P_t(y_j)\ \ge\ 2tz_j-z_j(2b_j-z_j).
$$

For $b_j\le t$ this is the strengthened tangent inequality. If $y_j\le t\lt b_j$, use also $H(t)\ge H(b_j)+(t-b_j)G(b_j)$. If $t\lt y_j$ the right side is nonpositive.

Sum over any subset $A$. Nonnegativity of the increments bounds the sum by the full telescoping sum $H(t)$. Thus $tM_A-W_A\le t^2/4$. Taking $t=2M_A$ gives $W_A\ge M_A^2$ as required.

![A mass placed at the right of a cell gives the least accumulated mass at every intermediate point.](figures/density-cell.svg)

*Figure 2.* The two densities have equal mass on a cell of width one. The area of the shaded triangle is $z^2$ with $z=1/2$. This is the correction to the ordinary tangent bound.

## 7. A grid for continuous tests

Suppose continuous $f,q$ satisfy $q(a+b)\le f(a)+f(b)$ for $a,b\in[0,1]$. We prove

$$
\mathbb E q(S)\le2\int_0^1 f(x)\thinspace dx .
$$

Fix $\varepsilon\gt 0$. Take $n$ so large that each function varies by less than $\varepsilon$ over distances at most $1/n$ on its relevant compact interval. Put $x_i=i/n$ for $0\le i\le n$ and use the knots $y_j=j/n$ for $0\le j\le 2n$ in Section 6. Write

$$
u_i=f(1-i/n),\qquad q_j=q(2-j/n),\qquad v_i=u_i-\varepsilon i .
$$

The $v_i$ strictly decrease. Take $\lambda_0=0$, $\lambda_i=v_{i-1}-v_i$ for $i\gt 0$, and $D_j=2u_0-q_j+\varepsilon j$. For $i+k=j$,

$$
c_i+c_k=2u_0-u_i-u_k+\varepsilon j\le D_j .
$$

If $i+k\lt j$, increase the indices to sum to $j$ without exceeding $n$. The cumulative weights only increase. The remaining pairs have $x_i+x_k\ge b_j$. This proves condition 3 of Theorem 2 using only grid values of $f$ and $q$. Pairs involving $x_n=1$ are exempt.

### Cost of the tilt

Summation by parts gives $\sum_i\lambda_i(1-x_i)=u_0-\frac1n\sum_{i=0}^{n-1}v_i$. Set $m_j=2z_j$. Applying Theorem 2 and expanding gives

$$
\sum_j q_j m_j\le \frac2n\sum_{i=0}^{n-1}u_i
+\varepsilon\left(\sum_j j m_j-(n-1)\right).
$$

On cell $j$ we have $j\le nV$, so $\sum_j j m_j\le n\mathbb E V=n$. The entire tilt costs at most $\varepsilon$ even though the last value of $v_i$ has shifted by $n\varepsilon$.

The sum on the left approximates $\mathbb E q(S)$ within $\varepsilon$, and the first term on the right approximates twice the integral of $f$ within $2\varepsilon$. Thus the proposed inequality holds with error at most $4\varepsilon$. Letting $\varepsilon$ decrease to zero proves it.

## 8. Construction of the coupling

Put $K=[0,1]^2$. For a triple $v=(f,g,h)$ of bounded continuous functions on the real line, define

$$
(Tv)(x,y)=f(x)+g(y)+h(x+y),\qquad
B(v)=\int_0^1(f+g)+\mathbb E h(S).
$$

If $Tv\ge0$, exchange $x$ and $y$ and average the two inequalities. Section 7 with $(f+g)/2$ and $-h$ gives $B(v)\ge0$. If $Tv=0$, apply the same reasoning to $-v$. Thus $Tv\mapsto B(v)$ is a well-defined positive linear functional on the range of $T$, taking value one on the constant one.

The range contains all constants. Every continuous function on the square is bounded above by a member of this range. The Riesz extension theorem therefore gives a positive linear functional on $C(K)$ extending it. By the Riesz–Markov representation theorem this functional is integration against a probability measure $\pi$.

### Three projections

Use respectively the triples $(f,0,0)$, $(0,g,0)$ and $(0,0,h)$. We obtain

$$
\int_K f(x)\thinspace d\pi=\int_0^1 f(x)\thinspace dx,\qquad
\int_K g(y)\thinspace d\pi=\int_0^1 g(y)\thinspace dy,
$$

$$
\int_K h(x+y)\thinspace d\pi=\mathbb E h(S).
$$

Bounded continuous functions determine finite Borel measures on the line. The first two equalities identify the marginals, and the third identifies the law of the sum. This proves sufficiency without a measurable selection of minimizers.

Necessity follows for every coupling. By convexity,

$$
\mathbb E f(X+Y)\le \tfrac12\mathbb E f(2X)+\tfrac12\mathbb E f(2Y)
=\mathbb E f(2U).
$$

This proves Theorem 1.

## 9. The original joint tail criterion

Theorem 2 also implies the joint tail inequalities in [Theorem 4.1 of Chaudhary and Khandelwal](https://arxiv.org/pdf/2610.24197v2#page=11). We index the thresholds from zero and append a final $1$.

$$
0\le u_0\le\cdots\le u_{r-1}\le u_r=1,\qquad
v_j=\max\lbrace u_i+u_k\mid 0\le i,k\le r,\ i+k=j\rbrace
\quad(0\le j\le 2r).
$$

The $v_j$ are nondecreasing. Before the final sum, at least one member of a maximizing pair can be increased. Take $x_i=1-u_{r-i}$, $\lambda_0=0$ and $\lambda_i=1$ for positive $i$. Use the knots

$$
y_j=2-v_{2r-j}\quad(0\le j\le2r),\qquad y_{2r+1}=2.
$$

Put $D_j=j$ for $0\le j\le2r$. If $j\lt i+k$ then $y_{j+1}\le y_{i+k}\le x_i+x_k$. By Theorem 2 and summation by parts,

$$
2\sum_{i=0}^{r-1}u_i\le\sum_{j=0}^{2r}j\big(G(y_{j+1})-G(y_j)\big)
=2r-\sum_{j=1}^{2r}G(y_j).
$$

Since $G(t)=\Pr(S\ge2-t)$, this is precisely

$$
\sum_{j=0}^{2r-1}\Pr(S\ge v_j)\le2\sum_{i=0}^{r-1}(1-u_i).
$$

Consecutive equal knots give bins of zero mass. If $u_{r-1}=1$, the last summand on the right vanishes. On the left, $v_{2r-2}=v_{2r-1}=2$, so both final terms equal $G(0)=0$.

The preceding display is equation (4.1) of the cited paper after the change of indices. Together with $\mathbb E S=1$ it gives the criterion in their Theorem 4.1. The proof in Sections 7 and 8 constructs the coupling directly.

## 10. Formal verification

The formal statement of Theorem 1 is at the end of [`UniformSums.lean`](lean/UniformSums.lean). It quantifies over probability measures on the real line with density bounded by two almost everywhere. The conclusion specifies a probability measure on the real plane and the three pushforwards under the coordinate projections and addition.

The convex order in the statement requires a finite first moment and tests continuous convex functions integrable under the proposed law. The test given by distance to $[0,2]$ forces the support. All continuous convex functions are then integrable, since the support is compact.

### Locating the arguments

- **Sections 1–5.** `Packing.threshold_bound` uses the finite sets and inequalities in Theorem 2. `UniformSums.weighted_graph` proves the graph estimate, counting a loop twice.
- **Section 6.** `Packing.Law.strong` proves the tangent estimate by bisection. The deficit on an interval is at most the sum of the deficits on its two halves, and each deficit is bounded above by the squared length. `Packing.Knots.moments` verifies every subset inequality.
- **Sections 7–8.** `Packing.GridTest.bound` controls the tilt. `Packing.Compare.expected` passes to continuous tests. `Packing.transport` obtains a measure by positive extension. `Packing.density_two_iff` proves both directions.
- **Section 9.** `Packing.density_two` proves the joint tail inequalities independently of the direct grid argument.

### Verification and provenance

[`Problem51.lean`](lean/Problem51.lean) restates the implication requested in the original problem using the expectation of $f(2U)$. The accompanying project pins Lean and Mathlib to version 4.24.0. [`Recheck.lean`](lean/Recheck.lean) sends the compiled declarations back to the Lean kernel in an environment containing their imports. The axiom report lists propositional extensionality, classical choice and soundness of the quotient construction.

The example establishing sharpness is due to Chaudhary and Khandelwal.

This work is part of Eureka Notes, a public research project on the transfer of methods between problems with shared mathematical structure. Two state-of-the-art language models were used in this study. OpenAI’s GPT 6.3-Astra served as the primary model and Anthropic’s Fable 5.2 as the adversarial verifier of the written proof of Theorem 1.

### Reference

Prashant Chaudhary and Kapil Khandelwal. [*Sums of two dependent uniform random variables: a characterization by joint tail bounds.*](https://arxiv.org/abs/2610.24197v2) arXiv:2610.24197v2, 29 October 2026. See pp. 10–11, 17 and 20–21.
