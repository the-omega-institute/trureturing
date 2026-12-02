---
slug: liu-zhao-2026-random-ksat-boundary-law
bibkey: liuzhao2026solution
doi: 10.48550/arXiv.2611.36117
url: https://arxiv.org/html/2611.36117v1#S6.SS2
triage: theorem
motivation_gids:
  - D5/S3/AnalyticClosure/BinomialLocalGaussian
---

# The finite logarithmic-width boundary law for random $K$-SAT

## Problem

Liu and Zhao ask in §6.2, “The main open problem is to determine the law of $X$ when $a_N\to a\in(0,\infty)$.” The result below uses the ensemble and increasing-sequence convention of §2.1.
[Original question](https://arxiv.org/html/2611.36117v1#S6.SS2) · [Issue #37191](https://github.com/the-omega-institute/trureturing/issues/37191) · [Source note](../Library/Asymptotics/liuzhao2026solution.md)

Let $N\to\infty$ through any increasing sequence of integers. Let $2\le K=K(N)\le N$ and $M=M(N)\ge0$ be integers. A formula has $M$ independent indexed clause slots. Each slot draws a uniform $K$-element subset of $[N]$ and a uniform sign pattern on that subset, with repetitions across slots permitted. Write $X_N$ for the number of satisfying assignments, and put
$
p=2^{-K},\qquad q=1-p,\qquad \lambda_N=2^Nq^M,\qquad a_N=Np.
$
Assume $\lambda_N\to\lambda>0$ and $a_N\to a>0$, with both limits finite. Join satisfying assignments by edges at Hamming distance one. A coordinate cube of dimension $d$ is obtained by fixing $N-d$ coordinates and allowing all values of the other $d$. Let $C_{N,d}$ count connected components that are coordinate cubes of dimension $d$ in the actual graph.

With probability tending to one, all components are coordinate cubes. The full count vector $(C_{N,d})_{d\ge0}$, jointly with $X_N$, converges in total variation to $((Z_d)_{d\ge0},Y)$, where the $Z_d$ are independent and
$
 Z_d\sim\operatorname{Pois}(\nu_d),\qquad
 \nu_d=\frac{\lambda e^{-a}a^d}{2^d d!},\qquad
 Y=\sum_{d\ge0}2^d Z_d.
$
Equivalently, $Y=\sum_{i=1}^{L}2^{J_i}$ in law, where $L\sim\operatorname{Pois}(\lambda e^{-a/2})$ and the $J_i$ are independent $\operatorname{Pois}(a/2)$ variables independent of $L$. Every fixed mixed factorial moment of the actual component counts converges to the corresponding moment of $Z$. Every fixed ordinary and factorial moment of $X_N$ converges to that of $Y$.

These hypotheses are attainable for every $a,\lambda>0$. Take $K_j=j$, $N_j=\lfloor a2^j\rfloor$ and $M_j=\lfloor(N_j\ln 2-\ln\lambda)/[-\ln(1-2^{-j})]\rfloor$ for sufficiently large $j$. The $N_j$ are eventually strictly increasing, $a_{N_j}\to a$, and $1\le\lambda_{N_j}/\lambda<(1-2^{-j})^{-1}$.

## Motivation

The paper identifies a Poisson number of free directions seen from a conditioned solution. The size of its cube weights the probability of seeing that cube. Counting whole components recovers the unconditioned law and the probabilities of unsatisfiability and unique satisfiability. The frozen `binomial_power_tail` theorem concerns the same binomial concentration mechanism as the separation estimate below. Here a distance from an independent uniform assignment has law $\operatorname{Bin}(N,1/2)$, and the weighted far tail needs a quantitative exponential bound on a different window.
[Binomial tail theorem](../D5/S3/AnalyticClosure/BinomialLocalGaussian.lean#L313)

## Gap

Theorem 2.3 gives the second factorial moment and a cube of solutions around a planted root. Section 6.2 identifies maximality and the joint occurrence of components as the remaining obligations. The independent Poisson component counts require uniform control after conditioning on deterministic central tuples. Passing from a high-probability description to factorial moments of the actual counts also requires a bound on large solution counts.
[Theorem 2.3](https://arxiv.org/html/2611.36117v1#S2.Thmtheorem3) · [§6.2](https://arxiv.org/html/2611.36117v1#S6.SS2)

## Route

### Normalization, clause probabilities, and Hamming distances

Write $c=\ln 2$, $\ell=-\ln q$, and $A=Mp/q$. The identity $M\ell=Nc-\ln\lambda_N$ and $p\le\ell\le p/q$ give
$
 Mp=Nc+O(1),\qquad A=Nc+O(1),\qquad Mp^2=O(1),\qquad
 K=\log_2 N+O(1).
 \tag{1}
$
Indeed $q\le p/\ell\le1$ and $1\le p/(q\ell)\le1/q$. Each bounded error in (1) can be chosen uniformly when $a_N\in[a/2,2a]$ and $\lambda_N\in[\lambda/2,2\lambda]$. A fixed assignment survives with probability $q^M$, so $\mathbb E X_N=\lambda_N$.

For a single unconditioned clause let $B_\xi$ be failure at assignment $\xi$, and define
$
 \rho(h)=\frac{\binom{N-h}{K}}{\binom NK}
 \le (1-h/N)^K\le e^{-Kh/N}.
 \tag{2}
$
The numerator is zero if $N-h<K$. The inequality follows by multiplying the successive conditional probabilities of sampling agreement coordinates without replacement. At Hamming distance $h=d(\xi,\eta)$, the exact intersection probability is $\Pr(B_\xi\cap B_\eta)=p\rho(h)$. Both failures require the support to lie in the agreement set and then specify the same unique failing sign pattern.

Call a distance $h$ central if $|h/N-1/2|\le\delta$, where $\delta=N^{-1/100}$. Call an ordered tuple central if every pair is at a central distance. A single root is central by convention. For a uniformly random assignment and a fixed root, the distance has law $\operatorname{Bin}(N,1/2)$. For this binomial law $H$, we use
$
 \Pr(|H-N/2|>N\theta)\le 2e^{-2N\theta^2}\qquad(\theta>0).
 \tag{3}
$
In fact $\mathbb E e^{t(H-N/2)}=\cosh(t/2)^N\le e^{Nt^2/8}$, since $(\ln\cosh x)''\le1$, with value and first derivative zero at the origin. Apply Markov's inequality to each tail at $t=4\theta$.

For central deterministic roots $\sigma=(\sigma_1,\ldots,\sigma_r)$, write $E_\sigma$ for joint survival and $s_r=\Pr(\bigcap_i B_{\sigma_i}^{\,c})$ for the one-slot probability. Here and below $r$ is fixed. We have $s_r\ge1-rp>0$ for large $N$. The conditional law given $E_\sigma$ is the product of the single-slot laws conditioned on passing all $r$ roots. Indeed for arbitrary slot events $T_1,\ldots,T_M$, the joint probability of their intersection and $E_\sigma$ is the product of the probabilities of $T_j$ and the pass event in slot $j$. Division by $s_r^M$ gives the product of the conditional probabilities.

Uniformly for a central pair, let $m=N-h=N(1/2+O(\delta))$. The formula for $\rho(h)$ gives
$
 \frac{\rho(h)}{(m/N)^K}=\prod_{j=0}^{K-1}\frac{1-j/m}{1-j/N}
 =\exp(O(K^2/N)),\qquad
 \rho(h)=p\bigl(1+O(K\delta+K^2/N)\bigr).
 \tag{4}
$
The first error follows by summing the logarithms using $m\ge N/3$ eventually, and the second uses $(m/N)^K=p\exp(O(K\delta))$. For three binary roots a coordinate with variation contributes two pair disagreements. Their common agreement set thus has size $N-(h_{12}+h_{13}+h_{23})/2=N(1/4+O(\delta))$. Their joint failure probability is bounded by $p(1/4+3\delta/2)^K=O(p^3)$, since $K\delta\to0$. Any larger failure intersection is contained in a triple intersection. Inclusion–exclusion now yields, for every fixed $r$,
$
 s_r=1-rp+\binom r2 p^2+o(p^2)=q^r+o(p^2),\qquad
 \Pr(E_\sigma)=s_r^M=q^{rM}(1+o(1)).
 \tag{5}
$
All errors are uniform in the deterministic central tuple. In the last equality the accumulated logarithmic error is $M o(p^2)=o(1)$ by (1).

### Uniform conditional first moment and separation

Given a test assignment $\tau$, put $h_i=d(\tau,\sigma_i)$ and $R=\sum_i\rho(h_i)$. Let $t$ be the one-slot probability of failure at $\tau$ and passing at all roots. The union bound gives $t\ge p(1-R)$ by the exact pair formula. Since $0\le t\le s_r\le1$, the conditional failure probability $t/s_r$ is at least $t$. Independence over slots therefore gives
$
 \Pr(\tau\models F\mid E_\sigma)=(1-t/s_r)^M
 \le (q+pR)^M\le q^M e^{AR}.
 \tag{6}
$
This bound also applies when $p(1-R)<0$.

We sum (6) over all $\tau$. Let $h=\min_i h_i$, assign ties to the least-index nearest root, and put $b=N/K^3$, $\epsilon=1/32$. A shell of nearest-root distance $h$ contains at most $r\binom Nh$ targets. For any other root the triangle inequality gives $h_i\ge N(1/2-\delta)-h$. Let $D$ bound both $|A-Nc|$ and $|Mp-Nc|$ under the compact interval restrictions following (1). Eventually $Nc/2\le A,Mp\le2N$, and $q^M e^A\le 2\lambda e^D$.

**Near shells $0\le h\le b$.** Each other root has $\rho(h_i)\le p(1+2\delta+2/K^3)^K\le2p$ for large $N$, since $K\delta+K^{-2}\to0$. Their total exponential factor in (6) is at most $e^{8a(r-1)}$. Put $x=Kh/N$, so $x\le h/K$ and $Nx^2\le h/K$. The inequality $1-e^{-x}\ge x/(1+x)\ge x-x^2$ for $x\ge0$ follows from $e^x\ge1+x$. It gives
$
 A(1-\rho(h))\ge cKh-(D+2)h/K.
$
Using $\binom Nh\le N^h/h!$, the entire shell contributes at most
$
 2r\lambda e^{D+8a(r-1)}
 \frac{(a_N e^{(D+2)/K})^h}{h!}.
 \tag{7}
$
This is uniformly summable, and its tail over $h>H_0$ tends to zero uniformly as $H_0\to\infty$.

**Middle shells $b<h\le N/K$.** In both middle ranges up to $\epsilon N$, the other roots have $\rho(h_i)\le(1/2+2\epsilon)^K=(9/16)^K\le\sqrt p$, since $\delta\le\epsilon$ eventually. Their total exponent is at most $C_m\sqrt N$, with $C_m=2(r-1)\sqrt{2a}$. In the first range $x=Kh/N\le1$, so $1-\rho(h)\ge x/2$. Also $\ln\binom Nh\le h\ln(eN/h)\le h(1+3\ln K)\le cKh/8$ eventually, using $h!\ge(h/e)^h$. Since $A\ge Nc/2$, the sum over these shells is bounded by
$
 2r\lambda e^D(N+1)\exp\bigl(-cN/(8K^2)+C_m\sqrt N\bigr)=o(1).
 \tag{8}
$

**Middle shells $N/K<h\le\epsilon N$.** Now $1-\rho(h)\ge1-e^{-1}$. The entropy function $\mathcal H(u)=-u\ln u-(1-u)\ln(1-u)$ gives $\binom Nh\le e^{N\mathcal H(h/N)}$ by bounding the $h$-th mass of $\operatorname{Bin}(N,h/N)$ by one. The function increases up to $1/2$, and $\mathcal H(1/32)\le(1+5c)/32$ using $-(1-u)\ln(1-u)\le u$. The gap $\gamma=(1-e^{-1})c-\mathcal H(\epsilon)$ is at least $(11c-1)/32\ge9/64$, using $c\ge1/2$ and $1-e^{-1}\ge1/2$. The sum over this range is at most
$
 2r\lambda e^D(N+1)\exp(-\gamma N+D+C_m\sqrt N)=o(1).
 \tag{9}
$

**Far shells $h>\epsilon N$.** Set $\beta=-\log_2(31/32)\ge1/32>2/100$. Then every $\rho(h_i)\le p^\beta\le(2a/N)^\beta$. For a uniform $\tau$, the proportion having at least one noncentral distance is at most $2r e^{-2N\delta^2}$ by (3), regardless of dependence between the distances. The sum of (6) over those far targets is at most
$
 2r\lambda_N\exp\bigl(2r(2a)^\beta N^{1-\beta}-2N^{1-2/100}\bigr)
 =o(1).
 \tag{10}
$
If all distances are central, each $\rho(h_i)\le2p$ eventually, and the sum of (6) over these targets is at most $2\lambda e^{8ar}$.

Thus for each fixed $a,\lambda,r$ a constant $B_r<\infty$ bounds $\mathbb E[X_N\mid E_\sigma]$ for all sufficiently large $N$, uniformly over deterministic central $\sigma$ and all allowed $K,M$ in the compact intervals. For $r=1$, (7)–(10) also show that the planted expected number of solutions at noncentral distances $>H_0$ has limit superior tending to zero as $H_0\to\infty$. In both statements the estimates use real shell cuts on integer distances.

The same estimates give the sharper uniform limit $\mathbb E[X_N\mid E_\sigma]\to\lambda+r e^a$ along each admissible sequence. To see this, fix $h$. For large $N$ the radius-$h$ balls about the roots are disjoint, and each such ball has its center as the unique nearest root. For $\tau$ at distance $h$ from $\sigma_k$, let $T$ be their difference set. In one slot $\Pr(B_\tau\setminus B_{\sigma_k})=p(1-\rho(h))$. If a clause in this event also fails at $\sigma_i$ with $i\ne k$, its support contains a coordinate of $T$ and lies inside the $\tau,\sigma_i$ agreement set. For each candidate coordinate of $T$, selection has probability $K/N$, and the rest of the support is a uniform $(K-1)$-subset of the other $N-1$ coordinates. The agreement set has size at most $N(1/2+\delta)+h$, so the remaining containment probability is at most $(1/2+\delta+O_h(1/N))^{K-1}=O(p)$. The chance of the sign pattern failing at $\tau$ is $p$. Summing over the at most $h(r-1)$ choices and dividing by $s_r=1+O_r(p)$ gives
$
 \frac{t}{s_r}=p(1-\rho(h))+O_{r,h}(p^2K/N),\qquad
 1-\rho(h)=\frac{Kh}{N}+O_h(K^2/N^2).
$
The second estimate is the union bound with its pairwise correction for the support hitting $T$, using inclusion probability $K/N$ and pair inclusion probability $K(K-1)/(N(N-1))$. Thus $M(t/s_r)=cKh+o(1)$ and $M(t/s_r)^2=o(1)$ by (1). Conditional survival is $p^h(1+o(1))$, uniformly at fixed $h$, including $h=0$. The shell contributes $r\binom Nh p^h(1+o(1))\to r a^h/h!$. Summing fixed shells and applying (7) gives $r e^a$ from $h\le b$. If $\tau$ is central to every root, the one-slot conditional pass probability is $s_{r+1}/s_r=q+o(p^2)$ by (5). Conditional survival is $q^M(1+o(1))$ uniformly. These targets have proportion $1-o(1)$ by (3) and contribute $\lambda+o(1)$. The other contributions vanish by (8)–(10).

### Free directions and maximal components

A direction $x$ is free at a solution $\sigma_i$ if flipping it preserves satisfaction. Write $U_{\sigma_i}$ for the free set and $D_{\sigma_i}=|U_{\sigma_i}|$. A clause blocks direction $x$ at root $i$ exactly when its sole true literal there is on $x$. Its unconditioned probability is $b_0=pK/N$. Given the blocker, the support outside $x$ is uniform of size $K-1$ off $x$. For another central root to fail, all those coordinates must agree between the two roots. For the clause also to block a coordinate $y$ at that root, the remaining coordinates must lie in the agreement set augmented by at most $y$. This includes $x=y$. Each containment probability is at most $(1/2+\delta+O(1/N))^{K-1}=O(p)$. Equivalently for $x\ne y$, condition also on $y$ being selected and bound the $K-2$ remaining coordinates by the same agreement fraction to that power. Distinct blockers at one root are disjoint.

For $m_0$ fixed distinct designated pairs $(i,x)$, the unconditioned union of their blockers has probability $m_0 b_0+O_{r,m_0}(p b_0)$ by the first two union bounds. Removing clauses failing any root costs $O_{r,m_0}(p b_0)$, and dividing by $s_r=1+O_r(p)$ has the same order of error. All the designated pairs are free exactly when no slot has a blocker in the union. With $u=m_0 b_0+O_{r,m_0}(p b_0)$, (1) gives
$
 Mu=m_0 Kc+O_{r,m_0}(K/N),\qquad
 Mu^2=O_{r,m_0}(K^2/N^2),\qquad
 (1-u)^M=p^{m_0}(1+o(1)).
 \tag{11}
$
For a nonnegative integer $j$, write $(n)_j=n(n-1)\cdots(n-j+1)$, with $(n)_0=1$. Summing (11) over ordered distinct coordinates within each root gives
$
 \mathbb E\!\left[\prod_{i=1}^r(D_{\sigma_i})_{m_i}\,\middle|\,E_\sigma\right]
 \longrightarrow a^{\sum_i m_i}
 \tag{12}
$
for fixed nonnegative $m_i$. Choices at different roots can use the same coordinate. The number of choices is $\prod_i (N)_{m_i}$.

We use the following factorial-moment argument twice. Suppose all fixed mixed factorial moments of a finite vector of nonnegative integer counts converge to $\prod_i v_i^{m_i}$ for fixed $v_i\ge0$. First moments give tightness. Ordinary powers of the sum of the coordinates are finite linear combinations of mixed factorials. A bound at degree $m+1$ makes mixed polynomials of degree at most $m$ uniformly integrable, by restricting to sums at most $L_0$ and bounding the tail by the higher power divided by $L_0$. Any subsequential law has the claimed factorial moments. For this law, expand $\prod_i(1+t_i)^{n_i}$ for $t_i\ge0$ and sum nonnegative terms to obtain $\exp(\sum_i v_i t_i)$. In particular, the resulting probability generating function has an exponential moment and is analytic for $|z_i|<2$, by taking all $t_i=1$. Its equality with the product Poisson generating function on $1< z_i<2$ extends throughout that polydisk by applying the one-variable identity theorem in each variable. Its coefficients give the unique law, independent Poisson coordinates. This proves convergence and convergence of each lattice point probability. For (12), the same reasoning applies along every sequence of deterministic central tuples. Choosing a tuple maximizing the error at a fixed point of the lattice would contradict this convergence if uniformity failed. The conditional marks thus have uniformly convergent point probabilities with independent $\operatorname{Pois}(a)$ limits.

For completeness we prove the local compatibility estimate of Liu–Zhao, Lemma 4.2, equation (28). Work under the planted law $\Pr_\star=\Pr(\cdot\mid \sigma\models F)$ at one deterministic root $\sigma$. Each support is still uniform since its one-slot pass probability is $q$. Given the support, the set of true literals is uniform among the $2^K-1$ nonempty subsets. Fix a flip set $S$ of size $h$, and let $T$ here denote the number of its coordinates in a slot's support. A clause forbids the full flip precisely when its true literals are exactly the support's intersection with $S$, which must be nonempty. It forbids at least one of the single flips precisely when its only true literal is at a coordinate in $S$. Let $u_1,u_2,w$ be their respective one-slot probabilities and the probability both happen. Then
$
 u_1=(p/q)\Pr(T\ge1),\qquad u_2=(p/q)\mathbb E T,\qquad
 w=(p/q)\Pr(T=1).
$
The symmetric difference of formula-level survival of the full flip and freedom of every coordinate in $S$ requires no common blocker in any slot and at least one slot of disagreement between the two blocking events. Its probability is at most $M(u_1+u_2-2w)(1-w)^{M-1}$. Now
$
 u_1+u_2-2w=(p/q)\mathbb E[(1+T)\mathbf 1_{\{T\ge2\}}]
 \le (3p/q)\binom h2\frac{K(K-1)}{N(N-1)}.
$
Also $\mathbb E T=Kh/N$ and $T\mathbf 1_{\{T\ge2\}}\le2\binom T2$, so $\Pr(T=1)=Kh/N+O_h(K^2/N^2)$. Consequently $Mw=cKh+O_h(K^2/N)$. Since $1-w\le e^{-w}$, the mismatch bound is $O_h((K^2/N)p^h)$, by (1). Summing over the $\binom Nh$ sets proves the $O_h(K^2/N)$ total mismatch bound. The single planted Poisson law follows from (12), in agreement with Liu–Zhao's Theorem 2.3. [Theorem 2.3](https://arxiv.org/html/2611.36117v1#S2.Thmtheorem3) · [Lemma 4.2](https://arxiv.org/html/2611.36117v1#S4.Thmtheorem2)

Fix $H_0\ge1$. Say a satisfying root passes the local test if $D_\sigma\le H_0$ and there is no mismatch for any flip set of size at most $H_0+1$. Then every flip in $U_\sigma$ and every combination of them gives a solution. The resulting cube is connected. Any edge leaving it would have its distant endpoint indexed by a flip set of size at most $H_0+1$ containing a coordinate outside $U_\sigma$. The test forbids that endpoint from satisfying. Thus the cube is the whole component, and the test also places every solution within distance $H_0$ in it. Sign symmetry converts the expected number of satisfying roots failing the test into $\lambda_N$ times the planted failure probability. The latter is bounded by
$
 \Pr_\star(D_\sigma>H_0)+\sum_{h=1}^{H_0+1}O_h(K^2/N).
$
First take $N\to\infty$ and then $H_0\to\infty$. With probability tending to one, all components are cubes. With the same two limits, all intercomponent distances are central. Indeed a pair of solutions at distance at most $H_0$ lies in one component if its first root passes the local test. For noncentral distances $>H_0$, the unconditional expected number of ordered satisfying pairs is $\lambda_N$ times the planted expectation bounded by the $r=1$ shell estimates, by summing over first roots. Finally, a cube containing a pair at a central distance must have at least $2^{N(1/2-\delta)}$ solutions. The probability that such a cube exists is at most $\lambda_N2^{-N(1/2-\delta)}$. Define $G_N$ as the event that all components are cubes, distances between their vertices in distinct components are central, and distances within any component are noncentral. These bounds give $\Pr(G_N)\to1$. On $G_N$ central tuples of solutions are exactly ordered root selections from distinct components.

### All-order bounds for the actual solution count

We show $\sup_N\mathbb E X_N^r<\infty$ along each admissible sequence for every fixed integer $r\ge1$. The case $r=1$ is exact. Fix $r\ge2$, let $B=2^{r-1}-1$, and choose $\epsilon_r>0$ so small that $v=(r-1)\epsilon_r<1/2$ and
$
 \mathcal H(v)+v\ln B < (1-e^{-1})c .
 \tag{13}
$
This is possible because the left side tends to zero with $v$. Expand $X_N^r$ over all ordered $r$-tuples of assignments, allowing repetitions. Partition their indices into connected groups of the graph with edges between assignments at distance at most $\epsilon_r N$. Let $g$ be the group count. In each group $\ell$, fix the least index as anchor and let $U_\ell$ be the union of all coordinates on which its members differ from that anchor. A spanning tree in the group shows that $U_\ell$ lies in the union of the difference sets of its tree edges, so $u_\ell=|U_\ell|\le vN$. For fixed partition, anchors, and $u_\ell$, there are at most $\binom N{u_\ell}B^{u_\ell}$ within-group descriptions. At each varying coordinate the description specifies a nonempty subset of the nonanchor indices that flip.

For a fixed clause support, each distinct restriction of the assignments in a group forbids one sign pattern. There is at least one restriction and at least two if the support meets $U_\ell$. Thus the one-slot probability that some member of group $\ell$ fails is at least $p[1+(1-\rho(u_\ell))]$. Intersections of the group failure events for two distinct groups are bounded by the sum of the pair failure probabilities $p\rho(h_{ij})$ with one root in each group. By the first two Bonferroni terms and $1-x\le e^{-x}$, the joint survival of the entire tuple is bounded by
$
 \exp\left[-Mp g-Mp\sum_\ell(1-\rho(u_\ell))
               +Mp\sum_{\{i,j\}\ {\rm across\ groups}}\rho(h_{ij})\right].
 \tag{14}
$
The inequality holds even if the algebraic Bonferroni lower bound is negative. Every cross-group distance is $>\epsilon_r N$. Put $c_r=-\log_2(1-\epsilon_r)>0$, so the last exponent in (14) is bounded by $O_r(N^{1-c_r})$ by (1)–(2).

Define $f_N(u)=\binom Nu B^u\exp[-Mp(1-\rho(u))]$ for $0\le u\le vN$. The local description sums in (14) are bounded by sums of products of these weights. For $u\le b$, apply $1-\rho(u)\ge x-x^2$ with $x=Ku/N$ and $Nx^2\le u/K$. As in (7), $f_N(u)\le (B a_N e^{(D+2)/K})^u/u!$. For $b<u\le N/K$, use $1-\rho(u)\ge x/2$, $Mp\ge Nc/2$, and $1+3\ln K+\ln B\le cK/8$ eventually. This gives $f_N(u)\le e^{-cKu/8}$. For $N/K<u\le vN$, we have $1-\rho(u)\ge1-e^{-1}$ and $\ln\binom Nu+u\ln B\le N(\mathcal H(v)+v\ln B)$. With $\gamma_r=(1-e^{-1})c-\mathcal H(v)-v\ln B>0$, this gives $f_N(u)\le e^{-\gamma_r N+D}$. It follows that
$
 \sum_{0\le u\le vN} f_N(u)=O_r(1),\qquad
 \sum_{b<u\le vN} f_N(u)=O_r\bigl((N+1)e^{-\kappa_r N/K^2}\bigr)
 \tag{15}
$
for some $\kappa_r>0$, with the fixed $a,\lambda$ allowed in the constants.

For the given partition there are $2^{Ng}$ unrestricted choices of anchors, and $2^{Ng}e^{-Mp g}$ is bounded by (1). If any $u_\ell>b$, the second bound of (15) absorbs the factor $\exp(O_r(N^{1-c_r}))$ from (14), since $K^2N^{-c_r}\to0$. This part of the sum tends to zero. Choose $0<\alpha<\min(c_r/2,1/100)$. If some anchor pair is outside the band $|h/N-1/2|\le N^{-\alpha}$, its proportion among unrestricted anchor choices is at most $2\binom g2 e^{-2N^{1-2\alpha}}$ by (3). That factor absorbs the same bound on cross-group interactions, since $2\alpha<c_r$. The product of local weight sums is bounded by (15). In the remaining case each $u_\ell\le b$, so any distance between two assignments from distinct groups differs from their anchor distance by at most $2b$. Hence
$
 \rho(h_{ij})\le(1/2+N^{-\alpha}+2b/N)^K=O(p)
$
since $K(N^{-\alpha}+2b/N)\to0$. The cross-group exponent is bounded by (1), and so is the total contribution by (15). Summing over the finitely many partitions completes the bound. The counting above extends descriptive upper bounds over all anchor choices, while (14) and the cross-group distance constraint are only applied to tuples realizing the given partition.

In particular, for every fixed $r$,
$
 \mathbb E[X_N^r\mathbf 1_{G_N^c}]
 \le L_0^r\Pr(G_N^c)+\mathbb E X_N^{r+1}/L_0\quad(L_0>0).
 \tag{16}
$
Taking $N\to\infty$ and then $L_0\to\infty$ makes this vanish. The higher-moment bound also gives uniform integrability of $X_N^r$.

### Actual factorial moments of component counts

Write $V_{N,r}$ for the number of ordered central $r$-tuples of satisfying roots and $V_{N,r}(\mathbf d)$ for the number having respective marks $D_{\sigma_i}=d_i$, with $\mathbf d=(d_1,\ldots,d_r)$ fixed. By (3) and the union bound over pairs of independent uniform roots, the number of deterministic central tuples is $2^{Nr}(1-o(1))$. Equations (5) and (12), including the uniform mark convergence, therefore give
$
 \mathbb E V_{N,r}\to\lambda^r,\qquad
 \mathbb E V_{N,r}(\mathbf d)\to
 \lambda^r\prod_{i=1}^r \frac{e^{-a}a^{d_i}}{d_i!}.
 \tag{17}
$

For each $j\ge0$, set $m_j=|\{i:d_i=j\}|$. On $G_N$, a central tuple chooses one vertex from each of $r$ distinct components. A component of dimension $d_i$ gives $2^{d_i}$ choices for its root, each of degree $d_i$. Thus on $G_N$,
$
 \prod_j(C_{N,j})_{m_j}
 =2^{-\sum_i d_i}V_{N,r}(\mathbf d).
 \tag{18}
$
This weighting removes the multiplicity of roots in each component exactly. For the counts truncated to zero off $G_N$, one can already remove the restriction in the expected weighted tuple count by the uniform conditional first-moment estimate. In detail, for each fixed $L_0>0$, sum conditional Markov's inequality over deterministic tuples to get
$
 \mathbb E[V_{N,r}\mathbf 1_{\{X_N>L_0\}}]\le
 (B_r/L_0)\mathbb E V_{N,r}.
$
On $\{X_N\le L_0\}$ the contribution from $G_N^c$ is at most $L_0^r\Pr(G_N^c)$. To pass to moments of the actual counts, both sides of (18) are bounded by $X_N^r$ on every formula. For the left side use $C_{N,j}\le X_N$. Applying (16) gives the actual mixed factorial moment limit
$
 \mathbb E\prod_j(C_{N,j})_{m_j}\longrightarrow \prod_j \nu_j^{m_j}.
 \tag{19}
$
The finite-vector factorial-moment argument following (12) gives independent Poisson limits for every fixed collection of dimensions.

### Cutoff removal and the unconditioned law

A component of any dimension $d>J$ contains at least $2^{J+1}$ solutions. Hence, for the actual counts,
$
 \Pr(\exists\,d>J:C_{N,d}>0)\le \lambda_N2^{-J-1},\qquad
 \Pr(\exists\,d>J:Z_d>0)\le\sum_{d>J}\nu_d.
 \tag{20}
$
The second tail tends to zero because $\sum_d\nu_d=\mu=\lambda e^{-a/2}$, and the limit vector has finite support almost surely. Finite-dimensional convergence on a countable discrete space implies total variation convergence by summing mass differences on a finite set carrying arbitrarily high limiting mass and bounding the two tails. Apply this to the coordinates up to $J$. The total variation distance between the laws of the full vectors is bounded by that for the cutoff vectors plus the two probabilities in (20), by coupling each vector to its own cutoff. Taking $N\to\infty$ and then $J\to\infty$ yields the claimed full-vector convergence. On $G_N$, $X_N=\sum_d2^d C_{N,d}$. Appending this sum as a coordinate is a deterministic map, which cannot increase total variation. The discrepancy between the appended sum and $X_N$ has probability at most $\Pr(G_N^c)$. This proves the joint assertion. Uniform integrability from (16) and the all-order bound give ordinary and factorial moment convergence of $X_N$.

The mark weights satisfy $\nu_d/\mu=e^{-a/2}(a/2)^d/d!$. If a $\operatorname{Pois}(\mu)$ number of points is marked independently with these probabilities, the generating function for any finite list of type counts is $\exp(\sum_d\nu_d(z_d-1))$ with $z_d=1$ outside that list. The counts are thus independent Poisson with means $\nu_d$, giving the stated representation of $Y$.

The change of law under planting can also be seen directly. The clause law is invariant under a simultaneous bit flip on assignments and sign swap on those variables in the formula. For a bounded sign-invariant function $f(F)$,
$
 \mathbb E_\star f(F)=\frac{\mathbb E[X_N f(F)]}{\lambda_N}.
 \tag{21}
$
Indeed $\mathbb E[f(F)\mathbf 1_{\{\sigma\models F\}}]$ is the same for all $\sigma$, so summing over roots and dividing by $2^Nq^M$ yields (21). For a root-dependent function, the same summation applies if the function is invariant under the simultaneous action on the formula and the distinguished root. In particular, on $G_N$ each cube of dimension $d$ supplies $2^d$ roots of mark $d$. With $C_N=(C_{N,j})_{j\ge0}$, $e_d$ the $d$-th unit vector, and $f$ bounded on the component-vector space, this gives
$
 \mathbb E_\star[\mathbf 1_{G_N}\mathbf 1_{\{D_\sigma=d\}}f(C_N-e_d)]
 =\frac{2^d}{\lambda_N}\mathbb E[\mathbf 1_{G_N}C_{N,d}f(C_N-e_d)].
 \tag{22}
$
Each shifted integrand is defined as zero when its indicator or count does not permit the shift. The event $G_N^c$ has planted probability tending to zero by (16) and (21). We can pass to the limit on the right by total variation and the uniform second-moment bound, truncating the weight $C_{N,d}$ first. Directly from the Poisson mass formula and independence,
$
 \mathbb E[Z_d f(Z-e_d)]=\nu_d\,\mathbb E[f(Z)].
$
Thus the planted cube has mark law $\Pr(D=d)=2^d\nu_d/\lambda=e^{-a}a^d/d!$ in the limit and the remaining component vector has the original law independent of the mark. This joint conclusion follows from (22) for each $d$ and the summable limiting mark masses. The planted count has limit $Y+2^D$ with $D\sim\operatorname{Pois}(a)$ independent of $Y$. Degrees observed from a planted solution are weighted by component size. Dividing by $2^d$ and multiplying by $\lambda$ recovers $\nu_d$. At the count level the exact inverse is
$
 \Pr(X_N=k)=\frac{\lambda_N}{k}\Pr_\star(X_N=k)\quad(k\ge1),
 \qquad
 \Pr(X_N=0)=1-\lambda_N\mathbb E_\star[1/X_N].
 \tag{23}
$
The reciprocal is bounded under planting. Alternatively (21), total variation, and the second-moment bound give convergence of the size-biased mass functions in total variation, by truncating $X_N$ before weighting. Thus the inverse at zero is valid in the limit as well.

### Consequences for satisfiability and moments

For $0\le z\le1$, the count has probability generating function
$
 \mathbb E z^Y=\exp\left(\sum_{d\ge0}\nu_d(z^{2^d}-1)\right),
$
with the usual convention $0^0=1$. In particular
$
 \Pr(X_N=0)\to e^{-\mu},\qquad
 \Pr(X_N=1)\to\lambda e^{-a}e^{-\mu}.
$
Both limits are positive for every finite positive $a,\lambda$, including $\lambda\ge1$. Also
$
 \mathbb E Y=\lambda,\qquad \operatorname{Var}(Y)=\lambda e^a,\qquad
 \mathbb E[(Y)_2]=\lambda^2+\lambda(e^a-1).
$
For every integer $m\ge1$ the order-$m$ ordinary cumulant is
$\sum_d 2^{dm}\nu_d=\lambda\exp(a(2^{m-1}-1))$. For this identity, use derivatives at zero from $t\ge0$ of $\log\mathbb E e^{-tY}=\sum_d\nu_d(e^{-t2^d}-1)$, with the sign factor $(-1)^m$. The series of $m$-th derivatives is dominated by the displayed summable series. The variance and second factorial moment agree with Liu–Zhao's boundary formulas. [Liu–Zhao v1, Theorem 2.3](https://arxiv.org/html/2611.36117v1#S2.Thmtheorem3)

## Falsifier

An admissible sequence with a different limiting mass at zero, a different fixed-dimensional component law, or a positive limit superior for the probability of a noncube component would refute the corresponding claim. For instance, $N=2^K$, $K\to\infty$, and the floor choice of $M$ in the theorem with $\lambda=1$ give $a=1$. The predicted limiting masses are $\exp(-e^{-1/2})$ at zero and $e^{-1}\exp(-e^{-1/2})$ at one.

## Evidence

The argument derives the full law in the exact fixed-slot model. The first two moments agree with Theorem 2.3. The bound (16) controls the exceptional event for factorial moments of the actual counts, and (20) controls the passage from finitely many dimensions to the full vector. The source note records the closest published comparisons.
[Theorem 2.3](https://arxiv.org/html/2611.36117v1#S2.Thmtheorem3) · [Source note](../Library/Asymptotics/liuzhao2026solution.md)

## Triage

Theorem. The analytical proof covers every admissible sequence, the full component-count vector, and the limiting solution count.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded search is unverified. The full probabilistic convergence theorem is established here by a written mathematical proof. The Lean checks cover selected finite and scalar identities.
[Source note](../Library/Asymptotics/liuzhao2026solution.md#literature-comparison)
