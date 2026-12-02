---
bibkey: merhav2026individualwork
authors: Neri Merhav
year: 2026
title: "Universal Work Extraction from Individual Sequences by Finite–State Information Engines"
doi: null
url: https://arxiv.org/abs/2611.33984v1
claim: "Definition 1 takes a prefixwise engine supremum and then a length liminf. Section 9 asks whether a single fixed finite-state information engine attains the resulting work capacity on every tape."
strata_touched:
  - D5/S3/StatisticalMechanics/FiniteStateWorkPathBound
  - D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation
license: citation-only
triage: anchor
---

## Verified locator

Neri Merhav, arXiv:2611.33984v1, submitted 25 November 2026. Section 3 describes the autonomous thermal stages and Definition 1 gives the two suprema and the liminf in (3.3). Appendix D gives the segment-first path ordering, the lift to global states, and the work-weighted reversal in (D.1)–(D.3). The last question in Section 9, printed p. 23, reads, “Can some single engine in a fixed class $\mathcal E(m,s)$ attain $C(x)$ for every $x$? We expect not.” [Version record](https://arxiv.org/abs/2611.33984v1) · [Pinned PDF](https://arxiv.org/pdf/2611.33984v1) · [Definition 1](https://arxiv.org/html/2611.33984v1#S3.E3) · [Appendix D](https://arxiv.org/html/2611.33984v1#A4.E1) · [Section 9 question](https://arxiv.org/html/2611.33984v1#S9.SS0.SSS0.Px5.p1.1)

## Exact reading

Let $A$ be a finite alphabet with $q=|A|\ge 2$. Fix positive integer resources $m,s$. A stage uses a nonempty finite memory $S_r$ and acts on $A^m\times S_r$ with fixed finite real energies and a finite continuous-time Markov generator. Write $e_r=E_r/(kT)$ at any fixed $kT>0$. The generator has nonnegative off-diagonal entries, zero row sums and detailed balance with weights $\exp(-e_r)$. At a fixed finite nonnegative time $\tau_r$ the kernel is $\exp(\tau_r G_r)$. There are finitely many stages and $\prod_r|S_r|\le s$. Each segment is loaded into the first stage with zero switching work. Stages pass the segment along in order, with each stage changing only its own memory. The work increment in units of $kT$ is $e_r(z')-e_r(z)$. The initial joint memory law is part of the fixed engine. Allowing correlated initial memories, reducible generators and zero interaction time enlarges the class used for the upper bound. The lower-bound construction uses one memoryless stage, strictly positive rates between distinct states and positive finite time. On its finite connected graph, the positive detailed-balance rates can also be written in the Arrhenius form (3.2) by choosing a common attempt rate large enough and deriving the symmetric barriers from the rates. [Section 3](https://arxiv.org/html/2611.33984v1#S3)

For a deterministic tape $x\colon\mathbb N\to A$, let $w_J(E,x)=\mathbb E_E[W_{mJ}]/(mJkT)$ for $J\ge1$. Definition 1 restricts $N$ to multiples of $m$, so write $N=mJ$. In the formal model the class capacity is $\liminf_{J\to\infty}\sup_{E\in\mathcal E(m,s)}w_J(E,x)$, and $C(x)$ is the supremum of those class capacities over positive $m,s$. The prefixwise supremum permits a different engine for each tape and prefix length. The Section 9 existential chooses one positive resource pair and one engine, including its initialization, before quantifying over tapes. The rate on that side is the liminf for that engine alone. The Lean proposition also existentially quantifies the finite alphabet with $q\ge2$, so its negation covers every such alphabet. [Definition 1](https://arxiv.org/html/2611.33984v1#S3.E3) · [Section 9 question](https://arxiv.org/html/2611.33984v1#S9.SS0.SSS0.Px5.p1.1)

The direct finite-alphabet quantifier is equivalent to using $\operatorname{Fin}(q)$ as in the preregistration. A bijection from $A$ to $\operatorname{Fin}(|A|)$ relabels letters and therefore blocks and tapes. It conjugates each stage kernel by the corresponding state relabeling and transports the energies along that relabeling. The memory types, initialization and resource bounds are preserved. The generator exponential commutes with this relabeling by its power series, and the finite path sums agree term by term. Work rates, the two capacity suprema and both limits are therefore invariant. In the other direction, $\operatorname{Fin}(q)$ is itself a finite alphabet of cardinality $q$. [Preregistration #35322](https://github.com/the-omega-institute/trureturing/issues/35322)

## Constant tapes

A reversible half-time kernel $Q$ gives $P_r(z,z)=\pi_r(z)\sum_y Q(z,y)^2/\pi_r(y)\ge\pi_r(z)$ at full finite time. Here $\pi_r$ is the normalized Gibbs law. Work weighting transposes each lifted stage kernel. In the product of the transposes, the all-stay path gives a positive diagonal floor $\delta=\prod_r\min_z\pi_r(z)$. Restricting the input to a given block discards the diagonal weights of every other block. The resulting memory-transfer column sums are bounded by $\lambda=q^m-(q^m-1)\delta<q^m$. The moment bound and Jensen's inequality give $\mathbb E[W_{mJ}]/(kT)\le\ln|\prod_r S_r|+J\ln\lambda$. Thus the fixed-engine limsup is at most $(\ln\lambda)/m<\ln q$ on every deterministic tape. Bounding $\lambda$ by $q^m$ gives the class-wide prefix bound $\ln q+(\ln s)/(mJ)$. [Appendix D](https://arxiv.org/html/2611.33984v1#A4.E3)

For the constant tape $n\mapsto a$, use a one-stage reset generator $P-I$, where every row of $P$ is the Gibbs law. Its kernel at time $t$ is $e^{-t}I+(1-e^{-t})P$. Give the constant block energy zero and every other block dimensionless energy $mc$ with $0<c<\ln q$. The Gibbs mass of the constant block is $p=[1+(q^m-1)e^{-mc}]^{-1}$. For each $J>0$ the normalized mean work is $(1-e^{-t})(1-p)c$. For any target $z<\ln q$, choose $c$ between $\max(0,z)$ and $\ln q$, then finite $t>0$ with $(1-e^{-t})^2c>z$, then finite $m$ with $p\le e^{-t}$. This gives one engine at its own resource pair $(m,1)$ whose rate exceeds $z$ at every positive prefix length of the constant tape. Taking the capacity suprema therefore gives $C(a^\infty)=\ln q$, and every fixed engine falls short on that tape.

The upper bound applies to the paper's connected-stage class by inclusion. The lower bound uses a competitor in that class, so both capacity calculations agree on the constant tape without a correspondence between all optimizers. Theorem 4 supplies a growing family $\mathcal U_m\in\mathcal E(m,1)$ and takes its outer limit along $m=j!$ after the length liminf. That order of limits is compatible with the strict gap for each fixed engine. The Section 9 questions about memory and about shortfalls on most inputs are separate from the universal-attainment existential. [Theorem 4](https://arxiv.org/html/2611.33984v1#ThmTheorem4) · [Section 9](https://arxiv.org/html/2611.33984v1#S9)
