---
slug: qi-guo-2021-exponential-matrix-parameters
bibkey: qiguo2021exponentialmatrix
doi: 10.1016/j.jmaa.2020.124478
url: https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/
triage: theorem
motivation_gids:
  - D5/S3/Analytic/QiGuoMatrixParameters/Result.result
---

# The Qi–Guo exponential matrix parameter range

## Problem

Feng Qi and Bai-Ni Guo ask “what are the largest ranges of α and ρ” for the following inequality. For a positive real matrix $(\lambda_{ij})$ of any positive dimensions $m,n$, let $r_i=\sum_j\lambda_{ij}$ and $c_j=\sum_i\lambda_{ij}$. With $f_\alpha(x,u)=u^\alpha/(\exp(x/u)-1)$, determine all real pairs $(\alpha,\rho)$ such that

$$
\sum_i f_\alpha(x,r_i)+\sum_j f_\alpha(x,c_j)
\;\ge\; \rho\sum_i\sum_j f_\alpha(x,\lambda_{ij})
$$

for every such matrix and every $x>0$. The same matrix inequality appears in arXiv:2001.02175v1, §1, Eq. (1.13), and in the journal article, DOI 10.1016/j.jmaa.2020.124478, §1, Eq. (1.12). The source writes $\nu_i$ and $\tau_j$ for $r_i$ and $c_j$, respectively. [Journal §1 question](https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/#pr0180) · [Journal Eq. (1.12)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/#fm0150) · [arXiv v1, p. 4](https://arxiv.org/pdf/2001.02175v1#page=4) · [#43976](https://github.com/the-omega-institute/trureturing/issues/43976)

## Motivation

The row-and-column estimate compares exponential functions evaluated at aggregated masses with the same functions evaluated entrywise. Theorem 4.1 with its exponent parameter set to $\alpha+1$ gives the case $\alpha\ge0$, $\rho=2$. Remark 4.1 records the range $\alpha\ge0$, $\rho\le2$. [Theorem 4.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/#en0080) · [Remark 4.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/#en0100)

## Gap

The known sufficient range leaves the possible positive factors for $\alpha<0$ to determine. The bounded preregistration search found no result excluding every $\alpha<0$ and $\rho>0$ for this inequality. The examined related works concern different gamma-ratio and polygamma conclusions. [#43976](https://github.com/the-omega-institute/trureturing/issues/43976) · [Gamma ratios](https://arxiv.org/abs/2004.14075) · [Polygamma bounds](https://arxiv.org/abs/2609.10628)

## Route

For $\rho\le0$, all summands are positive and the weighted entry sum is nonpositive. For $\alpha\ge0$ and fixed $x>0$, write

$$
\frac{f_\alpha(x,u)}{u}
=\frac{u^\alpha}{x\,\big((\exp(x/u)-1)/(x/u)\big)}.
$$

The denominator decreases as $u$ increases because the secant slope $(\exp t-1)/t$ increases for $t>0$. The numerator is nondecreasing in $u$. For an entry $u$ in a row or column with total $U$, the inequality $f_\alpha(x,u)\le (u/U)f_\alpha(x,U)$ follows. The weights sum to one in each row and column. Summing both estimates gives the factor 2.

For $\alpha<0$ and $\rho>0$, take $x=1$ and the all-ones $n\times n$ matrix. The ratio of the sum over row and column totals to the entry sum is bounded by $2(\exp(1)-1)n^\alpha$ using $\exp(1/n)-1\ge1/n$. The bound tends to zero as $n\to\infty$. For $\alpha>0$, the $1\times1$ all-ones matrix at $x=1$ has ratio 2. For $\alpha=0$ and $\rho>2$, the $2\times2$ all-ones matrix at $x=2\log(\rho/2)>0$ has ratio $1+\rho/2<\rho$. This last case also answers the earlier sharpness question for the constant 2 even if singleton matrices are excluded. [Earlier sharpness question, arXiv v1 §6.3](https://arxiv.org/pdf/1911.05883v1#page=8)

## Falsifier

A positive rectangular matrix and an $x>0$ violating the inequality for any pair in the proposed region would falsify sufficiency. A pair outside the region for which the inequality holds uniformly would falsify necessity. The all-ones witnesses above supply a strict failure at every excluded pair.

## Evidence

The Lean theorem quantifies over all real $\alpha,\rho$ and expresses the uniform inequality using matrices of type `Matrix (Fin m) (Fin n) ℝ`. The two dimension hypotheses are $0<m$ and $0<n$. The summand uses a real exponent. The entry and row and column sums range over the entire matrix and use separate $x>0$ and entrywise positivity hypotheses. [Lean endpoint](../D5/S3/Analytic/QiGuoMatrixParameters/Result.lean)

## Triage

The exact region, uniform over all positive matrix dimensions, is $\rho\le0$ or $(\alpha\ge0\ \land\ \rho\le2)$. The largest uniform coefficient is $0$ for $\alpha<0$ and $2$ for $\alpha\ge0$. With the additional restriction $\rho>0$, the region is $\alpha\ge0$ and $0<\rho\le2$.

## ASSUMED-UNVERIFIED

Worldwide literature coverage and priority for the full classification remain unverified. The bounded screen establishes the comparison with the sources examined for #43976. Equivalent settlements in unexamined sources remain unverified. [#43976](https://github.com/the-omega-institute/trureturing/issues/43976)
