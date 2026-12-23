---
slug: wang-hou-2024-problem-5-4
bibkey: wanghou2024crossintersecting
doi: 10.48550/arXiv.2411.02960
url: https://arxiv.org/abs/2411.02960v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SetFamily/SimultaneousCompression
---

# Wang–Hou Problem 5.4: product bound and two-label extremum

## Problem

The proposed universal star-square bound is false. At $(n,k,t)=(7,5,3)$, two copies of the previously published $G(1)$ have product $31^2=961>784=28^2$. On two labels the exact maximum is $(k-t+1)^2$ for every $1\le t\le k$. The product maximum for all $n,k,t$ remains open. The cited uniform-set product theorems give a sharp answer for the multiset range $n\ge t(k-t)+2$ when $k>t$, by the transfer below.

### Source and finite-family claim

Hongkui Wang and Xinmin Hou, *The maximal sum of sizes of cross intersecting families for multisets*, arXiv:2411.02960v1, submitted 5 November 2024. The abstract page lists v1 alone and supplies the arXiv DOI. The DataCite record has no linked publication. No separate journal version was verified in the bibliographic searches, so the wording and numbering here refer to the verified v1 PDF. Its SHA-256 is `1796868559c7b405220f4be7b5b10743e3b27bcc782f0a388139611553dde307`. Section 1, p. 3 defines multiset cardinality, intersection and cross-intersection. Section 5, p. 10, Problem 5.4 first asks for the maximum of $|\mathcal F||\mathcal G|$ and then asks whether it is bounded above by $\binom{n+k-t-1}{k-t}^{\,2}$. The problem prints no lower bound on $n$ of the kind used in Theorems 1.6 or 1.7. Problem 5.3 concerns bounded multisets and a sum. [arXiv abstract](https://arxiv.org/abs/2411.02960v1) · [v1 PDF, p. 3](https://arxiv.org/pdf/2411.02960v1#page=3) · [v1 PDF, p. 10](https://arxiv.org/pdf/2411.02960v1#page=10) · [DataCite record](https://api.datacite.org/dois/10.48550/arXiv.2411.02960)

For positive $n,k$ and $1\le t\le k$, a member is a multiplicity vector $a\in\mathbf Z_{\ge0}^n$ with $\sum_i a_i=k$. Each family is a subset of this finite universe, so each multiset counts once in the family cardinality. The whole-family condition is
$$
 \forall a\in\mathcal F\ \forall b\in\mathcal G,\qquad |a\cap b|=\sum_{i=1}^n\min(a_i,b_i)\ge t.
$$
The two families may coincide. An empty family gives product zero. Two copies of a star give positive product, so the maximum is the same if both families are required to be nonempty. A star consists of all multisets containing a fixed $t$-multiset. Subtracting that multiset leaves an arbitrary $(k-t)$-multiset on $n$ labels, giving $\binom{n+k-t-1}{k-t}$ members even when the center repeats labels.

## Motivation

The classic Frankl-type support family gives the obstruction. The two-label case reduces to a finite integer interval problem.

## Gap

The general maximum over arbitrary cross pairs remains open here.

## Route

### The witness and its exact comparison with the star

Fix a five-element set $C\subseteq[7]$ and let $\mathcal W$ be all $5$-multisets with at least four distinct labels from $C$. For any two members, their supports within $C$ have at least $4+4-5=3$ labels in common, each contributing at least one copy to their multiset intersection. The bound of three is attained, for example by $\{1,2,3,4,6\}$ and $\{1,2,3,5,7\}$ with $C=[5]$. The family consists of the one full core and the multisets obtained by choosing the one missing core label and adding one copy of any other label to the remaining four. The missing label and the extra copy are recoverable from each non-full-core member, so $|\mathcal W|=1+5\cdot6=31$. Setting $\mathcal F=\mathcal G=\mathcal W$ gives product $961$. The proposed bound is $\binom82^2=784$.

The construction is the published $G(1)$ of Meagher and Purdy. Their 2011 paper already compares this core family to the star in §4 and explicitly gives $(n,k,t)=(7,5,2)$, with sizes $91>84$. That example also refutes the later product bound by using the same family twice. Füredi, Gerbner and Vizer state the below-threshold obstruction after Conjecture 1.6. Meagher and Purdy name $G(r)$ after Theorem 1.4 and restate it in §4 of their 2016 paper. Wang–Hou cite these multiset papers as [12], [16] and [17]. Pairing the old family with itself gives no new construction credit. [Meagher–Purdy 2011, §4](https://arxiv.org/pdf/1111.4493#page=6) · [2011 journal DOI](https://doi.org/10.37236/707) · [Füredi–Gerbner–Vizer, p. 4](https://arxiv.org/pdf/1212.1071v2#page=4) · [2015 journal DOI](https://doi.org/10.1016/j.ejc.2015.02.023) · [Meagher–Purdy 2016, §4](https://arxiv.org/pdf/1504.06657v2#page=13) · [2016 journal DOI](https://doi.org/10.1016/j.ejc.2015.09.006)

More generally, write $d=k-t$. The same construction uses a core of $t+2$ distinct labels, requires $n\ge t+2$ and $d\ge1$, and takes all multisets using at least $t+1$ core labels. Any two supports share at least $2(t+1)-(t+2)=t$ core labels. With $L=n+d-3$, the family size and its difference from the star are
$$
\begin{aligned}
 |G(1)| &= (t+2)\binom{L}{d-1}+\binom{L}{d-2},\\
 |G(1)|-\binom{n+d-1}{d}
 &= t\binom{L}{d-1}-\binom{L}{d}
  =\binom{L}{d-1}\frac{td+2-n}{d}.
\end{aligned}
$$
The first term counts the members with exactly one missing core label, removing one copy of every present core label before choosing $d-1$ copies from the $n-1$ allowed labels. The second counts members containing the entire core, and is zero at $d=1$ by the convention $\binom{L}{-1}=0$. The second line follows by Pascal's identity and the ratio of consecutive binomial coefficients. Both sizes are positive, so their squares compare with the same sign.

For $k=t+2$ this gives $|G(1)|=1+(t+2)(n-1)$ and
$$
 |G(1)|-\binom{n+1}{2}=\frac{(n-1)(2t+2-n)}2.
$$
Over the full range where the core exists, the strict counterexamples are exactly $t+2\le n\le2t+1$ for $t\ge1$. The construction ties the star at $n=2t+2$ and is smaller at $n>2t+2$. Imposing $n\ge2k-t=t+4$ restricts the strict interval to $t+4\le n\le2t+1$, which is nonempty for $t\ge3$. The comparison gives a feasible product, and by itself gives no upper bound on arbitrary cross pairs.

### Exact maximum on two labels

Write $d=k-t$. The map $a\mapsto (a,k-a)$ bijects $\{0,\dots,k\}$ with the $k$-multisets on the two labels. The size of the intersection of the members indexed by $a,b$ is
$$
 \min(a,b)+\min(k-a,k-b)=k-|a-b|.
$$
Hence two index families $A,B$ are cross $t$-intersecting exactly when $|a-b|\le d$ for all $a\in A,b\in B$. The product is zero if either family is empty. Otherwise let $a_-,a_+$ and $b_-,b_+$ be the minima and maxima. The endpoint inequalities $a_+-b_-\le d$ and $b_+-a_-\le d$ imply
$$
 |A|+|B|
 \le (a_+-a_-+1)+(b_+-b_-+1)
 \le 2(d+1).
$$
The first inequality counts the integers in the two containing intervals. The identity $4|A||B|=(|A|+|B|)^2-(|A|-|B|)^2$ gives the upper bound $(d+1)^2$. Taking $A=B=\{0,\dots,d\}$ is feasible since $0\le d\le k$, and attains equality.

In fact equality forces both families to fill their containing intervals, each with $d+1$ elements. Their endpoint inequalities then give $a_-\le b_-\le a_-$, so the two intervals are identical. Every common interval of $d+1$ consecutive indices inside $\{0,\dots,k\}$ is an equality case. This includes $k=t$, where equality is a common singleton.

### Later product results and their scope

- Ahlswede and Khachatrian's complete intersection theorem gives the largest **one-family** size for ordinary $k$-sets. Füredi, Gerbner and Vizer, Theorem 1.8 and §4, transfer that maximum to multisets on $n\ge2k-t$ labels using a set ground of size $N=n+k-1$. For $k=t+2$ and $n\ge t+4$, the three one-family candidates $G(0),G(1),G(2)$ have sizes $\binom{n+1}{2}$, $1+(t+2)(n-1)$, and $\binom{t+4}{2}$. The $G(2)$ size is smaller than $G(1)$, already at $n=t+4$, where the difference is $(t+1)(t+2)/2$. Thus $G(1)$ is optimal for the one-family problem in $t+4\le n\le2t+1$. In particular $961$ is the largest product among same-family pairs for the witness parameters. Cross pairs may have members on a single side that fail the intersection requirement with each other. [Ahlswede–Khachatrian](https://doi.org/10.1006/eujc.1995.0092) · [Füredi–Gerbner–Vizer, Theorem 1.8 and §4](https://arxiv.org/pdf/1212.1071v2#page=4) · [Meagher–Purdy, §4](https://arxiv.org/pdf/1504.06657v2#page=13)
- For ordinary sets, Zhang and Wu, Theorem 1.6, prove the sharp product bound at $N\ge(t+1)(k-t+1)$ for $t\ge3$. Their preprint is dated 30 October 2024, before Wang–Hou v1, and their journal article appeared in 2025. Bao and Ji, Theorem 1.9 in their 2025 preprint with a 2026 SIAM journal record, cover $t\ge3$ with possibly different uniformities and ground sizes and recover this same diagonal range. Tanaka and Tokushige, Theorem 2 in v2, prove the $t=2$ product bound at $N\ge3(k-1)$. For $t=1$, Matsumoto and Tokushige prove the sharp ordinary-set product bound at $N\ge2k$ in the equal-uniformity case. Wang–Hou list the 2014 Frankl–Lee–Siggers–Tokushige paper as [9] and Tokushige's 2013 eigenvalue paper as [19]. The preceding paragraph of §5 reverses the bracket numbers when describing those two results. [Zhang–Wu, preprint](https://arxiv.org/pdf/2410.22792) · [Zhang–Wu, journal](https://doi.org/10.1016/j.jctb.2024.11.005) · [Bao–Ji, Theorem 1.9](https://arxiv.org/pdf/2510.11724#page=4) · [Bao–Ji, journal](https://doi.org/10.1137/25M1818552) · [Tanaka–Tokushige, Theorem 2](https://arxiv.org/pdf/2503.14844v2) · [Matsumoto–Tokushige](https://doi.org/10.1016/0097-3165(89)90065-4)
- The cited set results give a partial solution to Wang–Hou's multiset product question. For $t\ge2$, $d=k-t\ge1$ and $n\ge td+2$, one has $n\ge2k-t$ since $(td+2)-(2k-t)=(t-2)(d-1)\ge0$. In this range, Wang–Hou's Lemmas 4.1–4.2 give simultaneous down-compression preserving both individual cardinalities until the first copies of the $n$ labels form a cross $t$-kernel. The proof of Lemma 4.2 uses $n\ge2k-t$ to find an unused label. At each step it removes a higher copy from the kernel, starting with the kernel of all copies through level $k$. The compressed families therefore have cross supports of intersection size at least $t$. Each fixed support of size $s$ admits $\binom{k-1}{k-s}$ multisets and the same number of $k$-sets on $N=n+k-1$ with that trace on $[n]$. Choose a bijection on each support fiber, as in Lemma 3.1. It sends the compressed families to whole cross $t$-intersecting set families of the same sizes. Here $N\ge(t+1)(d+1)$, so the set bound is $\binom{N-t}{d}^{\,2}$, exactly the multiset star square. Two copies of a star attain it. For $t=1$, a nonempty multiset intersection is equivalent to a nonempty common support, so the same fiber bijection works directly and $n\ge td+2=k+1$ gives $N\ge2k$. For $k=t$, a nonempty cross pair consists of the same singleton on both sides and the maximum is 1. [Wang–Hou, Lemma 3.1 and §4](https://arxiv.org/pdf/2411.02960v1#page=5)
- The translated ground size for the witness is $N=11$, below the ordinary-set product threshold $12$. In the entire strict $G(1)$ interval one has $N<(t+1)(d+1)$. Wu and Zhang's later theorem for nontrivial ordinary-set cross pairs also requires $N\ge(t+1)(d+1)$. Wu and Feng's complete solution to Tokushige's measure conjecture uses biased measures on subsets and separately studies words with a coordinate-agreement condition. Neither premise supplies the uniform multiset count and minimum-multiplicity intersection of Problem 5.4. [Wu–Zhang, Theorems 1.4–1.5](https://arxiv.org/pdf/2611.15327) · [Wu–Feng, Theorem 1.2 and §1.2](https://arxiv.org/pdf/2608.29512)

The bounded citation check found the earlier explicit obstruction and the later applicable partial results above. It did not verify a direct subsequent paper settling Problem 5.4 for every $n,k,t$ or a separate prior statement of its two-label maximum. OpenAlex lists one incoming citation for the Wang–Hou preprint but its citing-work endpoint returned HTTP 429, so that citation's contents are unverified. The Semantic Scholar citation response and OpenCitations returned empty lists. These index results leave priority undetermined for the two-label proof. [OpenAlex work](https://openalex.org/works/W4404399180) · [OpenAlex citing-work endpoint](https://api.openalex.org/works?filter=cites:W4404399180) · [Semantic Scholar citation endpoint](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2411.02960/citations?fields=title,year,externalIds,contexts&limit=100)

## Falsifier

The explicit same-family pair at $(7,5,3)$ has product $961>784$, disproving the proposed inequality.

## Evidence

A finite enumeration checked all $462$ five-multisets on seven labels. The $961$ ordered pairs of witness members have intersection-size counts $620,310,31$ at sizes $3,4,5$, respectively. The enumeration independently counted $28$ star members. A finite interval calculation also checked the sharp two-label maximum for $1\le t\le k\le9$.

The supplied independent Lean 4.35.0 checks use the native `Multiset`
and `Finset` types with the pinned Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The repository modules give
the literal negation of the universal inequality, including the parametric
construction for $k=t+2$, and the two-label sharp product with every
equality case. The scoped repository report and first freeze remain pending.

- [Refutation Lean source](../D5/S3/Combinatorics/SetFamily/WangHouProductRefutation.lean)
- [Two-label Lean source](../D5/S3/Combinatorics/SetFamily/WangHouTwoLabels.lean)

The source problem is attributed to Hongkui Wang and Xinmin Hou. The core
construction is attributed to Meagher and Purdy and the prior one-family
results above. The coordinating Codex search derived and tested the finite
witness before the two forecasts. The preregistered joint event covers the
witness and the two-label maximum, with probabilities 0.99 and 0.9999
and a 7 December 2026 deadline. Both assertions hold by the supplied
Lean proofs. The forecasts were made with the candidate already known.
[Issue #37756](https://github.com/the-omega-institute/trureturing/issues/37756) · [Forecast registration](https://github.com/the-omega-institute/trureturing/issues/37756#issuecomment-7316995336)

## Triage

### What the settlement shows

The proposed universal inequality fails because a family can share enough
distinct core labels without requiring a common fixed $t$-multiset.
The exact two-label maximum and equality cases follow from the interval
argument. The large-ground-set maximum described above uses cited results
and a prose transfer. The all-parameter extremal problem, including the
unrestricted maximum at $(7,5,3)$, remains open here.

## ASSUMED-UNVERIFIED

The bounded citation search did not verify a separate two-label priority
claim or a complete later solution of the all-parameter problem.
