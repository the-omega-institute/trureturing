---
slug: bhunia-damase-khare-2025-schur-radius-question-74
bibkey: bhuniadamasekhare2025schurpowers
doi: 10.48550/arXiv.2501.03638
url: https://arxiv.org/abs/2501.03638v2
triage: theorem
motivation_gids:
  - D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.result
---

# Bhunia–Damase–Khare Question 7.4

## Problem

For each integer $n\ge2$, characterize the complex $n\times n$ matrices
$A$ for which $w(A)=\|A\|_{2\to2}$ and
$w(A^{\circ m})=w(A)^m$ for all positive integers $m$.
Here $w(A)$ is the maximum of $|x^*Ax|$ on the Euclidean unit sphere and
$A^{\circ m}$ is the entrywise power. [Question 7.4, p. 19](https://arxiv.org/pdf/2501.03638v2#page=19) · [Preregistration #37244](https://github.com/the-omega-institute/trureturing/issues/37244)

## Motivation

Theorem 7.5 gives sufficiency of the weighted permutation block with
contractive complement, rescaling and permutation similarity, and proves the
rank-one converse. The classification asks whether this construction exhausts
the solutions at all ranks. [Theorem 7.5, pp. 20–21](https://arxiv.org/pdf/2501.03638v2#page=20)

## Gap

For every fixed $m_0\ge3$, the single equality
$w(A^{\circ m_0})=\|A\|_{2\to2}^{m_0}$ forces the entire block structure.
The result includes $A=0$ and permits $k=n$ with the empty complement.
The coordinate map $q$ takes new indices to original ones, so the entry at
$(i,j)$ after similarity is $A_{q(i),q(j)}$. The block permutation has entry
one exactly when $j=\sigma(i)$.

## Route

Normalize by the nonzero Euclidean operator norm. Apply the operator and its
adjoint to coordinate unit vectors to bound the squared column and row sums.
At an attaining unit vector, the finite real gap identity forces every
supported row to have one modulus-one entry at a supported column. Distinct rows
select distinct columns, and saturation in those columns eliminates the other
off-block entries. The complementary contraction follows by zero padding.
For sufficiency, the first block in each positive Schur power has a unit-modulus
eigenvalue and a unit eigenvector. The same estimates bound the radius from above.

## Falsifier

The matrix with rows $(3,4)/5$ and $(4,-3)/5$ has operator norm one and
numerical radius one, and its Schur square has radius one. Its Schur cube has
radius strictly below one. Thus the threshold $m_0\ge3$ is sharp even when the
radius–norm equality is assumed.

## Evidence

The declaration `BhuniaSchurRadius.result` states the equivalences. A transient
Lean example checks the norm and numerical radii in the falsifier.

## Triage

The theorem settles the unrestricted necessity and the fixed-exponent test.
The compiled falsifier shows that exponent two cannot replace the threshold
$m_0\ge3$, even under the radius–norm equality.
The bounded literature check found the sufficient block construction and the
rank-one converse in Theorem 7.5, with no unrestricted classification in the
sources inspected. [Preregistration #37244](https://github.com/the-omega-institute/trureturing/issues/37244)

## ASSUMED-UNVERIFIED

Priority beyond the bounded literature search remains unverified.
