---
bibkey: phunphayap2023digitsumarcs
authors: P. N. Phunphayap; P. Noppakaew; P. Pongsriiam
year: 2023
title: Directed graphs of integers with arcs determined by an arithmetic function
doi: 10.61091/um124-06
url: https://arxiv.org/abs/2303.13017v1
claim: "Question 3 asks for a necessary and sufficient condition for infinitely many outgoing digit-sum arcs not divisible by the digit sum of n, and for their natural density. Question 9 asks whether there are infinitely many triangles or n-polygons in the arithmetic graph."
strata_touched:
  - D5/S3/Arith/Density/PhunphayapNoppakaewPongsriiamDigitSumArcs
  - D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation
license: citation-only
triage: anchor
---

# Arithmetic graphs, outgoing digit-sum arcs and polygons

The source is arXiv:2303.13017v1, also published in Utilitas Mathematica
124 (2025), 101–114. The published version retains arXiv Question 3 as Question 3.3.

## Verified locator

DOI: 10.61091/um124-06

Source: https://arxiv.org/abs/2303.13017v1

## Source definitions

Page 2 defines an arc:

> We say that there exists a g-directed edge or g-arc from n to u if there exists a positive integer N such that N is divisible by n and g(N) = u.

It then defines:

> Out(g, n) = {u ∈ ℕ | n →g u}.

Here ℕ denotes positive integers. The formal set therefore requires both
`0 < u` and `0 < N`. For the base-b digit sum it uses
`(Nat.digits b N).sum`. Page 3 gives the examples s₁₀(123) = 6 and s₅(123) = 11;
all digits, including the units digit, are counted.

## Question 3

Page 10 asks:

> We obtain in Theorem 2 that Out(s_b, n) contains every multiple of s_b(n). Does Out(s_b, n) contain an infinite number of positive integers that are not divisible by s_b(n)? When d = 1 and s_b(n) ≥ 2, the answer is yes. Can we determine a simple necessary and sufficient condition for the infinitely many elements in A ∩ Out(s_b, n) where A is the set of positive integers that are not divisible by s_b(n)? In that case, does Out(s_b, n) has a natural density?

The repository answer concerns all b ≥ 2 and n ≥ 1. It states that the set in the
question is infinite exactly when gcd(b−1,n) < s_b(n), and that Out has natural
density 1/gcd(b−1,n). The density counts the inclusive positive interval [1,x].
The proof also establishes qualitative cofiniteness among positive multiples of
the gcd. It supplies no explicit saturation threshold or sharp Frobenius number.

The definitions and question belong to the source. The answer and its proof are
repository-derived. Prior-art completeness is ASSUMED-UNVERIFIED.

## Question 9

Page 2 of arXiv:2303.13017v1 specifies the ambient class:

> To avoid some complications or trivialities, we restrict our attention to the g-arc where g is an arithmetic function that is surjective or has the range as a cofinite subset of ℕ ∪ {0}.

Thus the arithmetic-function domain is the positive naturals and the ambient
range is the nonnegative naturals. Vertices and divisibility witnesses are
positive, as in the source definition above.

Question 9, §3, page 11, reads:

> A triangle in a directed graph G = (V, E) is a triple (v₁, v₂, v₃) such that there exist directed edges from v₁ to v₂, v₂ to v₃, and v₃ to v₁. If n ≥ 3, an n-polygon in G is an n-tuple (v₁, v₂, …, vₙ) such that there are directed edges connecting from vₙ to v₁ and from vᵢ to vᵢ₊₁ for each i = 1, 2, …, n − 1. Suppose g is an arithmetic function, V = ℕ, and there exists a directed edge from n to u if there exists a g-arc from n to u. Are there infinitely many triangles or n-polygons in G?

The tuple definition allows repeated vertices. The fixed-length general
reading is registered in [#45269](https://github.com/the-omega-institute/trureturing/issues/45269).

In the repository-derived counterexample, g(m) = m + 1 has range
{2, 3, …}, with complement {0, 1} in the stated codomain. Any arc x to y
has a positive witness m divisible by x, so x ≤ m < y. Taking a maximum
vertex in a closed tuple yields a contradiction at its outgoing edge. The
same function has an empty set of n-polygons for every n ≥ 3. This answers
the general question negatively under the cofinite-range alternative. The
surjective-only variant and the four particular arithmetic functions
studied elsewhere in the paper are outside this result.

Source: https://arxiv.org/pdf/2303.13017v1#page=11
