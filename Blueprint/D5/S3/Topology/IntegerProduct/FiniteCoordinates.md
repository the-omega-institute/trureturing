# Finite Coordinates for Full Integer Products

## Abstract

Integer length growth forces every homomorphism from a countable full integer product to depend on finitely many coordinates.

**Theorem 1.1 (Finite-coordinate dependence from length growth).**

$$\forall I:\operatorname{Type}_{u}, B:\operatorname{Type}_{v}, [\operatorname{Countable}(I)], [\operatorname{AddGroup}(B)], L:B\to\mathbb{N}, h:\operatorname{AddHom}((I\to\mathbb{Z}),B), ((\forall b:B, L(-b)=L(b))\land(\forall b,c:B, L(b+c)\leq L(b)+L(c))\land(\forall b:B, b\neq 0\Rightarrow \forall n:\mathbb{N}, 1\leq n\Rightarrow \max(n,L(b))\leq L(n\cdot b)))\Rightarrow \exists S:\operatorname{Finset}(I), \forall x,y:(I\to\mathbb{Z}), (\forall j\in S, x(j)=y(j))\Rightarrow h(x)=h(y)$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/IntegerProduct/FiniteCoordinates.finite_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be any countable type in universe u and B any additive group in an independent universe v. Commutativity of B is not assumed. Let L map B to the natural numbers, with L(-b) = L(b), L(b+c) <= L(b)+L(c), and max(n,L(b)) <= L(n times b) whenever b is nonzero and n >= 1. Here n times b denotes the natural repeated group sum. For every additive homomorphism h from the full function group I -> Z to B, there is a finite subset S of I such that h(x) = h(y) whenever x(i) = y(i) for all i in S. The sequences x and y have no support restriction.

No continuity, measurability, boundedness, or other regularity of h is assumed. Neither L(0) = 0, a nonempty index type, nor a nontrivial target is required. Empty and finite index types and trivial groups remain in the statement. The controlling set can depend on h and L.

Give every integer factor and B their discrete topologies and uniformities, and give I -> Z the product structure. For countable I the source is a complete metrizable uniform group, including finite and empty products. Finite-coordinate dependence of h is equivalent to continuity into discrete B. Indeed, if S controls h, the open cylinder U_S of functions vanishing on S lies in the kernel. Each fiber of h is a union of translates of U_S and is therefore open, which proves continuity. Conversely, continuity makes the kernel an open neighborhood of zero, so it contains some such U_S. If x and y agree on S, then x-y lies in U_S, and additivity gives h(x)-h(y) = h(x-y) = 0. This equivalence itself needs neither countability nor commutativity of B. Thus finite_coordinates proves automatic continuity under its stated length hypotheses; the discrete structures add no regularity premise to the theorem.

For I = N, suppose that every tail contains a sequence g_n outside the kernel of h, with g_n(j) = 0 for j < n. Put a_n = h(g_n), A_n = sum of L(a_k) for k < n, and r_n = A_(n+1)+n+2. Define X_n(j) as the sum, over n <= i < j+1, of g_i(j) multiplied by the product of r_k for n <= k < i. All sums and products in this definition are finite; empty sums are zero and empty products are one. Splitting off the i = n term gives X_n = g_n + r_n times X_(n+1) when j >= n. For j < n both sides vanish. Thus one simultaneously defined family satisfies the recursion at every index.

Set y_n = h(X_n). Additivity and preservation of natural multiples give y_n = a_n + r_n times y_(n+1); h is never applied term by term to an infinite sum. Every y_n is nonzero. If y_n were zero, then r_n times y_(n+1) = -a_n. A zero y_(n+1) would contradict a_n != 0; otherwise length growth would give r_n <= L(a_n), contradicting r_n > L(a_n). Left cancellation gives the ordered identity r_n times y_(n+1) = -a_n + y_n. Symmetry and subadditivity therefore bound both r_n and L(y_(n+1)) by L(a_n)+L(y_n). No interchange of target group summands is used.

Induction gives L(y_n) <= L(y_0)+A_n. Combining this with the bound on r_n gives n+2 <= L(y_0) for every natural n, a contradiction at n = L(y_0). Consequently some full tail is killed by h. For general countable I, choose an injection e from I to N and define H(z) = h(z composed with e). Pull back a finite initial segment controlling H along e. If x and y agree there, extend x-y by zero outside the image of e; this extension vanishes on that initial segment and restricts back to x-y. Hence h(x-y) = 0 and h(x) = h(y).

For integer targets, absolute value satisfies the hypotheses; the result includes the finite-coordinate form of Specker's theorem. The length L(b) = |b|+1 also satisfies them, illustrating why normalization at zero is unnecessary. On Z x Z, the length |b_1|+|b_2| is another model. These examples illustrate the general theorem rather than add separate classification claims.

The nested-recursion and length-contradiction method belongs to the classical automatic continuity tradition. Samuel M. Corson, Automatic continuity of aleph_1-free groups, arXiv:1808.00272, Lemma 3, uses simultaneous nested powers and a length argument for free-group subgroups (https://ar5iv.labs.arxiv.org/html/1808.00272). That lemma has different hypotheses and is background for the method, rather than an exact citation for the arbitrary-length theorem stated here. Corson's bibliography cites R. Dudley, Continuity of homomorphisms, Duke Mathematical Journal 28 (1961), 587-594. The argument above establishes the displayed length formulation directly.

The conclusion concerns countable products and finite-coordinate dependence. It does not assert the same result for arbitrary uncountable index types or derive closure, nonclosedness, or lifting obstructions for another ambient group. Torsion-freeness by itself is insufficient: the identity on the full product Z^N is not determined by any finite set of its input coordinates. Given a finite S, choose j outside S. The zero sequence and the sequence with value one only at j agree on S, while their images under the identity are different.

## References

- Truth anchor: `D5/S3/Topology/IntegerProduct/FiniteCoordinates.finite_coordinates`
