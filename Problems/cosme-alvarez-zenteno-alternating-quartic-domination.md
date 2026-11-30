---
slug: cosme-alvarez-zenteno-alternating-quartic-domination
bibkey: cosmealvarezzenteno2026dominationgalois
doi: 10.48550/arXiv.2611.37797
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor.exists_connected_domination_quartic_alternating
---

# An alternating quartic factor of a domination polynomial

## Problem

In §6 after Proposition 6.3 of *On the inverse Galois problem for domination
polynomials*, José Luis Cosme-Álvarez and Adrián Zenteno identify $A_4$ as the
first even-order transitive group of degree at most four for which they do
not know a domination-polynomial realization.
[arXiv:2611.37797v1, §6](https://arxiv.org/html/2611.37797v1#S6.p10.1)

In the factor sense used by Proposition 6.3, the question asks for a finite
connected simple graph $G$ and a monic irreducible quartic $p$ over
$\mathbb Q$ dividing the domination polynomial of $G$ over $\mathbb Q$.
The automorphisms of the splitting field of $p$ over $\mathbb Q$ must
act faithfully on its four roots with image the full alternating group.
[Proposition 6.3](https://arxiv.org/html/2611.37797v1#S6.Thmtheorem3)
· [Issue #36437](https://github.com/the-omega-institute/trureturing/issues/36437)

## Motivation

The quartic question isolates the alternating action among the transitive
quartic groups discussed in §6. One connected graph whose domination
polynomial has the required factor suffices.
[Source note](../Library/Zeros/cosmealvarezzenteno2026dominationgalois.md)

## Gap

The source leaves the alternating quartic realization open. A factor of
degree four alone still leaves irreducibility over $\mathbb Q$ and
equality of the root-action image with $A_4$ to be proved.

## Route

Take the complete bipartite graph on parts $\{0,1,2,3\}$ and
$\{4,5,6,7\}$ and add the two edges $4\text{–}6$ and $5\text{–}7$ in
the second part. The cross edges make the graph connected. A dominating set
either meets both parts, consists of the entire first part, or lies inside
the second part and meets both matched edges. Weighting each set by
$X^{|S|}$ gives the identity

$$
D(G,X)=((1+X)^4-1)^2+X^4+((1+X)^2-1)^2
      =(X^4+2X^3+2X^2)p(X),
\qquad p(X)=X^4+6X^3+14X^2+16X+10.
$$

The monic translate $p(X-2)=X^4-2X^3+2X^2+2$ is Eisenstein at $2$.
For roots $a,b,c,d$ of $p$, the three pairing values $ab+cd$, $ac+bd$,
and $ad+bc$ are the roots of $Y^3-14Y^2+56Y-56$ by the Viète identities.
This monic resolvent is Eisenstein at $7$ and splits in the quartic
splitting field.

## Falsifier

A mismatch in the domination-set count or the product with the displayed
cofactor would invalidate the divisibility certificate. Reducibility over
$\mathbb Q$ or failure of the root action to have image $A_4$ would
invalidate the claimed witness.

## Evidence

The Lean theorem gives the connected eight-vertex graph and the monic
irreducible quartic divisor. Its final conjuncts assert injectivity of the
splitting-field action and equality of its range with the alternating
subgroup on the root set. The Blueprint attaches one typed
`OpenProblemResolutionClaim` with kind `Proved` to that theorem.
[Lean result](../D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor.lean)
· [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor.md)

## Triage

### What the settlement shows

The product of differences of the three pairing values equals the
quartic Vandermonde determinant in the ordering $a,b,c,d$. Its square
is the cubic resolvent discriminant $56^2$. The Vandermonde is therefore
$\pm56$, fixed by every $\mathbb Q$-automorphism of the splitting field.
The parity lemma in `LevensPascalian.sign_eq_one_of_vandermonde_sq`
puts the quartic image inside the alternating subgroup.

The quartic root action is transitive by irreducibility, so $4$ divides
the group order. Restriction onto the Galois group of the irreducible cubic
resolvent makes $3$ divide the same order. The quartic roots generate the
splitting field, so the action is faithful. The image lies inside a group
of order $12$ and has order divisible by $12$, giving equality. The same
pairing values supply both the square that controls parity and the cubic
extension that forces the factor of $3$ in the group order.

The degree of the full domination polynomial in this example is eight.
The Galois group of that full polynomial, the minimum number of vertices
for a quartic factor with this action, and a classification of all such
graphs lie outside the settlement. The cyclic cubic question in §6 has
its own scope.

## ASSUMED-UNVERIFIED

The literature screen in issue #36437 covers the versioned article, arXiv,
DataCite, and the formal-conjectures index. Forward-citation completeness
and global priority remain unverified.
