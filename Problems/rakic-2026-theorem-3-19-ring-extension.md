---
slug: rakic-2026-theorem-3-19-ring-extension
bibkey: rakic2026squareanalogue
doi: 10.48550/arXiv.2611.34245
triage: theorem
motivation_gids:
  - D5/S3/ArithUnits/RakicTheorem213RingExtension.MinusOrder
---

# Rakić's Theorem 3.19 over rings

## Problem

Theorem 3.19 concerns full complex matrix spaces. Section 4 names its
reliance on linear algebra and asks which results extend to rings.
For a unital associative ring \(R\), let
\(x\le_s y\) mean \(x\in yR\cap Ry\). A selection \(G\) assigns either
nothing or a single reflexive inverse \(u\) to \(x\), with
\(xux=x\) and \(uxu=u\). Write \(\Omega\) for its support.

The relation \(x\le_{G+}y\) requires \(x\le_s y\) and a selected
\(u\) at \(x\) with \(x=xuyux\), as in Definition 3.7. For the selected
reflexive inverse this is equivalent to \(uyu=u\). The relation \(x\preceq_{G+}y\)
requires \(x\le_s y\) and selected inverses \(u,v\) at \(x,y\)
with \(u\le^-v\). The minus relation means that some \(h\in R\)
satisfies \(uhu=u\), \(hu=hv\) and \(uh=vh\).

If \(\le_{G+}\) is transitive on all of \(R\), does (3.4) hold?
That is, for \(a,b\in\Omega\), do \(a\le_{G+}b\) and the existence
of \(z\in R\) with \(z\ne b\) and \(b\le_{G+}z\) imply \(a\preceq_{G+}b\)?
[Theorem 3.19 and (3.4)](https://arxiv.org/pdf/2611.34245v1#page=22) ·
[Section 4](https://arxiv.org/pdf/2611.34245v1#page=33)

## Motivation

This tests whether the transitivity criterion for full complex matrix
spaces extends to the preorder given by two principal ideals in a ring.

## Gap

The matrix proof of necessity shows that allowable increments above the
middle matrix span a sandwich kernel. Principal ideal comparisons in a
ring and generalized inverses inside that ring determine which increments
are available.

## Route

In the ring of upper triangular three by three matrices over the field
with two elements, put \(a=\operatorname{diag}(1,0,0)\),
\(b=\operatorname{diag}(1,1,0)\) and \(c=b+E_{13}\). Select \(0,a,c\)
for \(0,a,b\), respectively, and the ordinary inverse for each unit.
For the chain \(a\le_{G+}b\le_{G+}z\), the equation \(czc=c\)
forces \(z_{11}=1\), giving \(aza=a\).

## Falsifier

This selection falsifies the necessity implication if the plus relation
is transitive for all triples of ring elements, \(a\le_{G+}b\le_{G+}1\)
with \(b\ne1\), and \(a\not\preceq_{G+}b\).

## Evidence

An exact finite probe gives 64 ring elements, 8 units, 11 supported
elements and 96 plus comparisons, with zero failures of transitivity.
The probe also checks the two specified plus comparisons, \(b\ne1\)
and the absence of a minus-order witness for \(a\le^-c\).
[Preregistration #36201](https://github.com/the-omega-institute/trureturing/issues/36201) ·
[Versioned source and attribution](../Library/ArithUnits/rakic2026squareanalogue.md)

## Triage

Refuted. The target is the necessity direction under the stated ring
interpretation of the space preorder. The upper-triangular \(3\times3\)
matrix ring over \(\mathbb{F}_2\) supplies a singleton reflexive selection
whose g-plus relation is transitive on the whole ring, while the supported
pair \(a,b\) has a distinct plus successor above \(b\) and fails the strong
g-plus conclusion. The Lean `result` is the literal negation of `claim`.

The settled scope uses both principal ideals for the space comparison,
whole-ring transitivity, and whole-ring nonmaximality. It does not settle
the sufficiency direction of Theorem 3.19, the matrix-space theorem, or a
broader extension question for all ring orders.

## ASSUMED-UNVERIFIED

The preregistration records the bounded prior-result search. The
citing-work search is incomplete.
