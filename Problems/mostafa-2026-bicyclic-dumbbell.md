---
slug: mostafa-2026-bicyclic-dumbbell
bibkey: mostafa2026cyclomatic
doi: 10.48550/arXiv.2612.25511
url: https://arxiv.org/abs/2612.25511v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph.betweenness
---

# Mostafa Problem 3 on the bicyclic Goodman–Kruskal minimum

## Problem

> Is the triangle dumbbell \(D_n=C_3-P_{n-5}-C_3\) the unique global minimizer of \(\gamma(G)\) over all bicyclic graphs of order \(n\) for every \(n\geq 10\)?

Here the graphs are finite, simple, connected and unweighted. Bicyclic means \(|E|=|V|+1\). The source's \(\mathcal B_n\) specifies nonregular graphs. This condition follows from the positive \(C+D\) proved for every graph in the comparison, since a regular graph has no concordant or discordant pair. The triangle dumbbell has two disjoint triangles whose junctions are joined by a path of \(n-5\) edges with \(n-6\) internal vertices. [Problem 3](https://arxiv.org/html/2612.25511v1#S6.I1.i3) · [Graph conventions](https://arxiv.org/html/2612.25511v1#S1.p5.1) · [Construction](https://arxiv.org/html/2612.25511v1#S5.SS1)

Betweenness sums the fraction of shortest paths through the scored vertex once per unordered pair of distinct endpoints outside that vertex. Concordance and discordance count unordered vertex pairs for which the product of degree and betweenness differences is strictly positive or strictly negative, respectively. The linear order in Lean chooses one representative per unordered comparison pair. Pairs tied in either coordinate contribute to neither count. Goodman–Kruskal gamma is \((C-D)/(C+D)\) when \(C+D>0\). [§2.1 and Definition 2.1](https://arxiv.org/html/2612.25511v1#S2.SS1) · [Library note](../Library/GraphMetrics/mostafa2026cyclomatic.md)

## Motivation

Theorem 1.4 gives \(C(D_n)=8\), \(D(D_n)=2(n-6)\) and \(\gamma(D_n)=(10-n)/(n-2)\) for \(n\geq7\). Its census gives uniqueness at order ten. Problem 3 asks whether that extremal property holds at every order from ten. [Theorem 1.4](https://arxiv.org/html/2612.25511v1#S1.Thmtheorem4)

## Gap

The value on the dumbbell gives an attainable candidate. A sharp lower bound requires a positive denominator and the comparison on all eligible graphs, including graphs with leaves and leafless graphs with other cycle structures. Uniqueness requires a graph isomorphism for each equality case.

## Route

Once \(C+D>0\), cross multiplication reduces the bound to \((n-6)C\geq4D\), with the same equality and strictness cases. For the leaf branch, write \(L\) for the number of leaves, \(H\) for the number of vertices of degree at least three, and \(P,Z\) for the numbers of degree-two vertices with positive and zero betweenness. Leaves have score zero, and the degree-at-least-three vertices have positive score because a simplicial vertex of that degree would force a four-clique. The degree sum gives \(1\leq H\leq L+2\). The pair bounds are \(C\geq LP+(L+Z)H\) and \(D\leq PH+\binom{H}{2}\). These give strictness from order seventeen. At sixteen, the proof uses \(D\leq PH+K(H-1)\) and \(H+K\leq L+2\), where \(K\) counts vertices of degree at least four. A discordant pair of hubs must include one of these vertices.

For orders ten through fifteen, the count estimates restrict any remaining failure to bounded degree profiles. Suppressing degree-two paths gives subdivision codes. The coverage proof reduces surviving codes by degree-preserving relabeling and equivalent edge descriptions. The finite check covers 2,454 residual representatives, including one checked directly in the cover proof. Exact distances and shortest-path multiplicities give integer-scaled betweenness values. The proof transfers the resulting strict count inequalities to the native graph statistics.

In the leafless branch, the degree excess gives either one degree-four vertex or two degree-three vertices, with every other degree equal to two. The degree-four case is two cycles meeting at one vertex, with \(\gamma=1\). In the degree-three case the graph is a theta graph or has two disjoint cycles connected by a path. Theta graphs have \(C\geq10\) and \(C+D\leq2(n-2)\), which gives strictness. The joined-cycle comparison gives equality exactly when both cycles are triangles. The connector and the two triangles then give an isomorphism to the canonical graph on \(\mathrm{Fin}\,n\).

## Falsifier

An eligible graph with \(C+D=0\) would disprove the denominator claim. One with \(\gamma(G)<(10-n)/(n-2)\) would disprove the lower bound. Equality on a graph outside the triangle dumbbell isomorphism class would disprove uniqueness. An error in the canonical construction or its gamma value would disprove attainment.

## Evidence

The Lean theorem `MostafaFinal.mostafa_problem_3` gives an attaining graph at every eligible order, with connectivity, edge count, triangle dumbbell structure and a positive gamma denominator. Its universal comparison gives denominator positivity, the sharp lower bound, equality exactly up to graph isomorphism and strictness for graphs with leaves. [Lean theorem](../D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree.lean) · [Issue #45289](https://github.com/the-omega-institute/trureturing/issues/45289)

## Triage

- **Sharpness.** A leaf forces a strict comparison on the entire source range. For leafless graphs, the degree excess reduces the comparison to the three structures in the proof, and only the two triangular ends with a connector attain the bound. Thus the source's formula for the dumbbell is the exact minimum at each fixed order \(n\geq10\), including the zero minimum at order ten. The proof separates the all-order structural mechanisms from the finite leaf cases.
- **Finite coverage.** The 2,454 representatives cover residual subdivision codes for the leaf branch. The component counts are 364, 1,815, 150 and 125 for cores of sizes three through six, with the directly checked representative included in the first count.
- **Scope.** Theorem 1.4 gives the dumbbell formula beginning at order seven and the sign threshold for bicyclic graphs. The sharp extremal conclusion concerns Goodman–Kruskal gamma on finite connected simple bicyclic graphs of order at least ten. [Theorem 1.4](https://arxiv.org/html/2612.25511v1#S1.Thmtheorem4) · [§6](https://arxiv.org/html/2612.25511v1#S6)

## ASSUMED-UNVERIFIED

Independent publication priority is unverified. The paper gives the formula for the dumbbell and poses the all-order extremal question in Problem 3. [Theorem 1.4](https://arxiv.org/html/2612.25511v1#S1.Thmtheorem4) · [Problem 3](https://arxiv.org/html/2612.25511v1#S6.I1.i3)
