---
slug: garcia-sanchez-oneill-2026-even-multiplicity-descent
bibkey: garciasanchezoneill2026irreducibledecompositions
doi: 10.48550/arXiv.2602.00404
url: https://arxiv.org/abs/2602.00404v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/NumericalSemigroups/ChaudharyKhandelwalAperySpectrum
---

# Even-multiplicity descent for irreducible decompositions

## Problem

Conjecture 3.9 of Pedro A. García-Sánchez and Christopher O’Neill, *Lengths of irreducible decompositions of numerical semigroups*, asks whether every numerical semigroup $S$ of multiplicity $m=2k$, with $k\in\mathbb Z$, satisfies the following implication. If $S$ has a decomposition of length $j$ with $k<j<m$, then it has a decomposition of length $j-1$. [arXiv:2602.00404v1, p. 10](https://arxiv.org/pdf/2602.00404v1#page=10)

A numerical semigroup is an additive submonoid of $\mathbb N_0$ with finite complement, and its multiplicity is its least positive element. Thus $k\ge 1$. A length $r$ is in $L(S)$ if $r$ is a positive integer and $S$ is the intersection of an indexed family of $r$ globally irreducible numerical oversemigroups, with the intersection changing whenever a factor is deleted. This is equivalent to the source's condition for all proper subfamilies, since intersections grow as factors are deleted. The empty intersection is $\mathbb N_0$. Global irreducibility of a factor $I$ means that $I$ is never the intersection of two strictly larger numerical semigroups. Both the input and output families may use factors of smaller multiplicity than $S$. [Definitions on pp. 1–2](https://arxiv.org/pdf/2602.00404v1#page=1)

## Motivation

The existing Apéry spectrum formalization gives related examples of residue-indexed structure in numerical semigroups. It is a motivation reference. The descent problem uses the residues of special gaps and concerns irredundant intersections. [Apéry spectrum](../Blueprint/D5/S3/Arith/NumericalSemigroups/ChaudharyKhandelwalAperySpectrum.md) · [Research issue #36840](https://github.com/the-omega-institute/trureturing/issues/36840)

## Gap

Preserving the intersection while reducing the number of indexed factors can create redundant replacements. A proof of exact descent must keep a private witness for every factor in the new family. The local containment of endpoint intersections and the minimum valid branch supply those witnesses.

## Route

### Special gaps detect equality and irredundancy

Write $G(T)=\mathbb N_0\setminus T$ and let $E=\operatorname{SG}(S)$ be the set of $g\in G(S)$ for which $S\cup\{g\}$ is a numerical semigroup. By additivity and positivity, this is equivalent to $2g\in S$ and $g+s\in S$ for every positive $s\in S$.

A finite family of oversemigroups of $S$ has intersection $S$ exactly when every $g\in E$ is omitted by at least one factor. The forward direction follows from $g\notin S$. For the converse, if the intersection $T$ strictly contains $S$, take $g=\max(T\setminus S)$, which exists by cofiniteness. The elements $2g$ and $g+s$ for positive $s\in S$ lie in $T$ and exceed $g$, so they belong to $S$. Then $g\in E$ belongs to every factor, contradicting coverage. Applying the criterion after each single deletion shows that a cover is irredundant exactly when every factor has a private special gap, meaning one omitted by that factor alone. Private gaps for distinct factors are distinct. This is the covering criterion of Rosales and García-Sánchez, *Numerical Semigroups*, Proposition 4.48. [Proposition 4.48, printed p. 48](https://dylan-c-beck.github.io/mini-course_Numerical_Semigroups_Garcia-Sanchez_Rosales.pdf#page=56)

In equation (2.5) of arXiv v1, the covering sets should be $G(I_i)$, or equivalently $E\cap G(I_i)$ when covering $E$. The displayed $\operatorname{SG}(I_i)$ uses special gaps of the factors themselves. The following irredundancy criterion requires that the witness be private. The arguments above establish both facts directly. [Equation (2.5), p. 4](https://arxiv.org/pdf/2602.00404v1#page=4)

### A local replacement for two gaps

Let $R$ be a numerical semigroup and let $x<y$ be gaps of $R$ with $2(y-x)\in R$. Put $d=y-x$. The set $R\cup(d+R)$ is a cofinite additive submonoid. In particular, the sum of two elements of $d+R$ belongs to $R$ because $2d\in R$. This monoid omits $y$, since $y\notin R$ and $y-d=x\notin R$. Choose an inclusion-maximal numerical semigroup $U$ containing $R\cup(d+R)$ and omitting $y$. There are finitely many candidates because each extends $R$. If $U=V\cap W$ for two strictly larger numerical semigroups, both would contain $y$ by maximality, a contradiction. Thus $U$ is globally irreducible. Since $d\in U$ and $y=x+d\notin U$, it omits $x$ as well.

If $R=I_a\cap I_b$, the containment $R\subseteq U$ gives $G(U)\subseteq G(I_a)\cup G(I_b)$. In particular, a replacement can omit a special gap only if at least one endpoint factor omitted it.

### Exact descent from a partition into compatible pairs and singletons

Suppose $S$ is proper and $E$ has a partition into $q$ nonempty blocks of size one or two. Assume that every two-element block $\{x,y\}$ satisfies $2|x-y|\in S$. Fix an irredundant decomposition $S=\bigcap_{i=1}^{j} I_i$ with $j>q$. For $g\in E$ let $D(g)=\{i:g\notin I_i\}$ and choose an owner $o(g)\in D(g)$.

Make a multigraph on the $j$ factor indices. A pair block gives one labelled edge joining its owners, and a singleton gives a loop at its owner. Distinct blocks give distinct edges, even when their endpoints agree. Every vertex is incident to an edge because its private gap forces an owner there. Since there are $q<j$ edges, some connected component has fewer edges than vertices. A connected component with $v$ vertices has a spanning tree with $v-1$ edges, obtained by successively adding an edge to an unreached vertex. Thus a component with fewer than $v$ edges consists of that spanning tree. It contains no loop or parallel edge and has at least two vertices.

Choose a tree component $H$ of minimum size over **all** owner assignments and fix the assignment that displays it. For an edge $f$ of $H$ labelled $\{g,h\}$, deleting $f$ splits $H$ into sides $B$ and $C$ with $o(g)\in B$ and $o(h)\in C$. If some $i\in D(g)$ lay outside $B$, changing only $o(g)$ to $i$ would leave the subtree on $B$ as a connected component. Indeed, $f$ was its only edge to the rest of the graph and would now have both endpoints outside $B$. This also covers $i$ outside $H$ and $i=o(h)$. It contradicts the minimum size of $H$. Hence $D(g)\subseteq B$. The same reasoning gives $D(h)\subseteq C$.

For each edge $e=ab$ in $H$ fix an irreducible $U_e\supseteq I_a\cap I_b$ omitting both gaps in its block. The local lemma applies because each of the two gaps is omitted by its owner and their doubled difference lies in $S\subseteq I_a\cap I_b$. Every edge of $H$ comes from a pair block, since a singleton gives a loop.

Allow a vertex set $A$ to be all of $H$ or either side of the cut made by deleting a single edge of $H$. Replace the old factors indexed by $A$ with the fixed $U_e$ for the edges internal to $A$. Call $A$ valid when this family still intersects to $S$. The whole tree is valid. A gap whose owner lies outside $H$ is omitted by its retained owner, and a gap whose owner lies inside $H$ is omitted by the replacement for its block. All factors contain $S$, so the covering criterion applies. Choose a valid $A$ of minimum size. A singleton would delete an essential old factor without inserting any replacement, so $|A|\ge 2$. The induced tree on $A$ has $|A|-1$ edges.

To prove that each new factor is essential, fix an internal edge $f$ of $A$. One side $B$ of $H-f$ is strictly contained in $A$. If $A$ is the whole tree, either side works. Otherwise take the side away from the endpoint in $A$ of the unique edge from $A$ to $H\setminus A$. Let $g$ be the gap of block $f$ owned in $B$. The support property $D(g)\subseteq B$ ensures that every original factor outside $A$ contains $g$. An edge of $H$ other than $f$ lies wholly inside or wholly outside $B$. Every replacement for an edge wholly outside $B$ contains $g$ because both its old endpoint factors contain $g$.

If an internal replacement of $B$ omitted $g$, then $B$ would be valid. Every gap owned outside $B$ would still be omitted by its retained owner. Every gap owned in $B$ other than $g$ belongs to a block with an edge internal to $B$ and is omitted by its replacement. The gap $g$ would be omitted by the hypothesized internal replacement. This contradicts the minimality of $A$. Hence $U_f$ alone omits $g$ in the new family.

Every retained original $I_i$ keeps its original private gap. Each internal edge of $A$ has both endpoints different from $i$, so its replacement contains that gap by containment of the endpoint intersection. Thus the new family is irredundant, which also rules out duplicate factors. Its length is exactly $j-|A|+(|A|-1)=j-1$.

### Even multiplicity

Now let $m(S)=2k$. No gap has residue zero modulo $2k$. Two special gaps $x<y$ cannot have the same residue modulo $2k$, because then $y-x$ is a positive multiple of $2k$ in $S$, and specialness of $x$ forces $y\in S$. Partition $E$ by residues modulo $k$. There are at most $k$ nonempty blocks and at most two special gaps per block. For any pair $x<y$ in a block, $2(y-x)$ is a positive multiple of $2k$ and belongs to $S$. The descent theorem applies since $j>k\ge q$ and yields $j-1\in L(S)$.

The original bound $j<2k$ is automatic from $j\le |E|\le 2k-1$. For $k=1$ the stipulated input range is empty. The proof applies to every semigroup and every input decomposition in the stated range.

## Falsifier

A counterexample to the conjecture would require an even-multiplicity target and a certified length $j$ in the stipulated range, together with exclusion of **every** irredundant globally irreducible family of length $j-1$. The following example tests the whole-tree shortcut.

The whole-tree replacement can preserve the intersection while making a new factor redundant. For a concrete multiplicity-eight example, the following rows are full gap sets. A row represents its complement in $\mathbb N_0$.

| Semigroup | Full gap set |
| --- | --- |
| $S$ | 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 29 |
| $A$ | 1, 2, 3, 5, 6, 7, 9, 13, 17 |
| $B$ | 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 18, 21, 29 |
| $C$ | 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 23 |
| $D$ | 1, 2, 3, 6, 7, 11 |
| $E_0$ | 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 20 |
| $U_{AB}$ | 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 15, 17, 18, 21, 29 |
| $U_{BC}$ | 1, 2, 3, 5, 6, 7, 9, 10, 14, 18 |
| $U_{CD}$ | 1, 2, 3, 4, 5, 6, 7, 11, 13, 14, 15, 23 |

For each row, no listed integer is a sum of two positive integers absent from the row, so each complement is additive. For every factor row, with maximum $F$, exactly one member of each pair $\{u,F-u\}$ for $0<u<F/2$ is a gap, and the midpoint is a gap when $F$ is even. Thus adjoining a missing nonmidpoint forces $F$ by addition with its complement, and adjoining the midpoint forces $F$ by doubling. Each factor is maximal avoiding $F$, hence globally irreducible.

The special gaps of $S$ are $11,14,17,18,20,23,29$. The original omissions in this set, in order, are $\{17\}$, $\{18,29\}$, $\{14,23\}$, $\{11\}$ and $\{20\}$. The pair blocks modulo four are $\{17,29\}$, $\{18,14\}$ and $\{23,11\}$, giving the path $A,B,C,D$, with a loop at $E_0$ from the singleton $\{20\}$. The three edge factors above satisfy the local containment and omit the two gaps of their respective blocks. Their omissions within the special gaps are $\{17,18,29\}$, $\{14,18\}$ and $\{11,14,23\}$. The full-tree family $U_{AB},U_{BC},U_{CD},E_0$ covers every special gap, but $U_{BC}$ has no private gap, and deleting it leaves an irredundant family of length three. Replacing just $A,B$ instead gives $U_{AB},C,D,E_0$ with private gaps $17,23,11,20$, respectively, and length four.

## Evidence

The frozen Lean theorem `IrredundantExchange.irredundant_exchange` applies to finite factor indices and finite labelled blocks with two Boolean positions. It assumes fewer blocks than factors, a nonempty omitting support at each position, a private position for every original factor, and the existence, for **each** block and each choice of omitting endpoint factors, of a realized replacement mask that omits both positions of the block. Every omission in that mask must be an omission of at least one endpoint. It proves coverage, private witnesses for every retained factor and every selected replacement, and the exact indexed count of one fewer factor. The Lean proof establishes the finite incidence and cut arguments as well as the branch exchange. [Finite exchange](../Blueprint/D5/S3/Combinatorics/SetFamily/IrredundantExchange.md)

For the mathematical specialization, the positions name the special gaps, repeating the same gap at both positions of a singleton, and `Realized` means that a mask comes from a globally irreducible numerical oversemigroup of $S$. For a singleton and any choice of owners, an inclusion-maximal extension of their intersection avoiding its one gap realizes the mask by the same maximality argument. For a pair the local lemma realizes the mask. The covering criterion translates the output masks back to oversemigroups and their private witnesses. The frozen theorem `GarciaSanchezONeillEvenMultiplicityDescent.conjecture_3_9` formalizes these arguments for the full statement with $k<j<2k$. [Formal proof](../Blueprint/D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.md) · [Original conjecture, p. 10](https://arxiv.org/pdf/2602.00404v1#page=10)

Both theorem closures are `propext`, `Classical.choice` and `Quot.sound` on the pinned Mathlib backend. [Finite exchange freeze](../Golden/Frozen/state/D5/S3/Combinatorics/SetFamily/IrredundantExchange.lean.json) · [Conjecture 3.9 freeze](../Golden/Frozen/state/D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.lean.json)

## Triage

The earlier computation for #36840 covered the multiplicity-eight Kunz shell $1\le x_i\le 5$ with $\max_i x_i=5$ and $x_i=(a_i-i)/8$, where $a_i$ is the least element of $S$ of residue $i$ modulo eight. Among 61,741 raw vectors there were 13,263 valid targets. The respective numbers admitting $j=5,6,7$ were 8,163, 4,363 and 1,264, with zero failures of descent at each length. It used both Kunz and full gapset representations and allowed factors of smaller multiplicity. The proof above has no coordinate or conductor bound. [Shell report](https://github.com/the-omega-institute/trureturing/issues/36840#issuecomment-7294970068)

For even $m=2k$, iterating the theorem from any attained length $j>k$ gives every length from $k$ through $j$. The broader interval question asks whether every integer between any two attained lengths occurs. The theorem leaves possible holes strictly below $k$ outside this implication and gives no descent result for odd multiplicities. The broader question appeared in García-Sánchez's 2024 preprint and is Conjecture 1.1 in García-Sánchez and O’Neill. [2024 preprint, Future Work](https://arxiv.org/pdf/2410.13729v1#page=4) · [Conjecture 1.1](https://arxiv.org/pdf/2602.00404v1#page=2) · [Separate issue #32484](https://github.com/the-omega-institute/trureturing/issues/32484)

## ASSUMED-UNVERIFIED

Rosales and García-Sánchez's Proposition 4.48 supplies the special-gap covering criterion, and Algorithm 4.49 chooses a cover of minimum cardinality. García-Sánchez and O’Neill use low-multiplicity exchanges in Remark 3.1 and Theorem 3.5, and Theorem 4.3 gives an interval for a particular family. Bogart and Seyed Fakhari's Theorem 2.1 restates Rosales and Branco's bounds on minimum decomposition length, and their Lemma 2.3 uses Frobenius complements to force particular gaps to occur as Frobenius numbers in a particular family. These results have different conclusions from general one-step descent. Blanco and Puerto optimize within a fixed-multiplicity factor catalogue. Tringali's survey cites the arXiv paper in its discussion of minimal factorizations. [Proposition 4.48](https://dylan-c-beck.github.io/mini-course_Numerical_Semigroups_Garcia-Sanchez_Rosales.pdf#page=56) · [Algorithm 4.49](https://dylan-c-beck.github.io/mini-course_Numerical_Semigroups_Garcia-Sanchez_Rosales.pdf#page=57) · [García-Sánchez–O’Neill, Sections 3–4](https://arxiv.org/pdf/2602.00404v1#page=5) · [Bogart–Seyed Fakhari](https://arxiv.org/pdf/2405.11080v1#page=2) · [Blanco–Puerto](https://arxiv.org/abs/1101.4112v1) · [Tringali, reference 23](https://arxiv.org/html/2602.15754v3#bib.bib23)

The scope and priority review is bounded. Project Euclid served an access interstitial for Rosales and Branco's 2002 paper, so the review of its bounds relies on the later restatement. Priority for the pairing lemma and exchange argument is unverified. [Rosales–Branco DOI](https://doi.org/10.36045/BBMS/1102715062)
