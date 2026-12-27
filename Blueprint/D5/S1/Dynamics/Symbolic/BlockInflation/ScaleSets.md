# The Scales at Which a Local Rule Looks the Same

## Abstract

For a rule on block-inflated configurations, the scales at which b steps commute with inflation are 1 alone, the powers of one integer, or contain two multiplicatively independent integers.

Take a black and white picture on the integer lattice and enlarge it: every cell is replaced by a square block of side b with the same colour. Let a rule act on pictures, one step at a time. A rule looks the same at the scale b when it does not matter whether one step is made first and the result is enlarged, or the picture is enlarged first and b steps are made. The enlarged picture gets b steps because its details are b times as large.

Moving the whole picture by one cell passes this test for every b: after b steps the enlarged picture has moved by b cells, which is one cell before the enlargement. Exchanging black and white in every cell passes it exactly for odd b, because b exchanges must have the effect of one. The rule that replaces every cell of a line by the sum modulo 2 of itself and its right neighbour passes it for the powers of 2 and for no other b.

These three behaviours are typical. The set of all scales of a rule is closed under products and under quotients, and this leaves three possible shapes. Nothing is assumed about the alphabet or about the locality of the rule.

**Definition 1.1 (Block inflation).**

$$\begin{aligned}&\forall V, A: \operatorname{Type}, \;b \in \mathbb{N}, \;x: V \to A, \;v \in V, \quad I_b(x)(v)=x(\lfloor v/b \rfloor)\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.inflate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lattice V is the integers or a power of the integers. The quotient v / b is rounded down, in every coordinate separately. So all b cells of an interval that starts at a multiple of b, and all cells of a cube with side b, get one and the same symbol.

**Definition 1.2 (The scale law).**

$$\begin{aligned}&\forall V, A: \operatorname{Type}, \;F: (V \to A) \to (V \to A), \;b \in \mathbb{N},\\&\quad \operatorname{ScaleLaw}\left(F, b\right) \Leftrightarrow \forall x: V \to A, \;F^b(I_b(x))=I_b(F(x))\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.ScaleLaw` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Navot Israeli; Nigel Goldenfeld (2006). *Coarse-graining of cellular automata, emergence, and the predictability of complex systems*. DOI: [10.1103/PhysRevE.73.026203](https://doi.org/10.1103/PhysRevE.73.026203). URL: <https://arxiv.org/abs/nlin/0508033v1>.

*Commentary.*

The power of F is the iterate: F is applied b times. The law at b = 1 holds for every rule.

In the coarse graining of cellular automata studied by Israeli and Goldenfeld, blocks of cells are projected to single cells, and several steps of one automaton have to match one step of another. Here the comparison goes in the opposite direction, from single cells to blocks, and the rule is the same on both sides.

**Definition 1.3 (Multiplicative independence).**

$$\begin{aligned}&\forall a, b \in \mathbb{N}, \quad \operatorname{MultIndep}\left(a, b\right) \Leftrightarrow \forall m, n \in \mathbb{N}, \;a^m=b^n \Rightarrow m=0 \land n=0\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.MultIndep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integers 2 and 3 are multiplicatively independent, and so are 2 and 6. The integers 4 and 8 are not, because the third power of 4 is the second power of 8.

**Definition 1.4 (Lattices with blocks).**

$$\begin{aligned}&\forall V: \operatorname{Type}, \quad \operatorname{IsBlockLattice}\left(V\right) \Leftrightarrow\\&\quad (\forall v \in V, \;b, c \in \mathbb{N}, \;\lfloor \lfloor v/b \rfloor /c \rfloor =\lfloor v/(b \cdot c) \rfloor)\\&\quad \land (\forall v \in V, \;b \in \mathbb{N}, \;1 \leq b \Rightarrow \exists w \in V, \;\lfloor w/b \rfloor =v)\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.IsBlockLattice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two facts about rounded division are used. Division by b and then by c is division by the product, so an enlargement by c followed by an enlargement by b is an enlargement by the product. Every cell of the original picture has a block that is not empty, so the original picture can be read off from the enlarged one. Both facts hold for the integers and for every power of the integers, finite or infinite.

**Definition 1.5 (The set of scales).**

$$\begin{aligned}&\forall V, A: \operatorname{Type}, \;F: (V \to A) \to (V \to A), \;\operatorname{IsBlockLattice}\left(V\right) \Rightarrow\\&\quad S(F)=\{b \in \mathbb{N} \mid 1 \leq b \land \operatorname{ScaleLaw}\left(F, b\right)\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.scaleSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set contains 1 and is closed under multiplication: b steps on the enlarged picture imitate one step, so b c steps imitate c steps, and c steps on a picture that is itself enlarged by c imitate one step.

**Theorem 1.6 (Products and quotients of scales).**

$$\begin{aligned}&\forall V, A: \operatorname{Type}, \;F: (V \to A) \to (V \to A), \;\operatorname{IsBlockLattice}\left(V\right) \Rightarrow\\&\quad \forall b, c \in \mathbb{N}, \;b \in S(F) \Rightarrow (b \cdot c \in S(F) \Leftrightarrow c \in S(F))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.mul_mem_scaleSet_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If b and b c are scales, then c is a scale. Enlarge the picture by c and then by b. Making b c steps gives the same result as making c steps between the two enlargements, because b is a scale, and also the result of one step before both enlargements, because b c is a scale. Enlargement by b is injective, so the two pictures before it are equal, and this is the law at c.

**Theorem 1.7 (Three shapes of the set of scales).**

$$\begin{aligned}&\forall V, A: \operatorname{Type}, \;F: (V \to A) \to (V \to A), \;\operatorname{IsBlockLattice}\left(V\right) \Rightarrow\\&\quad S(F)=\{1\}\\&\quad \lor (\exists g \in \mathbb{N}, \;2 \leq g \land S(F)=\{g^k \mid k \in \mathbb{N}\})\\&\quad \lor (\exists a, b \in S(F), \;2 \leq a \land 2 \leq b \land \operatorname{MultIndep}\left(a, b\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.scaleSet_trichotomy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose that there is a scale larger than 1 and that no two scales are multiplicatively independent. Let g be the smallest scale larger than 1, and let b be any scale. Divide b by the largest power of g that does not exceed it. Some power of this quotient is an integer, since b and g have a common power, so the quotient itself is an integer. By the previous theorem it is a scale. It is smaller than g, so it is 1, and b is a power of g.

The sum modulo 2 of a cell and its right neighbour has the second shape with g = 2. Shifts have the third shape. A rule of the third shape is much more restricted than the definition shows: for two colours on the line, two independent scales already force one of a few explicit rules.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.IsBlockLattice`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.MultIndep`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.ScaleLaw`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.inflate`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.mul_mem_scaleSet_iff`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.scaleSet`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets.scaleSet_trichotomy`
