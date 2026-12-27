# The Scales of Binary Cellular Automata

## Abstract

A binary cellular automaton on the line with two multiplicatively independent scales is constant, an OR or an AND over an interval, or a complemented shift; the set of scales of a binary automaton on the line has one of four shapes.

A cellular automaton computes the new symbol of every cell from the old symbols in a finite window around it, by the same rule everywhere. On the line, with two symbols, this page shows that the set of scales has one of four shapes, and it finds all automata with more scales than the powers of one integer.

The hypothesis is as weak as possible in the following sense. The sum modulo 2 of a cell and its right neighbour satisfies the scale law at every power of 2, and it is not in the list below. So one scale, or all powers of one scale, is not enough. The scales 2 and 3 together are enough.

**Definition 1.1 (Cellular automata).**

$$\begin{aligned}&\forall V: \operatorname{AddGroup}, \;A: \operatorname{Type}, \;F: (V \to A) \to (V \to A), \quad \operatorname{IsCellularAutomaton}\left(F\right) \Leftrightarrow\\&\quad \exists U \subseteq V, \;\operatorname{Finite}\left(U\right) \land \exists \varphi : A^U \to A, \; \forall x: V \to A, \;v \in V, \;F(x)(v)=\varphi ((x(v+u))_{u \in U})\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.IsCellularAutomaton` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite set U is the window and phi is the table of the rule. On the line this is the same as to commute with shifts and to have some finite radius.

**Theorem 1.2 (Two independent scales are enough).**

$$\begin{aligned}&\forall F: \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}, \;\operatorname{IsCellularAutomaton}\left(F\right) \Rightarrow\\&\quad \forall \alpha , \beta \in S(F), \;\operatorname{MultIndep}\left(\alpha, \beta\right) \Rightarrow\\&\quad \quad \operatorname{IsWindowRule}\left(F\right) \lor (\operatorname{IsComplementShift}\left(F\right) \land \operatorname{Odd}\left(\alpha\right) \land \operatorname{Odd}\left(\beta\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.window_or_complement_of_multIndep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two independent scales generate close pairs of scales, and the classification under close scales applies. The scale 1 is not independent of anything, so both scales are at least 2. A complemented shift satisfies the law exactly at the odd integers, since an even number of exchanges of the colours has no effect.

In particular an automaton that satisfies the law at 2 and at 3 is constant, or an OR or an AND over an interval of shifts, and then it satisfies the law at every scale.

**Theorem 1.3 (Classification by the set of scales).**

$$\begin{aligned}&\forall F: \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}, \;\operatorname{IsCellularAutomaton}\left(F\right) \Rightarrow\\&\quad (S(F)=\{b \in \mathbb{N} \mid 1 \leq b\} \Leftrightarrow \operatorname{IsWindowRule}\left(F\right))\\&\quad \land (S(F)=\{b \in \mathbb{N} \mid \operatorname{Odd}\left(b\right)\} \Leftrightarrow \operatorname{IsComplementShift}\left(F\right))\\&\quad \land \exists !k \in \{1, 2, 3, 4\}, \;(k=1 \land S(F)=\{b \in \mathbb{N} \mid 1 \leq b\})\\&\quad \quad \lor (k=2 \land S(F)=\{b \in \mathbb{N} \mid \operatorname{Odd}\left(b\right)\})\\&\quad \quad \lor (k=3 \land \exists g \in \mathbb{N}, \;2 \leq g \land S(F)=\{g^m \mid m \in \mathbb{N}\})\\&\quad \quad \lor (k=4 \land S(F)=\{1\})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.scaleSet_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

By the theorem on the three shapes, the scales are 1 alone, or the powers of one integer, or contain two independent integers, and in the last case the automaton is known. The four cases exclude each other: all positive integers and all odd integers contain two independent members, while the powers of g do not.

The third case occurs for g = 2, with the sum modulo 2 above. The theorem does not say which other values of g occur for two symbols.

**Definition 1.4 (The rule induced on an axis).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;F: (\mathbb{Z}^\iota \to \{0, 1\}) \to (\mathbb{Z}^\iota \to \{0, 1\}), \;i \in \iota , \;x: \mathbb{Z} \to \{0, 1\}, \;n \in \mathbb{Z},\\&\quad F_i(x)(n)=F(v \mapsto x(v_i))((n)_{k \in \iota})\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.axisRule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A picture on the line is spread to a picture in several dimensions that depends only on the coordinate i. The rule F is applied, and the result is read at the point with all coordinates equal to n.

**Theorem 1.5 (Several dimensions).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;F: (\mathbb{Z}^\iota \to \{0, 1\}) \to (\mathbb{Z}^\iota \to \{0, 1\}), \;\operatorname{IsCellularAutomaton}\left(F\right) \Rightarrow \forall i \in \iota ,\\&\quad \operatorname{IsCellularAutomaton}\left(F_i\right) \land (\forall x: \mathbb{Z} \to \{0, 1\}, \;v \in \mathbb{Z}^\iota , \;F(w \mapsto x(w_i))(v)=F_i(x)(v_i))\\&\quad \land S(F) \subseteq S(F_i)\\&\quad \land \forall \alpha , \beta \in S(F), \;\operatorname{MultIndep}\left(\alpha, \beta\right) \Rightarrow\\&\quad \quad \operatorname{IsWindowRule}\left(F_i\right) \lor (\operatorname{IsComplementShift}\left(F_i\right) \land \operatorname{Odd}\left(\alpha\right) \land \operatorname{Odd}\left(\beta\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.axisRule_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pictures that depend on the coordinate i only are sent to pictures of the same kind, because the rule commutes with shifts along the other axes. The enlargement also preserves this kind of pictures. So every scale of F is a scale of the induced rule, and the classification on the line applies to it.

In two or more dimensions this is a necessary condition. There are rules with all scales that are neither an OR nor an AND over a set of shifts, for instance a maximum over one axis of minima over two neighbouring cells on another axis. On each axis they induce an OR or an AND over an interval.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.IsCellularAutomaton`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.axisRule`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.axisRule_spec`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.scaleSet_classification`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.window_or_complement_of_multIndep`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules](CloseScaleRules.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales](CloseScales.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema](NestedExtrema.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/WallImages](WallImages.md)
- Dependency: [D5/S1/Dynamics/Symbolic/LatticeGardenOfEden](../LatticeGardenOfEden.md)
