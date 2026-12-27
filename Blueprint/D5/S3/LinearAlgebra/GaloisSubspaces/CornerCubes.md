# Corner Cubes and Squaring

## Abstract

The cubes of side a power of two in the upper corner of a larger cube are matched with subspaces of a finite field of characteristic two so that a bitwise step on the coordinates becomes squaring.

Take a cube of side $16$ and look at its upper corner. There sit cubes of side $1$, $2$, $4$, $8$ and $16$, each inside the next. The part of a cube outside the next smaller one is a chair, a cube with one octant removed. The four chairs have $7$, $56$, $448$ and $3584$ cells. The field with $16$ elements has a similar chain of subsets with $1$, $2$, $4$, $8$ and $16$ elements, the zeros of the iterates of $z \mapsto z^{2} + z$. This section places the coordinates of the cube into the field so that one chain becomes the other.

Write $B_{L} = \{ x \in \mathbb{N} \mid x < 2^{L} \}$. A point of the cube of side $2^{L}$ is a function $x$ from a set $I$ of coordinates to $B_{L}$. For $I$ with three elements this is the ordinary cube with $8^{L}$ cells. The field with two elements is $\mathbb{F}_{2}$, and $S_{L}$ is the shift `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift` on the words $\mathbb{F}_{2}^{L}$.

**Definition 1.1 (Binary digits).**

$$\begin{aligned}&\forall L, x \in \mathbb{N}, \;\forall i < L, \;b_{L}(x)_{i} = \lfloor x/2^{i} \rfloor\;\operatorname{mod}\;2\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.bits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The word $b_{L}(x) \in \mathbb{F}_{2}^{L}$ contains the lowest $L$ binary digits of $x$, with the digit of weight $2^{i}$ at position $i$.

**Definition 1.2 (The map from the cube to the field).**

$$\begin{aligned}&\forall I, F\text{ sets} , \;\forall L \in \mathbb{N}, \;\forall \varphi : \mathbb{F}_{2}^{L} \to F, \;\forall x \in B_{L}^{I}, \;\forall i \in I, \;C_{\varphi}(x)_{i} = \varphi(b_{L}(2^{L} - 1 - x_{i}))\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each coordinate is replaced by its distance from the upper end $2^{L} - 1$, and the digits of this distance are sent to $F$ by $\varphi$.

**Definition 1.3 (Corner cubes).**

$$\begin{aligned}&\forall I\text{ set} , \;\forall L, k \in \mathbb{N}, \;Q_{L, k}^{I} = \{ x \in B_{L}^{I} \mid \forall i \in I, \;2^{L} - 2^{k} \leq x_{i} \}\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerCube` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For $k \leq L$ this is the cube of side $2^{k}$ in the upper corner. For $k \geq L$ it is the whole cube.

**Definition 1.4 (The step on the cube).**

$$\begin{aligned}&\forall I\text{ set} , \;\forall L \in \mathbb{N}, \;\forall x \in B_{L}^{I}, \;\forall i \in I, \;T(x)_{i} = \operatorname{xor}(x_{i}, \lfloor(2^{L} - 1 - x_{i})/2 \rfloor)\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The function $\operatorname{xor}$ adds binary digits without carry. For $L = 4$ the coordinate $7$ goes to $\operatorname{xor}(7, 4) = 3$. In terms of the distances from $15$ this is $8 \mapsto 12$, a step of the Gray code.

**Theorem 1.5 (Binary digits, the Gray code and the shift).**

$$\begin{aligned}&\forall I\text{ set} , \;\forall L \in \mathbb{N}, \;(x \mapsto b_{L}(x))\text{ is a bijection from} \;B_{L}\text{ onto} \;\mathbb{F}_{2}^{L}\\&\quad \land \;(\forall x < 2^{L}, \;\operatorname{gray}(x) < 2^{L} \land b_{L}(\operatorname{gray}(x)) = b_{L}(x) + S_{L}b_{L}(x))\\&\quad \land \;(\forall x < 2^{L}, \;\forall k \in \mathbb{N}, \;(S_{L}^{k}b_{L}(x) = 0 \Leftrightarrow x < 2^{k}))\\&\quad \land \;(\forall x \in B_{L}^{I}, \;\forall i \in I, \;2^{L} - 1 - T(x)_{i} = \operatorname{gray}(2^{L} - 1 - x_{i}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.gray_bits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Gray code is $\operatorname{gray}(x) = \operatorname{xor}(x, \lfloor x/2 \rfloor)$, the function `D5/S1/Digit/Admissibility/GrayCodeBinaryRecurrenceClosedForm.gray`. Halving a number shifts its digits one position down. This gives the second statement, and with it every result on the step $w \mapsto w + S_{L}w$ becomes a result on the Gray code.

**Theorem 1.6 (Differences of corner cubes are chairs).**

$$\begin{aligned}&\forall L, k \in \mathbb{N}, \;\forall I\text{ set} , \;I = \{ 0, 1, 2 \} \land k < L \Rightarrow\\&\quad (\lvert Q_{L, k + 1}^{I} \setminus Q_{L, k}^{I} \rvert = 7 \cdot 8^{k}\\&\quad \land \;\forall u \in \mathbb{Z}^{3}, \;(u \in \operatorname{chair}(2^{k}) \Leftrightarrow \exists x \in Q_{L, k + 1}^{I} \setminus Q_{L, k}^{I}, \;\forall i \in I, \;x_{i} = 2^{L} - 2^{k + 1} + u_{i}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerCube_shell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The chair $\operatorname{chair}(s)$ consists of the $u \in \mathbb{Z}^{3}$ with $0 \leq u_{i} < 2s$ for all $i$ and $u_{i} < s$ for at least one $i$. It is `D5/S3/Combinatorics/Polycubes/BareChair.cell`. So the difference of two consecutive corner cubes is a translate of this chair. For $L = 4$ the four chairs have $7 + 56 + 448 + 3584 = 4095$ cells and leave out one cell of the cube.

**Theorem 1.7 (Corner cubes in a field).**

$$\begin{aligned}&\forall I\text{ set} , \;\forall F\text{ field of characteristic two} , \;\forall L \in \mathbb{N}, \;\forall \varphi : \mathbb{F}_{2}^{L} \to F\text{ linear bijective} ,\\&\quad (\forall w \in \mathbb{F}_{2}^{L}, \;\varphi(w + S_{L}w) = \varphi(w)^{2}) \Rightarrow C_{\varphi} : B_{L}^{I} \to F^{I}\text{ is bijective} \\&\quad \quad \land \;(\forall x \in B_{L}^{I}, \;\forall i \in I, \;C_{\varphi}(x)_{i} = \varphi(b_{L}(x_{i})) + \varphi(b_{L}(2^{L} - 1)))\\&\quad \quad \land \;(\forall k \in \mathbb{N}, \;C_{\varphi}(Q_{L, k}^{I}) = \{ z \in F^{I} \mid \forall i \in I, \;N^{k}(z_{i}) = 0 \})\\&\quad \quad \land \;(\forall j \in \mathbb{N}, \;C_{\varphi}(Q_{L, 2^{j}}^{I}) = \{ z \in F^{I} \mid \forall i \in I, \;z_{i}^{2^{2^{j}}} = z_{i} \})\\&\quad \quad \land \;C_{\varphi}(Q_{L, L - 1}^{I}) = \{ z \in F^{I} \mid \forall i \in I, \;\operatorname{Tr}_{F/\mathbb{F}_{2}}(z_{i}) = 0 \}\\&\quad \quad \land \;(\forall x \in B_{L}^{I}, \;\forall i \in I, \;C_{\varphi}(T(x))_{i} = C_{\varphi}(x)_{i}^{2})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerMap_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $N(z) = z^{2} + z$ and $N^{k}$ is its iterate. The hypotheses force $F$ to have $2^{L}$ elements, and by `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff` the number $L$ is a power of two. For such $L$ the maps $\varphi$ are the Cantor bases of `D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases.cantor_basis_tfae`.

The word $b_{L}(2^{L} - 1)$ has all digits equal to $1$. So the second statement says that $C_{\varphi}$ is a linear function of the digits followed by a translation. The third statement matches the corner cubes with the zeros of the iterates. The fourth and the fifth single out the corner cubes that become subfields and the one that becomes the space of trace zero. The last one says that the step on the cube becomes squaring.

For $L = 4$ let $\zeta$ be a root of $X^{4} + X + 1$ and let $\varphi$ send the four unit words to $1$, $\zeta^{2} + \zeta + 1$, $\zeta^{2}$ and $\zeta^{3}$. The corner cubes of side $2$, $4$ and $8$ become the points with coordinates in the field with two elements, in the field with four elements, and in the space of trace zero.

**Theorem 1.8 (Values on a corner cube).**

$$\begin{aligned}&\forall I\text{ set} , \;\forall M\text{ monoid} , \;\forall L, k, j \in \mathbb{N}, \;\forall f : B_{L}^{I} \to M,\\&\quad k \leq 2^{j} \land (\forall x \in Q_{L, k}^{I}, \;f(T(x)) = f(x)^{2}) \Rightarrow \forall x \in Q_{L, k}^{I}, \;f(x)^{2^{2^{j}}} = f(x)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.corner_matching_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map $f$ need not be injective, and only its values on the corner cube matter. On this cube the step returns to every point after $2^{j}$ repetitions, by `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.periods_add_end`. Applying $f$ gives the equation. If $M$ is a field, the values lie in its subfield of the solutions of $z^{2^{2^{j}}} = z$.

**Theorem 1.9 (Corner cubes that match a given field).**

$$\begin{aligned}&\forall I\text{ nonempty set} , \;\forall F\text{ finite field of characteristic two} , \;\forall L, k, \nu \in \mathbb{N}, \;k \leq L \land \nu = [F : \mathbb{F}_{2}]_{2} \Rightarrow\\&\quad ((\exists f : B_{L}^{I} \to F^{I}, \;f\text{ injective on} \;Q_{L, k}^{I} \land \;\forall x \in Q_{L, k}^{I}, \;\forall i \in I, \;f(T(x))_{i} = f(x)_{i}^{2}) \Leftrightarrow k \leq \nu)\\&\quad \land \;((\exists \varphi : \mathbb{F}_{2}^{L} \to F\text{ linear} , \;C_{\varphi}\text{ injective on} \;Q_{L, k}^{I} \land \;\forall x \in Q_{L, k}^{I}, \;\forall i \in I, \;C_{\varphi}(T(x))_{i} = C_{\varphi}(x)_{i}^{2}) \Leftrightarrow k \leq \nu)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.exists_corner_matching_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number $[F : \mathbb{F}_{2}]_{2}$ is the largest power of two that divides the degree of $F$ over $\mathbb{F}_{2}$. The size of $F$ does not matter otherwise. For the field with $2^{20}$ elements and a cube of side $2^{20}$ the corner cube of side $16$ can be matched, and the one of side $32$ cannot.

If a map $f$ exists and $k \geq 1$, consider the point whose coordinates all have the distance $2^{k - 1}$ from the upper end. Its period under the step is the least power of two that is at least $k$. The value of $f$ has the same period under squaring, and this period divides $[F : \mathbb{F}_{2}]$. Conversely let $k \leq \nu$ and take a linear map on words of length $k$ from `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff`. Extended by zero on the higher digits it gives a map $C_{\varphi}$ with both properties.

## References

- Truth anchor: `D5/S1/Digit/Admissibility/GrayCodeBinaryRecurrenceClosedForm.gray`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.cell`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases.cantor_basis_tfae`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.bits`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerCube`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerCube_shell`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerMap`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerMap_image`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.cornerStep`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.corner_matching_pow`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.exists_corner_matching_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes.gray_bits`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.periods_add_end`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift`
- Dependency: [D5/S1/Digit/Admissibility/GrayCodeBinaryRecurrenceClosedForm](../../../S1/Digit/Admissibility/GrayCodeBinaryRecurrenceClosedForm.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/BareChair](../../Combinatorics/Polycubes/BareChair.md)
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords](ShiftWords.md)
