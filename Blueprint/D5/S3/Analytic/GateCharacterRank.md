# Character supports at the three nontrivial gate angles

On signed $\mathrm{SU}(2)$, consider a normalized continuous central positive-definite comparison of finite rank, with nonnegative readings and equality to one only at the identity. In the character expansion its positive weights are attached to $\phi_n(x)=U_n(x)/(n+1)$ for $x$ the scalar part, and support index $n$ contributes $(n+1)^2$ to the rank. These are the representation-theoretic hypotheses for the finite calculation. The positive Haar average gives positive constant weight. Seeing the central sign requires an odd index. The Lean result starts with these coefficient and support-cost conditions. For rank at most 42, $(n+1)^2\le42$ forces $n\le5$. The module uses the explicit first six character polynomials. [Character-expansion argument and gate-orbit hypotheses](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7266280306)

At an interior zero of a nonnegative reading, its derivative vanishes. The proof obtains this from a local minimum after differentiating the polynomial. Constraining the total support cost and solving the value, derivative and normalization equations gives all the following possibilities. Each row includes the matching lower bound, an attaining comparison and a check that every $x\in[-1,1)$ reads strictly below one.

| Common spinor product | Least rank | Positive character indices | Attaining polynomial |
| --- | ---: | --- | --- |
| $-1/2$ | 14 | $0,1,2$ | $(1+2x)^2/9$ |
| $0$ | 30 | $0,1,2,3$ | $x^2[t+(1-t)x]$, $1/2\le t<1$ |
| $1/2$ | 42 | $0,3,4$ | $(x-1/2)^2(x+1)^2$ |

For $x=-1/2$, the budget excludes indices three through five. Normalization and the double-root equations give the three weights $2/9,4/9,1/3$. For $x=0$, the slope condition links the odd coefficients. The support cost excludes index five and forces index four to vanish. The four remaining weights are $t/4,(1-t)/2,3t/4,(1-t)/2$. Nonnegativity at $-1$ gives $t\ge1/2$, while a positive odd weight gives $t<1$. At $x=1/2$, the derivative equation, the zero value and the nonnegative reflected reading at $-1/2$ exclude every support within budget except $0,3,4$. The weights are $3/16,1/2,5/16$. Their character combination has a second zero at $x=-1$. The first three states of a gate form a cyclic orbit with a common pairwise inner product. Thus the character zero at that product yields pairwise zero comparison on its orbit. [Gate orbit](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264772529)
