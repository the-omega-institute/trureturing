# Attaining the Bound for Every Order

## Abstract

On 2^r m points, with m odd, translation-invariant symmetric matrices attain every visible dimension from one to 2^(r-1) (m+1), and an explicit weight attains the largest value.

Every positive integer N is a product 2^r m with m odd. If a symmetry group acts transitively on N points, no vertex of an invariant real symmetric matrix sees more than 2^r (m+1)/2 dimensions. This section shows that the bound is reached for every N, already by matrices that are invariant under the translations of the abelian group F_2^r x Z/m.

The largest value needs 2^r simple eigenvalues, while all others are double. On the cyclic group Z/m the weight 1 at the elements 1 and -1 gives the eigenvalues 2 cos(2 pi j/m), of which one is simple and all others are double. The factor F_2^r is used to shift this list by 2^r different numbers. They are chosen so far apart that the shifted lists do not meet.

The matrix T_w has the entries w(y - x), and v_x(K) is the dimension of the span of delta_x, K delta_x, K^2 delta_x and so on. The unit vectors of F_2^r are e_0, ..., e_(r-1).

**Definition 1.1 (The extremal weight).**

$$\begin{aligned}&\forall(r,m:\mathbb{N})(z:\mathbb{F}_{2}^{r}\times \mathbb{Z}/m),\\&\quad w_{r,m}(z)=\sum_{i \in \operatorname{Fin}\left(r\right)}3\cdot 2^{i}\cdot[z=(e_{i},0)]+[m\geq 3\land(z=(0,1)\lor z=(0,-1))]\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues.extremalWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A bracket around a condition is 1 if the condition holds and 0 otherwise. For m = 1 the second term is absent.

**Theorem 1.2 (The weight attains the bound).**

$$\begin{aligned}&\forall(r,m:\mathbb{N})[\operatorname{NeZero}\left(m\right)],\;m\text{ is odd } \Rightarrow\\&\quad (\forall i \in \operatorname{Fin}\left(r\right),\;w_{r,m}(e_{i},0)=3\cdot 2^{i})\land(m\geq 3\Rightarrow w_{r,m}(0,1)=1\land w_{r,m}(0,-1)=1)\\&\quad \land(\forall z \in \mathbb{F}_{2}^{r}\times \mathbb{Z}/m,\;(\forall i \in \operatorname{Fin}\left(r\right),\;z\neq(e_{i},0))\land(m\geq 3\Rightarrow z\neq(0,1)\land z\neq(0,-1))\Rightarrow w_{r,m}(z)=0)\\&\quad \land(\forall x \in \mathbb{F}_{2}^{r}\times \mathbb{Z}/m,\;2\cdot v_{x}(T_{w_{r,m}})=2^{r}\cdot(m+1))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues.extremalWeight_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first three parts say what the weight is, without the brackets of the definition. The eigenvalues are the numbers s + 2 cos(2 pi j/m), where s is a sum of 3, 6, 12, ..., 3 2^(r-1) with arbitrary signs. Two different sums s differ by at least 6, and the cosine term varies by at most 4, so different sums give disjoint lists. Each list has (m+1)/2 members. For m = 1 the cosine term is missing and there are 2^r eigenvalues.

The number m has to be odd. For r = 0 and m = 2 the formula would give 2 v = 3. The condition NeZero(m) only records that m is not zero, so that Z/m is finite, and it follows from oddness.

**Theorem 1.3 (The exact range for translation-invariant matrices).**

$$\begin{aligned}&\forall(r,m:\mathbb{N})[\operatorname{NeZero}\left(m\right)](v:\mathbb{N}),\;m\text{ is odd } \Rightarrow\\&\quad ((\exists K:(\mathbb{F}_{2}^{r}\times \mathbb{Z}/m)\times(\mathbb{F}_{2}^{r}\times \mathbb{Z}/m)\to \mathbb{R},\;(\forall x,y,\;K(x,y)=K(y,x))\\&\quad \quad \land(\forall g,x,y,\;K(g+x,g+y)=K(x,y))\land(\forall x,\;v_{x}(K)=v))\\&\quad \Leftrightarrow 1\leq v \land 2\cdot v\leq 2^{r}\cdot(m+1))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues.exists_visibleDim_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The variables g, x and y run over F_2^r x Z/m. The irreducible real summands for the translations are the 2^r lines of the characters with values 1 and -1 and one plane for each pair of conjugate characters, together 2^r (m+1)/2. Every number from one to this one occurs, because the eigenvalues on the summands can be prescribed.

For even m the bound is wrong. With r = 0 and m = 2 the matrix that exchanges two points has the eigenvalues 1 and -1, so v = 2, while 2 v = 4 is larger than m + 1 = 3. This example was checked by hand and is not compiled in Lean.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues.exists_visibleDim_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues.extremalWeight`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues.extremalWeight_attains`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength](IrreducibleLength.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters](SignCharacters.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices](TranslationMatrices.md)
