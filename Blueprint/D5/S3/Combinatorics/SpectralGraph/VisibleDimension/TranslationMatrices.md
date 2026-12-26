# Translation-Invariant Matrices and the Walsh Transform

## Abstract

The spectrum of a translation-invariant matrix on a finite abelian group is the set of values of a Fourier transform, and for matrices K(x,y) = w(x+y) on a vector space over the field with two elements it is the set of values of the Walsh transform.

Let C be a finite abelian group and k a real function on C. The matrix with entries k(y - x) does not change when x and y are shifted by the same group element. If k(-z) = k(z) for all z, the matrix is symmetric. The group acts transitively on itself, so every vertex sees as many dimensions as the matrix has distinct eigenvalues.

The eigenvectors do not depend on k. They are the characters of C, the homomorphisms psi from C to the nonzero complex numbers, and the eigenvalue of psi is the sum of k(z) psi(z) over all z. Counting visible dimensions becomes counting the values of this Fourier transform.

An important case is a vector space V over the field F_2 with two elements, where x - y = x + y and the characters are the signs (-1)^(xi(t)) for the linear forms xi. The Fourier transform is then called the Walsh transform. For the weights 1 and 2 on the two unit vectors of the plane over F_2, it has the values 3, 1, -1 and -3. They are different, so every vertex sees all four dimensions. With the weights 1 and 1 the values are 2, 0, 0 and -2, and one dimension stays hidden.

**Definition 1.1 (Translation-invariant matrices).**

$$\begin{aligned}&\forall(C:\operatorname{Type})[\operatorname{AddCommGroup}\left(C\right)](k:C\to \mathbb{R})(x,y:C),\;T_{k}(x,y)=k(y-x)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.translationMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The definition does not need C to be finite. Finiteness enters with the spectrum.

**Definition 1.2 (The real Fourier transform).**

$$\begin{aligned}&\forall(C:\operatorname{Type})[\operatorname{AddCommGroup}\left(C\right)][\operatorname{Fintype}\left(C\right)](k:C\to \mathbb{R})(\psi:\operatorname{Hom}\left(C, \mathbb{C}\setminus\{0\}\right)),\;\widehat{k}(\psi)=\Re(\sum_{z \in C}k(z)\cdot \psi(z))\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.fourierR` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an even function k the sum is real, because psi(-z) is the complex conjugate of psi(z). Taking the real part changes nothing in that case.

**Theorem 1.3 (The spectrum is the set of values of the Fourier transform).**

$$\begin{aligned}&\forall(C:\operatorname{Type})[\operatorname{AddCommGroup}\left(C\right)][\operatorname{Fintype}\left(C\right)][\operatorname{DecidableEq}\left(C\right)](k:C\to \mathbb{R}),\;(\forall z \in C,\;k(-z)=k(z))\Rightarrow\\&\quad (\forall \mu \in \mathbb{R},\;\operatorname{mult}\left(T_{k}, \mu\right)=\lvert\{\psi \in \operatorname{Hom}\left(C, \mathbb{C}\setminus\{0\}\right) \mid \widehat{k}(\psi)=\mu\}\rvert)\\&\quad \land(\forall x \in C,\;v_{x}(T_{k})=\lvert\{\widehat{k}(\psi)\mid \psi \in \operatorname{Hom}\left(C, \mathbb{C}\setminus\{0\}\right)\}\rvert)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.translationMatrix_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here mult(T_k,mu) is the dimension of the space of real vectors f with T_k f = mu f, and v_x is the visible dimension of the vertex x. The characters form an orthogonal basis of the complex functions on C and are eigenvectors of T_k. The real eigenspace for mu has the same dimension as the complex one, since the matrix is real.

The function k has to be even. For the function on three rotations that is 1 at the generator and 0 elsewhere, the matrix is a cyclic shift. Its only real eigenvalue is 1, but the real parts of the character sums also include -1/2. This example was checked by hand and is not compiled in Lean.

**Definition 1.4 (The Walsh transform).**

$$\begin{aligned}&\forall(V:\operatorname{Type})[\operatorname{AddCommGroup}\left(V\right)][\operatorname{Module}\left(\mathbb{F}_{2}, V\right)][\operatorname{Fintype}\left(V\right)](w:V\to \mathbb{R})(\xi:\operatorname{Hom}\left(V, \mathbb{F}_{2}\right)),\;\widehat{w}(\xi)=\sum_{t \in V}w(t)\cdot(-1)^{\xi(t)}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.walsh` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The forms xi are the linear maps from V to F_2, and the exponent is 0 or 1.

**Definition 1.5 (The matrix of a weight on differences).**

$$\begin{aligned}&\forall(V:\operatorname{Type})[\operatorname{AddCommGroup}\left(V\right)](w:V\to \mathbb{R})(x,y:V),\;M_{w}(x,y)=w(x+y)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.xorMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over F_2 the sum x + y is also the difference of x and y. For binary words it is the bitwise exclusive or. The diagonal entries are all w(0).

**Theorem 1.6 (Spectrum and visibility for weights on binary words).**

$$\begin{aligned}&\forall(V:\operatorname{Type})[\operatorname{AddCommGroup}\left(V\right)][\operatorname{Module}\left(\mathbb{F}_{2}, V\right)][\operatorname{Fintype}\left(V\right)][\operatorname{DecidableEq}\left(V\right)](w:V\to \mathbb{R}),\\&\quad (\forall \mu \in \mathbb{R},\;\operatorname{mult}\left(M_{w}, \mu\right)=\lvert\{\xi \in \operatorname{Hom}\left(V, \mathbb{F}_{2}\right) \mid \widehat{w}(\xi)=\mu\}\rvert)\\&\quad \land(\forall x \in V,\;v_{x}(M_{w})=\lvert\{\widehat{w}(\xi)\mid \xi \in \operatorname{Hom}\left(V, \mathbb{F}_{2}\right)\}\rvert\\&\quad \quad \land(v_{x}(M_{w})=\lvert V\rvert \Leftrightarrow \widehat{w}\text{ is injective }))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.xorMatrix_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every function on V is even, because -t = t. There are as many linear forms as vectors, so a vertex sees all dimensions exactly when different forms have different values.

**Theorem 1.7 (The support must span the space).**

$$\begin{aligned}&\forall(V:\operatorname{Type})[\operatorname{AddCommGroup}\left(V\right)][\operatorname{Module}\left(\mathbb{F}_{2}, V\right)][\operatorname{Fintype}\left(V\right)](w:V\to \mathbb{R}),\;(\forall \xi \in \operatorname{Hom}\left(V, \mathbb{F}_{2}\right),\;\xi \neq 0\Rightarrow \widehat{w}(\xi)\neq \widehat{w}(0))\Rightarrow\\&\quad \operatorname{span}_{\mathbb{F}_{2}}\{t \in V \mid t\neq 0\land w(t)\neq 0\}=V\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.span_support_eq_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the vectors t with w(t) nonzero lay in a proper subspace, some nonzero form xi would vanish on all of them, and its value would equal the value at the zero form. In particular an injective transform needs at least as many nonzero off-diagonal weights as the dimension of V.

The converse is false. The weights 1 and 1 on the two unit vectors of the plane have a spanning support, and the transform takes the value 0 twice. This example was checked by hand and is not compiled in Lean.

**Theorem 1.8 (Weights on a basis).**

$$\begin{aligned}&\forall(V:\operatorname{Type})[\operatorname{AddCommGroup}\left(V\right)][\operatorname{Module}\left(\mathbb{F}_{2}, V\right)][\operatorname{Fintype}\left(V\right)](I:\operatorname{Type})[\operatorname{Fintype}\left(I\right)](b:\operatorname{Basis}\left(I, V\right))(w:V\to \mathbb{R}),\\&\quad (\forall t \in V,\;t\neq 0\land(\forall i \in I,\;t\neq b_{i})\Rightarrow w(t)=0)\Rightarrow\\&\quad (\widehat{w}\text{ is injective } \Leftrightarrow(\forall e:I\to\{-1,0,1\},\;\sum_{i \in I}e_{i}\cdot w(b_{i})=0\Rightarrow e=0))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.walsh_injective_iff_of_support_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a basis the transform is w(0) plus the sum of the weights w(b_i) with independent signs. Two such sums differ by twice a combination of the weights with coefficients -1, 0 and 1, so they agree for different signs exactly when such a combination vanishes.

The weights 1, 2 and 4 satisfy no relation of this kind. The weights 1, 2 and 3 do, because 1 + 2 - 3 = 0.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.fourierR`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.span_support_eq_top`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.translationMatrix`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.translationMatrix_spectrum`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.walsh`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.walsh_injective_iff_of_support_basis`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.xorMatrix`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices.xorMatrix_spectrum`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition](SpectralDecomposition.md)
