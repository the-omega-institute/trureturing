# Bacher–Chapman Conjecture 1.6

## Abstract

Characteristic polynomials of symmetric Pascal matrices at and above a prime power.

**Definition 1.1 (The symmetric Pascal matrix).**

$$\forall n \in Nat,\; \forall i \in Fin\left(n\right),\; \forall j \in Fin\left(n\right),\; P\left(n, i, j\right) = choose\left(i + j, i\right)$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/BacherChapman.pascal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Roland Bacher and Robin Chapman (2004). *Symmetric Pascal matrices modulo p*. DOI: [10.1016/j.ejc.2003.06.001](https://doi.org/10.1016/j.ejc.2003.06.001). URL: <https://arxiv.org/abs/math/0212144v2>.

*Commentary.*

For a commutative coefficient ring, chi(p,n) denotes the characteristic polynomial of P(n) over ZMod p, with indeterminate t. Reduce maps the integral coefficients to ZMod p. The indices run from zero to n minus one. Entry (i,j) is the binomial coefficient of i+j choose i.

**Definition 1.2 (The integral determinant).**

$$\forall k \in Nat,\; c\left(k\right) = det\left(\left(t^{4} - 2 \cdot t\right) \cdot I\left(k\right) + \left(1 - 2 \cdot t^{3}\right) \cdot P\left(k\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/BacherChapman.correction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Roland Bacher and Robin Chapman (2004). *Symmetric Pascal matrices modulo p*. DOI: [10.1016/j.ejc.2003.06.001](https://doi.org/10.1016/j.ejc.2003.06.001). URL: <https://arxiv.org/abs/math/0212144v2>.

*Commentary.*

The determinant combines the size-k identity matrix with the size-k Pascal matrix. The scalar polynomials are t^4−2t and 1−2t^3.

**Definition 1.3 (The representative modulo three).**

$$\forall q \in Nat,\; \left(q \bmod 3 = 0 \Rightarrow epsilon\left(q\right) = 0\right) \land \left(\left(q \bmod 3 = 1 \Rightarrow epsilon\left(q\right) = 1\right) \land \left(q \bmod 3 = 2 \Rightarrow epsilon\left(q\right) = -1\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/BacherChapman.epsilon` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Roland Bacher and Robin Chapman (2004). *Symmetric Pascal matrices modulo p*. DOI: [10.1016/j.ejc.2003.06.001](https://doi.org/10.1016/j.ejc.2003.06.001). URL: <https://arxiv.org/abs/math/0212144v2>.

*Commentary.*

The residues 0, 1 and 2 have respective integer representatives 0, 1 and −1.

**Theorem 1.4 (The cleared polynomial identity).**

$$\forall k \in Nat,\; \forall p \in Nat,\; Prime\left(p\right) \Rightarrow \left(\forall e \in Nat,\; 2 \cdot k \le p^{e} \Rightarrow \left(t^{3} - 1\right)^{k} \cdot chi\left(p, p^{e} + k\right) = chi\left(p, p^{e}\right) \cdot reduce\left(p, c\left(k\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinomialBases/BacherChapman.cleared_characteristic_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roland Bacher and Robin Chapman (2004). *Symmetric Pascal matrices modulo p*. DOI: [10.1016/j.ejc.2003.06.001](https://doi.org/10.1016/j.ejc.2003.06.001). URL: <https://arxiv.org/abs/math/0212144v2>.

*Commentary.*

Frobenius identifies the blocks at size q+k. The size-q matrix cubes to the identity, and the first k by k corner of its square vanishes under 2k≤q. Multiplication by a block triangular matrix of determinant (t^3−1)^k gives the identity over the polynomial ring.

**Theorem 1.5 (Monicity, degree and reciprocity).**

$$\forall k \in Nat,\; Monic\left(c\left(k\right)\right) \land \left(natDegree\left(c\left(k\right)\right) = 4 \cdot k \land reflect\left(4 \cdot k, c\left(k\right)\right) = c\left(k\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinomialBases/BacherChapman.correction_specification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roland Bacher and Robin Chapman (2004). *Symmetric Pascal matrices modulo p*. DOI: [10.1016/j.ejc.2003.06.001](https://doi.org/10.1016/j.ejc.2003.06.001). URL: <https://arxiv.org/abs/math/0212144v2>.

*Commentary.*

The degree-four matrix coefficient is the identity. Degree-four reflection exchanges the scalar polynomials. The Pascal factorization into a triangular shift and its transpose, and the alternating-sign conjugation of the inverse shift, show that exchanging the polynomials preserves the determinant.

**Theorem 1.6 (The characteristic polynomial at size q).**

$$\forall p \in Nat,\; Prime\left(p\right) \Rightarrow \left(\forall e \in Nat,\; chi\left(p, p^{e}\right) = \left(t^{2} + t + 1\right)^{\frac{p^{e} - epsilon\left(p^{e}\right)}{3}} \cdot \left(t - 1\right)^{\frac{p^{e} + 2 \cdot epsilon\left(p^{e}\right)}{3}}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinomialBases/BacherChapman.prime_power_characteristic_polynomial` (`✓ std3`). ∎

*Citation.* Roland Bacher and Robin Chapman (2004). *Symmetric Pascal matrices modulo p*. DOI: [10.1016/j.ejc.2003.06.001](https://doi.org/10.1016/j.ejc.2003.06.001). URL: <https://arxiv.org/abs/math/0212144v2>.

*Commentary.*

Proposition 1.2 gives this factorization. The signed homogeneous action on polynomials of bounded degree is triangular in a translated basis over the complex numbers. Its diagonal repeats the three cube roots of unity. The integral polynomial identity reduces in every characteristic, including characteristic three.

**Theorem 1.7 (The universal reciprocal polynomial).**

$$\forall k \in Nat,\; \exists w \in Polynomial\left(\mathbb{Z}\right),\; w = c\left(k\right) \land \left(\left(Monic\left(w\right) \land \left(natDegree\left(w\right) = 4 \cdot k \land reflect\left(4 \cdot k, w\right) = w\right)\right) \land \left(\forall p \in Nat,\; Prime\left(p\right) \Rightarrow \left(\forall e \in Nat,\; 2 \cdot k \le p^{e} \Rightarrow \left(\left(t^{3} - 1\right)^{k} \cdot chi\left(p, p^{e} + k\right) = chi\left(p, p^{e}\right) \cdot reduce\left(p, w\right) \land chi\left(p, p^{e} + k\right) = \left(t^{2} + t + 1\right)^{\frac{p^{e} - epsilon\left(p^{e}\right)}{3} - k} \cdot \left(t - 1\right)^{\frac{p^{e} + 2 \cdot epsilon\left(p^{e}\right)}{3} - k} \cdot reduce\left(p, w\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinomialBases/BacherChapman.result` (`✓ std3`). ∎

*Resolves.* `Problems/bacher-chapman-pascal-characteristic-polynomial` (proved) by `D5/S3/Combinatorics/BinomialBases/BacherChapman.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bacher-chapman-pascal-characteristic-polynomial","declaration_gid":"D5/S3/Combinatorics/BinomialBases/BacherChapman.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roland Bacher and Robin Chapman (2004). *Symmetric Pascal matrices modulo p*. DOI: [10.1016/j.ejc.2003.06.001](https://doi.org/10.1016/j.ejc.2003.06.001). URL: <https://arxiv.org/abs/math/0212144v2>.

*Commentary.*

One integral polynomial works for each k before the prime and its exponent are chosen. Reflection in degree 4k expresses the inversion symmetry. The cleared equality lies in the polynomial ring, and the signed exponents are taken in its fraction field. In characteristic three the quadratic factor equals the square of the linear factor, and cancellation uses their nonzero product. The case q=1 has k=0.

## References

- Truth anchor: `D5/S3/Combinatorics/BinomialBases/BacherChapman.cleared_characteristic_polynomial`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/BacherChapman.correction`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/BacherChapman.correction_specification`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/BacherChapman.epsilon`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/BacherChapman.pascal`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/BacherChapman.prime_power_characteristic_polynomial`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/BacherChapman.result`
