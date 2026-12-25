# Missing Corners and the Partial Transpose of a Dephased Pure State

## Abstract

The zero pattern of a bipartite pure vector decides whether partial dephasing makes its partial transpose positive.

**Definition 1.1 (Partial dephasing of a pure vector).**

$$\begin{aligned}\operatorname{dephasedPure}\left(c, t\right)((i, j), (k, l))=(1-t) c\left(i, j\right) \overline{c\left(k, l\right)}+t \operatorname{diagonal}\left(w\right)((i, j), (k, l)),\\w(i, j)=\left|c\left(i, j\right)\right|^{2}\end{aligned}$$

*Formalization.* `D5/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose.dephasedPure` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The array c holds the coefficients of a vector in the product basis indexed by A times B, so its entry at the pair p is c(fst p, snd p). The operator keeps the diagonal of the rank-one matrix of this vector and multiplies every off-diagonal entry by 1 minus t. No normalisation of c is required. The strength t is called η in the Lean source.

**Theorem 1.2 (A missing corner destroys positivity of the partial transpose).**

$$\begin{aligned}\forall c:A \times B \to \mathbb{C}, \forall t \in \mathbb{R}, \forall i,k \in A, \forall j,l \in B,\\t < 1 \land c\left(i, j\right)=0 \land c\left(i, l\right) \neq 0 \land c\left(k, j\right) \neq 0 \Rightarrow \neg \operatorname{PosSemidef}\left(\operatorname{partialTranspose}\left(\operatorname{dephasedPure}\left(c, t\right)\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose.missing_corner_not_ppt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* B. Kraus, J. I. Cirac, S. Karnas and M. Lewenstein (2000). *Separability in 2xN composite quantum systems*. DOI: [10.1103/PhysRevA.61.062302](https://doi.org/10.1103/PhysRevA.61.062302). URL: <https://arxiv.org/abs/quant-ph/9912010v1>.

*Commentary.*

The index sets A and B are arbitrary and t is any real number below 1. A missing corner is a zero entry whose row and column both contain a nonzero entry. PartialTranspose exchanges the second indices of a matrix on A times B.

Take the principal minor of the partial transpose on the two pairs (i, j) and (k, l). Its first diagonal entry is the squared modulus of c(i, j), which is 0. Its off-diagonal entries are (1 - t) c(i, l) times the conjugate of c(k, j), and the conjugate of that number. The minor therefore equals minus (1 - t) squared times the squared moduli of c(i, l) and c(k, j). It is negative for every t below 1, whatever the value of c(k, l). A positive semidefinite matrix has no negative principal minor. The statement also follows from the kernel lemma for states with positive partial transpose of Kraus, Cirac, Karnas and Lewenstein (arXiv:quant-ph/9912010, Lemma 5), applied to a product basis vector. The lemma is stated there for 2 by N systems, and its proof does not use the dimensions.

**Theorem 1.3 (The dephasing threshold and its two extreme values).**

$$\begin{aligned}\forall c:A \times B \to \mathbb{C}, \exists s \in [0, 1],\\(\forall t \in [0, 1], \operatorname{PosSemidef}\left(\operatorname{partialTranspose}\left(\operatorname{dephasedPure}\left(c, t\right)\right)\right) \Leftrightarrow s \le t) \land\\(s=0 \Leftrightarrow \exists x:A \to \mathbb{C}, \exists y:B \to \mathbb{C}, \forall i,j, c\left(i, j\right)=x\left(i\right) y\left(j\right)) \land\\(s=1 \Leftrightarrow \exists i,k,j,l, c\left(i, j\right)=0 \land c\left(i, l\right) \neq 0 \land c\left(k, j\right) \neq 0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose.exists_ppt_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jie-Hui Huang and Shi-Yao Zhu (2007). *Necessary and sufficient conditions for the entanglement sudden death under amplitude damping and phase damping*. DOI: [10.1103/PhysRevA.76.062322](https://doi.org/10.1103/PhysRevA.76.062322). URL: <https://doi.org/10.1103/PhysRevA.76.062322>.

*Acknowledgement.* Guifré Vidal and Rolf Tarrach (1999). *Robustness of entanglement*. DOI: [10.1103/PhysRevA.59.141](https://doi.org/10.1103/PhysRevA.59.141). URL: <https://doi.org/10.1103/PhysRevA.59.141>.

*Commentary.*

For finite A and B, the strengths in the unit interval with positive semidefinite partial transpose form a closed interval ending at 1. Its left end is 0 exactly for product vectors and 1 exactly for vectors with a missing corner. Every other vector has a threshold strictly between 0 and 1.

Finiteness is needed for the value 1. On the rows n = 0, 1, 2, ... and two columns, let row n be (1/(n+1), 1). No entry is zero, but the minor on rows 0 and n forces the threshold to be at least 1 - 1/(n+1) for every n, so it equals 1.

For a vector x, the quadratic form of the partial transpose is (1 - t) a(x) + t d(x). Here d(x) is the sum of the squares of |c(p)| |x(p)| and is nonnegative, and a(x) is the real quadratic form of the partially transposed rank-one matrix. The condition is closed in t and holds at t = 1. If it holds at one strength it holds at every larger strength up to 1, because the form is affine in t and nonnegative at t = 1. The least admissible strength is the threshold.

The threshold is 0 exactly when a is nonnegative. For rows i, k and columns j, l, put c(i, l), -c(i, j), c(k, l), -c(k, j) at the pairs (i, j), (i, l), (k, j), (k, l). On this vector the form equals minus twice the squared modulus of c(i, j) c(k, l) - c(i, l) c(k, j). So nonnegativity makes all two by two minors vanish, and c is a product array. Conversely, for a product array the partially transposed rank-one matrix is again positive semidefinite of rank at most one.

Suppose that there is no missing corner. An entry of the partially transposed rank-one matrix at (p, q) can be nonzero only if c(p) and c(q) are both nonzero. Hence it is bounded by k(p, q) |c(p)| |c(q)| for a finite nonnegative k(p, q). Let K be the sum of all k(p, q). Then a(x) is at least -K d(x), and the partial transpose is positive semidefinite at t = K / (1 + K), which is less than 1. If there is a missing corner, the preceding theorem excludes every t below 1.

For coefficients of equal modulus on a full rectangle with n entries, the least eigenvalue -a1 a2 of the partially transposed normalised pure state gives the threshold x/(1+x) with x = n a1 a2, where a1 and a2 are the two largest Schmidt coefficients. By Eq. (41) of Vidal and Tarrach this is also the separability threshold. The theorem here gives the extreme cases for arbitrary moduli and phases and does not give a closed form in between.

For two qubits the criterion for the value 1 is known. Huang and Zhu (Phys. Rev. A 76, 062322, 2007), as reported by Fanchini, Mendonça and Napolitano (arXiv:0810.5739), show that entanglement ends in finite time under independent dephasing exactly when the initial density matrix has no zero on its diagonal. For an entangled pure vector of two qubits a zero coefficient is a missing corner.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose.dephasedPure`
- Truth anchor: `D5/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose.exists_ppt_threshold`
- Truth anchor: `D5/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose.missing_corner_not_ppt`
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/Bipartite](../AbsolutePPT/Bipartite.md)
