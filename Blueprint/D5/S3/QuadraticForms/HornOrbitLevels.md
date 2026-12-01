# Every positive Parrilo level on the Horn orbit

## Abstract

Rational scalings on the unshifted Horn orbit attain every positive Parrilo SOS level.

The cone `D5/S3/QuadraticForms/ParriloHierarchy.K` at level k and dimension n consists of all real symmetric n-by-n matrices M for which the polynomial below is a finite sum of squares of real polynomials in the indeterminates x. The sums run over all indices and all ordered pairs, respectively.

$$
(\sum_{i} \left(x_{i}\right)^{2})^{k} (\sum_{i,j} M_{ij} \left(x_{i}\right)^{2} \left(x_{j}\right)^{2})
$$

**Theorem 1.1 (A rational Horn scaling of each minimal level).**

$$\forall r \in \mathbb{N}, 1 \leq r \implies \exists t \in \mathbb{Q}, 1 \leq t \land M(t) \in \left(K_{5}\right)^{r} \land \neg (M(t) \in \left(K_{5}\right)^{r-1})$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/HornOrbitLevels.result` (`✓ std3`). ∎

*Resolves.* `Problems/shen-zhong-2026-horn-orbit-entry-levels` (proved) by `D5/S3/QuadraticForms/HornOrbitLevels.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"shen-zhong-2026-horn-orbit-entry-levels","declaration_gid":"D5/S3/QuadraticForms/HornOrbitLevels.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jiachen Shen and Hui Zhong (2026). *Explicit Separators for Consecutive Levels of Parrilo's Sum-of-Squares Hierarchy over the Copositive Cone*. DOI: [10.48550/arXiv.2608.27743](https://doi.org/10.48550/arXiv.2608.27743). URL: <https://arxiv.org/abs/2608.27743v1>.

*Commentary.*

On Fin(5), H has diagonal entries one, entries minus one on the undirected cycle edges, and entries one on the other pairs. For t at least one, D(t) is diagonal with first entry 1/t and four remaining entries one. The matrix M(t) is D(t) H D(t), and t is coerced to the reals in M(t). This is the orbit existence question from Shen and Zhong, arXiv:2608.27743v1, Section 15, first question, with the stronger restriction to a single ray and rational parameters.

Rescaling one variable puts t on the first squared variable of the multiplier. The weighted Horn identity behind Laurent and Vargas's level-one characterization and Schweighofer and Vargas's Lemma 33 gives certificates for the sum of squares of the variables and for that sum plus the first squared variable, each multiplied by the Horn quartic. A difference-of-powers identity then allows a positive increase in t after adding one level.

At a fixed level the feasible parameters form a closed initial interval. Unboundedness would concentrate the normalized multiplier on the first variable. Fixed-degree SOS closedness and Reznick's square-factor cancellation would then make the Horn quartic a sum of squares, contradicting the constraints from its zeros on the odd cycle. This is the scaling obstruction underlying Dickinson, Dür, Gijben and Hildebrand's diagonal-orbit result. The interval endpoints strictly increase, so rational density gives a witness between successive endpoints. The unscaled Horn matrix gives the level-one witness.

**Theorem 1.2 (Strict adjacent inclusions in every dimension at least five).**

$$\forall n, r \in \mathbb{N}, 5 \leq n \implies (\left(K_{n}\right)^{r} \subseteq \left(K_{n}\right)^{r+1} \land \left(K_{n}\right)^{r} \neq \left(K_{n}\right)^{r+1})$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/HornOrbitLevels.adjacent_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aabhas Gulati, Ion Nechita and Sang-Jun Park (2025). *Positive maps and extendibility hierarchies from copositive matrices*. DOI: [10.48550/arXiv.2509.15201](https://doi.org/10.48550/arXiv.2509.15201).

*Commentary.*

This gives Question 8.21 of Gulati, Nechita and Park, arXiv:2509.15201v4, for every level at least one, and includes the classical level-zero step. Multiplication by the sum of squares of the variables gives nesting. Duplicating coordinates replaces each squared variable by the sum of the squared variables in its fiber. The even-form SOS representation gives membership after duplication. Keeping one variable in each fiber recovers the original polynomial and transfers exclusion at the lower level.

## References

- Truth anchor: `D5/S3/QuadraticForms/HornOrbitLevels.adjacent_strict`
- Truth anchor: `D5/S3/QuadraticForms/HornOrbitLevels.result`
- Truth anchor: `D5/S3/QuadraticForms/ParriloHierarchy.K`
- Dependency: [D5/S3/QuadraticForms/ParriloHierarchy](ParriloHierarchy.md)
