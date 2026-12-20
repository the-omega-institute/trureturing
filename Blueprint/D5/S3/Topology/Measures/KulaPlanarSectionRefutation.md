# A planar achievement section outside the class of P-sums

## Abstract

A planar achievement section contains an isolated zero together with a closed interval.

Question 6.1 of Kula and Nowakowski asks whether a horizontal zero section of a planar absolutely convergent series can fail to be a set of P-sums. Problem 26 of Głąb and Prus-Wiśniowski asks whether every vertical section is a set of P-sums. Interchanging the two coordinates interchanges the section orientations.

**Definition 1.1 (Actual planar achievement set).**

$$\begin{aligned}\forall (x : \mathbb{N} \to \mathbb{R}), \forall (y : \mathbb{N} \to \mathbb{R}), \\\operatorname{achievement}\left(x, y\right) = \{p : \mathbb{R}\times\mathbb{R} \mid \exists (A : \operatorname{Set}\left(\mathbb{N}\right)), \operatorname{HasSum}\left((n : A) \mapsto \operatorname{x}\left(\operatorname{val}\left(n\right)\right), \operatorname{fst}\left(p\right)\right) \land \operatorname{HasSum}\left((n : A) \mapsto \operatorname{y}\left(\operatorname{val}\left(n\right)\right), \operatorname{snd}\left(p\right)\right)\}\end{aligned}$$

*Formalization.* `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.achievement` (`✓ std3`).

*Citation.* Mateusz Kula and Piotr Nowakowski (2024). *Achievement Sets of Series in ℝ²*. DOI: [10.1007/s00025-024-02239-8](https://doi.org/10.1007/s00025-024-02239-8). URL: <https://arxiv.org/abs/2312.08155v1>.

*Commentary.*

For every x y : ℕ → ℝ, achievement x y : Set (ℝ × ℝ) consists of every pair p with a single set A : Set ℕ such that HasSum (fun n : A => x n.val) p.1 and HasSum (fun n : A => y n.val) p.2. Arbitrary subsets of natural indices include empty, finite and infinite selections. Under absolute summability, the subtype sums agree with the source's Boolean indicator sums.

**Definition 1.2 (Sets of P-sums).**

$$\begin{aligned}\forall (S : \operatorname{Set}\left(\mathbb{R}\right)), \operatorname{IsPSums}\left(S\right) \Leftrightarrow \exists (P : \operatorname{Finset}\left(\mathbb{R}\right)), \exists (a : \mathbb{N} \to \mathbb{R}), \\\operatorname{Summable}\left((n : \mathbb{N}) \mapsto \lvert\operatorname{a}\left(n\right)\rvert\right) \land (\forall (n : \mathbb{N}), \lvert\operatorname{a}\left(n+1\right)\rvert \le \lvert\operatorname{a}\left(n\right)\rvert \land 0 < \lvert\operatorname{a}\left(n+1\right)\rvert) \land \\S = \{z : \mathbb{R} \mid \exists (d : \mathbb{N} \to \mathbb{R}), (\forall (n : \mathbb{N}), \operatorname{d}\left(n\right) \in P) \land \operatorname{HasSum}\left((n : \mathbb{N}) \mapsto \operatorname{d}\left(n\right) \operatorname{a}\left(n\right), z\right)\}\end{aligned}$$

*Formalization.* `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.IsPSums` (`✓ std3`).

*Citation.* Mateusz Kula and Piotr Nowakowski (2024). *Achievement Sets of Series in ℝ²*. DOI: [10.1007/s00025-024-02239-8](https://doi.org/10.1007/s00025-024-02239-8). URL: <https://arxiv.org/abs/2312.08155v1>.

*Commentary.*

The finite alphabet P consists of real digits. The absolute values of the coefficients are summable, weakly decreasing and strictly positive at every successor. Every function d : ℕ → ℝ whose values lie in P is an allowed independent digit choice. The defining HasSum uses its actual convergent weighted series. Finite P supplies a uniform bound on the digit magnitudes, so absolute summability of a ensures convergence for every such function.

**Definition 1.3 (Universal vertical section proposition).**

$$claim \Leftrightarrow \begin{aligned}\forall (x : \mathbb{N} \to \mathbb{R}), \forall (y : \mathbb{N} \to \mathbb{R}), \\\operatorname{Summable}\left((n : \mathbb{N}) \mapsto \lvert\operatorname{x}\left(n\right)\rvert\right) \Rightarrow \operatorname{Summable}\left((n : \mathbb{N}) \mapsto \lvert\operatorname{y}\left(n\right)\rvert\right) \Rightarrow \\\forall (c : \mathbb{R}), \operatorname{IsPSums}\left(\{z : \mathbb{R} \mid (c, z) \in \operatorname{achievement}\left(x, y\right)\}\right)\end{aligned}$$

*Formalization.* `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.claim` (`✓ std3`).

*Citation.* Szymon Głąb and Franciszek Prus-Wiśniowski (2025). *Achievement sets — current results and open problems*. URL: <https://arxiv.org/abs/2512.17285v1>.

*Commentary.*

The closed proposition claim quantifies over all coordinate sequences with separately summable absolute values and all real section levels c. It asserts IsPSums {z | (c, z) ∈ achievement x y}. This is the vertical-section question in Problem 26.

**Theorem 1.4 (A vertical section refutes the universal proposition).**

$$\neg (\begin{aligned}\forall (x : \mathbb{N} \to \mathbb{R}), \forall (y : \mathbb{N} \to \mathbb{R}), \\\operatorname{Summable}\left((n : \mathbb{N}) \mapsto \lvert\operatorname{x}\left(n\right)\rvert\right) \Rightarrow \operatorname{Summable}\left((n : \mathbb{N}) \mapsto \lvert\operatorname{y}\left(n\right)\rvert\right) \Rightarrow \\\forall (c : \mathbb{R}), \operatorname{IsPSums}\left(\{z : \mathbb{R} \mid (c, z) \in \operatorname{achievement}\left(x, y\right)\}\right)\end{aligned})$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/glab-2025-planar-section-psums` (refuted) by `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"glab-2025-planar-section-psums","declaration_gid":"D5/S3/Topology/Measures/KulaPlanarSectionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mateusz Kula and Piotr Nowakowski (2024). *Achievement Sets of Series in ℝ²*. DOI: [10.1007/s00025-024-02239-8](https://doi.org/10.1007/s00025-024-02239-8). URL: <https://arxiv.org/abs/2312.08155v1>.

*Acknowledgement.* Szymon Głąb and Franciszek Prus-Wiśniowski (2025). *Achievement sets — current results and open problems*. URL: <https://arxiv.org/abs/2512.17285v1>.

*Acknowledgement.* J. E. Nymann and Ricardo A. Sáenz (1997). *The topological structure of the set of P-sums of a sequence*. DOI: [10.5486/pmd.1997.1808](https://doi.org/10.5486/pmd.1997.1808). URL: <https://publi.math.unideb.hu/paper/369/download/>.

*Commentary.*

Use q(n) = 2^(-(n+1)) for n ≥ 0. The sequence (x,y) has head (1,−1) followed by the pair (q(n),q(n)) and (0,q(n)) at positions 2n+1 and 2n+2 in zero-based indexing. Both coordinate series are absolutely summable.

The same section can also be derived from Kula and Nowakowski's §3, Example 1(b) with n = m = 1. Their unit-square series with the two prepended terms (1,1) and (−1,1) has achievement set consisting of four translates of the unit square. Apply their linear-image construction with F(u,v) = (v,2u+v). The line 2u+v = 0 meets the original square at the origin and the square shifted by (−1,1) in the segment u = −v/2 for 1 ≤ v ≤ 2. The other squares lie strictly on the positive side. The resulting horizontal zero section is {0} ∪ [1,2].

For every subset A, the proof regroups the two actual subtype sums into the head term and dyadic pairs. The first-coordinate tail lies in [0,1] and is bounded above by the nonnegative second-coordinate tail. If the head is absent and the second coordinate is zero, these inequalities force the first coordinate to equal zero. If the head is present, the first coordinate lies in [1,2].

The empty subset yields (0,0). For each z ∈ [1,2], Real.ofDigits_SurjOn supplies binary digits for z−1, including both endpoints. The subset includes the head and exactly one of each dyadic pair, choosing the first position for digit one and the second for digit zero. The second-coordinate tail is the sum of q, equal to one. The first-coordinate tail is z−1. The kernel-checked horizontal_section equality is therefore {z | (z,0) ∈ achievement x y} = {0} ∪ [1,2]. The proof vertical_swap interchanges the two HasSum witnesses on the same subset and obtains the same vertical section for achievement y x.

The no-isolated-points argument is that of Nymann–Sáenz, The topological structure of the set of P-sums of a sequence, Theorem 2.3, p. 308 (DOI 10.5486/pmd.1997.1808). Their perfectness theorem uses at least two distinct digits and the source's nonzero, ordered coefficient magnitudes. Suppose the interval together with zero had a finite independent-digit presentation. The representations of zero and one ensure the alphabet is nonempty and has two distinct digits. If nonzero coefficients occur arbitrarily late, absolute summability and a uniform finite alphabet bound allow a single changed digit at a sufficiently late nonzero coefficient. Mathlib's HasSum.update provides the new convergent sum, which differs from zero by a nonzero amount of absolute value less than one, contradicting the section equality. If the coefficients eventually vanish, every sum is determined by a finite prefix of digits from a finite alphabet. The resulting finite range cannot contain [1,2]. Thus even arbitrary ordering and zero coefficients cannot produce the section.

The theorem result : ¬ claim gives a negative answer to Problem 26. Its horizontal witness gives an affirmative answer to Question 6.1.

## References

- Truth anchor: `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.IsPSums`
- Truth anchor: `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.achievement`
- Truth anchor: `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.claim`
- Truth anchor: `D5/S3/Topology/Measures/KulaPlanarSectionRefutation.result`
