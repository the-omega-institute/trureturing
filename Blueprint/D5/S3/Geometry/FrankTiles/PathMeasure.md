# A labelled path probability from spectral weights

## Abstract

Finite transition kernels and exponentially controlled probabilities on signed paths.

**Theorem 1.1 (Markov law and exponential cylinder bound).**

Lean statement: `D5/S3/Geometry/FrankTiles/PathMeasure.exists_signedPath_probability_of_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PathMeasure.exists_signedPath_probability_of_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Fix k, initial signed displacement s and a finite state set S. Let W be nonnegative on all integers with W(s)>0, bounded above by B, and with its positive support inside S. Assume r>0 and r W(t) ≤ the sum of W(3t+b-a) over the nine ordered digit pairs for every integer t. There is a probability on SignedPath(k,s,S) whose mass on every length-n labelled cylinder is at most (B/W(s))·r^(-n).

At a positive-weight state, assign each labelled edge probability proportional to the weight of its signed successor. The lower row inequality makes the denominator at least r W(t). The one-step bound telescopes to W(t_n)/W(s)·r^(-n). The finite history recursion for the Ionescu–Tulcea law proves this for actual finite-prefix events. With probability one all visited states have positive weight. Restrict to the full-measure event and map its labels to actual signed paths. On a positive Perron block the row inequality is an equality.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/PathMeasure.exists_signedPath_probability_of_weight`
- Dependency: [D5/S3/Geometry/FrankTiles/SignedPaths](SignedPaths.md)
