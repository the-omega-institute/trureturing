# Fixed-count Grover rotation on an angle band

## Abstract

Exact worst-case success and rational schedule selection for a fixed Grover iteration count.

Chapter 15.1 chooses a single natural iteration count n for every real angle in the closed band centered at theta0 with half-width h. The band has positive half-width and lies strictly between zero and pi/2. The phase multiplier d is 2n+1.

For the chapter's source operators U=CJ and good projection P, uniform_operator_rotation in CoherentUniformAmplification supplies the good coefficient sin(d theta) at theta=arcsin(sqrt(p)), where p is the scalar success Gram coefficient of PU. The good projection fixes W and annihilates B. Since W is an isometry, the success Gram after n iterations has scalar coefficient sin(d theta)^2. Boyer et al. give this pointwise law in Section 3 and study randomized counts in Section 4. Diao studies exactness at a known rational marked fraction. Zhu et al. choose matching phases for Grover–Long search under marked-fraction uncertainty.

**Theorem 1.1 (The clipped radius and an attaining angle).**

Lean statement: `D5/S3/Quantum/Dynamics/GroverBandMinimax.attained_band_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverBandMinimax.attained_band_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gilles Brassard; Peter Høyer; Michele Mosca; Alain Tapp (2002). *Quantum Amplitude Amplification and Estimation*. URL: <https://arxiv.org/abs/quant-ph/0005055>.

*Acknowledgement.* Michel Boyer, Gilles Brassard, Peter Høyer, Alain Tapp (1998). *Tight Bounds on Quantum Searching*. URL: <https://arxiv.org/abs/quant-ph/9605034>.

*Acknowledgement.* Zijian Diao (2010). *Exactness of the Original Grover Search Algorithm*. DOI: [10.1103/PhysRevA.82.044301](https://doi.org/10.1103/PhysRevA.82.044301). URL: <https://arxiv.org/abs/1010.3652>.

*Acknowledgement.* Yuanye Zhu, Zeguo Wang, Bao Yan, Shijie Wei (2021). *Robust Quantum Search with Uncertain Number of Target States*. DOI: [10.3390/e23121649](https://doi.org/10.3390/e23121649). URL: <https://pmc.ncbi.nlm.nih.gov/articles/PMC8700126/>.

*Commentary.*

For any positive natural d and any nonnegative half-width, round d theta0 / pi - 1/2 to select the nearest peak a of the form pi/2 + k pi. Its angular distance from d theta0 is delta. Every angle in the band has success at least cos(min(pi/2, delta + d h))^2. The witness moves from theta0 away from a, to the right if d theta0 is at or above a. Its displacement has magnitude min(h, (pi/2 - delta)/d). This gives the farther endpoint whenever the enlarged radius is at most pi/2 and the outward adjacent zero whenever the enlarged radius is at least pi/2. The choices coincide at the clipping seam.

**Theorem 1.2 (Least absolute residues give the peak deviations).**

Lean statement: `D5/S3/Quantum/Dynamics/GroverBandMinimax.rational_deviation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverBandMinimax.rational_deviation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At theta0=p pi/(2q) with p odd and q positive, write d=q-2m with 2m at most q. The deviation is pi R_m/q, where R_m is the smaller of mp modulo q and q minus that residue. The nominal multiplier q has zero deviation.

**Theorem 1.3 (All optimal schedules come from a finite affine comparison).**

Lean statement: `D5/S3/Quantum/Dynamics/GroverBandMinimax.optimal_iff_affine_minimizer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverBandMinimax.optimal_iff_affine_minimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd p and q and an admissible band, every maximizing odd d equals q-2m for some m between zero and M=(q-1)/2. If qh is below pi/2, q strictly beats every larger multiplier. If qh reaches pi/2, each larger multiplier reaches zero and d=1 has a positive guarantee. Over the remaining schedules the exact maximizers minimize R_m - 2qhm/pi. The positive guarantee for d=1 ensures that an optimum has radius strictly below the clip.

**Theorem 1.4 (The signed modular inverse gives the critical width).**

Lean statement: `D5/S3/Quantum/Dynamics/GroverBandMinimax.critical_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverBandMinimax.critical_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd q at least three and p coprime to q, there is a unique b in [1,M] with bp congruent to 1 or -1 modulo q. For every m between zero and M, m is at most b R_m, with equality exactly when b divides m. The width pi/(2qb) is pi/2 times the minimum absolute difference between p/q and k/m over all integer k and positive denominators m at most M. Rounding bp/q supplies an attaining numerator at denominator b.

**Theorem 1.5 (Unique optimum below the threshold and all ties at equality).**

Lean statement: `D5/S3/Quantum/Dynamics/GroverBandMinimax.critical_schedule`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverBandMinimax.critical_schedule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an admissible band below pi/(2qb), the only maximizer is q. At equality the maximizers are all q-2jb with 0 <= j <= floor(M/b). Above equality q loses. With p=1, b=1 and the critical width is the excluded lower-endpoint boundary. With p=3 and q=5, b=2 and the crossover is pi/20. The sole maximizers below and above are 5 and 1 respectively, and both maximize at the seam.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/GroverBandMinimax.attained_band_minimum`
- Truth anchor: `D5/S3/Quantum/Dynamics/GroverBandMinimax.critical_denominator`
- Truth anchor: `D5/S3/Quantum/Dynamics/GroverBandMinimax.critical_schedule`
- Truth anchor: `D5/S3/Quantum/Dynamics/GroverBandMinimax.optimal_iff_affine_minimizer`
- Truth anchor: `D5/S3/Quantum/Dynamics/GroverBandMinimax.rational_deviation`
