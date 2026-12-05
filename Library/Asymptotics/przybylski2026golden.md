---
bibkey: przybylski2026golden
authors: Michał Przybylski
year: 2026
title: "The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum"
doi: 10.48550/arXiv.2611.00973
url: https://arxiv.org/html/2611.00973v3#Thmquestion3
claim: "Proposition 6.11 bounds the inclusion length of the real sup-norm almost periods by constants times the inverse tolerance. Section 8.8, Question 3 asks whether the normalized inclusion length converges at scale u=1."
strata_touched:
  - D5/S1/Phase/Basic
  - D5/S1/Phase/ThreeGap/Main
  - D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap
  - D5/S3/Fourier/GoldenInclusion/TransverseWindow
  - D5/S3/Fourier/GoldenInclusion/CosineTranslation
  - D5/S3/Fourier/GoldenInclusion/CosineLocalModel
  - D5/S3/Fourier/GoldenInclusion/NormalizedLimit
license: CC-BY-4.0
triage: anchor
---

# Przybylski’s golden cosine sum and inclusion length

## Verified locator

DOI: 10.48550/arXiv.2611.00973

URL: https://arxiv.org/html/2611.00973v3#Thmquestion3

The arXiv record dates v3 to 14 November 2026 and gives the CC BY 4.0 license. Question 3 is in §8.8. Definition 2.9 fixes the almost-period convention, and the definition immediately before Proposition 6.11 fixes the inclusion length. [Version and license](https://arxiv.org/abs/2611.00973v3) · [Definition 2.9](https://arxiv.org/html/2611.00973v3#S2.Thmlemma9) · [Proposition 6.11](https://arxiv.org/html/2611.00973v3#S6.Thmlemma11)

## Source statement and scope

Proposition 6.2 gives the four-frequency expansion and product formula for the six cosine terms associated with the positive differences of a golden quadruple. At $u=1$ the frequencies are $1,\varphi,\varphi^2,\varphi^3$ with multiplicities $1,2,2,1$, where $\varphi=(1+\sqrt5)/2$. Their sum is $8\cos^2(\pi\varphi t)\cos^2(\pi\varphi^2t)-2$. Definition 2.9 takes an almost period at $\varepsilon>0$ to be any real $\tau$ with $\sup_{t\in\mathbb R}|C_S(t+\tau)-C_S(t)|\le\varepsilon$. Lemma 6.3 gives relative density for trigonometric polynomials. The inclusion length takes the infimum of positive lengths for which every closed interval of that length contains such a real translation. For $0<\varepsilon\le1/2$, Proposition 6.11 gives

$$
\frac{\sqrt2}{3\varphi^2u\varepsilon}\le L(\varepsilon)
\le\frac1u\left(\frac{6\pi\varphi^3}{\varepsilon}+1\right)
$$

at positive scale $u$, using Fibonacci displacements and Cassini’s identity in the covering argument. Question 3 asks whether $\lim_{\varepsilon\downarrow0}\varepsilon L(\varepsilon)$ exists at $u=1$ and asks its value if it exists. [Proposition 6.2](https://arxiv.org/html/2611.00973v3#S6.Thmlemma2) · [Lemma 6.3](https://arxiv.org/html/2611.00973v3#S6.Thmlemma3) · [Proposition 6.11](https://arxiv.org/html/2611.00973v3#S6.Thmlemma11) · [Question 3](https://arxiv.org/html/2611.00973v3#Thmquestion3)

Lemma 6.6 gives density of the real line $(ut,\varphi ut)$ on the unit torus for every $u>0$. Remark 6.7 gives both the four-character sum and the product of cosine squares for the torus observable $\Gamma$, with $C_S(t)=\Gamma(ut,\varphi ut)$. Proposition 6.8 uses the torus supremum for the shifts $F_n/u$ with $n\ge1$ and gives their sharp errors and asymptotics. The repository’s all-shift identity at $u=1$ applies the same density argument to the continuous difference $|\Gamma(z+h)-\Gamma(z)|$ for $h=(\tau,\varphi\tau)$ at arbitrary real $\tau$. [Lemma 6.6](https://arxiv.org/html/2611.00973v3#S6.Thmlemma6) · [Remark 6.7](https://arxiv.org/html/2611.00973v3#S6.Thmlemma7) · [Proposition 6.8](https://arxiv.org/html/2611.00973v3#S6.Thmlemma8)

## Companion formalization and related results

The v3 Zenodo companion includes `lean_formalisation.zip`. In `GoldenDifference`, `cosine_closed_form` gives the real-time product formula at positive scale, and `cosine_rectangle` gives the trigonometric identity underlying the torus sum. The companion also proves `cosine_eq_six_iff`, `cosine_not_periodic`, `fibonacci_error`, and `fibonacci_almost_period`. The last theorem bounds the translation error uniformly in real evaluation time for the specified Fibonacci shifts. The examined archive has no inclusion-length or Question 3 declaration. [Versioned Zenodo record](https://doi.org/10.5281/zenodo.24218579)

The classical circle-gap and integer-return setting appears in Slater’s *Gaps and steps for the sequence \(n\theta\bmod1\)*. Anikushin’s inclusion-length estimates give growth exponents and bounds for quasiperiodic almost periods. [Slater](https://doi.org/10.1017/S0305004100042195) · [Anikushin on inclusion length](https://arxiv.org/abs/1710.03052)

For Question 3 at $u=1$, `cosine_normalized_no_limit` proves that $\varepsilon L(\varepsilon)$ has no real limit as positive tolerances tend to zero. The proof compares the real closed-interval inclusion length with the exact integer return gaps of two golden rotation windows. `cosine_normalized_distinct_subsequence_limits` gives two distinct limits using the same attained positive transverse minimum $\kappa$. Both theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The dossier gives the constants and an optional unverified radical formula for $\kappa$. [NormalizedLimit.lean](../../D5/S3/Fourier/GoldenInclusion/NormalizedLimit.lean) · [Problem dossier](../../Problems/przybylski-2026-golden-inclusion-length.md)
