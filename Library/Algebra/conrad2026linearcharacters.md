---
bibkey: conrad2026linearcharacters
authors: Keith Conrad
year: 2026
title: "Linear independence of characters"
doi: null
url: https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf
claim: "Hilbert's Theorem 90 for a cyclic extension: an element has norm one exactly when it is the quotient of the conjugate of a nonzero element by that element. For the Gaussian rationals this parametrizes the rational points of the unit circle."
strata_touched:
  - D5/S3/Algebra/QuadraticCayleyTorus
  - D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw
license: citation-only
triage: anchor
---

# Hilbert's Theorem 90 for cyclic extensions

Section 4, Theorem 4.1, states that in a cyclic extension L/K with generator σ an element α has norm one if and only if α = σ(β)/β for some nonzero β. The same section applies the theorem to the Gaussian rationals and obtains the rational points (m² - n², -2mn)/(m² + n²) of the unit circle.

For a quadratic field extension, replacing β by its inverse gives the surjectivity of the map z / star z in the Lean module. The module works with the algebra of basis 1, ω and ω² = a + bω over any field, so it also contains the split algebra, the inseparable extensions and the algebras with nilpotents, which Theorem 4.1 does not treat. The kernel, the range and the behaviour at discriminant zero are proved in the module by direct computation. The surjectivity at nonzero discriminant is classical and no priority is claimed for it.

The module CayleyGroupLaw uses the application to the Gaussian rationals as the source of the statement that every rational point of the unit circle is attained. Its proof comes from the OmegaMath library, by the pair (b, n + a) for the point (a/n, b/n).

The year denotes the PDF creation metadata rather than a first publication.

## Verified locator

- URL: https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf
- Locator: Section 4, Theorem 4.1, PDF page 7.
- Locator: Section 4, application to the Gaussian rationals, PDF pages 8 and 9.
