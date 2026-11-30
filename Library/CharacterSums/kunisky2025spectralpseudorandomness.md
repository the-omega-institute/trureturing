---
bibkey: kunisky2025spectralpseudorandomness
authors: Dmitriy Kunisky
year: 2025
title: 'Spectral pseudorandomness and the road to improved clique number bounds for Paley graphs'
doi: null
url: https://arxiv.org/abs/2303.16475
claim: 'Conjecture 1.14 asks for cancellation beyond the Gram operator-norm bound in necklace character sums with bounded anchor union.'
strata_touched:
  - D5/S3/Arith/CharacterSums/QuadraticCharacterGram
license: citation-only
triage: anchor
---

# Two-anchor necklace character sums

For fixed length $k$, Conjecture 1.14 requires $o(p^{k/2+1})$ uniformly
over nonempty vertex masks with bounded anchor union. The paper proves
the one-anchor case. Appendix B.1 treats the repeated two-element mask.
The quadratic character correlation identity supplies the matrix
operator-norm bound and controls exceptional coordinates.
[Conjecture 1.14](https://arxiv.org/html/2303.16475#S1.Thmtheorem14)

An independently reviewed analytic argument obtains $O_k(p^{(k+1)/2})$
for two anchors when some mask occupies all but at most four positions.
It gives the entire two-anchor bound through length seven. The proof
splits four exceptional positions into two paths. Their Katz middle
convolutions have opposite inertia eigenvalue majorities after the
endpoint twist, giving geometric cancellation in the correlation.
The general two-anchor conjecture remains open, starting with the
length-eight multiplicities $(3,3,2)$.
[Proof and request #1007](https://github.com/the-omega-institute/trureturing-requests/issues/1007)
