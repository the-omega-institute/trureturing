---
bibkey: kunisky2025spectralpseudorandomness
authors: Dmitriy Kunisky
year: 2025
title: 'Spectral pseudorandomness and the road to improved clique number bounds for Paley graphs'
doi: 10.1080/10586458.2024.2400182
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
At length eight, the original linear factors define a graphic hyperplane
arrangement with a quadratic sign local system. Over every odd
characteristic, the sign lattice's mod-two Bockstein is the Aomoto
differential. Exact ranks for 100 representatives under the dihedral
and mask symmetries give vanishing through degree six, and through
degree seven for the 25 representatives with multiplicities $(3,3,2)$.
Poincaré duality and Deligne's weight bound give $O(p^{9/2})$ uniformly
at length eight and $O(p^4)$ for the $(3,3,2)$ words. The independent
audit reproduced the rank certificate.
[Length-eight proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1007#issuecomment-7295178592)

At length nine, the four-exception argument handles every word with
a mask occurring at least five times. In the remaining 124 orbits,
the same exact rank computation gives vanishing through degree seven.
Duality in dimension nine and the weight bound give $O(p^5)$ for
all masks, with a power saving over $p^{11/2}$. Arbitrary length
and Lean formalization remain open.
[Length-nine proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1007#issuecomment-7296034160)
