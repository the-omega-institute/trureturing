# Signed Gaussian rotor counts from a single throat reading

## Abstract

Can one unsigned plane reading distinguish independent reversals of prime rotors?

Fix finitely many Gaussian elements πⱼ. Assume each πⱼ is prime. Conjugation is a Gaussian ring automorphism, so each conjugate is also prime. Assume the πⱼ are pairwise nonassociate and no πᵢ is associated to any conjugate πⱼ, including its own. Here associates differ by multiplication by a Gaussian unit. Choosing one factor above each of several distinct odd rational primes that split in the Gaussian integers is one way to obtain such a menu. The integer at port j records forward turns minus backward turns. Either order of commuting turns gives the same phase.

**Theorem 1.1 (The exact fibre consists of a signed count vector and its reversal).**

$$F(n) = F(m) \Leftrightarrow n = m \lor n = -m$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/SplitRotorReversal.same_throat_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Form C(n) by using πⱼ to the positive part of each count and its conjugate to the negative part. Reversing all signs conjugates C. Thus z(n)=C(n)/C(−n) has unit modulus and equals the product of the unit complex ratios (πⱼ/conjugate πⱼ) raised to their signed counts. Set F(n)=1/2+|Re(z(n)) Im(z(n))|. This is the symmetric throat fidelity of the two plane component magnitudes, including the axes. For x+iy on the unit circle, Re((x+iy)⁴)=1−8x²y². Equal readings consequently give equal real parts for the two unit fourth powers. Their imaginary parts must agree or be negatives, so the fourth powers coincide directly or after conjugation.

If the fourth powers agree directly, clearing the two nonzero Gaussian denominators gives C(n)⁴C(−m)⁴=C(m)⁴C(−n)⁴. The multiplicity of πⱼ in C(n) is exactly the positive part of nⱼ. The separated prime hypotheses exclude contributions from the other ports and from the conjugate. Taking this multiplicity on both sides yields nⱼ=mⱼ for every j. In the conjugate case the same argument gives nⱼ=−mⱼ for every j. A simultaneous reversal always preserves F because conjugation changes only the sign of the imaginary part. The zero vector is its own reversal.

For the chosen factors 1+2i and 2+3i, the readings at counts (1,1) and (1,−1) are respectively 7921/8450 and 6241/8450. The vector (−1,−1) again reads 7921/8450. A common mount and the specific symmetric two-component measurement give the physical interpretation in the coaxial example. The theorem uses exact real equality. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7356430763

## References

- Truth anchor: `D5/S3/Observer/Conditioning/SplitRotorReversal.same_throat_iff`
