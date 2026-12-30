# Finite-time gain from a two-state memory

## Abstract

A reversible bit stage gives positive drift for matching labels and bounds the loss otherwise.

Let B be a finite set of segments with strictly positive probabilities π(b) summing to one. Fix a binary label ℓ on B. The memory bit u takes values in {0,1}. A joint state z = (b,u) belongs to X = B × {0,1} and has tag a(z) = (ℓ(b),u). Write the four tags as 00, 01, 10 and 11.

In this order the energy correction C takes values 1, 1, 0 and 2. The energy is E(z) = −log π(b) + C(a(z)). The symmetric conductance c equals 1/2 on the unordered pairs {00,11} and {01,11}, equals 1/32 on {00,10}, and vanishes elsewhere. For distinct states z,w set Q(z,w) = c(a(z),a(w)) exp(−E(w)). Choose each diagonal entry to make its row sum zero. Symmetry gives detailed balance.

The observer chooses a bit i. Its potential Fᵢ(z) equals C(a(z)) minus three if i = u = 1, and equals C(a(z)) otherwise. The observer’s choice leaves the energy and rates unchanged. With P = exp(tQ), write gain(i,z) for the sum over w of P(z,w)(Fᵢ(w) − Fᵢ(z)).

Fix real numbers 0 < r ≤ 1/2 and q ≥ 1. Require the total π-mass of segments labelled differently from i to be at least r for each bit i. Set t = r/(1000q). Define L(i,z) = tr/300 when ℓ(b) = i and L(i,z) = −3t otherwise. The same stage and time serve every input.

**Theorem 1.1 (Conditional gain at the prescribed interaction time).**

$$\forall i \in Bool,\; \forall z \in X,\; L\left(i, z\right) \le gain\left(i, z\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitGain.actual_gain_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each outgoing rate to (c,v) is at most π(c)/2. Summing over both bits gives exit rate at most one, so K = I + Q is stochastic. When ℓ(b) = i, summing the potential increments weighted by K gives the opposite label’s mass times the corresponding slope in tag order, namely exp(−2)/2 − 1/32, exp(−2)/2, exp(−1)/32, exp(−1)/2. Since e < 3, this increment exceeds r/96.

The identity P = exp(−t) exp(tK) gives the entrywise lower bound exp(−t)(I + tK) by entrywise nonnegativity of every power of K. The remaining row mass is 1 − exp(−t)(1 + t) ≤ t²/2, since its derivative is t exp(−t) ≤ t for nonnegative t. Every potential increment is at least −3, so this remainder costs at most 3t²/2.

For matching labels, t ≤ 1/2000 gives exp(−t) ≥ 1/2. Hence the gain is at least tr/192 − 3t²/2 ≥ tr/300, using 1000t ≤ r. For differing labels retain only exp(−t)I. Its increment is zero and the remaining mass is at most t, giving the bound −3t.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/OneBitGain.actual_gain_lower`
- Dependency: [D5/S3/StatisticalMechanics/FiniteStateWorkPathBound](FiniteStateWorkPathBound.md)
