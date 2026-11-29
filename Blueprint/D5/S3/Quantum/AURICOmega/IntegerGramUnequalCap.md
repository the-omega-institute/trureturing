# Three probes with unequal coordinate caps

## Abstract

Which unequal channel limits expose a negative Gram sum?

**Theorem 1.1 (All third weights from three measured triples).**

Lean statement: `D5/S3/Quantum/AURICOmega/IntegerGramUnequalCap.integer_gram_unequal_cap_nonneg_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/IntegerGramUnequalCap.integer_gram_unequal_cap_nonneg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consider a unit-diagonal three-point table with first mutual reading one. Order the readings x ≥ y in a linearly ordered commutative ring, keeping each channel with its own nonnegative integer cap P or Q. At least one cap is positive. Let d = x − y, t = min(P,Q), u = min(P,Q+1), and v = min(Q,P+1). All integer triples with |p| ≤ P and |q| ≤ Q pass, for every third weight r, exactly when 2td ≤ 1, ud ≤ 1 − y, and vd ≤ 1 + x.

At third weight one the three admissible pairs (−t,t), (−u,u−1) and (1−v,v) measure the three inequalities. Conversely, reverse all signs to take r nonnegative. At p+q=0 the first bound pays for the cross term. At p+q=−n with n ≥ 1, p is at least −min(P,Q+n), hence at least −nu. Completing the square leaves a nonnegative term by the second inequality. At p+q=n, q is at most min(Q,P+n) ≤ nv, and the third inequality applies.

In Omega Math chapter 1 section 1.3 the pair x=3/4, y=1/4 passes at (P,Q)=(1,2). At (P,Q)=(2,1) the weights (−2,1,1) give −1/2. When one cap vanishes only the other channel's reading is measured. At P=Q=0 all triples allowed by the first two caps give the square r², including at readings where the displayed inequalities fail.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/IntegerGramUnequalCap.integer_gram_unequal_cap_nonneg_iff`
