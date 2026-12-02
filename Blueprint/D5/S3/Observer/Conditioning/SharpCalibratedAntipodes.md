# The sharp two-setting antipodal gap

## Abstract

How far apart are the two registered antipodal readings at their least separated direction?

Write the half-angle direction in homogeneous coordinates (u,v) and define d(u,v)=|120uv|/(225u²+289v²). The second setting uses (7u−24v,24u+7v). For a finite chart argument p=t use (1,t), and for p=∞ use (0,1). Let G(p) be the larger of the two d values. Both denominators stay positive because the input represents a direction and the second setting has determinant 625. These formulas retain the two detector settings used to distinguish the antipodal pair.

**Theorem 1.1 (The exact chart-wide minimum is attained).**

$$\forall p, m \le G(p) \land \exists t, G(t) = m, m = \frac{140}{\sqrt{4581161}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/SharpCalibratedAntipodes.sharp_pair_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The threshold m is positive. For a positive denominator b, the inequality |a|/b≥m is equivalent to 4581161a²−19600b²≥0. At a finite chart coordinate t put Q=2023t²+12336t−1575, R=2023t²−12336t−1575 and W=2880521t²+5292144t−3160521. The two cleared threshold differences factor as −400QR and 250000QW. At least one is nonnegative for every real t.

For t≤−3 the quantities R and W are nonnegative. For −3≤t≤−1/4 one has Q≤0 and R≥0. On [−1/4,0] one has Q≤0 and W≤0. On [0,1/4] one has R≤0 and W≤0. For 1/4≤t≤2 one has Q≥0 and R≤0, and for t≥2 both Q and W are nonnegative. In the two intervals where the sign of Q varies, its sign selects the required product. At t=∞ the second setting already clears the bound. The pole of the second setting at t=7/24 also remains within the homogeneous formula.

Take t=(−6168+3√4581161)/2023. Then Q=0, so both threshold differences vanish. Both denominators and m are positive, hence both unsigned gaps equal m. In the corresponding angular model d is the antipodal absolute label difference at one transverse prime-five setting. Passing from this antipodal minimum to a bound for all positive-length chords also uses the fixed-midpoint secant result. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7356514264 https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7357440793

## References

- Truth anchor: `D5/S3/Observer/Conditioning/SharpCalibratedAntipodes.sharp_pair_gap`
