# Three-frequency bounds for constrained all-pass poles

## Abstract

How many calibrated poles can match three logarithmic phase slopes?

**Definition 1.1 (Allowed resonances).**

Lean statement: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.Pole`

*Formalization.* `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.Pole` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John B. Garnett (2007). *Bounded Analytic Functions*. DOI: [10.1007/0-387-49763-3](https://doi.org/10.1007/0-387-49763-3). URL: <https://link.springer.com/book/10.1007/0-387-49763-3>.

*Commentary.*

Each factor carries a pole at −t+ip with t≥0 and p>0. A list counts poles with multiplicity. The reference frequency is one. A physical application needs independent calibration of these pole positions, total pole count and any direct delay. The ordinary finite Blaschke factorization supplies the analytic background.

**Definition 1.2 (Single-factor phase slope).**

Lean statement: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.delay`

*Formalization.* `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.delay` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positive frequency x, differentiating the phase of (x+t+ip)/(x+t−ip) gives the negative log-frequency slope 2px/((x+t)²+p²). The Lean input is this real rational observable. The complex factor interpretation is the written logarithmic derivative.

**Definition 1.3 (Three readings of one pole list).**

Lean statement: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.reading`

*Formalization.* `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.reading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the same individual slopes at 4/5, 1 and 5/4. Independent poles at the same position contribute with multiplicity.

**Definition 1.4 (Envelope for the outer average).**

Lean statement: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.envelope`

*Formalization.* `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.envelope` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let a be the central reading per pole. The outer mean per pole is at most f(a)=(41/40)a/(1+81a²/1600). Normalize the single pole by D=(1+t)²+p², b=2t/D and m=(1−t²−p²)/D. Then m²=1−a²−2b. The single-pole rational gap is nonnegative because b≥0. Summing the tangent majorant at the actual central mean yields the bound. Four pairs of axial inverse-radius poles can attain it with identical readings at the two outer frequencies.

**Definition 1.5 (Absolute three-reading accuracy).**

Lean statement: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.Fits`

*Formalization.* `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.Fits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A list fits within e when each of its three readings individually lies within e of six. The measurement units are radians per unit natural logarithm of frequency. An experiment must independently bound systematic and sampling errors on all three readings.

**Theorem 1.6 (Attainable envelope and exact minimum pole counts).**

Lean statement: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite list obeys the upper envelope at its central reading. Every positive central mean through one is attainable with equal outer readings and any positive even pole count by pairing p=(1+√(1−a²))/a with 1/p on the imaginary axis. The least count achieving (6,6,6) is nine. Eight axial poles plus a unit-radius ninth pole with central reading z give central total six for pair mean (6−z)/8. The two equal outer totals cross six for z between 1/2 and 3/4. For at most eight poles the least uniform error e lies in [0.01044,0.01045] and satisfies 8f((6+e)/8)=6−e. The proof constructs a simultaneous three-frequency optimizer and bounds every competing list. Repeated poles are allowed. The written sensitivity check for positive real-part poles is given in the experimental companion. This classification concerns finite scalar pole products and calibrated logarithmic group delays.

## References

- Truth anchor: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.Fits`
- Truth anchor: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.Pole`
- Truth anchor: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.delay`
- Truth anchor: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.envelope`
- Truth anchor: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.reading`
- Truth anchor: `D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.sharp`
