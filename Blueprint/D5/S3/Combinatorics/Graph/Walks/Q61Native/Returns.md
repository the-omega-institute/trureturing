# Two below-angle native returns on closed intervals

## Abstract

Literal native return identities and a common suffix on closed intervals.

The game and Questions 6.1–6.2 are due to Meyerovitch and Young. The construction is Lemma 213.1 at Theory revision f7793740bb84fe42c7b0242c5f57b55d00445f38. This module proves its exact positive-embedding square-root-of-two fixture. Alice has eleven duration-one physical edges; Bob retains every ordered transition on three states. Y permutes both matrix indices, and all forty-five preparation costs remain present. The recurrence minimizes over Bob's whole responding walk for each fixed Alice word. https://arxiv.org/html/2603.21449v1#S6

**Theorem 1.1 (The two-edge I return fixes the chart phase).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.I_return`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.I_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the raw chart L(z) = (0,z+d,z). I = X+ R has two physical edges. For every z in the closed interval [ell,top], its full output is (−t/3) times the all-ones row plus L(z). Finite certificates check all nine competitors at each edge of each endpoint calculation. The full min-plus product and the existing two-endpoint reconstruction theorem extend those checks to every real z in the interval.

**Theorem 1.2 (P translates the lower closed interval by c).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.P_return`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.P_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each bracket is a critical edge followed by R. The legal ten-edge word P = [Y−][Y+][X+][Y−][X+] sends L(z) to gP + L(z+c) for every z in [ell,cut], where gP = (2−3b−2t)/3 is the true common scalar. Every raw coordinate is retained, including at cut.

**Theorem 1.3 (M translates the upper closed interval by minus h).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.M_return`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.M_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The legal ten-edge word M = [Y+][Y−][X+][X+][X+] sends L(z) to gM + L(z−h) for every z in [cut,top], where gM = (1−2b−3t)/3. The left endpoint belongs to this interval.

**Theorem 1.4 (The two contact outputs are distinct physical rows).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.contact_returns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.contact_returns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At cut, both native words satisfy their closed-interval identities. Their normalized outputs are L(top) and L(ell), respectively, and these rows are unequal. The proof makes no identification of the physical interval endpoints.

**Theorem 1.5 (A twelve-edge word reaches the chart from the actual zero row).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_output`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_output` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The legal word E = IP has twelve physical edges and maps the free-start zero row to gE + L(z0), with z0 = 2b−1 and gE = −t−1/3. The chamber puts z0 strictly between ell and top.

**Theorem 1.6 (The actual free-start and free-end Bob payoff of entry).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_value`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The minimum over whole responding Bob walks to E is exactly −t−1/3. The least raw chart coordinate is zero, so the common scalar gE is the actual payoff.

**Theorem 1.7 (Subtracting the actual entry payoff recovers its chart row).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract matrixMinimum(matrix,E) from every coordinate of the actual zero-start endpoint row. The resulting row is exactly L(z0), with z0 = 2b−1.

**Theorem 1.8 (One legal suffix reads every phase on the closed chart interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.suffix_return`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.suffix_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For S = X− R and every z in [ell,top], the full raw output is (f(z),f(z),z+(1−t)/3), where f(z) = z+d−1+(1−t)/3. This includes the third raw coordinate as well as both minimal coordinates.

**Theorem 1.9 (The same physical suffix has residual payoff with slope one).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.physical_suffix_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.physical_suffix_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any legal prefix pre from A to A whose actual zero-start endpoint row is gain + L(z), with z in [ell,top], the difference between the whole-Bob minimum of pre followed by S and that of pre is exactly f(z). This is conditional on the stated actual reached row; it does not assert that every phase is reachable. The general five-parameter chamber, infinite orbit and density, fixed-clock state bounds, itinerary rates and the unrestricted original Questions 6.1–6.2 remain outside this module.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.I_return`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.M_return`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.P_return`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.contact_returns`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_normalized`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_output`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.entry_value`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.physical_suffix_residual`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns.suffix_return`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards](Guards.md)
