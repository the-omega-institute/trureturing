# Failure of bounded local tests for intensity discrepancy

## Abstract

Can a fixed number of phase addresses certify a common positive intensity tolerance?

Fix a discrepancy tolerance e strictly between zero and one and a sample budget k. A grid has n rows i/n around the unit circle and m+1 columns jw with 0≤j≤m. At address (D,S) the catalogue phases are (D+S)/2 and (S−D)/2. Given offsets t,u, its reading is the absolute difference between sin²(π(t+(D+S)/2)) and sin²(π(u+(S−D)/2)). Write O(e,k) for the following property. On some finite grid every global installation has at least one reading strictly above e, while each set of at most k addresses has its own installation with every reading strictly below e.

**Theorem 1.1 (Any finite budget can miss the global obstruction).**

$$0 < e < 1 \implies \forall k, O(e, k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/NoisyIntensityGrid.noisy_grid_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The intensity difference factors into |sin(π(D−A))| and |sin(π(S−B))|, where A=u−t and B=−u−t may be chosen independently. Among n equally spaced rows, one lies within half a cell of the peak A+1/2, giving row factor at least cos(π/(2n)). If one row is omitted, centering the peak at that row puts all surviving row factors at or below cos(π/n).

Choose w>0 with (m+1)w≤1. The longest empty interval between the columns has length 1−mw. For any B there is a column within half this length of the peak B+1/2. Its response is at least v=sin(πmw/2). At B=mw/2, all columns have response at most v. Because the grid contains every row and column pair, the row and column lower bounds can be attained or exceeded at the same address.

Choose n>max(k,2) so that cos(π/(2n)) exceeds e. There exists v between e/cos(π/(2n)) and the smaller of 1 and e/cos(π/n). Set the column span to 2 arcsin(v)/π and divide it into sufficiently many equal intervals to satisfy the spacing condition. The full grid then forces a discrepancy above e. Any set of at most k addresses misses a row. The installation aligned with that missing row and the midpoint of the columns makes every selected discrepancy strictly smaller than e.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/NoisyIntensityGrid.noisy_grid_obstruction`
