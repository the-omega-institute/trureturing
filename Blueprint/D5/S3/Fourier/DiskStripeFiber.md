# Finite Disk Stripe Fibers

## Abstract

Exact integer fibers of open disk slices.

A radius-b disk in frequency space is sliced at height v along the lattice u + 4j. The finite geometry determines the possible block sizes for the stripe decomposition. The matrix action, measurable unitary, operator spectra and annulus transfer belong to the wider request. Sources are https://github.com/the-omega-institute/trureturing-books/issues/10521#issuecomment-7721848807 and https://github.com/the-omega-institute/trureturing-requests/issues/2119 .

**Theorem 1.1 (Exact disk membership).**

Lean statement: `D5/S3/Fourier/DiskStripeFiber.mem_fiber_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/DiskStripeFiber.mem_fiber_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite index set is Ico with lower endpoint floor((-r-u)/4) + 1 and exclusive upper endpoint ceil((r-u)/4), where r is the square root of b² - v². Its integer members satisfy (u + 4j)² + v² < b².

**Theorem 1.2 (Exterior heights).**

Lean statement: `D5/S3/Fourier/DiskStripeFiber.fiber_eq_empty_of_height`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/DiskStripeFiber.fiber_eq_empty_of_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The strict fiber is empty whenever b² - v² is nonpositive, including equality.

**Theorem 1.3 (Consecutive indices).**

Lean statement: `D5/S3/Fourier/DiskStripeFiber.mem_fiber_of_between`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/DiskStripeFiber.mem_fiber_of_between` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every integer between two members of the fiber belongs to the same fiber.

**Theorem 1.4 (Sharp cardinality bound).**

Lean statement: `D5/S3/Fourier/DiskStripeFiber.card_fiber_le`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/DiskStripeFiber.card_fiber_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive b, the cardinality is at most ceil(b/2). The separation of the extreme points of a nonempty fiber is strictly below the disk diameter. At b = 2m the open boundary thus excludes size m + 1.

**Theorem 1.5 (Interior rectangles).**

Lean statement: `D5/S3/Fourier/DiskStripeFiber.exists_rectangle_fiber_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/DiskStripeFiber.exists_rectangle_fiber_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive admissible size occurs on a nonempty open rectangle in (0,4) × (-b,b). A parity-dependent centered block is shifted by a small positive offset. Strict inclusion of its endpoints and strict exclusion of the two nearest exterior indices persist on a rectangle by continuity. The interval property fills the block between the included endpoints.

## References

- Truth anchor: `D5/S3/Fourier/DiskStripeFiber.card_fiber_le`
- Truth anchor: `D5/S3/Fourier/DiskStripeFiber.exists_rectangle_fiber_eq`
- Truth anchor: `D5/S3/Fourier/DiskStripeFiber.fiber_eq_empty_of_height`
- Truth anchor: `D5/S3/Fourier/DiskStripeFiber.mem_fiber_iff`
- Truth anchor: `D5/S3/Fourier/DiskStripeFiber.mem_fiber_of_between`
