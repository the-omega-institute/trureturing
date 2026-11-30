# Small pure circuits and their complements

## Abstract

The centre stabilizer excludes a complementary star from an eight-bank pure line.

**Theorem 1.1 (A connected balanced cubic component cannot have a transverse star as its chosen support).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9PureStarExclusion.no_chosen_star`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9PureStarExclusion.no_chosen_star` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed transverse equation makes every leaf field a nonzero scalar multiple of the same free profile. Permuting the four transverse coordinates about the centre therefore preserves chosen membership. The unsigned adjacency equation modulo two recovers the other parity from the chosen side and extends the symmetry to the full component.

The centre stabilizer acts transitively on the four transverse directions. At a centre vertex either all four corresponding neighbours belong to the component or none does. Cubic regularity leaves zero transverse edges from the centre, contradicting connectivity between the centre and the occupied leaves.

**Theorem 1.2 (A thirteen-pure candidate has a pure circuit of size at most eight).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureComplement.small_pure_line_of_thirteen_pure`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureComplement.small_pure_line_of_thirteen_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a minimal nonzero transverse codeword in the pure part of one colour. A linear combination cancelling one coordinate would have smaller support, so the shortening to its support is one-dimensional. The opposite colour gives a nonzero vector on the complement. Self-duality of the eight-dimensional transverse code bounds the circuit size by eight.

At size eight the complementary shortening is one-dimensional. A transverse star in that complement supplies a nonzero codeword and would force the opposite colour to use exactly that star. The four-leaf orbit obstruction excludes this case from the 129-point chosen side of the five-free-axis branch of Hong, Wu and Xia's Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

**Theorem 1.3 (An eight-bank pure line forces a pure star or complementary eight-cycles).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9EightCircuitComplement.eight_pure_line_star_or_cycles`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9EightCircuitComplement.eight_pure_line_star_or_cycles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cube action gives three eight-bank support shapes. In each case the opposite colour occupies the support of the complementary shortened line. Its support is a star, three parallel edges, or an induced eight-cycle.

Connectivity rules out the star. With three parallel edges, the count of thirteen pure banks forces the first colour to occupy a bank that completes a pure star. In the cycle case the two cycles partition the transverse cube and the same count forces exactly three mixed banks.

**Theorem 1.4 (The anchored eight-cycle model has chosen capacity at most 110).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9CycleShellCapacity.capacity_le_110`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9CycleShellCapacity.capacity_le_110` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Five ternary coefficients give the shell field. The free Huang row gives the other free parity. Every transverse bank has two neighbours on the eight-cycle, so their equal chosen memberships cancel in the parity readout. The cubicity test on the chosen side uses the free neighbour count and the two possible transverse neighbours.

The finite check considers all nonzero shell labels and each of the three possible mixed triples through the anchor. It bounds the combined chosen occupancy by 110 after the forbidden contacts are removed.

**Theorem 1.5 (Each complementary eight-cycle orbit has chosen capacity at most 110).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9CycleExclusion.cycle_orbit_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9CycleExclusion.cycle_orbit_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cycle stabilizer acts transitively on its banks, so a mixed bank moves to bank zero. Translating the free coordinates sends a chosen point of the other colour to the origin. The action preserves both the distance-two restrictions and the chosen occupancy.

The four exterior rows force the cycle shortening to be a line. The shared origin confines the line's free profile to the five words at distance four. The parity readout and the capacity calculation then give the same bound in the original coordinates.

**Theorem 1.6 (A thirteen-pure candidate has a pure word on at most seven banks).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureSevenCircuit.pure_word_le_seven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureSevenCircuit.pure_word_le_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A pure line on eight banks leaves three possible complementary shapes. A complementary star is excluded by connectivity. The six-bank complement forces a smaller pure star on the first colour. The complementary cycle has capacity 110, below the required 129.

**Theorem 1.7 (A thirteen-pure candidate has a pure word on at most six banks).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SevenShellExclusion.pure_word_le_six`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SevenShellExclusion.pure_word_le_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a transverse cube action to put a smallest seven-bank pure support in its representative position. In the complementary shortening, the row at bank 1 kills the coefficient at bank 3. The two remaining coefficients generate four projective lines. Their supports are two stars and two seven-bank translates.

The union of two of these supports has eight banks. A two-bank overlap gives incompatible ratios for the two star words, by parity orthogonality. A three-bank overlap completes a smaller pure star in the first colour. The remaining connected component must occupy a seven-bank translate and have a mixed bank.

At a mixed vertex, shortening to a line confines the five free coordinates to one ternary shell. Even transverse translations identify anchors with the same parity. Unsigned adjacency modulo two recovers the other parity, including vertices outside the seven chosen banks. The joint chosen capacity is at most 125 after the forbidden contacts are removed. This excludes a smallest pure word of size seven at the required occupancy of 129.

**Theorem 1.8 (A smallest six-bank pure circuit forces at least eight opposing banks).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureSixCircuit.small_pure_word_or_large_opposition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureSixCircuit.small_pure_word_or_large_opposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complement of the six-bank circuit has three free ternary coordinates. Its nonzero words have weights five, six and eight, with multiplicities four, eight and fourteen. Any opposing support of size at most seven is a star or a translate of the three-parallel-edge circuit. Connectivity excludes a star as the full support of the opposing colour. A six-bank opposition has two mixed banks and leaves one unoccupied bank.

The stabilizer of the three parallel edges acts transitively on their endpoints. At any mixed endpoint, the two exterior Huang rows give a one-dimensional shortening. The five shell coefficients determine the chosen sites and unsigned adjacency modulo two recovers the opposite layer. Each mixed bank has at most one available chosen point of the first colour. Removing the unoccupied exterior bank bounds the joint chosen layer by 127, below 129.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9CycleExclusion.cycle_orbit_capacity`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9CycleShellCapacity.capacity_le_110`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9EightCircuitComplement.eight_pure_line_star_or_cycles`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9PureStarExclusion.no_chosen_star`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SevenShellExclusion.pure_word_le_six`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureComplement.small_pure_line_of_thirteen_pure`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureSevenCircuit.pure_word_le_seven`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPureSixCircuit.small_pure_word_or_large_opposition`
