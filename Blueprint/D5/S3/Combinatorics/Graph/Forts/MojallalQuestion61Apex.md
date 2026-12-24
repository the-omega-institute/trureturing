# The seed graph and its fort certificate

## Abstract

The seventeen-vertex seed carries ten indexed fort inequalities of incidence load at most three.

**Definition 1.1 (Two rooted branches).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.D`

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.D` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Take two copies of the rooted graph in Section 3.1 and identify their roots. Each copy has two arms. In an arm the edges are a–p, a–b, b–c, root–a and root–c. The two a vertices within one rooted branch are adjacent. There are seventeen vertices.

**Theorem 1.2 (Weight required by the certificate).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.local_certificate_weight_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.local_certificate_weight_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Each entry is a fort of D with at least two vertices. The certificate indexes the four U forts of size four, the four V forts of size five and two occurrences of the same five-vertex root-and-b fort from Proposition 3.7. A fort is nonempty, and no outside vertex has exactly one neighbor in it. For a nonnegative real weighting of D that gives each indexed support weight at least one, the sum of the ten support weights is at least ten. Interchanging sums counts each vertex at most three times. By nonnegativity, the sum is at most three times the total vertex weight.

**Definition 1.3 (The all-fort objective).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.fractionalZeroForcing`

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.fractionalZeroForcing` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

On a finite simple graph take the infimum of total nonnegative real vertex weight among weightings that give every fort weight at least one, as in Equation (2.1). The ten indexed supports are used to bound this objective on each copy.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.D`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.fractionalZeroForcing`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex.local_certificate_weight_lower`
- Dependency: [D5/S3/Combinatorics/GeneralizedPetersen/ZeroForcingThreeFinite](../../GeneralizedPetersen/ZeroForcingThreeFinite.md)
