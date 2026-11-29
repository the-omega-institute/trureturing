# One-center and two-center trees

## Abstract

Spiders and trees with two adjacent centers provide coefficient comparisons at a fixed order and leaf count.

**Theorem 1.1 (The spider is a tree).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.spider_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.spider_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The graph built from one center and any finite family of paths emanating from it is a tree. The parent of every noncentral vertex is its unique neighbor closer to the center.

**Theorem 1.2 (Exactly one leaf per positive leg).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.spider_leafCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.spider_leafCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A spider with p at least two positive-length legs has exactly p degree-one vertices, the terminal vertices of the legs.

**Theorem 1.3 (The degree-p coefficient of a two-center tree).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.exists_double_center`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.exists_double_center` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For p at least four and n at least p plus two, there is a tree on n vertices with p leaves and exactly 2(p − 2) connected zero forcing sets of size p. The adjacent centers carry two and p minus two legs. Both centers belong to every forcing set, and a size-p set must select exactly the first vertex on each leg except one at each center. Each pair of omissions produces a connected set that forces both omitted legs.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.exists_double_center`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.spider_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.spider_leafCount`
- Dependency: [D5/S3/Combinatorics/GeneralizedPetersen/ZeroForcingThree](../../GeneralizedPetersen/ZeroForcingThree.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ConnectedForcingCrossingRefutation](ConnectedForcingCrossingRefutation.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SpiderConnectedForcing](SpiderConnectedForcing.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore](TreeBranchCore.md)
