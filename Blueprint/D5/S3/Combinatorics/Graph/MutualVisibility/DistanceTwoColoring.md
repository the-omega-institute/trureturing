# Distance-two mutual-visibility coloring

## Abstract

Finite colorings by distance-two mutual-visibility classes.

**Definition 1.1 (Color class).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.colorFiber`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.colorFiber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

The fiber of a color contains the vertices mapped to it.

**Theorem 1.2 (Membership in a color class).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.mem_colorFiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.mem_colorFiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

A vertex lies in the fiber exactly when it has the given color.

**Definition 1.3 (Distance-two visibility in every color class).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.IsColoring`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.IsColoring` (`✓ std3`).

*Citation.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

Each pair of distinct equally colored vertices has a geodesic of length at most two in the original graph whose internal vertices have a different color.

**Definition 1.4 (Pairwise adjacency criterion).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.PairCheck`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.PairCheck` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

Distinct equally colored vertices are adjacent or have a common neighbor of a different color.

**Theorem 1.5 (The pairwise criterion is equivalent to distance-two visibility coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.pairCheck_iff_isColoring`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.pairCheck_iff_isColoring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

An edge gives a geodesic of length one. For nonadjacent vertices a two-edge walk is a geodesic. A geodesic of length two uses a middle vertex outside the color class.

**Definition 1.6 (Feasible palette size).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.Colorable`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.Colorable` (`✓ std3`).

*Citation.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

A palette of size n is feasible if there is a distance-two mutual-visibility coloring into it.

**Definition 1.7 (Minimum palette size).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.chi`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.chi` (`✓ std3`).

*Citation.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

The distance-two mutual-visibility coloring number is the least feasible palette size.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.Colorable`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.IsColoring`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.PairCheck`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.chi`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.colorFiber`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.mem_colorFiber`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring.pairCheck_iff_isColoring`
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/Model](Model.md)
