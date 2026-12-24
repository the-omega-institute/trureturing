# Yoshida’s six-edge Ramsey question

## Abstract

Every isolate-free six-edge graph on more than five vertices has equal ordinary and target Ramsey numbers.

**Theorem 1.1 (Exact orders by isomorphism class).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.classify`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.classify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Every finite simple graph with no isolated vertices, six edges, and more than five vertices is isomorphic to the decoded graph in a unique row of the threshold table. That row gives both least positive forcing orders.

The table pairs each label from the checked 62-class census with a common order. A proof for each pair identifies the two minima for the decoded representative. Completeness and pairwise nonisomorphism come from the census. Graph isomorphism preserves both forcing predicates at every host order.

**Theorem 1.2 (Equality of the ordinary and target Ramsey numbers).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.ramsey_orders_agree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.ramsey_orders_agree` (`✓ std3`). ∎

*Resolves.* `Problems/yoshida-six-edge-target-ramsey` (refuted) by `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.ramsey_orders_agree`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"yoshida-six-edge-target-ramsey","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.ramsey_orders_agree","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The question following Theorem 1.2 in Yoshida’s paper asks whether any isolate-free six-edge graph on more than five vertices has a larger target Ramsey number. The common least positive order supplied by the unique census row rules out every such counterexample.

Under Definition 1.1, a red–blue coloring of the complete host forces the target when it contains six monochromatic links with one through six edges, respectively. The links have disjoint edge sets. They may share vertices and choose their colors independently. Each link embeds as an ordinary subgraph of the next abstract graph, and the last link is isomorphic to the target.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.classify`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.ramsey_orders_agree`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEight](../YoshidaEight.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44](../YoshidaEleven/Census/EightVertices/Target44.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target45](../YoshidaEleven/Census/EightVertices/Target45.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target46](../YoshidaEleven/Census/EightVertices/Target46.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47](../YoshidaEleven/Census/EightVertices/Target47.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target48](../YoshidaEleven/Census/EightVertices/Target48.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49](../YoshidaEleven/Census/EightVertices/Target49.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50](../YoshidaEleven/Census/EightVertices/Target50.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51](../YoshidaEleven/Census/NineVertices/Target51.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52](../YoshidaEleven/Census/NineVertices/Target52.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53](../YoshidaEleven/Census/NineVertices/Target53.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SevenVertices/Target35](../YoshidaEleven/Census/SevenVertices/Target35.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target08](../YoshidaEleven/Census/SixVertices/Target08.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target09](../YoshidaEleven/Census/SixVertices/Target09.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10](../YoshidaEleven/Census/SixVertices/Target10.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target11](../YoshidaEleven/Census/SixVertices/Target11.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target12](../YoshidaEleven/Census/SixVertices/Target12.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target13](../YoshidaEleven/Census/SixVertices/Target13.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target14](../YoshidaEleven/Census/SixVertices/Target14.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15](../YoshidaEleven/Census/SixVertices/Target15.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine](../YoshidaNine.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target17](../YoshidaNine/Census/Target17.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target18](../YoshidaNine/Census/Target18.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target19](../YoshidaNine/Census/Target19.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target20](../YoshidaNine/Census/Target20.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target21](../YoshidaNine/Census/Target21.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target22](../YoshidaNine/Census/Target22.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target23](../YoshidaNine/Census/Target23.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target24](../YoshidaNine/Census/Target24.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target25](../YoshidaNine/Census/Target25.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26](../YoshidaNine/Census/Target26.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target27](../YoshidaNine/Census/Target27.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target28](../YoshidaNine/Census/Target28.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target29](../YoshidaNine/Census/Target29.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target30](../YoshidaNine/Census/Target30.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36](../YoshidaNine/Census/Target36.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37](../YoshidaNine/Census/Target37.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven](../YoshidaSeven.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaSixCycle](../YoshidaSixCycle.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey](../YoshidaTargetRamsey.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38](../YoshidaTen/Census/EightVertices/Target38.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target39](../YoshidaTen/Census/EightVertices/Target39.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target40](../YoshidaTen/Census/EightVertices/Target40.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target41](../YoshidaTen/Census/EightVertices/Target41.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42](../YoshidaTen/Census/EightVertices/Target42.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target43](../YoshidaTen/Census/EightVertices/Target43.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31](../YoshidaTen/Census/SevenVertices/Target31.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target32](../YoshidaTen/Census/SevenVertices/Target32.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target33](../YoshidaTen/Census/SevenVertices/Target33.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target34](../YoshidaTen/Census/SevenVertices/Target34.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06](../YoshidaTen/Census/SixVertices/Target06.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07](../YoshidaTen/Census/SixVertices/Target07.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen](../YoshidaThirteen.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges](../YoshidaThirteen/TriangleThreeEdges.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54](../YoshidaTwelve/Census/NineVertices/Target54.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55](../YoshidaTwelve/Census/NineVertices/Target55.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56](../YoshidaTwelve/Census/NineVertices/Target56.md)
