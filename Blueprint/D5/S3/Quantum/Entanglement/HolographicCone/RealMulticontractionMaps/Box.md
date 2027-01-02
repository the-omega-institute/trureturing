# Box

## Abstract

Boolean output laws are equivalent to box contraction maps.

When every output color set is Boolean, distributional certificates are equivalent to point-valued maps into the unit box with the weighted absolute-value metric. Input color sets remain arbitrary finite nonempty types. Threshold intervals turn each box coordinate into a law on whole Boolean colorings; the opposite direction takes the marginal probability of true.

**Definition 1.1 (IsBoxRealContractionMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.IsBoxRealContractionMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.IsBoxRealContractionMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

With Boolean output color types, a box contraction map sends each input word to one scalar per output. It agrees with the prescribed zero-one boundary outputs, every scalar lies between zero and one, and its beta-weighted absolute-value distance is bounded by the alpha-weighted input distance for every pair of input words.

**Theorem 1.2 (threshold_law).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.threshold_law`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.threshold_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

Fix an output coordinate j and a function p from the finite input-word product into the unit interval. If p agrees with the prescribed zero-one boundary values, there is a nonnegative probability law on Part s j whose expected separation at every input pair u,v is exactly the absolute difference between p u and p v.

**Theorem 1.3 (bipartite_distributional_iff_rcm).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.bipartite_distributional_iff_rcm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.bipartite_distributional_iff_rcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xin-Xiang Ju and Yang Zhao (2026). *The Holographic Multi-Entropy Cone*. DOI: [10.1007/JHEP09(2026)253](https://doi.org/10.1007/JHEP09(2026)253). URL: <https://arxiv.org/abs/2606.15173v2>.

*Commentary.*

When every output color type is Boolean, a distributional multicontraction certificate exists if and only if a point-valued box contraction map exists. Input color types may be arbitrary finite types; the conclusion does not require them to be Boolean.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.IsBoxRealContractionMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.bipartite_distributional_iff_rcm`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.threshold_law`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea](../RealContractionMaps/Coarea.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Model](Model.md)
