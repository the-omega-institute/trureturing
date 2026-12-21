# Rational intermediate thresholds for non-overlapping uni-domination

## Abstract

NP-completeness for fixed rational weak uni-domination thresholds on finite simple graphs.

**Theorem 1.1 (The weak threshold language is NP-complete).**

$$\forall a, d \in \mathbb{N},\quad0 < d \land 1 < \frac{a}{d} < 4 \implies \operatorname{NPComplete}(L_{a,d})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold.registered_45946` (`✓ std3`). ∎

*Resolves.* `Problems/foucaud-2026-rational-intermediate-uni-domination-thresholds` (proved) by `D5/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold.registered_45946`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"foucaud-2026-rational-intermediate-uni-domination-thresholds","declaration_gid":"D5/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold.registered_45946","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Florent Foucaud, Yan Gerard, Christian Laforest, Le Vu Pham (2026). *Full-Cover and Non-Overlapping Uni-domination in Graphs: Bounds and Complexity*. URL: <https://arxiv.org/abs/2611.21210v1>.

*Acknowledgement.* Janosch Döcker, Britta Dorn, Hannah Van Santvliet, Katrin Willger (2026). *Connecting k-Dimensional Matching and Exact Cover by k-Sets: A complete complexity classification of k-Partitioned 1-in-3-SAT for planar, linear and 3-connected instances*. URL: <https://arxiv.org/abs/2611.31145v1>.

*Acknowledgement.* Wayne Goddard, Ortrud R. Oellermann, Peter J. Slater, Henda C. Swart (2000). *Bounds on the Total Redundance and Efficiency of a Graph*. URL: <https://combinatorialpress.com/article/ars/Volume%20054/volume-54-paper-10.pdf>.

*Commentary.*

The quotient is taken in the rationals, then interpreted as a real number in the threshold. Every rational strictly between one and four has a natural numerator and positive natural denominator. A fixed pair selects a language whose inputs are binary words.

A graph on vertices indexed from zero through its order minus one is encoded by one bit equal to one per vertex, a separator zero, and the full row-major adjacency matrix. Valid words have exactly the prescribed payload length, a symmetric matrix and a zero diagonal. The order-zero graph has the one-bit encoding zero. The language rejects malformed words.

On a valid word for a graph of order $n$, membership is $\frac{a}{d} \sqrt{n} \le F(G)$. Here $F$ maximizes the sum of the sizes of pairwise disjoint closed neighborhoods of selected vertices. Each covered vertex contributes once.

Foucaud, Gerard, Laforest and Pham give the split-graph reduction at four in Theorem 9 and Appendix B. The binary reduction uses a regular exact cover instance with three ones per row and column and distinct rows. A polarity graph adds a known packing value. The least number of isolated vertices that crosses the weak cutoff makes the new ceiling equal to the old ceiling plus the added packing value.

The verifier uses one certificate bit per vertex. It checks disjointness of the selected closed neighborhoods and compares the squared integer threshold with the squared certified weight after clearing the positive denominator. The reduction and verifier admit polynomial bounds in the length of the explicit input, for each fixed pair.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold.registered_45946`
- Dependency: [D5/S3/Combinatorics/Graph/UniDomination/Machine/MachineVerifier](Machine/MachineVerifier.md)
- Dependency: [D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingReduction](Machine/PaddingReduction.md)
- Dependency: [D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveRX3CMachine](PositiveRX3C/PositiveRX3CMachine.md)
