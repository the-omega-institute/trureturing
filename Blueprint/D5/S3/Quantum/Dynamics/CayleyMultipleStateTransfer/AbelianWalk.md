# Transfer on the binary–ternary factor

## Abstract

The 32 generating oriented connections give a column translation by the negative ternary displacement.

**Theorem 1.1 (Order-three column displacement).**

$$U(t)=T_{(0,-b)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/AbelianWalk.paper_skew_walk_exp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ming Jiang, Xiaogang Liu, Jing Wang (2026). *Perfect state transfer in oriented abelian Cayley graphs*. DOI: [10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991). URL: <https://arxiv.org/abs/2612.14991v1>.

*Commentary.*

In D = F₂² × F₃³ take b = (1,0,0) in the ternary factor. For w = (0,0), (0,1), (1,0), (1,1) the corresponding vectors a_w are (0,1,0), (0,0,1), (0,1,1), (0,1,2). The connections are (h, (−1)^(h·w)d), with h and w binary vectors and d drawn from {a_w,b−a_w}. The index map is injective, the connections generate D and their negatives are disjoint from them.

The four Walsh sums total 4I. Each intertwines the target-row skew matrix with four times a sum of two commuting skew matrices for cubic shifts. The real sine and cosine series give the shift by d at this scaled time. The two displacements sum to b. Transposing to the source-row convention of Jiang–Liu–Wang (2.2) gives the displayed shift at t = π/(6√3).

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/AbelianWalk.paper_skew_walk_exp`
