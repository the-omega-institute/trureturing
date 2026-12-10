# Complete transfer times in regular oriented graphs

## Abstract

Connected oriented realizations with return phase +1 admit connected regular realizations with the same complete normalized transfer times.

**Theorem 1.1 (Exact regularization of a complete transfer class).**

Lean statement: `D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.regularize_oriented_time_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.regularize_oriented_time_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write H = iA and U(t) = exp(tA). A modulus-one entry occupies the entire source column because U(t) is unitary. Since U(t) commutes with H², a transfer from a to b gives (H²)ₐₐ = (H²)ᵦᵦ. Each of these diagonal entries equals the degree of the corresponding vertex. The degree d is positive for a connected graph with a least positive line return.

Put B = A ⊗ I + I ⊗ A. The diagonal copies of the complete class are independent, and each has degree 2d in the square. Choose r = 2|V|. Apply the signed regular lift to B and these diagonal copies to obtain a connected graph of degree 2dr².

For a source and destination in the marked class the new amplitude at time t is the square of the old amplitude at time rt. All other entries of that source column have modulus at most 1/r, with zero entries on the attachments. Thus all real times with transfer, including return times, correspond by multiplication by r. If the original least positive line return is T, the new one is T/r and its return phase is +1. The equality t/(T/r) = rt/T gives equality of the full normalized images in ℝ/ℤ, including irrational classes.

**Theorem 1.2 (Song's admissible sets in regular oriented graphs).**

Lean statement: `D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.song_regular_oriented_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.song_regular_oriented_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Let Λ be a finite subset of ℝ/ℤ containing zero, with rational cosines of every pairwise difference multiplied by 2π. Song's Theorem 1.1 (iv) → (ii) supplies a connected unweighted oriented realization with least positive vertex period and return phase +1. The Lean theorem takes this implication as a premise and regularizes its realization.

For necessity, the published implication (i) → (iv) applies to connected unweighted regular mixed graphs by viewing them as connected unweighted mixed graphs. The two implications give the regular mixed graph classification asked for in Question 4.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.regularize_oriented_time_realization`
- Truth anchor: `D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.song_regular_oriented_realization`
- Dependency: [D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularRealization](OrientedRegularRealization.md)
