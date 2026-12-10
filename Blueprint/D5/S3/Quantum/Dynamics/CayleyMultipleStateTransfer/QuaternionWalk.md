# Transfer on the quaternion quotient

## Abstract

At time π/(6√3), the skew walk on the quaternion quotient is the permutation for the central involution.

**Theorem 1.1 (The quaternion exponential).**

$$U(\tau)=M_{z}, \tau=\frac{\pi}{6\sqrt{3}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk.quaternion_exp_at_tau` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ming Jiang, Xiaogang Liu, Jing Wang (2026). *Perfect state transfer in oriented abelian Cayley graphs*. DOI: [10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991). URL: <https://arxiv.org/abs/2612.14991v1>.

*Commentary.*

Here U(t) = exp(tA), with A the signed row-regular adjacency for the 27 axis triples. M_z has its unit at row x and column xz. The regular representation sends the group-ring identity to A² = 54(M_z−I) and sends the annihilation identity to A(I+M_z) = 0.

The complementary projectors (I+M_z)/2 and (I−M_z)/2 split the vertex state space into the +1 and −1 eigenspaces of M_z. The generator vanishes on the first eigenspace. Its square is −108 times the identity on the second, so at time τ the cosine is −1 and the sine is zero. The resulting exponential is M_z.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk.quaternion_exp_at_tau`
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionGroupRing](QuaternionGroupRing.md)
