# Transfer on the quaternion quotient

## Abstract

At time π/(6√3), the skew walk on the quaternion quotient is the permutation for the central involution.

**Theorem 1.1 (The quaternion exponential).**

$$U(t)=M_{z}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk.quaternion_exp_at_tau` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ming Jiang, Xiaogang Liu, Jing Wang (2026). *Perfect state transfer in oriented abelian Cayley graphs*. DOI: [10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991). URL: <https://arxiv.org/abs/2612.14991v1>.

*Commentary.*

Here t = π/(6√3), and U(t) is the exponential of t times the signed row-regular matrix for the 27 axis triples. The regular representation sends the group-ring identity to A² = 54(M_z−I) and sends the annihilation identity to A(I+M_z) = 0.

The commuting involution splits the real algebra into its +1 and −1 sectors. The generator vanishes on the first sector. Its square is −108 times the identity on the second sector, so at time t the cosine is −1 and the sine is zero. The resulting exponential is M_z.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk.quaternion_exp_at_tau`
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionGroupRing](QuaternionGroupRing.md)
