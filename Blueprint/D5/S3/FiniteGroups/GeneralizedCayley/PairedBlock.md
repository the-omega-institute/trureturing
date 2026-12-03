# Paired Block

## Abstract

Uniform selections in paired complete bipartite blocks.

Cyclic differences partition the complete bipartite cells into disjoint degree-one layers. Pairing the selected layer with its image under the involution gives the same count on both sides.

**Theorem 1.1 (select_paired_block).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/PairedBlock.select_paired_block`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/PairedBlock.select_paired_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {A : Type u_1} {n : ℕ} [NeZero n] (left right : A → ZMod n) (c b : ℕ) (labels : (x y : ZMod n) → { a // left a = x ∧ right a = y } ≃ Fin c), b ≤ n * c → ∃ S, (∀ (x : ZMod n), (S ∩ {a | left a = x}).ncard = b) ∧ ∀ (y : ZMod n), (S ∩ {a | right a = y}).ncard = b

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/PairedBlock.select_paired_block`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/StableBlock](StableBlock.md)
