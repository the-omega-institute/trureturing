# Injective pairs for wide offset data

## Abstract

Wide offset pairs give an injective charge with bounded coordinates.

In the wide case the maximum first offset a satisfies d ≤ 2a. The last second-layer offset is a + k with k > 0. Pair coordinates recover the source offset and satisfy the strict inequality needed to place the second coordinate below the last member.

**Theorem 1.1 (exists injective pair charge).**

$$\forall ( D : WideOffsets ) , \exists ( A : \{ x : \mathbb{N} | NeedsPair ( D , x ) \} \to \mathbb{N} \times \mathbb{N} ) , ( \forall ( x : \{ x : \mathbb{N} | NeedsPair ( D , x ) \} ) , ValidPair ( D , A ( x ) . 1 , A ( x ) . 2 ) ) \land ( \forall ( x , y : \{ x : \mathbb{N} | NeedsPair ( D , x ) \} ) , A ( x ) = A ( y ) \Rightarrow x = y )$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/WideCharge.exists_injective_pair_charge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the wide case the maximum first offset a satisfies d ≤ 2a. The last second-layer offset is a + k with k > 0. Pair coordinates recover the source offset and satisfy the strict inequality needed to place the second coordinate below the last member.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/WideCharge.exists_injective_pair_charge`
