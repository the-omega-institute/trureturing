# Quadratic expressions for path-arm charges

## Abstract

Quadratic expressions for path-arm charges.

**Definition 1.1 (Centered path polynomial).**

$$\forall ( \varepsilon i : \mathbb {Q} ) , q ( \varepsilon , i ) = i \cdot ( i + \varepsilon - 1 )$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.q` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two path parities share this quadratic in the distance rank.

**Definition 1.2 (Quadratic prefix polynomial).**

$$\forall ( \varepsilon i : \mathbb {Q} ) , \operatorname{prefixSquare} ( \varepsilon , i ) = i \cdot ( i + 1 ) \cdot ( 2 \cdot i + 3 \cdot \varepsilon - 2 ) / 6$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.prefixSquare` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This cubic evaluates the prefix of the centered path polynomial.

**Theorem 1.3 (Summing centered path ranks).**

$$\forall ( \varepsilon : \mathbb {Q} ) , \forall ( i : \mathbb {N} ) , \sum_{{j < i}} q ( \varepsilon , j + 1 ) = \operatorname{prefixSquare} ( \varepsilon , i )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.sum_q` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Successive differences of the cubic give the terms indexed from one through the prefix length.

**Theorem 1.4 (The support bound at height zero).**

$$\forall ( \varepsilon \kappa : \mathbb {Q} ) , \forall ( r M d x y : \mathbb {N} ) , 0 \leq \varepsilon \land 0 \leq \kappa \leq 1 \land x \leq M \land y \leq r \implies \operatorname{prefixSquare} ( \varepsilon , d ) - ( \operatorname{prefixSquare} ( \varepsilon , r + x ) - \operatorname{prefixSquare} ( \varepsilon , r ) - x \cdot r \cdot ( r + \kappa ) + \operatorname{prefixSquare} ( \varepsilon , M + y ) - \operatorname{prefixSquare} ( \varepsilon , M ) - y \cdot M \cdot ( M + \varepsilon - \kappa ) ) - ( d - ( x + y ) ) \cdot q ( \varepsilon , d ) \leq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.rootSupport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two cutoff increments dominate the cubic at their combined index. A tangent bound at the missing-arm length yields the inequality.

**Definition 1.5 (Integrated edge increment).**

$$\forall ( n s : \mathbb {Q} ) , g ( n , s ) = s \cdot ( n - s - 1 )$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.g` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The difference between successive values is the transmission change across a cut of the corresponding size.

**Definition 1.6 (Upper prefix polynomial).**

$$\forall ( n u : \mathbb {Q} ) , \operatorname{topPrefix} ( n , u ) = u \cdot ( u - 1 ) \cdot ( 3 \cdot n - 2 \cdot u - 2 ) / 6$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.topPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This polynomial sums the integrated cut increments starting at index zero.

**Definition 1.7 (Lower prefix polynomial).**

$$\forall ( n a b : \mathbb {Q} ) , \operatorname{bottomPrefix} ( n , a , b ) = b \cdot ( b + 1 ) \cdot ( 3 \cdot n - 6 \cdot a + 2 \cdot b - 2 ) / 6$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.bottomPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This polynomial sums the heights from the root end of an arm.

**Theorem 1.8 (Summing integrated cuts).**

$$\forall ( n : \mathbb {Q} ) , \forall ( u : \mathbb {N} ) , \sum_{{j < u}} g ( n , j ) = \operatorname{topPrefix} ( n , u )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.sum_g` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The upper prefix polynomial sums the integrated cut polynomial over the indicated range.

**Theorem 1.9 (Summing root-end heights).**

$$\forall ( n a : \mathbb {Q} ) , \forall ( b : \mathbb {N} ) , \sum_{{j < b}} ( j + 1 ) \cdot ( n - 2 \cdot a + j ) = \operatorname{bottomPrefix} ( n , a , b )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.sum_bottom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lower prefix polynomial sums the successive root-end arm heights before translation.

**Definition 1.10 (Support at prescribed cutoff counts).**

$$\forall ( n \alpha \beta a H b u : \mathbb {Q} ) , \operatorname{support} ( n , \alpha , \beta , a , H , b , u ) = u \cdot ( H + g ( n , a ) - \beta ) - \operatorname{topPrefix} ( n , u ) + b \cdot ( \alpha - H ) - \operatorname{bottomPrefix} ( n , a , b ) - a \cdot \alpha$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.support` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The expression adds the upper and lower hinge contributions at fixed counts and subtracts the arm length times the lower threshold.

**Theorem 1.11 (Translation of fixed cutoffs).**

$$\forall ( n \alpha \beta a H b u : \mathbb {Q} ) , \operatorname{support} ( n , \alpha , \beta , a , H , b , u ) = \operatorname{support} ( n , \alpha , \beta , a , 0 , b , u ) + ( u - b ) \cdot H$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.affine_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Raising the attachment height at fixed counts gives the slope upper count minus lower count.

**Theorem 1.12 (Increasing the arm length at strict cutoff balance).**

$$\forall ( \alpha \beta H \varepsilon b \ell t z E a n : \mathbb {Q} ) , 0 \leq \varepsilon \land 0 \leq b \land 1 \leq \ell \land 0 \leq t \land 0 \leq z \land a = 2 \cdot b + \ell + z \land n = 2 \cdot a + 2 + ( 2 \cdot ( \ell + t ) + \varepsilon ) \land \operatorname{support} ( n , \alpha , \beta , a + 1 , H , b , b + \ell ) \leq E \land \operatorname{support} ( n , \alpha , \beta , a + 1 , H , b + 1 , b + \ell ) \leq E \land \operatorname{support} ( n , \alpha , \beta , a + 1 , H , b , b + \ell + 1 ) \leq E \implies ( a + 1 ) \cdot \operatorname{support} ( n , \alpha , \beta , a , H , b , b + \ell ) \leq a \cdot E$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.adjacent_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three cutoff choices on the longer arm give an upper bound on the shorter arm's support per vertex. Their nonnegative weighted sum controls the change in normalized support.

**Theorem 1.13 (Increasing the arm length at saturated balance).**

$$\forall ( \varepsilon d a n \alpha \beta H b u E : \mathbb {Q} ) , 0 \leq \varepsilon \leq 1 \land 1 \leq d \leq a \land H \leq q ( \varepsilon , d - 1 ) \land n = 2 \cdot a + 2 \cdot d + \varepsilon \land u - b = d \land \operatorname{support} ( n , \alpha , \beta , a , 0 , b , u ) \leq 0 \land \operatorname{support} ( n , \alpha , \beta , a + 1 , H , b + 1 , u ) \leq E \implies ( a + 1 ) \cdot \operatorname{support} ( n , \alpha , \beta , a , H , b , u ) \leq a \cdot E$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.adjacent_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At saturated balance, adding the new lowest entry to the lower cutoff controls the normalized support.

**Theorem 1.14 (Reindexing cutoff increments).**

$$\forall ( \varepsilon \kappa r M a d b u H x y : \mathbb {Q} ) , a = r + M - d \land x = d + b - r \land y = r - u \implies \operatorname{support} ( ( 2 \cdot ( r + M ) + \varepsilon ) , ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , a , H , b , u ) = \operatorname{prefixSquare} ( \varepsilon , d ) - ( \operatorname{prefixSquare} ( \varepsilon , r + x ) - \operatorname{prefixSquare} ( \varepsilon , r ) - x \cdot ( r \cdot ( r + \kappa ) ) + \operatorname{prefixSquare} ( \varepsilon , M + y ) - \operatorname{prefixSquare} ( \varepsilon , M ) - y \cdot ( M \cdot ( M + \varepsilon - \kappa ) ) ) - ( d - ( x + y ) ) \cdot ( q ( \varepsilon , d ) - H )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.support_reindex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The change from cutoff counts to offsets in the full path rewrites the fixed-count support in terms of quadratic prefix polynomials.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.adjacent_boundary`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.adjacent_strict`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.affine_support`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.bottomPrefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.g`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.prefixSquare`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.q`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.rootSupport`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.sum_bottom`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.sum_g`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.sum_q`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.support`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.support_reindex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic.topPrefix`
