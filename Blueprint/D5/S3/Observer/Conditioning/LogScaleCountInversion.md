# Inverting local counts on indexed blocks

## Abstract

When do counts on fixed height offsets determine both the final displacement of a growing index block and its largest adjacent gap?

For block n let h(n) be the final index offset and L(n)>0 its intensity, tending to infinity. At each initial index k≤h(n), the height D(n,k,j) of the jth subsequent occurrence is nonnegative. Its inclusive count C(n,k,a) satisfies D(n,k,j)≤a exactly when j≤C(n,k,a), for a≥0. The count may register tied occurrences. Assume that for every fixed a>0, C(n,k,a)/L(n) tends to a uniformly over all these k, and h(n)/L(n) tends to u. Write X(n)=D(n,0,h(n)), and let G(n) be the maximum of D(n,k,1) over 0≤k≤h(n).

**Theorem 1.1 (The block displacement tends to the scaled endpoint and its mesh vanishes).**

$$X(n) \Rightarrow u \land G(n) \Rightarrow 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/LogScaleCountInversion.count_to_mesh` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scaled index is nonnegative, so its limit u is nonnegative. To control the endpoint within ε, compare the count at u+ε/2 with h(n). After division by L(n), each approximation can be made accurate to ε/8. Thus the count is at least h(n), giving an upper bound for X(n). When u≥ε use u−ε/2 for a strict lower bound by the opposite comparison. For u<ε the nonnegative height already supplies the lower bound.

At the positive offset ε/2, the normalized count eventually exceeds ε/4 simultaneously for every retained starting index. Once L(n)≥4/ε, every such start contains at least one subsequent occurrence within ε/2. This gives uniform control of the largest one-step gap, including the step from the terminal index. The Riemann–von Mangoldt application uses the local intensity log(T)/(2π) and the conditional error estimate for S(T) to verify the count premise.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/LogScaleCountInversion.count_to_mesh`
