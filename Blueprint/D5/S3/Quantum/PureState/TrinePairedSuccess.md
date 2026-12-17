# Paired-label success in heralded trine cloning

## Abstract

The sharp success sum for a designated pair of trine inputs and the compatible third-label probabilities.

Let ω be any primitive cube root of unity and let σ be any permutation of the three labels. The favored labels are σ(0) and σ(1), and the third label is σ(2). Write A and B for the two-copy and three-copy Gram matrices. For arbitrary complex three-by-three matrices S and R, let F(S,R) mean S and R are positive semidefinite and R = A − B ∘ S. Let P(S) be the sum of the real parts of the two favored diagonal entries and T(S) the real part of the third diagonal entry.

Let v, w and e be the column vectors obtained from (1,−1,0), (1,1,7/4) and (0,0,1), respectively. To obtain any of the three vectors in the original coordinates, take the coordinate at σ inverse of i and multiply it by the conjugate of ω to the power i.

The primitive root keeps the input rays distinct. At ω = 1, identical inputs admit the all-ones success Gram and zero residual, giving a pair sum of two. Distinct labels matter too. In the phase coordinates the success Gram with diagonal (9/10, 0, 0) and no cross entries is feasible. Counting its first label twice would give 9/5. Both positivity conditions matter. Under the exact residual relation, the success Gram 3I − 2J gives zero residual and pair sum two when success positivity is dropped, where J is the all-ones matrix. The success Gram I gives an indefinite residual and pair sum two when residual positivity is dropped. Without the residual relation, S = I and R = 0 also give two. These examples are checked by direct substitution.

**Theorem 1.1 (Sharp pair sum and complete third-label interval).**

$$\begin{aligned}&\forall S,R, F\left(S, R\right) \Rightarrow P\left(S\right) \le \frac{12}{7},\\&\forall t\in\mathbb{R}, \forall S,R, (F\left(S, R\right) \land P\left(S\right)=\frac{12}{7} \land T\left(S\right)=t) \Leftrightarrow \\& (0 \le t \le \frac{9}{16} \land S=\frac{6}{7}vv^{*}+tee^{*} \land R=\frac{1}{7}ww^{*}+(\frac{9}{16}-t)ee^{*}),\\&\forall t\in\mathbb{R}, (\exists S,R, (F\left(S, R\right) \land P\left(S\right)=\frac{12}{7} \land T\left(S\right)=t)) \Leftrightarrow 0 \le t \le \frac{9}{16}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrinePairedSuccess.paired_success_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the upper bound, the pair-sum gap is a nonnegative sum of one quadratic form in the success Gram and one in the failure Gram. At equality both tested vectors belong to the corresponding kernels. The two equations in the third row fix the two cross entries of the success Gram.

The remaining success diagonal and the complementary failure quadratic form give exactly the two endpoints. Positive combinations of the indicated outer products exhibit every intermediate value.

## References

- Truth anchor: `D5/S3/Quantum/PureState/TrinePairedSuccess.paired_success_optimum`
- Dependency: [D5/S3/Quantum/PureState/TrineHeraldedCloning](TrineHeraldedCloning.md)
