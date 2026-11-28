# Balance from Sturmian Factor Complexity

## Abstract

A binary infinite word of factor complexity n + 1 is balanced.

**Definition 1.1 (True-letter count of a factor).**

$$\forall(u:\mathbb{N}\to\operatorname{Bool})(i n:\mathbb{N}),\operatorname{factorTrueCount}(u,i,n)=\sum_{0\leq k<n}[\mathbf{1}_{u(i+k)=\operatorname{true}}]$$

*Formalization.* `D5/S1/Words/Complexity/SturmianBalance.factorTrueCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indicator is one for true and zero for false. The empty factor has count zero.

**Theorem 1.2 (Equal-length factors differ by at most one true letter).**

$$\forall(u:\mathbb{N}\to\operatorname{Bool}),(\forall(n:\mathbb{N}),\lvert\operatorname{wordFactorSet}(u,n)\rvert=n+1)\longrightarrow\forall(i j n:\mathbb{N}),\lvert\operatorname{factorTrueCount}(u,i,n)-\operatorname{factorTrueCount}(u,j,n)\rvert\leq1$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Complexity/SturmianBalance.balanced_of_factor_complexity` (`✓ std3`). ∎

*Citation.* Marston Morse and Gustav A. Hedlund (1940). *Symbolic Dynamics II. Sturmian Trajectories*. DOI: [10.2307/2371431](https://doi.org/10.2307/2371431).

*Commentary.*

For a one-sided infinite word over the binary alphabet, assume there are exactly n + 1 distinct length-n factors for every natural n. Any two equal-length factors then have true-letter counts differing by at most one. A shortest unbalanced pair must have the form 0w0 and 1w1 with w a palindrome. Every factor occurs in every tail. The complexity count makes w the unique factor of its length with two right extensions. Between consecutive occurrences of w, the intervening factors of that length are distinct, which bounds the return length by the length of w plus one. Palindromicity then identifies the letter following the first copy with the one preceding the second. Moving between the two kinds of right extension in both directions forces both mixed factors, making 0w and 1w right-special at the next length.

## References

- Truth anchor: `D5/S1/Words/Complexity/SturmianBalance.balanced_of_factor_complexity`
- Truth anchor: `D5/S1/Words/Complexity/SturmianBalance.factorTrueCount`
