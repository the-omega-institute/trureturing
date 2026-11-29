# Logarithmic Palindromic Length from Sturmian Complexity

## Abstract

The bounded-type logarithmic lower bound under the factor-complexity definition of Sturmian words.

**Definition 1.1 (Maximum factor palindromic length).**

$$\forall(u:\mathbb{N}\to\operatorname{Bool})(n:\mathbb{N}),\operatorname{maxFactorPalindromicLength}(u,n)=\max_{v\in\operatorname{wordFactorSet}(u,n)}\operatorname{PL}(\operatorname{List}.\operatorname{ofFn}(v))$$

*Formalization.* `D5/S1/Phase/SturmianComplexityPalindromicLength.maxFactorPalindromicLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite factor set is nonempty because the prefix is one of its members. List.ofFn reads the full factor in order.

**Theorem 1.2 (Arbitrarily large logarithmic witnesses).**

$$\forall(\alpha:\mathbb{R})(B:\mathbb{N})(u:\mathbb{N}\to\operatorname{Bool}),\operatorname{Irrational}(\alpha)\longrightarrow0<\alpha\longrightarrow\alpha<1\longrightarrow\operatorname{BoundedPartialQuotients}(\alpha,B)\longrightarrow(\forall(n:\mathbb{N}),\operatorname{wordFactorSet}(u,n)=\operatorname{wordFactorSet}(\operatorname{lowerMechanicalWord}(\alpha,\alpha),n))\longrightarrow\forall(c:\mathbb{R}),0\leq c\longrightarrow c<\frac{1}{64\pi\operatorname{ln}(B+1)}\longrightarrow\forall(N:\mathbb{N}),\exists(n:\mathbb{N}),N\leq n\land2\leq n\land c<\frac{\operatorname{maxFactorPalindromicLength}(u,n)}{\operatorname{ln}(n)}$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/SturmianComplexityPalindromicLength.frequently_log_lt_of_characteristic_language` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The characteristic witnesses occur in any word with the characteristic factor language. Their length is bounded by four times the corresponding continuant denominator, which grows at most exponentially when the partial quotients are bounded.

**Theorem 1.3 (Limsup bound from characteristic-language equality).**

$$\forall(\alpha:\mathbb{R})(B:\mathbb{N})(u:\mathbb{N}\to\operatorname{Bool}),\operatorname{Irrational}(\alpha)\longrightarrow0<\alpha\longrightarrow\alpha<1\longrightarrow\operatorname{BoundedPartialQuotients}(\alpha,B)\longrightarrow(\forall(n:\mathbb{N}),\operatorname{wordFactorSet}(u,n)=\operatorname{wordFactorSet}(\operatorname{lowerMechanicalWord}(\alpha,\alpha),n))\longrightarrow0<\frac{1}{64\pi\operatorname{ln}(B+1)}\land\frac{1}{64\pi\operatorname{ln}(B+1)}\leq\operatorname{limsup}_{n\to\infty}\frac{\operatorname{maxFactorPalindromicLength}(u,n)}{\operatorname{ln}(n)}$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/SturmianComplexityPalindromicLength.log_limsup_lower_bound_of_characteristic_language` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existence of arbitrarily large witnesses for each constant below the bound implies that the extended-real limsup is at least the bound.

**Theorem 1.4 (Conjecture 6 using the factor-complexity premise).**

$$\forall(\alpha:\mathbb{R})(B:\mathbb{N})(u:\mathbb{N}\to\operatorname{Bool}),\operatorname{BoundedPartialQuotients}(\alpha,B)\longrightarrow(\lim_{n\to\infty}\frac{\operatorname{factorTrueCount}(u,0,n)}{n}=\alpha)\longrightarrow(\forall(n:\mathbb{N}),\lvert\operatorname{wordFactorSet}(u,n)\rvert=n+1)\longrightarrow0<\frac{1}{64\pi\operatorname{ln}(B+1)}\land\frac{1}{64\pi\operatorname{ln}(B+1)}\leq\operatorname{limsup}_{n\to\infty}\frac{\operatorname{maxFactorPalindromicLength}(u,n)}{\operatorname{ln}(n)}$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/SturmianComplexityPalindromicLength.sturmian_complexity_log_limsup_lower_bound` (`✓ std3`). ∎

*Resolves.* `Problems/ambroz-pelantova-2018-sturmian-palindromic-length` (proved) by `D5/S1/Phase/SturmianComplexityPalindromicLength.sturmian_complexity_log_limsup_lower_bound`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ambroz-pelantova-2018-sturmian-palindromic-length","declaration_gid":"D5/S1/Phase/SturmianComplexityPalindromicLength.sturmian_complexity_log_limsup_lower_bound","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Petr Ambrož and Edita Pelantová (2018). *A note on palindromic length of Sturmian sequences*. URL: <https://arxiv.org/abs/1808.08879v1>.

*Commentary.*

A one-sided binary word with n + 1 factors of every length and true-letter frequency α has the characteristic language at α. When all positive-index partial quotients exist and are bounded by B, the slope is irrational and the logarithmic limsup of maximum factor palindromic length is at least 1/(64π log(B + 1)), which is positive.

## References

- Truth anchor: `D5/S1/Phase/SturmianComplexityPalindromicLength.frequently_log_lt_of_characteristic_language`
- Truth anchor: `D5/S1/Phase/SturmianComplexityPalindromicLength.log_limsup_lower_bound_of_characteristic_language`
- Truth anchor: `D5/S1/Phase/SturmianComplexityPalindromicLength.maxFactorPalindromicLength`
- Truth anchor: `D5/S1/Phase/SturmianComplexityPalindromicLength.sturmian_complexity_log_limsup_lower_bound`
- Dependency: [D5/S1/Phase/CharacteristicPalindromeScore](CharacteristicPalindromeScore.md)
- Dependency: [D5/S1/Words/Complexity/SturmianFactorLanguage](../Words/Complexity/SturmianFactorLanguage.md)
