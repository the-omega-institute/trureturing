# Characteristic Palindrome Witnesses

## Abstract

Rotation-cell reflection and finite palindromic-length witnesses for characteristic prefixes.

**Definition 1.1 (Distance after reflection).**

$$\forall(\alpha:\mathbb{R})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ReflectedDistance}(\alpha,q)\iff[\forall(i j r:\mathbb{N}),i<j\longrightarrow\operatorname{Palindrome}(\operatorname{lowerMechanicalFactor}(\alpha,\alpha,j-i,i))\longrightarrow q(r)\leq j-i\longrightarrow j-i<q(r+1)\longrightarrow3<q(r)\longrightarrow\lvert\operatorname{phase}(\alpha,i)-(1-\operatorname{phase}(\alpha,j))\rvert\leq3/q(r)]$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeScore.ReflectedDistance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The comparison concerns palindrome endpoints at the adjacent-denominator cutoff when the smaller denominator exceeds three.

**Theorem 1.2 (Reflected distance at the computed convergents).**

$$\forall(\alpha:\mathbb{R}),\operatorname{Irrational}(\alpha)\longrightarrow0<\alpha\longrightarrow\alpha<1\longrightarrow\operatorname{ReflectedDistance}(\alpha,\operatorname{convergentDenominator}(\alpha))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScore.pinned_reflected_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The common open cell has width at most three divided by the cutoff denominator.

**Theorem 1.3 (Score change across a palindrome).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ConvergentBounds}(\alpha,p,q)\longrightarrow\operatorname{ReflectedDistance}(\alpha,q)\longrightarrow\forall(m i j:\mathbb{N}),i<j\longrightarrow\operatorname{Palindrome}(\operatorname{lowerMechanicalFactor}(\alpha,\alpha,j-i,i))\longrightarrow\lvert\operatorname{score}(\alpha,q,m,j)-\operatorname{score}(\alpha,q,m,i)\rvert\leq32\pi$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScore.palindrome_score_edge_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The length chooses a convergent cutoff. Small denominators use the unit-interval bound and larger ones use reflected distance.

**Theorem 1.4 (Finite characteristic-prefix witness).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ConvergentBounds}(\alpha,p,q)\longrightarrow\operatorname{ReflectedDistance}(\alpha,q)\longrightarrow\forall(m:\mathbb{N}),5\leq m\longrightarrow\exists(n:\mathbb{N}),1\leq n\land n\leq4q(m+1)\land\operatorname{ceil}{[(m-4)/(64\pi)]}\leq\operatorname{PL}(\operatorname{lowerMechanicalFactor}(\alpha,\alpha,n,0))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScore.characteristic_finite_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Telescoping the score along a minimal factorization turns the endpoint score into a lower bound for palindromic length.

**Theorem 1.5 (From palindromic length to length).**

$$\forall(\alpha:\mathbb{R})(m n:\mathbb{N}),\operatorname{ceil}{[(m-4)/(64\pi)]}\leq\operatorname{PL}(\operatorname{lowerMechanicalFactor}(\alpha,\alpha,n,0))\longrightarrow\operatorname{ceil}{[(m-4)/(64\pi)]}\leq n$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScore.witness_length_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Single letters give an upper bound for palindromic length by the length of the prefix.

**Theorem 1.6 (A cutoff for any length threshold).**

$$\forall(B:\mathbb{N}),\exists(M:\mathbb{N}),\forall(m n:\mathbb{N}),M\leq m\longrightarrow\operatorname{ceil}{[(m-4)/(64\pi)]}\leq n\longrightarrow B\leq n$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScore.witness_lengths_eventually_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the cutoff greater than four plus the threshold multiplied by 64π.

**Theorem 1.7 (Reflection in a characteristic palindrome).**

$$\forall(\alpha:\mathbb{R})[\operatorname{Fact}(\operatorname{Irrational}(\alpha))](i j:\mathbb{N}),0<\alpha\longrightarrow\alpha<1\longrightarrow i<j\longrightarrow\operatorname{Palindrome}(\operatorname{lowerMechanicalFactor}(\alpha,\alpha,j-i,i))\longrightarrow\exists(r:\operatorname{Fin}(j-i+1)),\operatorname{phase}(\alpha,i)\in\operatorname{Ioo}(\operatorname{rotationCut}(\alpha,j-i+1,\operatorname{r}.\operatorname{castSucc}),\operatorname{rotationCut}(\alpha,j-i+1,\operatorname{r}.\operatorname{succ}))\land1-\operatorname{phase}(\alpha,j)\in\operatorname{Ioo}(\operatorname{rotationCut}(\alpha,j-i+1,\operatorname{r}.\operatorname{castSucc}),\operatorname{rotationCut}(\alpha,j-i+1,\operatorname{r}.\operatorname{succ}))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScore.reflected_palindrome_cell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A characteristic palindrome on the half-open index interval [i,j) has the same successive floor increments as the readout from the reflected terminal phase. The two characteristic phases avoid all relevant cuts by irrationality and positivity of the orbit indices. The common floor profile puts both phases in the same open rotation cell.

**Theorem 1.8 (Finite witness at the computed convergents).**

$$\forall(\alpha:\mathbb{R})(m:\mathbb{N}),\operatorname{Irrational}(\alpha)\longrightarrow0<\alpha\longrightarrow\alpha<1\longrightarrow5\leq m\longrightarrow\exists(n:\mathbb{N}),1\leq n\land n\leq4\operatorname{convergentDenominator}(\alpha,m+1)\land\operatorname{ceil}{[(m-4)/(64\pi)]}\leq\operatorname{PL}(\operatorname{lowerMechanicalFactor}(\alpha,\alpha,n,0))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScore.pinned_characteristic_finite_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The convergent grid bounds the rotation-cell width by three divided by the cutoff denominator. Each palindrome piece changes the score by at most 32π. Telescoping along a minimum palindrome factorization and applying the finite score witness gives the stated ceiling lower bound.

**Theorem 1.9 (Witness lengths exceed any fixed threshold).**

$$\forall(\alpha:\mathbb{R})(B:\mathbb{N}),\operatorname{Irrational}(\alpha)\longrightarrow0<\alpha\longrightarrow\alpha<1\longrightarrow\exists(M:\mathbb{N}),\forall(m:\mathbb{N}),M\leq m\longrightarrow\exists(n:\mathbb{N}),1\leq n\land B\leq n\land n\leq4\operatorname{convergentDenominator}(\alpha,m+1)\land\operatorname{ceil}{[(m-4)/(64\pi)]}\leq\operatorname{PL}(\operatorname{lowerMechanicalFactor}(\alpha,\alpha,n,0))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScore.pinned_characteristic_witnesses_eventually_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factorization into single letters bounds palindromic length by word length. The ceiling lower bound for the witness cost therefore also bounds its length, and this bound grows with the cutoff.

## References

- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.ReflectedDistance`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.characteristic_finite_witness`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.palindrome_score_edge_le`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.pinned_characteristic_finite_witness`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.pinned_characteristic_witnesses_eventually_ge`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.pinned_reflected_distance`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.reflected_palindrome_cell`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.witness_length_lower_bound`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScore.witness_lengths_eventually_ge`
- Dependency: [D5/S1/Phase/CharacteristicPalindromeContinuants](CharacteristicPalindromeContinuants.md)
- Dependency: [D5/S1/Words/Mechanical/MechanicalFactorComplexity](../Words/Mechanical/MechanicalFactorComplexity.md)
- Dependency: [D5/S1/Words/Palindromes/FridPrefix/PalindromicLength](../Words/Palindromes/FridPrefix/PalindromicLength.md)
