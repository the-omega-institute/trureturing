# Several Margin-Gap Classes in Cooperative Fill

## Abstract

Equal-gap classes reduce the exact minimum over directions to a capacity recurrence.

**Theorem 1.1 (Exact class-count score and fill criterion).**

$$\begin{aligned}\operatorname{CountBound}\left(m, k\right) \land\\(\forall r, z, z \le \operatorname{P}\left(r\right) \Leftrightarrow \exists v, \operatorname{ProfileScore}\left(r, v\right) \land z \le v) \land\\(\forall r, n, \operatorname{Fill}\left(r, n\right) \Leftrightarrow \forall v, \operatorname{ProfileScore}\left(r, v\right) \Rightarrow\\2(r+1)D+v \le 2n+kr)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/MultiGapFill.multi_gap_fill` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a wall-free rectangle with natural left and right margins and a reachable whole-source distance D at least the number k of bilateral axes. Fix any enumeration of these axes by increasing absolute margin gap. Group the axes into nonempty classes of strictly increasing gap g with sizes m. Within each class the enumeration preserves axis order. The empty bilateral set has the empty list of classes.

A profile has lower centered coordinate a and a positive lower count l in each class. The first l coordinates equal a and the remaining m minus l equal a plus two. Both used levels lie on the nonnegative radius-r parity grid, and the largest value of an earlier class is at most the smallest of a later class. This describes an attained full-grid optimum by the balanced fill theorem. Each admissible profile expands to a valid probe by the inverse alignment.

Let H be twice D minus the baseline capacity that includes both margins on bilateral axes and twice the available margin on one-sided axes. Let T be the nonnegative part of the ceiling of half the sum of H and all products g times m. Choosing p positive signs in each class is feasible exactly when the sum of g times p is at least T. The class cost is a times the difference of twice p and m, plus four times the positive part of p minus l, minus twice the difference of m and l. Putting the positive signs at the smallest coordinates of the class attains it. The class choices are independent once their counts satisfy the common threshold.

The recurrence for a remaining natural capacity t tries each count from zero to m in the first class and adds its cost to the tail cost at t minus g times p, with the subtraction truncated at zero. It takes the minimum over reachable terms. An empty tail returns zero at capacity zero and is unreachable at positive capacity. The root capacity is T. The result uses products of class counts to bound the total tuples before imposing the threshold. This product is at most the number of sign vectors and strictly smaller whenever some class has at least two axes.

CountBound(m,k) is the weak and strict product comparison just described. P(r) is the full parity-grid score. ProfileScore(r,v) means some admissible profile has recurrence value v. Fill(r,n) means a whole-source family at nearest distance exactly D fills by tick n at width r plus one. The two equivalences hold for the same class decomposition at every radius. Checking every admissible profile in the tick law is equivalent to testing an attaining profile.

The take-or-skip capacity update in Staudacher, Wagner and Filipp (2022), Algorithm 1, DOI 10.3390/g13010006, counts coalition multiplicities. Here the recurrence minimizes attained scores over counts within each equal margin class. A bottom-up implementation can share equal remaining capacities. The recursive definition and equivalences give no bit-complexity bound for the outer maximization.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/MultiGapFill.multi_gap_fill`
- Dependency: [D5/S3/Combinatorics/Polycubes/BalancedFillProbe](BalancedFillProbe.md)
