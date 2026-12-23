# Simultaneous Fubini–Study record budgets

## Abstract

A scalar cutoff decides heterogeneous angle budgets for records sharing a unit anchor.

**Theorem 1.1 (The weighted anchor-overlap bound).**

$$((\Vert a \Vert = 1) \land ((\forall i \in \iota,\; \Vert v\left(i\right) \Vert = 1) \land ((\forall i \in \iota,\; (0 \le c\left(i\right)) \land (c\left(i\right) \le \Vert \langle a, v\left(i\right) \rangle \Vert)) \land ((\forall i \in \iota,\; 0 \le w\left(i\right)) \land (\forall i \in \iota,\; \forall j \in \iota,\; (i \neq j) \Rightarrow (\Vert \langle v\left(i\right), v\left(j\right) \rangle \Vert \le \gamma)))))) \Rightarrow ((\sum_{i \in \iota}(c\left(i\right) \cdot w\left(i\right)))^{2} \le (1-\gamma) \cdot \sum_{i \in \iota}((w\left(i\right))^{2})+\gamma \cdot (\sum_{i \in \iota}(w\left(i\right)))^{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/FubiniStudyRecordFeasibility.weighted_record_overlap_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take unit vectors a and v(i) in a complex inner product space, indexed by a finite type. The nonnegative thresholds c(i) are at most the corresponding anchor-overlap moduli. The weights w(i) are nonnegative. Every pair of distinct records has overlap modulus at most γ. Rephase the records independently to make their anchor overlaps nonnegative real. Cauchy–Schwarz bounds the weighted overlap by the norm of the weighted sum. The diagonal terms in the squared norm use unit length. The other terms use the cap γ.

**Theorem 1.2 (The exact cutoff for unequal budgets).**

$$((0 \le \gamma < 1) \land (\forall i \in Fin\left(n\right),\; c\left(i\right) \in [0,1])) \Rightarrow (\exists! t:\mathbb{R}, (t \in [0,1]) \land (((1-\gamma) \cdot t = \gamma \cdot \sum_{i \in Fin\left(n\right)}(max\left(c\left(i\right)-t, 0\right))) \land ((\sum_{i \in Fin\left(n\right)}(c\left(i\right) \cdot \frac{max\left(c\left(i\right)-t, 0\right)}{1-\gamma}) \le 1) \Leftrightarrow (\exists a \in EuclideanSpace\left(\mathbb{C}, Fin\left(max\left(1, n\right)\right)\right),\; \exists v \in Fin\left(n\right) \to EuclideanSpace\left(\mathbb{C}, Fin\left(max\left(1, n\right)\right)\right),\; (\Vert a \Vert = 1) \land ((\forall i \in Fin\left(n\right),\; \Vert v\left(i\right) \Vert = 1) \land ((\forall i \in Fin\left(n\right),\; c\left(i\right) \le \Vert \langle a, v\left(i\right) \rangle \Vert) \land (\forall i \in Fin\left(n\right),\; \forall j \in Fin\left(n\right),\; (i \neq j) \Rightarrow (\Vert \langle v\left(i\right), v\left(j\right) \rangle \Vert \le \gamma))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/FubiniStudyRecordFeasibility.record_overlap_feasibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let 0 ≤ γ < 1 and let c(i) lie in the unit interval for all n records. The unique cutoff t in that interval balances (1 − γ)t with the sum of the excess thresholds multiplied by γ. A configuration exists precisely when the clipped weighted sum in the formula is at most one. The ambient complex dimension is max(1,n) and includes a unit anchor for the empty family.

Set w(i) = max(c(i) − t,0)/(1 − γ). The cutoff equation turns the upper quadratic bound evaluated at w into the clipped weighted sum itself. The converse uses a family with Gram matrix (1 − γ)I + γ11ᵀ. Its weighted sum has squared norm equal to the clipped weighted sum and overlap max(c(i),t) with record i. Normalize the sum when it is nonzero. When the sum vanishes, every threshold vanishes and a coordinate unit vector is an anchor.

## References

- Truth anchor: `D5/S3/QuantumBounds/FubiniStudyRecordFeasibility.record_overlap_feasibility`
- Truth anchor: `D5/S3/QuantumBounds/FubiniStudyRecordFeasibility.weighted_record_overlap_bound`
