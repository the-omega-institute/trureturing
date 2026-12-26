# Half agreement under a parity-reversing toggle

## Abstract

An unused input bit pairs correct and incorrect predictions of full parity.

**Theorem 1.1 (A prediction-invariant toggle pairs the two agreement classes).**

$$\forall A \in \operatorname{FiniteType},\; \forall T \in A \to A,\; Involutive\left(T\right) \Rightarrow \left(\forall P \in A \to \operatorname{Bool},\; \forall Q \in A \to \operatorname{Bool},\; \left(\forall x \in A,\; P\left(T\left(x\right)\right) = P\left(x\right)\right) \Rightarrow \left(\left(\forall x \in A,\; Q\left(T\left(x\right)\right) \ne Q\left(x\right)\right) \Rightarrow 2 \cdot Card\left(Agreement\left(A, P, Q\right)\right) = Card\left(A\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Prediction/ParityToggleAgreement.twice_agreement_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a finite assignment type, T an involution, and P and Q Boolean-valued maps on A. Agreement(A, P, Q) is the set of assignments where the prediction P equals the target Q. If T preserves P and changes Q at each assignment, then T maps each correct prediction to an incorrect one and conversely. The two classes have the same size and partition A.

For full parity, flipping an unread bit preserves the prediction and changes parity. A four-bit context with a shallow table indexed by its two low bits has such an unread bit. Each table therefore matches exactly eight of the sixteen contexts.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Prediction/ParityToggleAgreement.twice_agreement_card`
