# Dissipative observable derivative

## Abstract

A bounded time-dependent observable has an exact dissipative Schrödinger derivative.

**Theorem 1.1 (Observable derivative under dissipative Schrödinger evolution).**

Lean statement: `D5/S3/HilbertOperators/DissipativeObservable.observable_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/DissipativeObservable.observable_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a complex inner-product space, bounded symmetric Hamiltonian and dissipative operators, and a differentiable state and observable, the observable expectation has an exact derivative.

It consists of the explicit time derivative of the observable, the imaginary unit times the Hamiltonian commutator, and the dissipative anticommutator. The identity applies to bounded occupation sections.

The radiation occupation-dissipation argument uses this identity before passing to the weighted variational Hilbert scale by a separate limiting argument.

## References

- Truth anchor: `D5/S3/HilbertOperators/DissipativeObservable.observable_derivative`
