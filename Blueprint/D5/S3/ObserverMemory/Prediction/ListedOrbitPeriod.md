# Period of an orbit within a list of states

## Abstract

An orbit within n listed states has entry time plus period at most n, as do readouts.

A function F acts on the states of a type S, and orbit(F, x, t) is the state after t steps from x. The states need no equality test. A finite list s of states with length(s) entries is given, possibly with repetitions.

The module on the period bound for finite types states the same bounds for a finite type of states. The mathematics belongs to OmegaMath, and the theorem below applies its proofs.

**Theorem 1.1 (Entry time and period of an orbit and its readouts).**

$${(\forall F, q, x, s, {(\forall t, t \le \operatorname{length}\left(s\right) \Rightarrow \operatorname{mem}\left(\operatorname{orbit}\left(F, x, t\right), s\right))} \Rightarrow {(\exists e, p, \left(0 < p \land e + p \le \operatorname{length}\left(s\right)\right) \land {(\forall t, e \le t \Rightarrow \left(\operatorname{orbit}\left(F, x, t + p\right) = \operatorname{orbit}\left(F, x, t\right) \land \operatorname{q}\left(\operatorname{orbit}\left(F, x, t + p\right)\right) = \operatorname{q}\left(\operatorname{orbit}\left(F, x, t\right)\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Prediction/ListedOrbitPeriod.orbit_and_readout_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The letter e, written μ in the Lean source, is a step from which on the orbit is periodic, and p is a period. The readout q is an arbitrary function on the states. Only the first length(s) + 1 states of the orbit are assumed to be in the list; the conclusion covers all steps.

This is Omega.FiniteOrbit.exists_period.

## References

- Truth anchor: `D5/S3/ObserverMemory/Prediction/ListedOrbitPeriod.orbit_and_readout_period`
