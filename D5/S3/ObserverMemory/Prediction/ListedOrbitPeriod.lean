/- GID: D5/S3/ObserverMemory/Prediction/ListedOrbitPeriod
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Prediction/ListedOrbitPeriod
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: An orbit within n listed states has entry time plus period at most n, as do readouts. -/

module
prelude
public import OmegaMath.Computability.FiniteOrbit

/-! Orbits of a map whose states lie in a finite list.

`orbit F x t` is the state after `t` steps of `F` from `x`. The states need no equality test, and
the list may contain repetitions. The theorem applies a proof from `Omega.FiniteOrbit` of
OmegaMath. It is the statement of `finite_orbit_and_readout_eventually_periodic` in
`D5/S3/ObserverMemory/Prediction/FiniteOrbitPeriodBound`, with a list of states in place of a finite
type and without Mathlib.
-/

@[expose] public section

namespace D5.S3.ObserverMemory.Prediction.ListedOrbitPeriod

open Omega Omega.FiniteOrbit

universe u v

/-- If the first `n + 1` states of an orbit lie in a list of length `n`, there are `μ` and `p > 0`
with `μ + p ≤ n` such that the orbit and every readout `q` of it have period `p` from step `μ`
on. -/
theorem orbit_and_readout_period {S : Type u} {O : Type v} (F : S → S) (q : S → O) (x : S)
    (states : Omega.List S)
    (cover : ∀ t, Omega.Nat.le t states.length → Omega.List.Mem (orbit F x t) states) :
    Omega.Exists (fun μ : Omega.Nat => Omega.Exists (fun p : Omega.Nat =>
      Omega.And (Omega.Nat.lt Omega.Nat.zero p)
        (Omega.And (Omega.Nat.le (μ.add p) states.length)
          (∀ t : Omega.Nat, Omega.Nat.le μ t →
            Omega.And (Omega.Eq (orbit F x (t.add p)) (orbit F x t))
              (Omega.Eq (q (orbit F x (t.add p))) (q (orbit F x t))))))) :=
  exists_period F q x states cover

end D5.S3.ObserverMemory.Prediction.ListedOrbitPeriod
