/- GID: D5/S1/FixedPoints/CyclicFiniteChainExactPeriods
   generality: G
   mirror-B: D5/B/S1/FixedPoints/CyclicFiniteChainExactPeriods
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact point and orbit counts for each positive period of a cyclic finite chain. -/

import D5.S1.Dynamics.PeriodicOrbits.OrbitCounting
import D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts
import Mathlib.Order.Setoid.Basic

/-! The divisor partition and actual orbit phases give exact counts on the periodic restriction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.FixedPoints.CyclicFiniteChainExactPeriods

open Function
open D5.S1.Dynamics.PeriodicOrbits.OrbitCounting
  (Stratum Orbits fixedCount delta delta_fixed_count multiplicity_eq_orbit_card stratum_card)
open CyclicFiniteChains
open CyclicFiniteChainOrbitCounts
open OddCyclicFiniteChains (SingleSeam periodicRanks)
open scoped BigOperators

/-- Points are identified precisely when they determine the same forward cycle. -/
def OrbitClasses {α : Type*} (F : α → α) (h : ℕ) :=
  Quotient (Setoid.ker (fun x : Stratum F h => periodicOrbit F x.val))

variable {k : ℕ} [NeZero k]

/-- The carrier of valid labeled configurations that lie on cycles. -/
abbrev PeriodicStates (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ) :=
  {x : Fin k → ℕ // Valid n x ∧ x ∈ periodicPts (tick f)}

/-- Least-period fibers measured under the original tick on labeled configurations. -/
abbrev ExactStates (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ) (h : ℕ) :=
  {x : PeriodicStates n f // minimalPeriod (tick f) x.val = h}

instance (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ) : Finite (PeriodicStates n f) :=
  Finite.of_injective (fun (x : PeriodicStates n f) i => (⟨x.val i, x.property.1 i⟩ : Fin (n i)))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

/-- The original synchronous tick restricted to valid periodic configurations. -/
def periodicTick (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) : PeriodicStates n f → PeriodicStates n f :=
  fun x => ⟨tick f x.val, (fun i => by
    simpa only [tick, sub_add_cancel] using hb (i - 1) (x.val (i - 1)) (x.property.1 (i - 1))),
    (show Semiconj (tick f) (tick f) (tick f) from fun _ => rfl).mapsTo_periodicPts x.property.2⟩

private theorem periodicTick_return (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (t : ℕ) (x : PeriodicStates n f) :
    IsPeriodicPt (periodicTick n f hb) t x ↔ IsPeriodicPt (tick f) t x.val := by
  have hs : Semiconj (Subtype.val : PeriodicStates n f → _) (periodicTick n f hb) (tick f) :=
    fun _ => rfl
  change (periodicTick n f hb)^[t] x = x ↔ (tick f)^[t] x.val = x.val
  rw [← hs.iterate_right t x]
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

private theorem periodicTick_fixed_card (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (t : ℕ) :
    Nat.card {x // IsPeriodicPt (periodicTick n f hb) t x} =
      Nat.card {x : PeriodicStates n f // IsPeriodicPt (tick f) t x.val} :=
  Nat.card_congr (Equiv.subtypeEquivRight (periodicTick_return n f hb t))

private theorem periodicTick_stratum_card (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (h : ℕ) :
    Nat.card (ExactStates n f h) = Nat.card (Stratum (periodicTick n f hb) h) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    rw [minimalPeriod_eq_minimalPeriod_iff.mpr (fun t => periodicTick_return n f hb t x)])

/-- The fixed-count sequence of the single reversing seam, indexed by tick. -/
def twistedFixedCounts (k r t : ℕ) : ℕ :=
  if gcd (2 * k) t ∣ k then (if Odd r then 1 else 0) else r ^ (gcd (2 * k) t / 2)

private theorem period_counts {α : Type*} [Finite α] (F : α → α) (counts : ℕ → ℕ)
    (hcounts : ∀ t, Nat.card {x // IsPeriodicPt F t x} = counts t) {h : ℕ} (hh : 0 < h) :
    (Nat.card (Stratum F h) : ℤ) = delta counts h ∧
    delta counts h = (h : ℤ) * (Nat.card (OrbitClasses F h) : ℤ) := by
  classical
  let := Fintype.ofFinite α
  have hfixed : fixedCount F = counts := by
    funext t
    rw [← hcounts t, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x => IsPeriodicPt F t x)).symm
  have hdelta := delta_fixed_count F hh
  rw [hfixed, multiplicity_eq_orbit_card F hh] at hdelta
  have e : OrbitClasses F h ≃ Orbits F h := Setoid.quotientKerEquivRange _
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, stratum_card F hh, Nat.cast_mul]
    exact hdelta.symm
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    exact hdelta

/-- The exact point count and orbit multiplicity for order-preserving edges. -/
theorem even_exact_period_count (n : Fin k → ℕ) (h : ℕ) (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i)) (hb : ∀ i a, a < n i → f i a < n (i + 1)) (hh : 0 < h) :
    (Nat.card (ExactStates n f h) : ℤ) =
      delta (fun t => Nat.card (Equilibria n f) ^ gcd k t) h ∧
    delta (fun t => Nat.card (Equilibria n f) ^ gcd k t) h =
      (h : ℤ) * (Nat.card (OrbitClasses (periodicTick n f hb) h) : ℤ) := by
  rw [periodicTick_stratum_card n f hb]
  exact period_counts _ _ (fun t =>
    (periodicTick_fixed_card n f hb t).trans (even_fixed_iterate_count n t f hf hb)) hh

/-- The exact point count and orbit multiplicity for a single reversing seam. -/
theorem odd_exact_period_count (n : Fin k → ℕ) (h : ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam) (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (hn : ∀ i, 0 < n i) (hh : 0 < h) :
    (Nat.card (ExactStates n f h) : ℤ) =
      delta (twistedFixedCounts k (periodicRanks n f (seam + 1)).card) h ∧
    delta (twistedFixedCounts k (periodicRanks n f (seam + 1)).card) h =
      (h : ℤ) * (Nat.card (OrbitClasses (periodicTick n f hb) h) : ℤ) := by
  rw [periodicTick_stratum_card n f hb]
  exact period_counts _ _ (fun t =>
    (periodicTick_fixed_card n f hb t).trans (odd_fixed_iterate_count n t f seam hf hb hn).1) hh

end D5.S1.FixedPoints.CyclicFiniteChainExactPeriods
