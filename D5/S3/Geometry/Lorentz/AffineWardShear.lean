/- GID: D5/S3/Geometry/Lorentz/AffineWardShear
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/AffineWardShear
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Ward correction and universal obstruction under affine source time shear. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A time shear acts on the spatial derivatives in a compact stress symbol. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Geometry.Lorentz.AffineWardShear

private def transverseA {R : Type*} [CommRing R] (d : Fin 3 → R) : Fin 3 → R :=
  ![d 1, -d 0, 0]

private def transverseB {R : Type*} [CommRing R] (d : Fin 3 → R) : Fin 3 → R :=
  ![d 0 * d 2, d 1 * d 2, -(d 0 ^ 2 + d 1 ^ 2)]

/-- The trace-free compact cross-stress symbol. -/
def stressSymbol {R : Type*} [CommRing R] (d : Fin 3 → R) (i j : Fin 3) : R :=
  transverseA d i * transverseB d j + transverseA d j * transverseB d i

/-- Spatial differentiation at fixed laboratory time after pulling back the potential. -/
def shearedDerivative {R : Type*} [CommRing R] (slope d : Fin 3 → R) (dt : R) (i : Fin 3) : R :=
  d i - slope i * dt

private theorem stress_ward {R : Type*} [CommRing R] (d : Fin 3 → R) (j : Fin 3) :
    (∑ i, d i * stressSymbol d i j) = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_three, stressSymbol, transverseA, transverseB] <;> ring

/-- Reassembly from the sheared potential restores symmetry, zero trace and the Ward identity.
Sampling the original stress components obeys the sheared Ward identity for every symbol
input precisely at zero shear. -/
theorem affine_ward {R : Type*} [CommRing R] (slope : Fin 3 → R) :
    (∀ (d : Fin 3 → R) (dt : R),
      let ds := shearedDerivative slope d dt
      (∀ i j, stressSymbol ds i j = stressSymbol ds j i) ∧
      (∑ i, stressSymbol ds i i) = 0 ∧
      ∀ j, (∑ i, ds i * stressSymbol ds i j) = 0) ∧
    ((∀ (d : Fin 3 → R) (dt : R) (j : Fin 3),
      (∑ i, shearedDerivative slope d dt i * stressSymbol d i j) = 0) ↔ slope = 0) := by
  constructor
  · intro d dt
    dsimp only
    let ds := shearedDerivative slope d dt
    refine ⟨fun i j => add_comm _ _, ?_, stress_ward ds⟩
    change (∑ i, stressSymbol ds i i) = 0
    simp [Fin.sum_univ_three, stressSymbol, transverseA, transverseB]
    ring
  · constructor
    · intro h
      have atFirst2 := h (![1, 0, 0] : Fin 3 → R) 1 1
      have atFirst3 := h (![1, 0, 0] : Fin 3 → R) 1 2
      have atSecond3 := h (![0, 1, 0] : Fin 3 → R) 1 2
      simp [Fin.sum_univ_three, stressSymbol, transverseA, transverseB, shearedDerivative]
        at atFirst2 atFirst3 atSecond3
      funext i
      fin_cases i
      · simpa using atSecond3
      · simpa using atFirst3
      · simpa using atFirst2
    · intro h d dt j
      simpa [h, shearedDerivative] using stress_ward d j

end D5.S3.Geometry.Lorentz.AffineWardShear
