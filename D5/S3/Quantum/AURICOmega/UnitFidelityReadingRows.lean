/- GID: D5/S3/Quantum/AURICOmega/UnitFidelityReadingRows
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/UnitFidelityReadingRows
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Bound symmetrized rational reading gaps by an explicit three-point Gram probe. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.Ring

compile_only_with_mathlib

public section

open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.UnitFidelityReadingRows

/-- A single three-point probe controls the symmetrized gap of a directed reading. -/
theorem symmetrized_gap_sq_le {M : Type*} (k : M → M → ℚ)
    (hdiag : ∀ a, k a a = 1) (x y z : M)
    (hgram : ∀ c : Fin 3 → ℚ, 0 ≤ ∑ i, ∑ j, c i * c j *
      k (![x, y, z] i) (![x, y, z] j)) :
    ((k x z + k z x - (k y z + k z y)) / 2) ^ 2 ≤ 2 - k x y - k y x := by
  let d := (k x z + k z x - (k y z + k z y)) / 2
  change d ^ 2 ≤ 2 - k x y - k y x
  apply sub_nonneg.mp
  let c : Fin 3 → ℚ := ![1, -1, -d]
  calc
    0 ≤ ∑ i, ∑ j, c i * c j * k (![x, y, z] i) (![x, y, z] j) := hgram c
    _ = 2 - k x y - k y x - d ^ 2 := by
      simp only [Fin.sum_univ_three, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdiag, d]
      ring

end D5.S3.Quantum.AURICOmega.UnitFidelityReadingRows
