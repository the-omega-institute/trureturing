/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralLimit
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eight tetrahedral qubit factors realize the limiting table with one complex child level. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ProjectionAlgebra
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RationalDistance
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

noncomputable def bloch (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (z : ℂ))/2, ((x : ℂ) - (y : ℂ)*Complex.I)/2;
     ((x : ℂ) + (y : ℂ)*Complex.I)/2, (1 - (z : ℂ))/2]

theorem bloch_hermitian (x y z : ℝ) : (bloch x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bloch, Matrix.conjTranspose_apply, sub_eq_add_neg, mul_comm]

theorem bloch_trace (x y z : ℝ) : trace (bloch x y z) = 1 := by
  simp [bloch, Matrix.trace, Fin.sum_univ_two]
  ring

private theorem offdiag_product (x y : ℂ) :
    (x + y*Complex.I)*(x - y*Complex.I) = x^2 + y^2 := by
  calc
    _ = x^2 - y^2*Complex.I^2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem bloch_idempotent (x y z : ℝ) (unit : x^2+y^2+z^2=1) :
    bloch x y z * bloch x y z = bloch x y z := by
  have norm_eq : (x:ℂ)^2+(y:ℂ)^2+(z:ℂ)^2=1 := by exact_mod_cast unit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bloch, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [div_mul_div_comm, div_mul_div_comm, mul_comm ((x:ℂ)-(y:ℂ)*Complex.I),
      offdiag_product]
    linear_combination norm_eq / 4
  · ring
  · ring
  · rw [div_mul_div_comm, offdiag_product]
    linear_combination norm_eq / 4

theorem bloch_posSemidef (x y z : ℝ) (unit : x^2+y^2+z^2=1) :
    (bloch x y z).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (bloch x y z)
  rwa [(bloch_hermitian x y z).eq, bloch_idempotent x y z unit] at h

theorem bloch_rank (x y z : ℝ) (unit : x^2+y^2+z^2=1) : (bloch x y z).rank = 1 := by
  have h := trace_of_idempotent (bloch_idempotent x y z unit)
  rw [bloch_trace] at h
  exact_mod_cast h.symm

/-- The trace pairing of two Bloch matrices is one half of one plus
the Euclidean inner product of their coefficient vectors. -/
theorem bloch_trace_pair (x y z u v w : ℝ) :
    trace (bloch x y z * bloch u v w) = (((1 + x*u + y*v + z*w)/2 : ℝ) : ℂ) := by
  simp [Matrix.trace, Fin.sum_univ_two, bloch]
  linear_combination (-((y:ℂ)*(v:ℂ))/2) * Complex.I_sq

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

def tetra (i : Fin 4) : Fin 3 → ℝ :=
  ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]] i

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem tetra_dot (i j : Fin 4) :
    (∑ z, tetra i z * tetra j z) = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [tetra, Fin.sum_univ_three]

noncomputable def tetraDir (a : CellLabel) (z : Fin 3) : ℝ :=
  sign a.2 * tetra a.1 z / Real.sqrt 3

theorem dir_dot (a b : CellLabel) :
    (∑ z, tetraDir a z * tetraDir b z) =
      sign a.2 * sign b.2 / 3 * (if a.1 = b.1 then 3 else -1) := by
  have root : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    _ = ∑ z, (sign a.2*sign b.2/3) * (tetra a.1 z * tetra b.1 z) := by
      apply Finset.sum_congr rfl
      intro z _
      unfold tetraDir
      rw [div_mul_div_comm, root]
      ring
    _ = _ := by rw [← Finset.mul_sum, tetra_dot]

theorem dir_unit (a : CellLabel) :
    (tetraDir a 0)^2 + (tetraDir a 1)^2 + (tetraDir a 2)^2 = 1 := by
  have squares := dir_dot a a
  have sign_sq : sign a.2 * sign a.2 = 1 := by
    cases b : a.2 <;> norm_num [sign,b]
  simp [Fin.sum_univ_three, sign_sq, pow_two] at squares ⊢
  exact squares

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open scoped ComplexOrder ComplexConjugate BigOperators

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

noncomputable def tetraProjection (a : CellLabel) : Matrix (Fin 2) (Fin 2) ℂ :=
  bloch (tetraDir a 0) (tetraDir a 1) (tetraDir a 2)

/-- The tetrahedral projection overlaps give the target probability table scaled by 32. -/
theorem projection_law (a b : CellLabel) :
    trace (tetraProjection a * tetraProjection b) =
      ((32 * parameterTable 0 a b : ℝ) : ℂ) := by
  unfold tetraProjection
  rw [bloch_trace_pair]
  apply Complex.ofReal_injective.eq_iff.mpr
  have dot := dir_dot a b
  simp only [Fin.sum_univ_three] at dot
  calc
    _ = (1 + (tetraDir a 0 * tetraDir b 0 + tetraDir a 1 * tetraDir b 1 +
        tetraDir a 2 * tetraDir b 2))/2 := by ring
    _ = _ := by
      rw [dot]
      rcases a with ⟨i,s⟩
      rcases b with ⟨j,t⟩
      cases s <;> cases t <;> by_cases h : i = j <;>
        norm_num [parameterTable,sign,h]

private theorem limit_total :
    ∑ a : CellLabel, ∑ b : CellLabel, parameterTable 0 a b = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  norm_num [parameterTable]

private noncomputable def factor (a : CellLabel) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 32)⁻¹ • tetraProjection a

/-- The limiting eight-label table is attained with one complex child
level. The factors are normalized tetrahedral qubit projectors and
their complements. -/
theorem tetrahedral_limit : DensityAttainable (H := Fin 1) (parameterTable 0) := by
  apply gram_to_density limit_total factor
  · intro a
    exact (bloch_posSemidef _ _ _ (dir_unit a)).smul (by positivity)
  · intro a
    have rank_eq := bloch_rank _ _ _ (dir_unit a)
    have nonzero : ((Real.sqrt 32)⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast (inv_ne_zero (by positivity : Real.sqrt 32 ≠ 0))
    change ((Real.sqrt 32)⁻¹ • tetraProjection a).rank ≤ Fintype.card (Fin 1)
    have scaled : (Real.sqrt 32)⁻¹ • tetraProjection a =
        ((Real.sqrt 32)⁻¹ : ℂ) • tetraProjection a := by
      ext i j
      simp [Complex.real_smul, smul_eq_mul]
    rw [scaled, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nonzero)]
    simpa [tetraProjection] using rank_eq.le
  · intro a b
    change (trace (((Real.sqrt 32)⁻¹ : ℝ) • tetraProjection a *
      (((Real.sqrt 32)⁻¹ : ℝ) • tetraProjection b))).re = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, projection_law]
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have sqrt : (Real.sqrt 32)^2 = 32 := Real.sq_sqrt (by norm_num)
    have h : (Real.sqrt 32)⁻¹ * (Real.sqrt 32)⁻¹ = (1:ℝ)/32 := by
      rw [← pow_two, inv_pow, sqrt, one_div]
    rw [h]
    ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
