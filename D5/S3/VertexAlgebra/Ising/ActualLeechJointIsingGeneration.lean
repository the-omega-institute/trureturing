/- GID: D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite joint highest-weight generation for the actual Leech Ising frame. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.ActualLeechIsingFrame
import D5.S3.VertexAlgebra.Lattice.LeechFrame.ActualLeechNormFourFrame
import D5.S3.VertexAlgebra.Ising.IsingNegativeSectorCoverage
import D5.S3.VertexAlgebra.Ising.IsingJointGradedGeneration
import D5.S3.VertexAlgebra.Lattice.LeechLowSpectrum

/-! Joint highest-weight generators for the literal 48-axis frame on the actual
Leech twisted odd sector. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

noncomputable section

namespace D5.S3.VertexAlgebra.ActualLeechJointIsingGeneration

open ActualLeechHyperbolic (leechData leech_spec)
open ActualLeechNormFourFrame (charge charge_norm)
open ActualLeechIsingFrame (AxisIndex Orbifold axis axisMode sign conformalState conformalMode
  conformal_mode_sum axis_modes_commute axis_virasoro)
open IsingGradedSplitting
open IsingGradedSplitting.ActualNegative (totalGrade totalGrade_finite iSup_totalGrade
  totalGrade_eq_bot_of_lt_two negativeMode negativeMode_mem_totalGrade hasIsingCubic_negative)
open HalfFock.LatticeHalfFockParityField (paritySpace)
open HalfFock.NormFourAxisAdjoint (ising_mode_adjoint)
open LatticeGeneratingFieldLocality (Charge bilinear)
open LatticeHalfFockGradedTrace (actualTensorL0)
open TwistedGround.Orbifold
open scoped BigOperators InnerProductSpace VertexOperator

open private leech_unit leech_positive sign_sq from
  D5.S3.VertexAlgebra.Lattice.LeechFrame.ActualLeechIsingFrame
open private no_roots from D5.S3.VertexAlgebra.Lattice.LeechLowSpectrum
open private negativeInnerCore mem_totalGrade from D5.S3.VertexAlgebra.Ising.IsingNegativeSectorCoverage

local notation "D" => leechData

/-- The original twisted negative-parity submodule in the full Leech orbifold. -/
abbrev OddSector := paritySpace D leech_unit (-1)

/-- Virasoro modes of the original 48 signed frame axes on the odd sector. -/
def oddAxisMode (p : AxisIndex) (n : ℤ) : Module.End ℂ OddSector :=
  negativeMode D leech_unit (charge p.1) (sign p.2) n

/-- Integer eigenspaces of the original unshifted total conformal energy. -/
abbrev oddGrade (d : ℤ) : Submodule ℂ OddSector := totalGrade D leech_unit d

theorem card_axes : Fintype.card AxisIndex = 48 := by
  change Fintype.card ((Fin 12 × Bool) × Bool) = 48
  norm_num

private theorem leech_no_roots (b : Charge D) : bilinear D b b ≠ 2 :=
  no_roots ActualLeechHyperbolic.leechCoordinates leech_spec.2.2.2 b

/-- The odd modes are exactly the restrictions of the full orbifold field coefficients. -/
theorem axisMode_on_odd (p : AxisIndex) (n : ℤ) (x : OddSector) :
    axisMode p n (0, x) = (0, oddAxisMode p n x) := by
  change ((OriginalOrbifoldField.Y D leech_unit leech_positive (axis p))[[n + 1]]) (0, x) = _
  rw [axis, OriginalOrbifoldField.Y_fixed_ncoeff_apply, map_zero]
  rfl

theorem oddAxisMode_commute {p q : AxisIndex} (hpq : p ≠ q) (m n : ℤ) :
    Commute (oddAxisMode p m) (oddAxisMode q n) := by
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (axis_modes_commute hpq m n).eq ((0, x) : Orbifold)
  simp only [Module.End.mul_apply, axisMode_on_odd] at h
  exact congrArg Prod.snd h

theorem oddAxisMode_virasoro (p : AxisIndex) (m n : ℤ) (x : OddSector) :
    oddAxisMode p m (oddAxisMode p n x) - oddAxisMode p n (oddAxisMode p m x) =
      ((m : ℂ) - (n : ℂ)) • oddAxisMode p (m + n) x +
        (if m + n = 0 then (((m : ℂ)^3 - (m : ℂ)) / 24) • x else 0) := by
  have h := congrArg Prod.snd (axis_virasoro p m n ((0, x) : Orbifold))
  by_cases hmn : m + n = 0 <;> simpa [axisMode_on_odd, hmn] using h

theorem oddAxis_totalL0 (x : OddSector) :
    (∑ p : AxisIndex, oddAxisMode p 0 x).val = actualTensorL0 D leech_unit x.val := by
  let proj : Orbifold →ₗ[ℂ] OddSector := LinearMap.snd ℂ _ _
  have h := congrArg proj (LinearMap.congr_fun (conformal_mode_sum 0) ((0, x) : Orbifold))
  simp only [LinearMap.sum_apply, map_sum, axisMode_on_odd, proj, LinearMap.snd_apply] at h
  rw [h]
  change (((OriginalOrbifoldField.Y D leech_unit leech_positive (conformalState))[[1]])
    (0, x)).2.val = _
  rw [conformalState, OriginalOrbifoldField.Y_fixed_ncoeff_apply]
  exact FixedSourceIsing.odd_stress_zero D leech_unit x

theorem oddAxisMode_mem_grade (p : AxisIndex) (n e : ℤ) (x : OddSector)
    (hx : x ∈ oddGrade e) : oddAxisMode p n x ∈ oddGrade (e - n) :=
  negativeMode_mem_totalGrade D leech_unit leech_positive leech_spec.1 leech_no_roots
    (charge p.1) (charge_norm p.1) (sign p.2) (sign_sq p.2) n e x hx

theorem oddAxis_cubic (p : AxisIndex) : HasIsingCubic (V := ↥OddSector) (oddAxisMode p) :=
  hasIsingCubic_negative D leech_unit leech_positive leech_spec.1 leech_no_roots
    (charge p.1) (charge_norm p.1) (sign p.2) (sign_sq p.2)

private theorem oddAxis_grade_sum (d : ℤ) (x : OddSector) (hx : x ∈ oddGrade d) :
    (∑ p : AxisIndex, oddAxisMode p 0 x) = (d : ℂ) • x :=
  Subtype.ext ((oddAxis_totalL0 x).trans ((mem_totalGrade D leech_unit).mp hx))

private theorem oddAxis_zero_comm (p q : AxisIndex) :
    Commute (oddAxisMode p 0) (oddAxisMode q 0) := by
  by_cases hpq : p = q
  · rw [hpq]
  · exact oddAxisMode_commute hpq 0 0

private theorem oddAxis_zero_preserves_kernels (p : AxisIndex) (x : OddSector)
    (hx : ∀ q (n : ℤ), 0 < n → oddAxisMode q n x = 0)
    (q : AxisIndex) (n : ℤ) (hn : 0 < n) :
    oddAxisMode q n (oddAxisMode p 0 x) = 0 := by
  by_cases hpq : p = q
  · subst q
    have h := oddAxisMode_virasoro p n 0 x
    rw [hx p n hn, map_zero] at h
    have hz : oddAxisMode p n (oddAxisMode p 0 x) - (0 : OddSector) = 0 := by
      simpa [hx p n hn, ne_of_gt hn] using h
    exact sub_eq_zero.mp hz
  · have h := LinearMap.congr_fun (oddAxisMode_commute hpq 0 n).eq x
    simpa [Module.End.mul_apply, hx q n hn] using h.symm

/-- A nonzero joint highest-weight vector belongs to an integer total-energy grade,
with degree equal to the sum of its 48 axis weights. -/
theorem jointHighestWeight_mem_grade {x : OddSector} {h : AxisIndex → ℂ}
    (highest : IsJointHighestWeight oddAxisMode x h) :
    ∃ d : ℕ, x ∈ oddGrade (d : ℤ) ∧ (∑ p, h p) = (d : ℂ) := by
  let T := actualTensorL0 D leech_unit
  let w := ∑ p, h p
  have heig (p : AxisIndex) := (highest.2 p).1
  have hw : T x.val = w • x.val := by
    have he := oddAxis_totalL0 x
    simp only [heig, ← Finset.sum_smul] at he
    exact he.symm
  have hwRange : w ∈ Set.range (fun d : ℕ => (d : ℂ)) := by
    by_contra hn
    let U := ⨆ z ∈ Set.range (fun d : ℕ => (d : ℂ)), T.eigenspace z
    have grades_le (d : ℕ) : oddGrade (d : ℤ) ≤ U.comap (paritySpace D leech_unit (-1)).subtype := by
      intro y hy
      change y.val ∈ U
      apply Submodule.mem_iSup_of_mem (d : ℂ)
      apply Submodule.mem_iSup_of_mem (show (d : ℂ) ∈ Set.range _ from ⟨d, rfl⟩)
      apply Module.End.mem_eigenspace_iff.mpr
      simpa only [Int.cast_natCast] using (mem_totalGrade D leech_unit).mp hy
    have hxU : x.val ∈ U := by
      have hall := iSup_le grades_le
      rw [iSup_totalGrade D leech_unit leech_spec.1] at hall
      exact hall Submodule.mem_top
    have hdisjoint : Disjoint (T.eigenspace w) U :=
      T.eigenspaces_iSupIndep.disjoint_biSup hn
    exact highest.1 (Subtype.ext (Submodule.disjoint_def.mp hdisjoint x.val
      (Module.End.mem_eigenspace_iff.mpr hw) hxU))
  obtain ⟨d, hd⟩ := hwRange
  change (d : ℂ) = w at hd
  refine ⟨d, (mem_totalGrade D leech_unit).mpr ?_, hd.symm⟩
  rw [Int.cast_natCast, hd]
  exact hw

/-- Every homogeneous joint highest-weight vector has total conformal weight between 2 and 24. -/
theorem jointHighestWeight_degree_bounds {d : ℤ} {x : OddSector} {h : AxisIndex → ℂ}
    (hx : x ∈ oddGrade d) (highest : IsJointHighestWeight oddAxisMode x h) :
    2 ≤ d ∧ d ≤ 24 := by
  constructor
  · by_contra! hd
    change x ∈ totalGrade D leech_unit d at hx
    rw [totalGrade_eq_bot_of_lt_two D leech_unit leech_spec.1 hd] at hx
    exact highest.1 (by simpa only [Submodule.mem_bot] using hx)
  · have bound := jointHighestWeight_degree_le (ι := AxisIndex) (V := ↥OddSector) oddGrade oddAxisMode
      oddAxis_grade_sum oddAxis_cubic hx highest
    rw [card_axes] at bound
    omega

/-- Every joint highest-weight vector has integer total conformal weight from 2 through 24. -/
theorem jointHighestWeight_bounded {x : OddSector} {h : AxisIndex → ℂ}
    (highest : IsJointHighestWeight oddAxisMode x h) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ 24 ∧ x ∈ oddGrade (d : ℤ) ∧ (∑ p, h p) = (d : ℂ) := by
  obtain ⟨d, hgrade, hsum⟩ := jointHighestWeight_mem_grade highest
  obtain ⟨hlo, hhi⟩ := jointHighestWeight_degree_bounds hgrade highest
  exact ⟨d, by exact_mod_cast hlo, by exact_mod_cast hhi, hgrade, hsum⟩

/-- The actual odd Leech sector is generated by a finite set of joint highest-weight
vectors for the literal frame, using just its strictly negative Virasoro modes. -/
theorem exists_finite_jointHighestWeight_generators :
    ∃ s : Finset OddSector,
      (∀ x ∈ s, ∃ (d : ℕ) (h : AxisIndex → ℂ), 2 ≤ d ∧ d ≤ 24 ∧
        x ∈ oddGrade (d : ℤ) ∧ IsJointHighestWeight oddAxisMode x h ∧
          ∀ p, IsIsingWeight (h p)) ∧
      negativeModeSpan oddAxisMode (s : Set OddSector) = ⊤ := by
  let core := negativeInnerCore D leech_unit leech_positive
  let pre : PreInnerProductSpace.Core ℂ OddSector := inferInstance
  let : NormedAddCommGroup OddSector := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ OddSector := InnerProductSpace.ofCore pre
  have adjoint (p : AxisIndex) (n : ℤ) (x y : OddSector) :
      ⟪oddAxisMode p n x, y⟫_ℂ = ⟪x, oddAxisMode p (-n) y⟫_ℂ :=
    (ising_mode_adjoint D leech_unit leech_positive (charge p.1) (charge_norm p.1)
      (sign p.2) (sign_sq p.2) n).2 x y
  obtain ⟨s, hs, hspan⟩ := exists_finite_jointHighestWeight_negativeModeSpan
    (ι := AxisIndex) (E := ↥OddSector) oddGrade oddAxisMode
    (fun d => totalGrade_finite D leech_unit leech_spec.1 d)
    (fun d hd => totalGrade_eq_bot_of_lt_two D leech_unit leech_spec.1 (by omega))
    (iSup_totalGrade D leech_unit leech_spec.1) oddAxisMode_mem_grade adjoint
    oddAxis_zero_comm oddAxis_zero_preserves_kernels oddAxis_cubic oddAxis_grade_sum
  refine ⟨s, ?_, hspan⟩
  intro x hx
  obtain ⟨d, h, _, hgrade, hhighest, hweights⟩ := hs x hx
  have bounds := jointHighestWeight_degree_bounds hgrade hhighest
  exact ⟨d, h, by exact_mod_cast bounds.1, by exact_mod_cast bounds.2, hgrade, hhighest, hweights⟩

end D5.S3.VertexAlgebra.ActualLeechJointIsingGeneration
