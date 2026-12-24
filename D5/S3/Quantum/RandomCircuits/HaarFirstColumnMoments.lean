/- GID: D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments
   generality: G
   mirror-B: D5/B/S3/Quantum/RandomCircuits/HaarFirstColumnMoments
   mirror-E: none(waiver:kernel-checked-content)
   anchors: []
   utility: none
   digest: Polarization gives the indexed second and fourth moments of a normalized Haar column. -/

import D5.S3.Quantum.RandomCircuits.HaarTwoCopyTwirl

/-! # Indexed second and fourth moments of the normalized Haar first column. -/

open Matrix MeasureTheory TopologicalSpace
open D5.S3.Quantum.RandomCircuits.HaarTwoCopyTwirl (pure_quadratic)

noncomputable section
set_option autoImplicit false

namespace D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments

variable {d : ℕ} [NeZero d]

private abbrev haar (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ))

private def projector (u : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  u.1 * Matrix.single 0 0 1 * u.1ᴴ

private def pairing (A B : Matrix (Fin d) (Fin d) ℂ)
    (u : Matrix.unitaryGroup (Fin d) ℂ) : ℂ :=
  (projector u * A * projector u * B).trace

private theorem pairing_comm (A B : Matrix (Fin d) (Fin d) ℂ)
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    pairing A B u = pairing B A u := by
  simpa only [pairing, mul_assoc] using
    Matrix.trace_mul_comm (projector u * A) (projector u * B)

private theorem pairing_integrable (A B : Matrix (Fin d) (Fin d) ℂ) :
    Integrable (pairing A B) (haar d) := by
  have hp : Continuous (projector (d := d)) :=
    (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_conjTranspose
  have h : Continuous (pairing A B) := by
    unfold pairing Matrix.trace Matrix.diag
    apply continuous_finsetSum
    intro i _
    exact (((hp.matrix_mul continuous_const).matrix_mul hp).matrix_mul
      continuous_const).matrix_elem i i
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Polarize the public two-copy Haar trace formula over complex matrices. -/
private theorem mean_pairing (A B : Matrix (Fin d) (Fin d) ℂ) :
    (∫ u, pairing A B u ∂haar d) =
      (A.trace * B.trace + (A * B).trace) / ((d : ℂ) * (d + 1)) := by
  have hexpand (u : Matrix.unitaryGroup (Fin d) ℂ) :
      pairing (A + B) (A + B) u =
        (pairing A A u + pairing A B u) + (pairing B A u + pairing B B u) := by
    simp only [pairing, mul_add, add_mul, Matrix.trace_add]
    abel
  have hIntegral :
      (∫ u, pairing (A + B) (A + B) u ∂haar d) =
        ((∫ u, pairing A A u ∂haar d) + (∫ u, pairing A B u ∂haar d)) +
        ((∫ u, pairing B A u ∂haar d) + (∫ u, pairing B B u ∂haar d)) := by
    simp_rw [hexpand]
    have houter := integral_add ((pairing_integrable A A).add (pairing_integrable A B))
      ((pairing_integrable B A).add (pairing_integrable B B))
    simp only [Pi.add_apply] at houter
    rw [houter]
    rw [integral_add (pairing_integrable A A) (pairing_integrable A B),
      integral_add (pairing_integrable B A) (pairing_integrable B B)]
  have hquad (C : Matrix (Fin d) (Fin d) ℂ) :
      (∫ u, pairing C C u ∂haar d) =
        (C.trace ^ 2 + (C * C).trace) / ((d : ℂ) * (d + 1)) :=
    pure_quadratic C
  have h := hquad (A + B)
  rw [hIntegral] at h
  simp only [pairing_comm B A, mul_add, add_mul, Matrix.trace_add,
    Matrix.trace_mul_comm B A, div_eq_mul_inv] at h
  have hA := hquad A
  have hB := hquad B
  simp only [div_eq_mul_inv] at hA hB ⊢
  linear_combination (h - hA - hB) / 2

private theorem projector_apply (u : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    projector u i j = u.1 i 0 * star (u.1 j 0) := by
  unfold projector
  rw [Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  simp [Matrix.vecMulVec_apply, Matrix.single_vecMul, Matrix.conjTranspose_apply]

private theorem pairing_single (u : Matrix.unitaryGroup (Fin d) ℂ) (i j k l : Fin d) :
    pairing (Matrix.single i j 1) (Matrix.single k l 1) u =
      star (u.1 i 0) * u.1 j 0 * star (u.1 k 0) * u.1 l 0 := by
  classical
  rw [pairing, Matrix.trace_mul_single]
  have h (P : Matrix (Fin d) (Fin d) ℂ) :
      (P * Matrix.single i j 1 * P : Matrix (Fin d) (Fin d) ℂ) l k = P l i * P j k := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul]
  rw [h, projector_apply, projector_apply]
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
  ring

omit [NeZero d] in
private theorem trace_single (a b : Fin d) :
    (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst b
    simp
  · rw [Matrix.trace_single_eq_of_ne _ _ _ hab, ite_eq_right hab]

/-- The two Kronecker pairings of the first-column fourth moment under unitary Haar. -/
theorem firstColumn_fourthMoment (i j k l : Fin d) :
    (∫ u : Matrix.unitaryGroup (Fin d) ℂ,
      star (u.1 i 0) * u.1 j 0 * star (u.1 k 0) * u.1 l 0
        ∂(Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ)))) =
      ((if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)) /
        ((d : ℂ) * (d + 1)) := by
  have h := mean_pairing (Matrix.single i j 1) (Matrix.single k l 1)
  simp only [pairing_single, trace_single, Matrix.trace_mul_single, Matrix.single_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one,
    eq_comm (a := j) (b := k)] at h
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simpa [hij, hkl] using h


/-- Contract the mixed trace moment against the identity. -/
theorem firstColumn_secondMoment (i j : Fin d) :
    (∫ u : Matrix.unitaryGroup (Fin d) ℂ, star (u.1 i 0) * u.1 j 0 ∂haar d) =
      (if i = j then 1 else 0) / (d : ℂ) := by
  classical
  let E : Matrix (Fin d) (Fin d) ℂ := Matrix.single i j 1
  have hentry (u : Matrix.unitaryGroup (Fin d) ℂ) :
      pairing E 1 u = star (u.1 i 0) * u.1 j 0 := by
    have hsingle : IsIdempotentElem (Matrix.single (0 : Fin d) (0 : Fin d) (1 : ℂ)) := by
      simpa only [IsIdempotentElem, mul_one] using
        Matrix.single_mul_single_same (1 : ℂ) (0 : Fin d) (0 : Fin d) (0 : Fin d) 1
    have hp : projector u * projector u = projector u := by
      simpa only [projector, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        (hsingle.map (Unitary.conjStarAlgAut ℂ _ u)).eq
    rw [pairing, mul_one, Matrix.trace_mul_cycle, hp]
    change (projector u * Matrix.single i j 1).trace = _
    rw [Matrix.trace_mul_single, projector_apply]
    simp [mul_comm]
  have h := mean_pairing E 1
  simp_rw [hentry] at h
  rw [Matrix.trace_one, Fintype.card_fin, mul_one] at h
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  rw [← mul_add_one, mul_div_mul_right _ _ hd1] at h
  simp only [E, trace_single] at h
  exact h

end D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments
