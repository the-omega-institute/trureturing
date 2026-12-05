/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native laboratory beat transports dephasing between the three physical vertex frames. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
import D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
import Batteries.Tactic.OpenPrivate

namespace D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory

open Matrix NativeFrameLaw
open scoped Matrix Quaternion
open private throat coord from D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity

open private rotor_norm from D5.S3.Quantum.AURICOmega.HurwitzGateRelation

local instance : DecidableEq ℍ[ℚ] := fun p q =>
  decidable_of_iff (p.re = q.re ∧ p.imI = q.imI ∧ p.imJ = q.imJ ∧ p.imK = q.imK)
    ⟨fun ⟨hr, hi, hj, hk⟩ => Quaternion.ext p q hr hi hj hk,
      fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

noncomputable section

private def beatRat (g : Fin 64) : Matrix Axis Axis ℚ := throat * Klein64TwoSheetPurity.gateMatrix g

/-- Apply the native bilateral Hurwitz gate and then the quaternion throat. -/
def beatMatrix (g : Fin 64) : Mat := (Rat.castHom ℝ).mapMatrix (beatRat g)

/-- Laboratory conjugation by one chronological native beat. -/
def act (g : Fin 64) (M : Mat) : Mat := beatMatrix g * M * (beatMatrix g).transpose

private def columnQuat (j : Row) (i : Axis) : ℍ[ℚ] :=
  ⟨rationalVertexFrame j 0 i, rationalVertexFrame j 1 i, rationalVertexFrame j 2 i, rationalVertexFrame j 3 i⟩

private def columnImage (g : Fin 64) (j : Row) (i : Axis) : ℍ[ℚ] :=
  throatAction (HurwitzGateRelation.action g (columnQuat j i))

private noncomputable def signedColumns (j : Row) : Finset ℍ[ℚ] :=
  (Finset.univ.image (columnQuat j)) ∪ (Finset.univ.image fun i => -columnQuat j i)

private theorem signedColumns_eq : ∀ j, signedColumns j = NativeFrameLaw.vertexFrame j := by
  decide +kernel

private theorem columns_separate : ∀ (j : Row) (i k : Axis),
    (columnQuat j i = columnQuat j k ∨ columnQuat j i = -columnQuat j k) → i = k := by
  decide +kernel

private theorem exists_column (g : Fin 64) (j : Row) (i : Axis) :
    ∃ k, columnImage g j i = columnQuat (beatPerm g j) k ∨
      columnImage g j i = -columnQuat (beatPerm g j) k := by
  have hc : columnQuat j i ∈ NativeFrameLaw.vertexFrame j := by
    rw [← signedColumns_eq]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have h : columnImage g j i ∈ (NativeFrameLaw.vertexFrame j).image
      (throatAction ∘ HurwitzGateRelation.action g) :=
    Finset.mem_image.mpr ⟨columnQuat j i, hc, rfl⟩
  rw [beat_frame_image, ← signedColumns_eq] at h
  obtain ha | ha := Finset.mem_union.mp h
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ha
    exact ⟨k, Or.inl hk.symm⟩
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ha
    exact ⟨k, Or.inr hk.symm⟩

private def indexImage (g : Fin 64) (j : Row) (i : Axis) : Axis :=
  Classical.choose (exists_column g j i)

private theorem match_column (g : Fin 64) (j : Row) (i : Axis) :
    columnImage g j i = columnQuat (beatPerm g j) (indexImage g j i) ∨
      columnImage g j i = -columnQuat (beatPerm g j) (indexImage g j i) :=
  Classical.choose_spec (exists_column g j i)

private theorem match_bijective (g : Fin 64) (j : Row) : Function.Bijective (indexImage g j) := by
  apply (Finite.injective_iff_bijective).1
  intro i k he
  have hi := match_column g j i
  rw [he] at hi
  have hk := match_column g j k
  have hn (u : HurwitzGateRelation.Spin) : HurwitzGateRelation.rotor u ≠ 0 := by
    intro h
    have h₁ := rotor_norm u
    rw [h, map_zero] at h₁
    exact zero_ne_one h₁
  have hI : NativeCyclicSpinObstruction.axisI ≠ 0 := by decide +kernel
  have hinj : Function.Injective (throatAction ∘ HurwitzGateRelation.action g) := by
    intro x y h
    unfold Function.comp throatAction HurwitzGateRelation.action NativeCyclicSpinObstruction.twoSided at h
    exact mul_left_cancel₀ (hn _) (mul_right_cancel₀ (star_ne_zero.mpr (hn _))
      (star_injective (mul_right_cancel₀ hI h)))
  have hneg (q : ℍ[ℚ]) : (throatAction ∘ HurwitzGateRelation.action g) (-q) =
      -(throatAction ∘ HurwitzGateRelation.action g) q := by
    simp [throatAction, HurwitzGateRelation.action, NativeCyclicSpinObstruction.twoSided]
  apply columns_separate j
  rcases hi with hi | hi <;> rcases hk with hk | hk
  · exact Or.inl (hinj (hi.trans hk.symm))
  · apply Or.inr
    apply hinj
    rw [hneg]
    change columnImage g j i = -columnImage g j k
    rw [hi, hk, neg_neg]
  · apply Or.inr
    apply hinj
    rw [hneg]
    change columnImage g j i = -columnImage g j k
    rw [hi, hk]
  · exact Or.inl (hinj (hi.trans hk.symm))

private theorem coord_column (j : Row) (i : Axis) :
    coord (columnQuat j i) = fun a => rationalVertexFrame j a i := by
  funext a
  fin_cases a <;> rfl

private theorem beat_column (g : Fin 64) (j : Row) (i a : Axis) :
    (beatRat g * rationalVertexFrame j) a i = coord (columnImage g j i) a := by
  have h := congrFun (beatMatrix_mulVec_coord g (columnQuat j i)) a
  rw [coord_column] at h
  exact h

private theorem column_sign (g : Fin 64) (j : Row) (i : Axis) :
    (∀ a, (beatMatrix g * LabelledQubit.vertexFrame j) a i =
      LabelledQubit.vertexFrame (beatPerm g j) a (indexImage g j i)) ∨
    (∀ a, (beatMatrix g * LabelledQubit.vertexFrame j) a i =
      -LabelledQubit.vertexFrame (beatPerm g j) a (indexImage g j i)) := by
  have hc (a : Axis) : (beatMatrix g * LabelledQubit.vertexFrame j) a i =
      (coord (columnImage g j i) a : ℝ) := by
    change ((Rat.castHom ℝ).mapMatrix (beatRat g) * (Rat.castHom ℝ).mapMatrix (rationalVertexFrame j)) a i = _
    rw [← map_mul]
    exact congrArg (fun t : ℚ => (t : ℝ)) (beat_column g j i a)
  rcases match_column g j i with h | h
  · left
    intro a
    rw [hc, h, coord_column]
    rfl
  · right
    intro a
    rw [hc, h]
    change (coord (-columnQuat _ _) a : ℝ) = -(rationalVertexFrame _ a _ : ℝ)
    have hneg (q : ℍ[ℚ]) : coord (-q) a = -coord q a := by fin_cases a <;> rfl
    rw [hneg, coord_column, Rat.cast_neg]

/-- The transpose is the inverse of the laboratory beat matrix. -/
theorem act_orthogonal (g : Fin 64) : (beatMatrix g).transpose * beatMatrix g = 1 := by
  have hu : LabelledQubit.vertexFrame 0 = 1 := by
    change (Rat.castHom ℝ).mapMatrix (rationalVertexFrame 0) = 1
    rw [show rationalVertexFrame 0 = 1 by rfl, map_one]
  have cs := column_sign g 0
  simp only [hu, mul_one] at cs
  have hinj := (match_bijective g 0).injective
  ext i k
  have hv := congrArg (fun V : Mat => V (indexImage g 0 i) (indexImage g 0 k))
    (vertexFrame_orthonormal (beatPerm g 0))
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hinj.eq_iff] at hv ⊢
  by_cases he : i = k
  · subst k
    rcases cs i with hi | hi <;> simpa only [hi, neg_mul, mul_neg, neg_neg] using hv
  · rcases cs i with hi | hi <;> rcases cs k with hk | hk
    all_goals simp only [hi, hk, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, hv, he, ite_false, neg_zero]

theorem act_trace (g : Fin 64) (M : Mat) : (act g M).trace = M.trace := by
  rw [act, Matrix.trace_mul_cycle, act_orthogonal, one_mul]

/-- Native orthogonal conjugation preserves products of arbitrary real matrices. -/
theorem act_mul (g : Fin 64) (M N : Mat) : act g (M * N) = act g M * act g N := by
  simp only [act, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (beatMatrix g).transpose, act_orthogonal, one_mul]

theorem act_squareNormalize (g : Fin 64) (M : Mat) :
    squareNormalize (act g M) = act g (squareNormalize M) := by
  unfold squareNormalize
  rw [← act_mul, act_trace]
  simp only [act, Matrix.mul_smul, Matrix.smul_mul]

private def projector (U : Mat) (i : Axis) : Mat := U * single i i 1 * U.transpose

private theorem projector_entry (U : Mat) (i a b : Axis) :
    projector U i a b = U a i * U b i := by
  rw [projector, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.mul_single_apply_same]
  · intro k _ hki
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hki, zero_mul]
  · simp

private theorem projector_image (g : Fin 64) (j : Row) (i : Axis) :
    projector (LabelledQubit.vertexFrame (beatPerm g j)) (indexImage g j i) =
      act g (projector (LabelledQubit.vertexFrame j) i) := by
  have h : act g (projector (LabelledQubit.vertexFrame j) i) =
      projector (beatMatrix g * LabelledQubit.vertexFrame j) i := by
    simp only [act, projector, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h]
  ext a b
  simp only [projector_entry]
  rcases column_sign g j i with h | h <;> simp [h]

private theorem frameDiagonal_projectors (j : Row) (M : Mat) :
    frameDiagonal j M =
      ∑ i : Axis, projector (LabelledQubit.vertexFrame j) i * M * projector (LabelledQubit.vertexFrame j) i := by
  let U := LabelledQubit.vertexFrame j
  change U * diagonal (diag (U.transpose * M * U)) * U.transpose = _
  rw [← Matrix.sum_single_eq_diagonal, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h : single i i ((U.transpose * M * U) i i) =
      single i i 1 * (U.transpose * M * U) * single i i 1 := by simp
  change U * single i i ((U.transpose * M * U) i i) * U.transpose = _
  rw [h]
  simp only [projector, Matrix.mul_assoc, U]

/-- Every laboratory dephasing channel is transported by the actual native beat. -/
theorem act_dephase (g : Fin 64) (c : ℝ) (j : Row) (M : Mat) :
    frameDephase c (beatPerm g j) (act g M) = act g (frameDephase c j M) := by
  have hD : frameDiagonal (beatPerm g j) (act g M) = act g (frameDiagonal j M) := by
    rw [frameDiagonal_projectors, frameDiagonal_projectors]
    let e := Equiv.ofBijective (indexImage g j) (match_bijective g j)
    rw [← e.sum_comp]
    simp only [Equiv.ofBijective_apply, e, projector_image, ← act_mul]
    simp only [act, Matrix.mul_sum, Matrix.sum_mul]
  simp only [frameDephase, hD]
  simp only [act, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

end

end D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory
