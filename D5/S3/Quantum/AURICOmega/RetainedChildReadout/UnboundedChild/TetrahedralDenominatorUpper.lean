/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive trace-one approximants to the tetrahedral table achieve quadratic denominator decay in both arithmetic models. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.Realification
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RationalDistance
import Mathlib.Analysis.Complex.Basic
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.RealDeriv

open Matrix Finset
open scoped ComplexOrder ComplexConjugate BigOperators NNReal Topology
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper

section AffineGram

variable {m n : Type*} [Fintype m]

private noncomputable def affineGram (P Q : Matrix m n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Pᴴ * P + (3 : ℝ) • (Qᴴ * Q) + t • (Pᴴ * Q + Qᴴ * P)

private theorem affineGram_eq (P Q : Matrix m n ℂ) (t : ℝ) :
    affineGram P Q t = (P + t • Q)ᴴ * (P + t • Q) + (3 - t^2) • (Qᴴ * Q) := by
  simp only [affineGram, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_add]
  module

private theorem affineGram_positive [Finite n] (P Q : Matrix m n ℂ) (t : ℝ) (range : t^2 ≤ 3) :
    (affineGram P Q t).PosSemidef := by
  rw [affineGram_eq]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).add
    ((Matrix.posSemidef_conjTranspose_mul_self _).smul (sub_nonneg.mpr range))

private theorem affineGram_endpoint (P Q : Matrix m n ℂ) (t : ℝ) (root : t^2 = 3) :
    affineGram P Q t = (P + t • Q)ᴴ * (P + t • Q) := by
  rw [affineGram_eq, root, sub_self, zero_smul, add_zero]

private theorem affineGram_trace [Fintype n] (P Q : Matrix m n ℂ) (r t : ℝ) (ne : r ≠ 0)
    (upper : (affineGram P Q r).trace = 1) (lower : (affineGram P Q (-r)).trace = 1) :
    (affineGram P Q t).trace = 1 := by
  simp only [affineGram, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul,
    Complex.ofReal_neg, neg_mul] at upper lower ⊢
  let s := (Pᴴ * Q).trace + (Qᴴ * P).trace
  have zero : (r : ℂ) * s = 0 := by
    dsimp [s]
    linear_combination (upper - lower) / 2
  have rNe : (r : ℂ) ≠ 0 := by exact_mod_cast ne
  have sZero : s = 0 := (mul_eq_zero.mp zero).resolve_left rNe
  change _ + (t : ℂ) * s = 1
  change _ + (r : ℂ) * s = 1 at upper
  simpa only [sZero, mul_zero, add_zero] using upper

end AffineGram

section SpinorCoordinates

open Complex

private noncomputable def plusSpinor (t : ℝ) (i : Fin 4) : Fin 2 → ℂ :=
  ![![1, 0],
    ![⟨t/3, 0⟩, ⟨t/3, t/3⟩],
    ![⟨t/3, 0⟩, ⟨-t/6-1/2, -t/6+1/2⟩],
    ![⟨t/3, 0⟩, ⟨-t/6+1/2, -t/6-1/2⟩]] i

private def complementSpinor (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![-conj (v 1), conj (v 0)]

private def innerTwo (u v : Fin 2 → ℂ) : ℂ :=
  conj (u 0) * v 0 + conj (u 1) * v 1

private theorem spinors_unit (t : ℝ) (root : t^2 = 3) (i : Fin 4) :
    innerTwo (plusSpinor t i) (plusSpinor t i) = 1 := by
  apply Complex.ext <;> fin_cases i <;>
    norm_num [innerTwo, plusSpinor, Complex.mul_re, Complex.mul_im, normSq_apply]
  all_goals nlinarith

private theorem spinors_cross (t : ℝ) (root : t^2 = 3) (i j : Fin 4) (distinct : i ≠ j) :
    normSq (innerTwo (plusSpinor t i) (plusSpinor t j)) = 1/3 := by
  have fourth : t^2 * t^2 = 9 := by rw [root]; norm_num
  fin_cases i <;> fin_cases j <;> norm_num at distinct
  all_goals
    norm_num [innerTwo, plusSpinor, Complex.mul_re, Complex.mul_im, normSq_apply]
  all_goals
    nlinarith [fourth]

private theorem complement_norm (u v : Fin 2 → ℂ) :
    normSq (innerTwo (complementSpinor u) (complementSpinor v)) =
      normSq (innerTwo u v) := by
  simp [innerTwo, complementSpinor, normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem mixed_norm (u v : Fin 2 → ℂ) :
    normSq (innerTwo (complementSpinor u) v) =
      normSq (innerTwo u (complementSpinor v)) := by
  simp [innerTwo, complementSpinor, normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem norm_partition (u v : Fin 2 → ℂ) :
    normSq (innerTwo u v) + normSq (innerTwo u (complementSpinor v)) =
      (innerTwo u u).re * (innerTwo v v).re := by
  simp [innerTwo, complementSpinor, normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

private noncomputable def cellSpinor (t : ℝ) (a : CellLabel) : Fin 2 → ℂ :=
  if a.2 then complementSpinor (plusSpinor t a.1) else plusSpinor t a.1

private theorem endpoint_cell_norm (t : ℝ) (root : t^2 = 3) (a b : CellLabel) :
    normSq (innerTwo (cellSpinor t a) (cellSpinor t b)) = 32 * parameterTable 0 a b := by
  rcases a with ⟨i, ε⟩
  rcases b with ⟨j, ζ⟩
  have partition := norm_partition (plusSpinor t i) (plusSpinor t j)
  rw [spinors_unit t root i, spinors_unit t root j, Complex.one_re, one_mul] at partition
  have like : normSq (innerTwo (plusSpinor t i) (plusSpinor t j)) =
      if i=j then 1 else 1/3 := by
    split_ifs with eq
    · subst j
      rw [spinors_unit t root i, normSq_one]
    · exact spinors_cross t root i j eq
  have unlike : normSq (innerTwo (plusSpinor t i) (complementSpinor (plusSpinor t j))) =
      if i=j then 0 else 2/3 := by
    rw [like, add_comm] at partition
    apply eq_sub_of_add_eq at partition
    rw [partition]
    split <;> norm_num
  cases ε <;> cases ζ
  all_goals
    simp [cellSpinor]
    try rw [complement_norm]
    try rw [mixed_norm]
    first | rw [like] | rw [unlike]
    by_cases eq : i=j <;> norm_num [parameterTable, eq]

private theorem cell_spinor_affine (t : ℝ) (a : CellLabel) (c : Fin 2) :
    cellSpinor t a c = cellSpinor 0 a c + t • (cellSpinor 1 a c - cellSpinor 0 a c) := by
  rcases a with ⟨i, ε⟩
  cases ε <;> fin_cases i <;> fin_cases c <;> apply Complex.ext <;>
    norm_num [cellSpinor, plusSpinor, complementSpinor, Complex.real_smul,
      Complex.mul_re, Complex.mul_im] <;> ring

end SpinorCoordinates

private noncomputable def spinorMatrix (t : ℝ) : Matrix (Fin 2) CellLabel ℂ :=
  fun c a => cellSpinor t a c

private noncomputable def tetraGram (t : ℝ) : Matrix CellLabel CellLabel ℂ :=
  affineGram ((1/Real.sqrt 8 : ℝ) • spinorMatrix 0)
    ((1/Real.sqrt 8 : ℝ) • (spinorMatrix 1 - spinorMatrix 0)) t

private theorem tetraGram_rational_form (t : ℝ) :
    tetraGram t = (1/8 : ℝ) • affineGram (spinorMatrix 0) (spinorMatrix 1 - spinorMatrix 0) t := by
  have scaleSq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1/8 := by
    rw [← pow_two, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [tetraGram, affineGram, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_add, scaleSq]
  module

private theorem spinorMatrix_affine (t : ℝ) :
    spinorMatrix t = spinorMatrix 0 + t • (spinorMatrix 1 - spinorMatrix 0) := by
  ext c a
  exact cell_spinor_affine t a c

private theorem tetraGram_positive (t : ℝ) (range : t^2 ≤ 3) : (tetraGram t).PosSemidef :=
  affineGram_positive _ _ t range

private theorem tetraGram_at_root (t : ℝ) (root : t^2 = 3) :
    tetraGram t = (1/8 : ℝ) • ((spinorMatrix t)ᴴ * spinorMatrix t) := by
  unfold tetraGram
  rw [affineGram_endpoint _ _ _ root, smul_comm t (1/Real.sqrt 8 : ℝ),
    ← smul_add, ← spinorMatrix_affine, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← pow_two, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem tetraGram_entry (t : ℝ) (root : t^2 = 3) (a b : CellLabel) :
    tetraGram t a b = (1/8 : ℝ) • innerTwo (cellSpinor t a) (cellSpinor t b) := by
  rw [tetraGram_at_root t root]
  simp [Matrix.smul_apply, Matrix.mul_apply, spinorMatrix, Fin.sum_univ_two,
    innerTwo, Matrix.conjTranspose_apply]

private theorem inner_cell_unit (t : ℝ) (root : t^2 = 3) (a : CellLabel) :
    innerTwo (cellSpinor t a) (cellSpinor t a) = 1 := by
  obtain ⟨i,s⟩ := a
  cases s
  · exact spinors_unit t root i
  · have eq := spinors_unit t root i
    simp only [cellSpinor, ite_true]
    unfold complementSpinor innerTwo at *
    simp_all [add_comm, mul_comm]

private theorem tetraGram_at_root_trace (t : ℝ) (root : t^2 = 3) :
    (tetraGram t).trace = 1 := by
  change (∑ a : CellLabel, tetraGram t a a) = 1
  simp_rw [tetraGram_entry t root, inner_cell_unit t root]
  norm_num [CellLabel]

private theorem tetraGram_trace (t : ℝ) : (tetraGram t).trace = 1 := by
  have root : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply affineGram_trace _ _ (Real.sqrt 3) t (Real.sqrt_ne_zero'.2 (by norm_num))
  · exact tetraGram_at_root_trace _ root
  · exact tetraGram_at_root_trace _ (by simp [root])

private theorem tetraGram_at_root_norm (t : ℝ) (root : t^2 = 3) (a b : CellLabel) :
    Complex.normSq (tetraGram t a b) = parameterTable 0 a b / 2 := by
  rw [tetraGram_entry t root, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal,
    endpoint_cell_norm t root]
  ring

private def parentView : (CellLabel × Fin 1) ≃ CellLabel :=
  Equiv.prodUnique CellLabel (Fin 1)

private noncomputable def tetraParentDensity (t : ℝ) :
    Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ :=
  (tetraGram t).submatrix parentView parentView

private theorem tetraParentDensity_positive (t : ℝ) (range : t^2 ≤ 3) :
    (tetraParentDensity t).PosSemidef :=
  (tetraGram_positive t range).submatrix parentView

private theorem tetraParentDensity_trace (t : ℝ) : (tetraParentDensity t).trace = 1 := by
  unfold tetraParentDensity Matrix.trace
  simpa using (Equiv.sum_comp parentView (fun a => tetraGram t a a)).trans (tetraGram_trace t)

private theorem tetraParent_block_energy (t : ℝ) (a b : CellLabel) :
    frobeniusSquare (block (tetraParentDensity t) a b) = Complex.normSq (tetraGram t a b) := by
  simp [block, tetraParentDensity, parentView, frobeniusSquare]

private theorem tetraParent_purity_root (t : ℝ) (root : t^2 = 3) :
    (trace (tetraParentDensity t * tetraParentDensity t)).re = 1/2 := by
  have total : ∑ a : CellLabel, ∑ b : CellLabel, parameterTable 0 a b = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [parameterTable]
  have herm := (tetraParentDensity_positive t root.le).isHermitian.eq
  have byFrobenius := frobenius_trace (tetraParentDensity t)
  rw [herm] at byFrobenius
  rw [byFrobenius, ← squared_blocks_total]
  simp_rw [tetraParent_block_energy, tetraGram_at_root_norm t root]
  simp_rw [← Finset.sum_div]
  rw [total]

private theorem tetraParent_endpoint (t : ℝ) (root : t^2 = 3) (a b : CellLabel) :
    densityReading (tetraParentDensity t) a b = parameterTable 0 a b := by
  rw [densityReading, tetraParent_block_energy, tetraGram_at_root_norm t root,
    tetraParent_purity_root t root]
  ring

private def offset : Fin 4 → Fin 2 → GaussianInt :=
  ![![⟨6,0⟩, ⟨0,0⟩], ![⟨0,0⟩, ⟨0,0⟩],
    ![⟨0,0⟩, ⟨-3,3⟩], ![⟨0,0⟩, ⟨3,-3⟩]]

private def slope : Fin 4 → Fin 2 → GaussianInt :=
  ![![⟨0,0⟩, ⟨0,0⟩], ![⟨2,0⟩, ⟨2,2⟩],
    ![⟨2,0⟩, ⟨-1,-1⟩], ![⟨2,0⟩, ⟨-1,-1⟩]]

private def signedSpinor (v : Fin 4 → Fin 2 → GaussianInt) :
    Matrix (Fin 2) CellLabel GaussianInt :=
  fun c a => if a.2 then ![-star (v a.1 1), star (v a.1 0)] c else v a.1 c

private theorem offset_scale :
    (signedSpinor offset).map GaussianInt.toComplex = (6 : ℝ) • spinorMatrix 0 := by
  ext c a
  rcases a with ⟨i,s⟩
  apply Complex.ext <;> cases s <;> fin_cases i <;> fin_cases c <;>
    norm_num [signedSpinor, offset, spinorMatrix, cellSpinor, plusSpinor, complementSpinor,
      GaussianInt.toComplex_def₂, Complex.real_smul, Complex.mul_re, Complex.mul_im]

private theorem slope_scale :
    (signedSpinor slope).map GaussianInt.toComplex =
      (6 : ℝ) • (spinorMatrix 1 - spinorMatrix 0) := by
  ext c a
  rcases a with ⟨i,s⟩
  apply Complex.ext <;> cases s <;> fin_cases i <;> fin_cases c <;>
    norm_num [signedSpinor, slope, spinorMatrix, cellSpinor, plusSpinor, complementSpinor,
      GaussianInt.toComplex_def₂, Complex.real_smul, Complex.mul_re, Complex.mul_im]

private def offsetGram : Matrix CellLabel CellLabel GaussianInt :=
  let P := signedSpinor offset
  let Q := signedSpinor slope
  Pᴴ*P + (3 : ℕ) • (Qᴴ*Q)

private def slopeGram : Matrix CellLabel CellLabel GaussianInt :=
  let P := signedSpinor offset
  let Q := signedSpinor slope
  Pᴴ*Q + Qᴴ*P

private theorem gaussian_map_ct {m n : Type*} (A : Matrix m n GaussianInt) :
    Aᴴ.map GaussianInt.toComplex = (A.map GaussianInt.toComplex)ᴴ :=
  Matrix.conjTranspose_map _ (fun a => GaussianInt.toComplex_star a)

private theorem offset_gram_map :
    offsetGram.map GaussianInt.toComplex =
      (36 : ℝ) • ((spinorMatrix 0)ᴴ * spinorMatrix 0 +
        (3 : ℝ) • ((spinorMatrix 1 - spinorMatrix 0)ᴴ * (spinorMatrix 1 - spinorMatrix 0))) := by
  simp only [offsetGram, three_nsmul, Matrix.map_add _ (map_add GaussianInt.toComplex),
    Matrix.map_mul, gaussian_map_ct,
    offset_scale, slope_scale, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem slope_gram_map :
    slopeGram.map GaussianInt.toComplex =
      (36 : ℝ) • ((spinorMatrix 0)ᴴ * (spinorMatrix 1 - spinorMatrix 0) +
        (spinorMatrix 1 - spinorMatrix 0)ᴴ * spinorMatrix 0) := by
  simp only [slopeGram, Matrix.map_add _ (map_add GaussianInt.toComplex),
    Matrix.map_mul, gaussian_map_ct, offset_scale,
    slope_scale, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_add]
  module

private theorem budget_numerator (a b : ℕ) :
    (b • offsetGram + a • slopeGram).map GaussianInt.toComplex =
      (b : ℝ) • offsetGram.map GaussianInt.toComplex +
        (a : ℝ) • slopeGram.map GaussianInt.toComplex := by
  change GaussianInt.toComplex.mapMatrix (b • offsetGram + a • slopeGram) = _
  rw [map_add, map_nsmul, map_nsmul]
  simp only [Nat.cast_smul_eq_nsmul]
  rfl

private theorem tetraGram_has_common_denominator (a b : ℕ) (hb : 0 < b) :
    ∃ numerator : Matrix CellLabel CellLabel GaussianInt,
      tetraGram ((a : ℝ)/(b : ℝ)) =
        (1/(288*(b : ℝ)) : ℝ) • numerator.map GaussianInt.toComplex := by
  refine ⟨b • offsetGram + a • slopeGram, ?_⟩
  rw [tetraGram_rational_form, budget_numerator, offset_gram_map, slope_gram_map]
  unfold affineGram
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have baseScale : (1 / (288 * (b : ℝ))) * ((b : ℝ) * 36) = 1/8 := by
    field_simp
    ring
  have slopeScale : (1 / (288 * (b : ℝ))) * ((a : ℝ) * 36) =
      (1/8) * ((a : ℝ) / (b : ℝ)) := by
    field_simp
    ring
  rw [smul_add (1 / (288 * (b : ℝ)) : ℝ)]
  simp only [smul_smul, baseScale, slopeScale]
  rw [smul_add, smul_smul]

private theorem tetraGram_smooth (a b : CellLabel) :
    ContDiff ℝ 1 (fun t : ℝ => tetraGram t a b) := by
  simp only [tetraGram_rational_form, affineGram, Matrix.smul_apply, Matrix.add_apply,
    Complex.real_smul]
  exact contDiff_const.mul
    (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))

private theorem tetraParent_smooth (a b : CellLabel × Fin 1) :
    ContDiff ℝ 1 (fun t : ℝ => tetraParentDensity t a b) := by
  change ContDiff ℝ 1 (fun t : ℝ => tetraGram t a.1 b.1)
  exact tetraGram_smooth a.1 b.1

private theorem tetraParent_energy_smooth :
    ContDiff ℝ 1 (fun t : ℝ => ((tetraParentDensity t)^2).trace.re) := by
  have h : ContDiff ℝ 1 (fun t : ℝ => ((tetraParentDensity t)^2).trace) := by
    simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
      (tetraParent_smooth i j).mul (tetraParent_smooth j i)))
  exact Complex.reCLM.contDiff.comp h

private theorem tetraCell_norm_smooth (a b : CellLabel) :
    ContDiff ℝ 1 (fun t : ℝ => Complex.normSq (tetraParentDensity t (a,0) (b,0))) := by
  let f := fun t : ℝ => tetraParentDensity t (a,0) (b,0)
  have h : ContDiff ℝ 1 f := tetraParent_smooth (a,0) (b,0)
  have re := Complex.reCLM.contDiff.comp h
  have im := Complex.imCLM.contDiff.comp h
  exact (re.mul re).add (im.mul im)

private theorem tetraCell_reading_smooth (r : ℝ) (hr : r^2 = 3) (a b : CellLabel) :
    ContDiffAt ℝ 1 (fun t : ℝ => densityReading (tetraParentDensity t) a b) r := by
  have numerator := (tetraCell_norm_smooth a b).contDiffAt (x := r)
  have denominator := tetraParent_energy_smooth.contDiffAt (x := r)
  have nonzero : ((tetraParentDensity r)^2).trace.re ≠ 0 := by
    rw [pow_two, tetraParent_purity_root r hr]
    norm_num
  simp only [densityReading, frobeniusSquare, block, Matrix.submatrix_apply, Fin.sum_univ_one, ← pow_two]
  exact numerator.div denominator nonzero

private theorem tetraParent_readout_locally_lipschitz (r : ℝ) (hr : r^2 = 3) :
    ∃ K : ℝ≥0, ∃ u ∈ 𝓝 r,
      LipschitzOnWith K (fun t : ℝ => fun ab : CellLabel × CellLabel =>
        densityReading (tetraParentDensity t) ab.1 ab.2) u := by
  apply ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ)
  exact contDiffAt_pi.mpr fun ab => tetraCell_reading_smooth r hr ab.1 ab.2

private theorem tetraParent_error_locally_linear (r : ℝ) (hr : r^2 = 3) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ t : ℝ, |t-r| < ε →
      totalVariation (parameterTable 0) (densityReading (tetraParentDensity t)) ≤ K * |t-r| := by
  obtain ⟨C,u,near,lipschitz⟩ := tetraParent_readout_locally_lipschitz r hr
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨32*(C:ℝ)+1, ε, by positivity, pos, ?_⟩
  intro t close
  let read (s : ℝ) (ab : CellLabel × CellLabel) :=
    densityReading (tetraParentDensity s) ab.1 ab.2
  have ht : t ∈ u := ball (by simpa [Metric.mem_ball, Real.dist_eq] using close)
  have hroot : r ∈ u := ball (Metric.mem_ball_self pos)
  have bound : ‖read r - read t‖ ≤ (C : ℝ) * |t-r| := by
    have b := lipschitz.dist_le_mul r hroot t ht
    simpa [read, dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using b
  have total : (∑ ab : CellLabel × CellLabel, |(read r - read t) ab|) ≤
      64 * ((C : ℝ) * |t-r|) := by
    have b := Pi.sum_norm_apply_le_norm (read r - read t)
    simp only [Real.norm_eq_abs, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat] at b
    norm_num at b
    exact b.trans (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 64))
  unfold totalVariation
  rw [Fintype.sum_prod_type] at total
  simp only [Pi.sub_apply, read, tetraParent_endpoint r hr] at total
  nlinarith [abs_nonneg (t-r)]

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 =>
    let (a,b) := pellPair n
    (2*a+3*b, a+2*b)

private theorem pell_pair_properties (n : ℕ) :
    0 < (pellPair n).1 ∧ n+1 ≤ (pellPair n).2 ∧
      (pellPair n).1 < 2*(pellPair n).2 ∧
      ((pellPair n).1 : ℤ)^2 - 3*((pellPair n).2 : ℤ)^2 = -2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases eq : pellPair n with ⟨a,b⟩
    simp only [eq, pellPair] at ih ⊢
    obtain ⟨ha, hb, _, norm⟩ := ih
    refine ⟨by omega, by omega, by omega, ?_⟩
    push_cast
    calc
      _ = (a : ℤ)^2 - 3*(b : ℤ)^2 := by ring
      _ = -2 := norm

private theorem pell_denominators_cover (B : ℕ) (positive : 0 < B) :
    ∃ n, (pellPair n).2 ≤ B ∧ B < 4 * (pellPair n).2 := by
  have existsAbove : ∃ n, B < (pellPair n).2 :=
    ⟨B, lt_of_lt_of_le (Nat.lt_succ_self B) (pell_pair_properties B).2.1⟩
  have above := Nat.find_spec existsAbove
  cases first : Nat.find existsAbove with
  | zero => rw [first] at above; simp [pellPair] at above; omega
  | succ n =>
    have prevLt : n < Nat.find existsAbove := by rw [first]; omega
    have under : (pellPair n).2 ≤ B := le_of_not_gt (Nat.find_min existsAbove prevLt)
    rw [first] at above
    have enough : (pellPair (n+1)).2 < 4*(pellPair n).2 := by
      have ratio := (pell_pair_properties n).2.2.1
      rcases eq : pellPair n with ⟨a,b⟩
      simp only [pellPair, eq] at ratio ⊢
      omega
    exact ⟨n, under, above.trans enough⟩

private theorem pell_approximation (n : ℕ) :
    let a : ℝ := (pellPair n).1
    let b : ℝ := (pellPair n).2
    0 < Real.sqrt 3 - a / b ∧ Real.sqrt 3 - a / b ≤ 2 / b^2 := by
  dsimp only
  obtain ⟨aPos, bLarge, _, norm⟩ := pell_pair_properties n
  let a : ℝ := (pellPair n).1
  let b : ℝ := (pellPair n).2
  change 0 < Real.sqrt 3 - a / b ∧ Real.sqrt 3 - a / b ≤ 2 / b^2
  have ha : 0 < a := by dsimp [a]; exact_mod_cast aPos
  have hb : 0 < b := by dsimp [b]; exact_mod_cast (show 0 < (pellPair n).2 by omega)
  have norm' : a^2 - 3*b^2 = -2 := by dsimp [a,b]; exact_mod_cast norm
  have rootSq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have rootOne : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have denominator : 0 < b^2 * (Real.sqrt 3 + a/b) :=
    mul_pos (sq_pos_of_pos hb) (add_pos_of_pos_of_nonneg (by linarith) (div_nonneg ha.le hb.le))
  have error : Real.sqrt 3 - a/b = 2 / (b^2 * (Real.sqrt 3 + a/b)) := by
    apply (eq_div_iff denominator.ne').2
    calc
      _ = b^2 * (Real.sqrt 3)^2 - a^2 := by field_simp; ring
      _ = 2 := by rw [rootSq]; linarith
  rw [error]
  refine ⟨div_pos (by norm_num) denominator, ?_⟩
  have bound : b^2 ≤ b^2 * (Real.sqrt 3 + a/b) := by
    calc
      b^2 = b^2 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [div_nonneg ha.le hb.le]) (sq_nonneg _)
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hb) bound

/-- A one-level Gaussian-rational child achieves quadratic total variation decay for every sufficiently large denominator budget. -/
theorem gaussian_density_error_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D ≥ D₀,
      ∃ (Y : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ)
        (G : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) GaussianInt) (d : ℕ),
        Y.PosSemidef ∧ Y.trace = 1 ∧ 0 < d ∧ d ≤ D ∧
        Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex ∧
        totalVariation (parameterTable 0) (densityReading Y) ≤ C / (D : ℝ)^2 := by
  let r := Real.sqrt 3
  have root : r^2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨K, ε, hK, hε, near⟩ := tetraParent_error_locally_linear r root
  obtain ⟨limit, hLimit⟩ := exists_nat_gt (2*(1152:ℝ)^2/ε + 289)
  refine ⟨K*(2*(1152:ℝ)^2), by positivity, limit, ?_⟩
  intro D enough
  have enoughReal : (limit : ℝ) ≤ (D : ℝ) := by exact_mod_cast enough
  have dLarge : 2*(1152:ℝ)^2/ε + 289 < (D : ℝ) :=
    hLimit.trans_le enoughReal
  have d288 : 288 ≤ D := by
    have nonneg : 0 ≤ 2*(1152:ℝ)^2/ε := by positivity
    exact_mod_cast (show (288:ℝ) ≤ (D:ℝ) by linarith)
  let B := D/288
  have hB : 0 < B := by exact Nat.div_pos d288 (by decide)
  obtain ⟨n, under, above⟩ := pell_denominators_cover B hB
  let a := (pellPair n).1
  let b := (pellPair n).2
  have bPos : 0 < b := by
    have info := (pell_pair_properties n).2.1
    omega
  have budget : 288*b ≤ D := by
    have under' : b ≤ D / 288 := under
    omega
  have approxBudget : D < 1152*b := by
    have rem : D < 288*(B+1) := by
      change D < 288*(D/288+1)
      omega
    have big : B+1 ≤ 4*b := by omega
    exact rem.trans_le (calc
      288*(B+1) ≤ 288*(4*b) := Nat.mul_le_mul_left 288 big
      _ = 1152*b := by omega)
  let t : ℝ := (a : ℝ)/(b : ℝ)
  have hPell : 0 < r-t ∧ r-t ≤ 2/(b : ℝ)^2 := pell_approximation n
  have tNonneg : 0 ≤ t := by dsimp [t]; positivity
  have range : t^2 ≤ 3 := by nlinarith [hPell.1]
  have realBudget : (D : ℝ) ≤ 1152*(b : ℝ) := by exact_mod_cast approxBudget.le
  have DLower : (288 : ℝ) ≤ (D : ℝ) := by exact_mod_cast d288
  have DPos : 0 < (D : ℝ) := by linarith
  have bReal : 0 < (b : ℝ) := by exact_mod_cast bPos
  have inverseBound : 2/(b : ℝ)^2 ≤ 2*(1152:ℝ)^2/(D : ℝ)^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos bReal) (sq_pos_of_pos DPos)).2
    have square := pow_le_pow_left₀ DPos.le realBudget 2
    nlinarith only [square]
  have hSmall : 2*(1152:ℝ)^2/(D : ℝ)^2 < ε := by
    have useful : 2*(1152:ℝ)^2 < ε*(D:ℝ) := by
      have comparison : 2*(1152:ℝ)^2/ε < (D:ℝ) := by linarith
      linarith [(div_lt_iff₀ hε).mp comparison]
    apply (div_lt_iff₀ (sq_pos_of_pos DPos)).2
    nlinarith [mul_nonneg hε.le (show 0 ≤ (D : ℝ)^2 - D by nlinarith)]
  have err : |t-r| ≤ 2*(1152:ℝ)^2/(D : ℝ)^2 := by
    rw [abs_of_neg (sub_neg.mpr (sub_pos.mp hPell.1))]
    exact (by linarith [hPell.2] : -(t-r) ≤ 2/(b:ℝ)^2).trans inverseBound
  obtain ⟨N, rational⟩ := tetraGram_has_common_denominator a b bPos
  refine ⟨tetraParentDensity t, N.submatrix parentView parentView, 288*b,
    tetraParentDensity_positive t range, tetraParentDensity_trace t, by positivity, budget, ?_, ?_⟩
  · unfold tetraParentDensity
    rw [rational]
    push_cast
    rfl
  · have upper := near t (err.trans_lt hSmall)
    exact upper.trans (by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left err hK.le)


/-- A two-level real-rational child achieves quadratic decay with the doubled Gaussian numerator. -/
theorem real_density_error_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D ≥ D₀,
      ∃ (Y : Matrix (CellLabel × (Fin 1 × Bool)) (CellLabel × (Fin 1 × Bool)) ℝ)
        (G : Matrix (CellLabel × (Fin 1 × Bool)) (CellLabel × (Fin 1 × Bool)) ℤ) (d : ℕ),
        Y.PosSemidef ∧ Y.trace = 1 ∧ 0 < d ∧ d ≤ D ∧
        Y = (1 / (d : ℝ) : ℝ) • G.map (Int.cast : ℤ → ℝ) ∧
        totalVariation (parameterTable 0) (realDensityReading Y) ≤ C / (D : ℝ)^2 := by
  obtain ⟨C, hC, D₀, upper⟩ := gaussian_density_error_upper
  refine ⟨9*C, by positivity, 2*D₀+3, fun D enough => ?_⟩
  let B := D/2
  have hB : D₀ ≤ B := by dsimp [B]; omega
  obtain ⟨M,N,d,pos,tr,dPos,dle,grid,error⟩ := upper B hB
  obtain ⟨rPos,rTr,reading⟩ := realified_density_reading M pos tr
  have twice : 2*d ≤ D := by dsimp [B] at dle; omega
  refine ⟨realifiedDensity M, integerRealification N, 2*d, rPos, rTr,
    by omega, twice, ?_, ?_⟩
  · rw [grid, realified_density_budget]
    push_cast
    rfl
  · rw [reading]
    have cover : D ≤ 3*B := by dsimp [B]; omega
    have coverR : (D : ℝ) ≤ 3*(B : ℝ) := by exact_mod_cast cover
    have bPos : 0 < (B : ℝ) := by exact_mod_cast (dPos.trans_le dle)
    have DPos : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    apply error.trans
    apply (div_le_div_iff₀ (sq_pos_of_pos bPos) (sq_pos_of_pos DPos)).2
    have square := pow_le_pow_left₀ DPos.le coverR 2
    have weighted := mul_le_mul_of_nonneg_left square hC.le
    nlinarith only [weighted]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper
