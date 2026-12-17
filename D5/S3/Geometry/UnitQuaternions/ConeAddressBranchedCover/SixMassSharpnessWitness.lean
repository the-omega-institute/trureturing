/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eight-address densities can have quadratic changes in the six readings while their distance to every pure state stays linear. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import D5.S3.Quantum.PureState.TraceDistance



namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix
noncomputable section

private def firstSide (ε : ℝ) : Fin 4 → ℝ :=
  ![3/4-ε/8, 1/12+ε/24, 1/12+ε/24, 1/12+ε/24]

private def secondSide (ε : ℝ) : Fin 4 → ℝ :=
  ![1/2-ε/16, 1/6+ε/48, 1/6+ε/48, 1/6+ε/48]

private def contrast : Fin 4 → ℝ := ![0, 1/Real.sqrt 2, -(1/Real.sqrt 2), 0]

private def vectors (weight : Fin 4 → ℝ) (tail : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  fun i => ![Real.sqrt (weight i), Real.sqrt tail * contrast i]

private theorem frame_gram_of_shared_middle (weight : Fin 4 → ℝ) (tail : ℝ)
    (tail0 : 0 ≤ tail) (nonneg : ∀ i, 0 ≤ weight i)
    (normalized : ∑ i, weight i = 1) (middle : weight 1 = weight 2) :
    (vectors weight tail)ᵀ * vectors weight tail = diagonal ![1, tail] := by
  have s2 : (Real.sqrt 2)^2 = 2 := by norm_num
  have root2 : Real.sqrt (2:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j
  fin_cases i <;> fin_cases j
  · change (∑ k, Real.sqrt (weight k) * Real.sqrt (weight k)) = 1
    simp_rw [← pow_two, Real.sq_sqrt (nonneg _)]
    exact normalized
  · simp [Matrix.mul_apply, vectors, contrast, Fin.sum_univ_four, middle]
  · simp [Matrix.mul_apply, vectors, contrast, Fin.sum_univ_four, middle]
  · simp [Matrix.mul_apply, vectors, contrast, Fin.sum_univ_four]
    have hTail : (Real.sqrt tail)^2 = tail := Real.sq_sqrt tail0
    have same : (Real.sqrt tail * (Real.sqrt 2)⁻¹)^2 = tail/2 := by
      rw [mul_pow, hTail, inv_pow, s2, div_eq_mul_inv]
    nlinarith only [same]

/-- The two positive four-row frames in the sharpness family have eigenvalue
pairs (1, ε) and (1, ε/8) before trace normalization. -/
private theorem sharp_family_side_grams (ε : ℝ) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) :
    (vectors (firstSide ε) ε)ᵀ * vectors (firstSide ε) ε = diagonal ![1, ε] ∧
    (vectors (secondSide ε) (ε/8))ᵀ * vectors (secondSide ε) (ε/8) = diagonal ![1, ε/8] := by
  constructor
  · apply frame_gram_of_shared_middle _ _ ε0
    · intro i
      fin_cases i <;> norm_num [firstSide] <;> linarith
    · simp [firstSide, Fin.sum_univ_four]
      ring
    · rfl
  · apply frame_gram_of_shared_middle _ _ (by positivity)
    · intro i
      fin_cases i <;> norm_num [secondSide] <;> linarith
    · simp [secondSide, Fin.sum_univ_four]
      ring
    · rfl

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix
noncomputable section

private def jointRows (ε : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2) ℝ :=
  fun i j => if i.1 = 0 then vectors (firstSide ε) ε i.2 j
    else vectors (secondSide ε) (ε/8) i.2 j

private theorem joint_gram (ε : ℝ) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) :
    (jointRows ε)ᵀ * jointRows ε = diagonal ![2, 9*ε/8] := by
  obtain ⟨firstG,secondG⟩ := sharp_family_side_grams ε ε0 ε1
  have split : (jointRows ε)ᵀ * jointRows ε =
      (vectors (firstSide ε) ε)ᵀ * vectors (firstSide ε) ε +
      (vectors (secondSide ε) (ε/8))ᵀ * vectors (secondSide ε) (ε/8) := by
    ext i j
    simp [Matrix.mul_apply, jointRows, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [split,firstG,secondG]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal] <;> ring


end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness


namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
noncomputable section

private def core (ε : ℝ) : ℝ := (1/12+ε/24)*(1/6+ε/48)

private def crossNumerator (ε : ℝ) : ℝ :=
  2 * ((3/4-ε/8)*(1/2-ε/16) + 3*core ε +
    (2/Real.sqrt 8)*ε*Real.sqrt (core ε) + 2*(ε/(2*Real.sqrt 8))^2)

/-- The cross equal-corner numerator has no first-order change along
the sharpness family. This explicit quadratic estimate uses no expansion of a quotient. -/
private theorem cross_numerator_quadratic (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    |crossNumerator ε - 5/6| ≤ ε^2 := by
  let s := Real.sqrt (1/72 : ℝ)
  let r := Real.sqrt 8
  let z := Real.sqrt (core ε)
  have p0 : 0 ≤ core ε := by unfold core; positivity
  have ss : s^2 = 1/72 := by dsimp [s]; norm_num
  have rs : r^2 = 8 := by dsimp [r]; norm_num
  have zz : z^2 = core ε := Real.sq_sqrt p0
  have hs : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have sr : s*r = 1/3 := by
    have sq : (s*r)^2=(1/3:ℝ)^2 := by rw [mul_pow,ss,rs]; norm_num
    exact (sq_eq_sq_iff_eq_or_eq_neg ..).mp sq |>.resolve_right (by
      have h := mul_pos hs hr
      linarith)
  have thirtySix : 1/9 ≤ s := by
    apply (sq_le_sq₀ (by norm_num) hs.le).1
    rw [ss]
    norm_num
  have dcore : core ε - 1/72 = (5/576)*ε+ε^2/1152 := by unfold core; ring
  have nonneg : 0 ≤ core ε - 1/72 := by rw [dcore]; positivity
  have zLe : s ≤ z := (sq_le_sq₀ hs.le hz).1 (by rw [ss,zz]; linarith)
  have eq : (z-s)*(z+s) = core ε - 1/72 := by nlinarith only [zz,ss]
  have delta : z-s ≤ (1/10)*ε := by
    have side : (z-s)*(1/9:ℝ) ≤ (z-s)*(z+s) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr zLe)
    rw [eq,dcore] at side
    have εsq : ε^2 ≤ ε := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    linarith
  have coeff : 2*s/r = 1/12 := by
    apply (div_eq_iff hr.ne').2
    have triple : (s*r)*r = r/3 := by rw [sr]; ring
    have same : s*r*r = 8*s := by nlinarith only [congrArg (fun x => s*x) rs]
    linarith
  have rate : 0 ≤ (2/r)*ε*(z-s) := by positivity
  have rgt : 2 ≤ r := (sq_le_sq₀ (by norm_num) hr.le).1 (by rw [rs]; norm_num)
  have rr : 2/r ≤ 1 := (div_le_one hr).2 rgt
  have rateUpper : (2/r)*ε*(z-s) ≤ (1/10)*ε^2 := by
    have wd := mul_le_mul_of_nonneg_left delta (mul_nonneg (by positivity : 0 ≤ 2/r) h0)
    have cp := mul_le_mul_of_nonneg_right rr (by positivity : 0 ≤ ε*((1/10)*ε))
    calc
      _ ≤ (2/r)*ε*((1/10)*ε) := wd
      _ = (2/r)*(ε*((1/10)*ε)) := by ring
      _ ≤ 1*(ε*((1/10)*ε)) := cp
      _ = _ := by ring
  have tail : (ε/(2*r))^2 = ε^2/32 := by
    rw [div_pow,mul_pow,rs]
    norm_num
  have expanded : crossNumerator ε - 5/6 = (7/48)*ε^2 + 2*((2/r)*ε*(z-s)) := by
    change 2 * ((3/4-ε/8)*(1/2-ε/16) + 3*core ε + (2/r)*ε*z +
      2*(ε/(2*r))^2) - 5/6 = _
    rw [tail]
    have coeff' : (2/r)*s = 1/12 := by rw [div_mul_eq_mul_div, coeff]
    have cross : (2/r)*ε*z = (2/r)*ε*(z-s)+(1/12)*ε := by
      rw [show (1/12:ℝ) = (2/r)*s from coeff'.symm]
      ring
    rw [cross]
    unfold core
    ring
  rw [expanded, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ε]

end

open scoped BigOperators
noncomputable section

private def firstDiagonal (ε : ℝ) : ℝ :=
  (3/4-ε/8)^2 + 2*(1/12+ε/24+ε/2)^2 + (1/12+ε/24)^2

private def secondDiagonal (ε : ℝ) : ℝ :=
  (1/2-ε/16)^2 + 2*(1/6+ε/48+ε/16)^2 + (1/6+ε/48)^2

private def energy (ε : ℝ) : ℝ := 4+(9*ε/8)^2

private def readoutNumerator (ε : ℝ) : Fin 6 → ℝ :=
  ![firstDiagonal ε, 1+ε^2-firstDiagonal ε,
    secondDiagonal ε, 1+ε^2/64-secondDiagonal ε,
    crossNumerator ε, 2+ε^2/4-crossNumerator ε]

private def baseNumerator : Fin 6 → ℝ := ![7/12,5/12,1/3,2/3,5/6,7/6]

private theorem first_delta (ε : ℝ) : firstDiagonal ε - 7/12 = (29/48)*ε^2 := by
  unfold firstDiagonal
  ring

private theorem second_delta (ε : ℝ) : secondDiagonal ε - 1/3 = (7/384)*ε^2 := by
  unfold secondDiagonal
  ring

private theorem all_numerators_quadratic (ε : ℝ) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (k : Fin 6) :
    |readoutNumerator ε k - baseNumerator k| ≤ (5/4)*ε^2 := by
  have a := first_delta ε
  have b := second_delta ε
  have cross := cross_numerator_quadratic ε ε0 ε1
  have crossBounds := abs_le.mp cross
  apply abs_le.mpr
  fin_cases k <;> norm_num [readoutNumerator,baseNumerator] <;>
    constructor <;> nlinarith only [a,b,crossBounds.1,crossBounds.2,sq_nonneg ε]

/-- The six explicit witness readout numbers are quadratically close to their
reference values after the common energy normalization. -/
private theorem six_numbers_quadratic (ε : ℝ) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (k : Fin 6) :
    |readoutNumerator ε k / energy ε - baseNumerator k / 4| ≤ ε^2 := by
  have pref : 0 ≤ baseNumerator k ∧ baseNumerator k ≤ 2 := by
    fin_cases k <;> norm_num [baseNumerator]
  have mass : 4 ≤ energy ε := by unfold energy; nlinarith [sq_nonneg (9*ε/8)]
  have pos : 0 < energy ε := lt_of_lt_of_le (by norm_num) mass
  have delta := all_numerators_quadratic ε ε0 ε1 k
  have ed : energy ε - 4 = (81/64)*ε^2 := by unfold energy; ring
  have walk :
      readoutNumerator ε k / energy ε - baseNumerator k/4 =
        (4*(readoutNumerator ε k - baseNumerator k)-baseNumerator k*(energy ε-4)) /
          (4*energy ε) := by
    field_simp
    ring
  rw [walk, abs_div, abs_of_pos (mul_pos (by norm_num) pos)]
  apply (div_le_iff₀ (by positivity : 0 < 4*energy ε)).2
  have hg : 0 ≤ energy ε - 4 := sub_nonneg.mpr mass
  have numer :
      |4*(readoutNumerator ε k - baseNumerator k)-baseNumerator k*(energy ε-4)| ≤
        4*((5/4)*ε^2) + 2*((81/64)*ε^2) := by
    calc
      _ ≤ |4*(readoutNumerator ε k - baseNumerator k)| + |baseNumerator k*(energy ε-4)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0:ℝ) _
      _ = 4*|readoutNumerator ε k - baseNumerator k| + baseNumerator k*((81/64)*ε^2) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (4:ℝ) by norm_num),
          abs_of_nonneg pref.1,abs_of_nonneg hg,ed]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left delta (by norm_num))
        (mul_le_mul_of_nonneg_right pref.2 (by positivity))
  have rhs : 16*ε^2 ≤ ε^2*(4*energy ε) := by
    have h := mul_le_mul_of_nonneg_left mass (show 0 ≤ 4*ε^2 by positivity)
    nlinarith only [h]
  exact numer.trans (le_trans (by nlinarith only [sq_nonneg ε]) rhs)

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix
open scoped BigOperators ComplexOrder
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout

noncomputable section

private def cornerIndex : Corner ≃ Fin 4 := finProdFinEquiv

private def addressIndex : Address ≃ Fin 2 × Fin 4 :=
  (Equiv.refl (Fin 2)).prodCongr cornerIndex

private def complexRows (ε : ℝ) : Matrix Address (Fin 2) ℂ :=
  (jointRows ε).submatrix addressIndex id |>.map Complex.ofReal

private def witness (ε : ℝ) : StateMatrix :=
  (2+9*ε/8)⁻¹ • (complexRows ε * (complexRows ε)ᴴ)

private theorem support_gram (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (complexRows ε)ᴴ * complexRows ε = diagonal ![(2 : ℂ), ((9*ε/8 : ℝ) : ℂ)] := by
  have realGram := joint_gram ε h0 h1
  ext i j : 1
  have entry := congrArg Complex.ofReal (congrFun₂ realGram i j)
  have comp := Equiv.sum_comp addressIndex
    (fun k => jointRows ε k i * jointRows ε k j)
  have sameCast := congrArg Complex.ofReal comp
  have diagCast : (diagonal ![(2 : ℂ), ((9*ε/8 : ℝ) : ℂ)]) i j =
      Complex.ofReal ((diagonal ![2, (9*ε/8 : ℝ)]) i j) := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
  rw [diagCast]
  refine Eq.trans ?_ entry
  simpa [complexRows, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul] using sameCast

private theorem witness_density (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (witness ε).PosSemidef ∧ (witness ε).trace = 1 := by
  have diag := support_gram ε h0 h1
  constructor
  · exact (posSemidef_self_mul_conjTranspose _).smul (by positivity)
  · rw [witness, Matrix.trace_smul, Matrix.trace_mul_comm, diag, Matrix.trace_diagonal,
      Fin.sum_univ_two]
    have hn : 2 + 9*ε/8 ≠ 0 := by positivity
    rw [Complex.real_smul]
    push_cast
    have hnC : (2 + 9 * (ε : ℂ) / 8) ≠ 0 := by exact_mod_cast hn
    exact inv_mul_cancel₀ hnC

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open scoped BigOperators ComplexOrder

noncomputable section

private theorem addressMass_smul
    (A : StateMatrix) (c : ℝ) (hc : c ≠ 0) (k : Slot) :
    addressMass (c • A) k = addressMass A k := by
  simp only [addressMass, denominator, combine, rawWeight, Matrix.smul_apply,
    Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal]
  have distribute (t : Cell) :
      (if slot t = k then (c*c) * Complex.normSq (A t.1 t.2) else 0) =
          (c*c) * (if slot t = k then Complex.normSq (A t.1 t.2) else 0) := by
    by_cases h : slot t = k <;> simp only [h, ite_true, ite_false, mul_zero]
  simp_rw [distribute, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

private def entry (ε : ℝ) (a b : Fin 2 × Fin 4) : ℝ :=
  ∑ i : Fin 2, jointRows ε a i * jointRows ε b i

private def scalarSlot (ab : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : Slot :=
  slot ((addressIndex.symm.prodCongr addressIndex.symm) ab)

private theorem scalar_slot_transport (ab : Cell) :
    scalarSlot (addressIndex.prodCongr addressIndex ab) = slot ab := by
  rcases ab with ⟨a,b⟩
  simp [scalarSlot]

private theorem scalar_raw (ε : ℝ) (ab : Cell) :
    rawWeight (complexRows ε * (complexRows ε)ᴴ) ab =
      (entry ε (addressIndex ab.1) (addressIndex ab.2))^2 := by
  have a : (complexRows ε * (complexRows ε)ᴴ) ab.1 ab.2 =
      ((entry ε (addressIndex ab.1) (addressIndex ab.2)) : ℂ) := by
    simp [complexRows, entry, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rw [rawWeight,a,Complex.normSq_ofReal,pow_two]

private theorem readout_as_scalar (ε : ℝ) (h0 : 0 ≤ ε) (k : Slot) :
    addressMass (witness ε) k =
      (∑ ab : (Fin 2 × Fin 4) × (Fin 2 × Fin 4),
        if scalarSlot ab = k then (entry ε ab.1 ab.2)^2 else 0) /
      (∑ ab : (Fin 2 × Fin 4) × (Fin 2 × Fin 4), (entry ε ab.1 ab.2)^2) := by
  rw [witness, addressMass_smul _ _ (by positivity)]
  simp only [addressMass, combine, denominator, scalar_raw]
  have numerator := Equiv.sum_comp (addressIndex.prodCongr addressIndex)
    (fun ab => if scalarSlot ab = k then (entry ε ab.1 ab.2)^2 else 0)
  have denominatorEq := Equiv.sum_comp (addressIndex.prodCongr addressIndex)
    (fun ab => (entry ε ab.1 ab.2)^2)
  rw [← denominatorEq, ← numerator]
  congr 1

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix
open scoped BigOperators

private theorem gram_pair_squares {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I K ℝ) (B : Matrix J K ℝ) :
    (∑ i : I, ∑ j : J, (A * Bᵀ) i j ^ 2) =
      trace ((Aᵀ * A) * (Bᵀ * B)) := by
  have cycle : trace ((Aᵀ * A) * (Bᵀ * B)) = trace ((A * Bᵀ) * (B * Aᵀ)) := by
    calc
      _ = trace (Aᵀ * ((A * Bᵀ) * B)) := by simp only [Matrix.mul_assoc]
      _ = trace (((A * Bᵀ) * B) * Aᵀ) := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc]
  rw [cycle]
  change _ = ∑ i, (((A * Bᵀ) * (B * Aᵀ)) i i)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have flip : (∑ k : K, B j k * A i k) = ∑ k : K, A i k * B j k := by
    simp only [mul_comm]
  rw [pow_two, flip]

private theorem scalar_energy (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∑ ab : (Fin 2 × Fin 4) × (Fin 2 × Fin 4), (entry ε ab.1 ab.2)^2) =
      4+(9*ε/8)^2 := by
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ b, ((jointRows ε) * (jointRows ε)ᵀ) a b ^ 2) = _
  rw [gram_pair_squares, joint_gram ε h0 h1, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num [pow_two]

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix
open scoped BigOperators
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout (Slot slot)

noncomputable section

private def group (ε : ℝ) (s t : Fin 2) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (entry ε (s,i) (t,j))^2

private def sameCorner (ε : ℝ) (s t : Fin 2) : ℝ :=
  ∑ i : Fin 4, (entry ε (s,i) (t,i))^2

private theorem group00 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    group ε 0 0 = 1+ε^2 := by
  change (∑ i, ∑ j, (vectors (firstSide ε) ε * (vectors (firstSide ε) ε)ᵀ) i j ^ 2) = _
  rw [gram_pair_squares, (sharp_family_side_grams ε h0 h1).1, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num [pow_two]

private theorem group11 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    group ε 1 1 = 1+ε^2/64 := by
  change (∑ i, ∑ j, (vectors (secondSide ε) (ε/8) * (vectors (secondSide ε) (ε/8))ᵀ) i j ^ 2) = _
  rw [gram_pair_squares, (sharp_family_side_grams ε h0 h1).2, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num [pow_two]
  ring

private theorem group01 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    group ε 0 1 = 1+ε^2/8 := by
  change (∑ i, ∑ j, (vectors (firstSide ε) ε * (vectors (secondSide ε) (ε/8))ᵀ) i j ^ 2) = _
  rw [gram_pair_squares, (sharp_family_side_grams ε h0 h1).1,
    (sharp_family_side_grams ε h0 h1).2, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two]
  simp [pow_two]
  ring

private theorem entry_comm (ε : ℝ) (a b : Fin 2 × Fin 4) :
    entry ε a b = entry ε b a := by
  simp [entry, mul_comm]

private theorem groups_comm (ε : ℝ) (s t : Fin 2) : group ε s t = group ε t s := by
  unfold group
  rw [Finset.sum_comm]
  simp_rw [entry_comm ε (s,_)]

private theorem remove_diag (f : Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ j, if i ≠ j then f i j else 0) = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have part := Finset.sum_erase_add (f := f i) (s := Finset.univ)
    (Finset.mem_univ i)
  have removed : (∑ j, if i ≠ j then f i j else 0) =
      ∑ j ∈ Finset.univ.erase i, f i j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [ne_comm]
  rw [removed]
  linarith

private theorem slot_sums (ε : ℝ) (k : Slot) :
    (∑ ab : (Fin 2 × Fin 4) × (Fin 2 × Fin 4),
      if scalarSlot ab = k then (entry ε ab.1 ab.2)^2 else 0) =
    ![sameCorner ε 0 0, group ε 0 0 - sameCorner ε 0 0,
      sameCorner ε 1 1, group ε 1 1 - sameCorner ε 1 1,
      2*sameCorner ε 0 1, 2*(group ε 0 1-sameCorner ε 0 1)] k := by
  have flipped : ∀ i j : Fin 4, entry ε (1,i) (0,j) = entry ε (0,j) (1,i) :=
    fun i j => entry_comm ε _ _
  have crossed : ∑ i : Fin 4, ∑ j : Fin 4, entry ε (1,i) (0,j)^2 =
      ∑ i : Fin 4, ∑ j : Fin 4, entry ε (0,i) (1,j)^2 := groups_comm ε _ _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases k <;> simp [scalarSlot, slot, addressIndex, cornerIndex, sameCorner, group, ite_eq_iff']
  · simpa only [ne_eq, ite_not] using remove_diag (fun i j => entry ε (0,i) (0,j)^2)
  · simpa only [ne_eq, ite_not] using remove_diag (fun i j => entry ε (1,i) (1,j)^2)
  · simp_rw [flipped]
    ring
  · have first := remove_diag (fun i j => entry ε (0,i) (1,j)^2)
    have second := remove_diag (fun i j => entry ε (1,i) (0,j)^2)
    rw [crossed] at second
    have same : (∑ i : Fin 4, entry ε (1,i) (0,i)^2) =
        ∑ i : Fin 4, entry ε (0,i) (1,i)^2 := by simp_rw [flipped]
    rw [same] at second
    simp only [ne_eq, ite_not] at first second
    rw [first, second]
    ring

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix
open scoped BigOperators

noncomputable section

private theorem firstSide_nonneg (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (i : Fin 4) :
    0 ≤ firstSide ε i := by
  fin_cases i <;> norm_num [firstSide] <;> linarith

private theorem secondSide_nonneg (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (i : Fin 4) :
    0 ≤ secondSide ε i := by
  fin_cases i <;> norm_num [secondSide] <;> linarith

private theorem contrast_square (i : Fin 4) :
    (contrast i)^2 = ![(0 : ℝ),1/2,1/2,0] i := by
  have h : (Real.sqrt (2:ℝ))^2 = 2 := by norm_num
  fin_cases i <;> simp [contrast, inv_pow, h] <;> norm_num

private theorem diagonal_entry00 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (i : Fin 4) :
    entry ε (0,i) (0,i) = firstSide ε i + ε*(contrast i)^2 := by
  unfold entry
  simp only [jointRows, Fin.sum_univ_two, vectors, if_pos rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt (firstSide_nonneg ε h0 h1 i),
    Real.sq_sqrt h0]

private theorem diagonal_entry11 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (i : Fin 4) :
    entry ε (1,i) (1,i) = secondSide ε i + (ε/8)*(contrast i)^2 := by
  unfold entry
  simp only [jointRows, Fin.sum_univ_two, vectors, if_false,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt (secondSide_nonneg ε h0 h1 i),
    Real.sq_sqrt (by positivity : 0 ≤ ε/8)]

private theorem diagonal_entry01 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (i : Fin 4) :
    entry ε (0,i) (1,i) =
      Real.sqrt (firstSide ε i * secondSide ε i) + (ε/Real.sqrt 8)*(contrast i)^2 := by
  unfold entry
  simp only [jointRows, Fin.sum_univ_two, vectors, if_pos rfl, if_false,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  rw [← Real.sqrt_mul (firstSide_nonneg ε h0 h1 i)]
  have scale : Real.sqrt ε * Real.sqrt (ε/8) = ε/Real.sqrt 8 := by
    rw [Real.sqrt_div h0, ← mul_div_assoc, ← pow_two, Real.sq_sqrt h0]
  calc
    _ = _ + (Real.sqrt ε * Real.sqrt (ε/8)) * (contrast i)^2 := by ring
    _ = _ := by rw [scale]

private theorem diagonal00 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    sameCorner ε 0 0 = firstDiagonal ε := by
  simp_rw [sameCorner, diagonal_entry00 ε h0 h1, contrast_square]
  norm_num [Fin.sum_univ_four, firstDiagonal, firstSide]
  ring

private theorem diagonal11 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    sameCorner ε 1 1 = secondDiagonal ε := by
  simp_rw [sameCorner, diagonal_entry11 ε h0 h1, contrast_square]
  norm_num [Fin.sum_univ_four, secondDiagonal, secondSide]
  ring

private theorem diagonal01 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    2*sameCorner ε 0 1 = crossNumerator ε := by
  have quadratic : (Real.sqrt (core ε))^2 = core ε :=
    Real.sq_sqrt (by unfold core; positivity)
  have top : (Real.sqrt ((3/4-ε/8)*(1/2-ε/16)))^2 = (3/4-ε/8)*(1/2-ε/16) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  simp_rw [sameCorner, diagonal_entry01 ε h0 h1, contrast_square]
  norm_num [Fin.sum_univ_four, firstSide, secondSide, crossNumerator, core, top]
  ring_nf
  have hNorm : (1 / 72 + ε * (5 / 576) + ε ^ 2 * (1 / 1152)) = core ε := by
    unfold core
    ring
  simp only [hNorm, quadratic]
  unfold core
  ring

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout

private theorem witness_readout_quadratic (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (k : Slot) :
    |addressMass (witness ε) k - ![(7/48 : ℝ),5/48,1/12,1/6,5/24,7/24] k| ≤ ε^2 := by
  rw [readout_as_scalar ε h0 k, scalar_energy ε h0 h1, slot_sums,
    group00 ε h0 h1, group11 ε h0 h1, group01 ε h0 h1,
    diagonal00 ε h0 h1, diagonal11 ε h0 h1]
  have cross := diagonal01 ε h0 h1
  have main := six_numbers_quadratic ε h0 h1 k
  fin_cases k <;> norm_num [baseNumerator,readoutNumerator,energy] at main ⊢
  · exact main
  · exact main
  · exact main
  · exact main
  · simpa [cross] using main
  · have subtract :
        2 * (1 + ε^2/8 - sameCorner ε 0 1) = 2 + ε^2/4 - crossNumerator ε := by
        rw [← cross]
        ring
    rw [subtract]
    exact main

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix Unitary
open scoped BigOperators ComplexOrder

noncomputable section

private theorem psd_polynomial (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ((2 : ℂ) • (complexRows ε * (complexRows ε)ᴴ) -
      (complexRows ε * (complexRows ε)ᴴ) * (complexRows ε * (complexRows ε)ᴴ)).PosSemidef := by
  let F := complexRows ε
  have small : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Fᴴ * F).PosSemidef := by
    have expr : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Fᴴ * F =
        diagonal ![(0 : ℂ), ((2 - 9*ε/8 : ℝ) : ℂ)] := by
      rw [show Fᴴ * F = diagonal ![(2 : ℂ), ((9*ε/8 : ℝ) : ℂ)] from support_gram ε h0 h1]
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [expr, posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · norm_num
    · change (0 : ℂ) ≤ ((2-9*ε/8 : ℝ) : ℂ)
      exact_mod_cast (show 0 ≤ 2-9*ε/8 by linarith)
  have big := small.conjTranspose_mul_mul_same Fᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc F Fᴴ F, Matrix.mul_assoc (F*Fᴴ)] at big
  exact big

private theorem spectral_upper_of_polynomial {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.PosSemidef) (p : ((2 : ℂ) • A - A*A).PosSemidef) :
    ((2 : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
  let U := hA.isHermitian.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let values := hA.isHermitian.eigenvalues
  let Λ := diagonal (fun i => (values i : ℂ))
  have spec : A = Φ Λ := hA.isHermitian.spectral_theorem
  have p' : (Φ ((2 : ℂ) • Λ - Λ*Λ)).PosSemidef := by
    simpa only [map_sub, map_mul, map_smul, ← spec] using p
  have diagP : ((2 : ℂ) • Λ - Λ*Λ).PosSemidef := by
    rw [Unitary.conjStarAlgAut_apply] at p'
    exact ((Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff).mp p'
  have poly : (2 : ℂ) • Λ - Λ*Λ = diagonal (fun i => ((2*values i - (values i)^2 : ℝ) : ℂ)) := by
    ext i j : 1
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hi : i = j
    · subst j
      simp [Λ, pow_two]
    · simp [Λ, Matrix.diagonal_apply_ne _ hi]
  rw [poly, posSemidef_diagonal_iff] at diagP
  have upper (i : n) : values i ≤ 2 := by
    have nonneg : 0 ≤ values i := hA.eigenvalues_nonneg i
    have r : 0 ≤ 2 * values i - (values i)^2 := by exact_mod_cast diagP i
    by_contra! out
    nlinarith [mul_pos (show 0 < values i by linarith) (sub_pos.mpr out)]
  have inside : ((2 : ℂ) • (1 : Matrix n n ℂ) - Λ).PosSemidef := by
    have expr : (2 : ℂ) • (1 : Matrix n n ℂ) - Λ =
        diagonal (fun i => ((2-values i : ℝ) : ℂ)) := by
      ext i j : 1
      by_cases hi : i=j
      · subst j
        simp [Λ]
      · simp [Λ, Matrix.one_apply_ne hi, Matrix.diagonal_apply_ne _ hi]
    rw [expr, posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (upper i)
  have transported : (Φ ((2 : ℂ) • (1 : Matrix n n ℂ) - Λ)).PosSemidef := by
    rw [Unitary.conjStarAlgAut_apply]
    exact ((Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff).mpr inside
  simpa only [map_sub, map_smul, map_one, ← spec] using transported

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness


namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
open Matrix
open scoped BigOperators ComplexOrder
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Quantum.Foundation.FiniteTraceDistance

noncomputable section

private theorem normalized_cap (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ((16/(16+9*ε)) • (1 : StateMatrix) - witness ε).PosSemidef := by
  let F := complexRows ε
  have cap := spectral_upper_of_polynomial (F * Fᴴ)
    (posSemidef_self_mul_conjTranspose F) (psd_polynomial ε h0 h1)
  let scale : ℝ := (2+9*ε/8)⁻¹
  have scale0 : 0 ≤ scale := by dsimp [scale]; positivity
  have raw : scale * 2 = 16/(16+9*ε) := by
    dsimp [scale]
    have a : 2 + 9*ε/8 ≠ 0 := by positivity
    have b : 16 + 9*ε ≠ 0 := by positivity
    field_simp
    ring
  have transport := cap.smul scale0
  have s : ((2 : ℂ) • (1 : StateMatrix)) = (2 : ℝ) • (1 : StateMatrix) := by
    rfl
  rw [s, smul_sub, smul_smul, raw] at transport
  exact transport

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address)

private theorem witness_top_eigenvalue (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (pos : (witness ε).PosSemidef) :
    ∃ k : Address, pos.isHermitian.eigenvalues k = 16/(16+9*ε) ∧
      ∀ j, pos.isHermitian.eigenvalues j ≤ pos.isHermitian.eigenvalues k := by
  let F := complexRows ε
  let scale : ℝ := (2+9*ε/8)⁻¹
  let cap : ℝ := 16/(16+9*ε)
  let coordinate : Fin 2 → ℂ := Pi.single 0 1
  let v := F *ᵥ coordinate
  have gram : Fᴴ * F = diagonal ![(2 : ℂ), ((9*ε/8 : ℝ) : ℂ)] :=
    support_gram ε h0 h1
  have gramColumn : (Fᴴ * F) *ᵥ coordinate = (2 : ℂ) • coordinate := by
    rw [gram]
    ext i
    fin_cases i <;> simp [coordinate]
  have coordinate_ne : coordinate ≠ 0 := by
    intro hz
    have h := congrFun hz 0
    simpa [coordinate] using h
  have hv : v ≠ 0 := by
    intro zero
    have hit : (Fᴴ * F) *ᵥ coordinate = 0 := by
      rw [← mulVec_mulVec]
      change Fᴴ *ᵥ v = 0
      rw [zero, mulVec_zero]
    exact coordinate_ne (by simpa using (gramColumn.symm.trans hit))
  have multiply : (F * Fᴴ) *ᵥ v = (2 : ℂ) • v := by
    dsimp only [v]
    rw [mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, gramColumn, mulVec_smul]
  have cap_eq : scale * 2 = cap := by
    dsimp [scale, cap]
    have a : 2+9*ε/8 ≠ 0 := by positivity
    have b : 16+9*ε ≠ 0 := by positivity
    field_simp
    ring
  have move : witness ε *ᵥ v = (cap : ℂ) • v := by
    change (scale • (F * Fᴴ)) *ᵥ v = _
    rw [smul_mulVec, multiply, ← smul_assoc]
    change (((scale : ℂ) * 2) • v) = _
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, cap_eq]
  have ev : Module.End.HasEigenvector (witness ε).toLin' (cap : ℂ) v :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using move), hv⟩
  have spec : (cap : ℂ) ∈ spectrum ℂ (witness ε) := by
    have h := Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector ev)
    let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := Address)
    change (cap : ℂ) ∈ spectrum ℂ (e (witness ε)) at h
    rwa [AlgEquiv.spectrum_eq e (witness ε)] at h
  rw [pos.isHermitian.spectrum_eq_image_range] at spec
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := spec
  have eqk : pos.isHermitian.eigenvalues k = cap :=
    Complex.ofReal_injective hk
  refine ⟨k, eqk, fun j => ?_⟩
  rw [eqk]
  let u : Address → ℂ := ⇑(pos.isHermitian.eigenvectorBasis j)
  have eig : witness ε *ᵥ u = (pos.isHermitian.eigenvalues j : ℂ) • u := by
    simpa [u] using pos.isHermitian.mulVec_eigenvectorBasis j
  have bounded := (normalized_cap ε h0 h1).dotProduct_mulVec_nonneg u
  change 0 ≤ star u ⬝ᵥ (cap • (1 : StateMatrix) - witness ε) *ᵥ u at bounded
  rw [sub_mulVec, smul_mulVec, one_mulVec, eig] at bounded
  have unit : star u ⬝ᵥ u = (1 : ℂ) := by
    dsimp [u]
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact inner_self_eq_one_of_norm_eq_one (pos.isHermitian.eigenvectorBasis.orthonormal.1 j)
  simpa [dotProduct_sub, dotProduct_smul, unit, sub_nonneg] using bounded

/-- The two-column eight-address densities have quadratically close readings.
The exact distance to the set of pure states is `9 * ε / (16 + 9 * ε)`. -/
theorem six_readings_sharpness_witness (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (∀ k : Slot, |addressMass ρ k - ![(7/48 : ℝ),5/48,1/12,1/6,5/24,7/24] k| ≤ ε^2) ∧
      (∃ P : StateMatrix, P.PosSemidef ∧ P.trace = 1 ∧ P * P = P ∧
        traceNorm (ρ - P) / 2 = 9 * ε / (16 + 9 * ε)) ∧
      ∀ P : StateMatrix, P.PosSemidef → P.trace = 1 → P * P = P →
        9 * ε / (16 + 9 * ε) ≤ traceNorm (ρ - P) / 2 := by
  obtain ⟨pos, traceOne⟩ := witness_density ε h0 h1
  obtain ⟨k, value, top⟩ := witness_top_eigenvalue ε h0 h1 pos
  have nearest := D5.S3.Quantum.PureState.TraceDistance.top_projection_minimizes_trace_distance
    (witness ε) pos traceOne k top
  have denom : 16 + 9 * ε ≠ 0 := by positivity
  have distance : 1 - 16 / (16 + 9 * ε) = 9 * ε / (16 + 9 * ε) := by
    field_simp
    ring
  exact ⟨witness ε, pos, traceOne, witness_readout_quadratic ε h0 h1,
    by simpa only [value, distance] using nearest⟩

end
/-- No exponent strictly above one half bounds the pure-state distance
in terms of a uniform upper bound on the six reading errors. -/
theorem six_readings_no_higher_holder_exponent
    (β K radius : ℝ) (hβ : 1/2 < β) (hK : 0 ≤ K) (radius0 : 0 < radius) :
    ∃ δ > 0, δ ≤ radius ∧ ∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (∀ k : Slot, |addressMass ρ k - ![(7/48 : ℝ),5/48,1/12,1/6,5/24,7/24] k| ≤ δ) ∧
      ∀ P : StateMatrix, P.PosSemidef → P.trace = 1 → P*P=P →
        K * δ ^ β < traceNorm (ρ-P)/2 := by
  let exponent : ℝ := 2*β-1
  have exponent0 : 0 < exponent := by dsimp [exponent]; linarith
  let factor : ℝ := 9/(50*(K+1))
  have factor0 : 0 < factor := by dsimp [factor]; positivity
  let cutoff := factor ^ (1/exponent)
  have cutoff0 : 0 < cutoff := Real.rpow_pos_of_pos factor0 _
  let ε := min cutoff (min 1 radius)
  have ε0 : 0 < ε := lt_min cutoff0 (lt_min (by norm_num) radius0)
  have ε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have near : ε ≤ radius := (min_le_right _ _).trans (min_le_right _ _)
  have exactPower : cutoff ^ exponent = factor := by
    rw [show cutoff = factor ^ (1/exponent) from rfl, ← Real.rpow_mul factor0.le,
      one_div_mul_cancel exponent0.ne', Real.rpow_one]
  have power : ε ^ exponent ≤ factor :=
    (Real.rpow_le_rpow ε0.le (min_le_left _ _) exponent0.le).trans_eq exactPower
  have small : K * factor < 9/25 := by
    dsimp [factor]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  obtain ⟨ρ, pos, tr, reading, _, dist⟩ := six_readings_sharpness_witness ε ε0.le ε1
  refine ⟨ε^2, pow_pos ε0 _, ?_, ρ,pos,tr,reading,?_⟩
  · exact (by nlinarith [mul_nonneg ε0.le (sub_nonneg.mpr ε1)] : ε^2 ≤ ε).trans near
  intro P positive traceOne idem
  apply lt_of_lt_of_le _ (dist P positive traceOne idem)
  have factorRewrite : (ε^2) ^ β = ε * ε ^ exponent := by
    rw [← Real.rpow_natCast_mul ε0.le]
    norm_num
    rw [show 2*β = 1+exponent by dsimp [exponent]; ring,
      Real.rpow_add ε0, Real.rpow_one]
  rw [factorRewrite, mul_left_comm]
  have strict : K * ε ^ exponent < 9/25 := (mul_le_mul_of_nonneg_left power hK).trans_lt small
  refine (mul_lt_mul_of_pos_left strict ε0).trans_le ?_
  apply (le_div_iff₀ (by positivity : 0 < 16+9*ε)).2
  nlinarith [mul_nonneg ε0.le (sub_nonneg.mpr ε1)]

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
