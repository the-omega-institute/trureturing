/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact realization of the tetrahedral table has child cost two over Gaussian rationals and three over real rationals. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RationalDistance
import D5.S3.Quantum.Gauge.FiniteSpectralTripleSM
import Mathlib.Algebra.Quaternion
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

section

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private def hamiltonUnitNumerator : ℍ[ℤ] := ⟨1,1,1,0⟩

private def halfPureDirections : Fin 3 → ℍ[ℤ] :=
  ![⟨0,1,1,0⟩, ⟨0,-1,0,1⟩, ⟨0,0,-1,-1⟩]

private def quaternionSide (d : Fin 3) : Bool → Fin 2 → ℍ[ℤ] :=
  let h := hamiltonUnitNumerator
  let v := halfPureDirections d * h
  fun complement => if complement then ![-(h * star v)*h, (9 - v * star v)*h] else ![3*h, 3*v]

/-- Integer quaternion columns obtained by multiplying the source's unit columns by nine. -/
private def integerQuaternionColumn (a : CellLabel) : Fin 2 → ℍ[ℤ] :=
  Fin.cases (if a.2 then ![0,9] else ![9,0]) (fun d => quaternionSide d a.2) a.1

private def integerQuaternionGram (a b : CellLabel) : ℍ[ℤ] :=
  ∑ k, star (integerQuaternionColumn a k) * integerQuaternionColumn b k

/-- The relation classes for the integer quaternion columns have weights 3, 0, 1, 2. -/
private def tetraQuaternionWeight (a b : CellLabel) : ℤ :=
  if a.1 = b.1 then (if a.2 = b.2 then 3 else 0) else (if a.2 = b.2 then 1 else 2)

set_option maxHeartbeats 1000000 in
private theorem integer_quaternion_gram_squared_norm (a b : CellLabel) :
    Quaternion.normSq (integerQuaternionGram a b) = 2187 * tetraQuaternionWeight a b := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;> decide

set_option maxHeartbeats 200000 in
private theorem integer_quaternion_gram_self (a : CellLabel) : integerQuaternionGram a a = 81 := by
  rcases a with ⟨i,s⟩
  fin_cases i <;> cases s <;> apply Quaternion.ext <;> decide

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped Quaternion ComplexOrder ComplexConjugate
open D5.S3.Quantum.Gauge.FiniteSpectralTripleSM (quatHom quatMatrix)
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private def quaternionCast (q : ℍ[ℤ]) : ℍ[ℝ] := ⟨q.re,q.imI,q.imJ,q.imK⟩

private theorem quaternionCast_add (a b : ℍ[ℤ]) :
    quaternionCast (a+b) = quaternionCast a + quaternionCast b := by
  apply Quaternion.ext <;> simp [quaternionCast]

private theorem quaternionCast_star_mul (a b : ℍ[ℤ]) :
    quaternionCast (star a * b) = star (quaternionCast a) * quaternionCast b := by
  apply Quaternion.ext <;> simp [quaternionCast] <;> ring

private def gaussianQuaternionBlock (q : ℍ[ℤ]) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![⟨q.re,q.imI⟩, ⟨q.imJ,q.imK⟩; ⟨-q.imJ,q.imK⟩, ⟨q.re,-q.imI⟩]

private theorem quaternionBlock_cast (q : ℍ[ℤ]) :
    (gaussianQuaternionBlock q).map GaussianInt.toComplex = quatMatrix (quaternionCast q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [gaussianQuaternionBlock,quatMatrix,quaternionCast,GaussianInt.toComplex_def]

private def numeratorFactors : Matrix (Fin 2 × Fin 2) (CellLabel × Fin 2) GaussianInt :=
  fun k a => gaussianQuaternionBlock (integerQuaternionColumn a.1 k.1) k.2 a.2

private noncomputable def factors : Matrix (Fin 2 × Fin 2) (CellLabel × Fin 2) ℂ :=
  numeratorFactors.map GaussianInt.toComplex

private noncomputable def gram : Matrix (CellLabel × Fin 2) (CellLabel × Fin 2) ℂ :=
  factorsᴴ * factors

private theorem gram_blocks (a b : CellLabel) :
    block gram a b = quatMatrix (quaternionCast (integerQuaternionGram a b)) := by
  have factor_entry (k r : Fin 2) (c : CellLabel) (j : Fin 2) :
      factors (k,r) (c,j) = quatMatrix (quaternionCast (integerQuaternionColumn c k)) r j :=
    congrFun₂ (quaternionBlock_cast (integerQuaternionColumn c k)) r j
  ext i j
  simp only [block, Matrix.submatrix_apply, gram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, factor_entry]
  change (∑ k, (quatMatrix (quaternionCast (integerQuaternionColumn a k)))ᴴ *
    quatMatrix (quaternionCast (integerQuaternionColumn b k))) i j = _
  change (∑ k, (quatHom (quaternionCast (integerQuaternionColumn a k)))ᴴ *
    quatHom (quaternionCast (integerQuaternionColumn b k))) i j =
    quatHom (quaternionCast (integerQuaternionGram a b)) i j
  simp only [← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul, ← quaternionCast_star_mul,
    Fin.sum_univ_two, ← map_add, ← quaternionCast_add, integerQuaternionGram]

private theorem represent_square (q : ℍ[ℤ]) :
    frobeniusSquare (quatMatrix (quaternionCast q)) = (2 : ℝ) * ((Quaternion.normSq q : ℤ) : ℝ) := by
  simp [frobeniusSquare, Fin.sum_univ_two, quatMatrix, quaternionCast,
    Complex.normSq_apply, Quaternion.normSq_def']
  ring

private theorem target_weights (a b : CellLabel) :
    ((tetraQuaternionWeight a b : ℤ) : ℝ) = 96 * parameterTable 0 a b := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  by_cases paired : i=j <;> cases s <;> cases t <;>
    norm_num [tetraQuaternionWeight,parameterTable,paired]

private noncomputable def tetraDensity : Matrix (CellLabel × Fin 2) (CellLabel × Fin 2) ℂ :=
  (1 / (1296 : ℝ) : ℝ) • gram

private theorem density_blocks (a b : CellLabel) :
    block tetraDensity a b = (1 / (1296 : ℝ) : ℝ) •
      quatMatrix (quaternionCast (integerQuaternionGram a b)) := by
  ext i j
  exact congrArg ((1 / (1296 : ℝ) : ℝ) • ·) (congrFun₂ (gram_blocks a b) i j)

private theorem density_psd : tetraDensity.PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self factors).smul (by norm_num)

private theorem density_mass : tetraDensity.trace = 1 := by
  have diag (a : CellLabel) (i : Fin 2) : tetraDensity (a,i) (a,i) = 1/16 := by
    have h := congrFun₂ (density_blocks a a) i i
    rw [integer_quaternion_gram_self] at h
    change tetraDensity (a,i) (a,i) = _ at h
    rw [h]
    fin_cases i <;> apply Complex.ext <;>
      norm_num [quaternionCast,quatMatrix,Complex.real_smul,Complex.mul_re,Complex.mul_im,
        QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat]
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  simp_rw [diag]
  norm_num [CellLabel]

private theorem density_normalized_read : densityReading tetraDensity = parameterTable 0 := by
  let scale : ℝ := (1/(1296:ℝ))^2 * (2*2187*96)
  let d := (trace (tetraDensity*tetraDensity)).re
  have energies (a b : CellLabel) :
      frobeniusSquare (block tetraDensity a b) = scale * parameterTable 0 a b := by
    rw [density_blocks]
    have square (Z : Matrix (Fin 2) (Fin 2) ℂ) :
        frobeniusSquare ((1/(1296:ℝ) : ℝ) • Z) =
          (1/(1296:ℝ))^2 * frobeniusSquare Z := by
      simp only [frobeniusSquare, Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul,
        Complex.normSq_ofReal, ← pow_two, ← Finset.mul_sum]
    rw [square, represent_square, integer_quaternion_gram_squared_norm]
    push_cast
    rw [target_weights]
    unfold scale
    ring
  have read (a b : CellLabel) : densityReading tetraDensity a b =
      (scale/d) * parameterTable 0 a b := by
    rw [densityReading,energies]
    change (scale * parameterTable 0 a b) / d = _
    ring
  have total := density_reading_total
    (H := Fin 2) (p := densityReading tetraDensity) ⟨tetraDensity,density_psd,density_mass,fun _ _ => rfl⟩
  have targetMass : ∑ a : CellLabel, ∑ b : CellLabel, parameterTable 0 a b = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [parameterTable]
  simp_rw [read,← Finset.mul_sum] at total
  rw [targetMass,mul_one] at total
  funext a b
  rw [read,total,one_mul]

/-- The quaternion construction realizes the exact tetrahedral cell table with two Gaussian-rational levels. -/
theorem gaussian_rational_two_level_tetrahedral :
    ∃ (Y : Matrix (CellLabel × Fin 2) (CellLabel × Fin 2) ℂ)
      (G : Matrix (CellLabel × Fin 2) (CellLabel × Fin 2) GaussianInt),
      Y.PosSemidef ∧ Y.trace = 1 ∧
      Y = (1 / (1296 : ℝ) : ℝ) • G.map GaussianInt.toComplex ∧
      densityReading Y = parameterTable 0 := by
  refine ⟨tetraDensity,numeratorFactorsᴴ*numeratorFactors,density_psd,density_mass,?_,density_normalized_read⟩
  simp only [tetraDensity,gram,Matrix.map_mul,Matrix.conjTranspose_map _ GaussianInt.toComplex_star,
    factors]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

/-- The six coordinates represent the unordered pairs 01, 02, 03, 12, 13, 23.
The positive rows select pairs through their vertex; the negative rows select the others. -/
private def edge (a : CellLabel) : Fin 3 → Fin 6 :=
  if a.2 then ![![3,4,5],![1,2,5],![0,2,4],![0,1,3]] a.1
  else ![![0,1,2],![0,3,4],![1,3,5],![2,4,5]] a.1

private def incidence (K : Type*) [Zero K] [One K] :
    Matrix (CellLabel × Fin 3) (Fin 6) K :=
  fun a e => if edge a.1 a.2 = e then 1 else 0

private def density : Matrix (CellLabel × Fin 3) (CellLabel × Fin 3) ℚ :=
  (1/24 : ℚ) • (incidence ℚ * (incidence ℚ)ᵀ)

private noncomputable def realification :
    Matrix (CellLabel × Fin 3) (CellLabel × Fin 3) ℚ →+*
      Matrix (CellLabel × Fin 3) (CellLabel × Fin 3) ℂ :=
  (Rat.castHom ℂ).mapMatrix

private theorem density_entry (a b : CellLabel × Fin 3) :
    density a b = if edge a.1 a.2 = edge b.1 b.2 then 1/24 else 0 := by
  have entry :
      ∑ e, (if edge a.1 a.2 = e then (1:ℚ) else 0) *
        (if edge b.1 b.2 = e then (1:ℚ) else 0) =
        if edge a.1 a.2 = edge b.1 b.2 then 1 else 0 := by
    simp_rw [ite_mul, one_mul, zero_mul, eq_comm (a := edge a.1 a.2)]
    simp [eq_comm]
  change (1/24 : ℚ) * (∑ e, (if edge a.1 a.2 = e then (1:ℚ) else 0) *
      (if edge b.1 b.2 = e then (1:ℚ) else 0)) = _
  rw [entry]
  split <;> norm_num

private theorem positive : (realification density).PosSemidef := by
  let B := incidence ℂ
  have pos : (B*Bᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (Matrix.posSemidef_conjTranspose_mul_self Bᴴ)
  have mapQ : (incidence ℚ).map (Rat.castHom ℂ) = B := by
    ext a b
    by_cases h : edge a.1 a.2 = b <;> simp [incidence, B, h]
  have mapT : ((incidence ℚ)ᵀ).map (Rat.castHom ℂ) = Bᴴ := by
    ext a b
    by_cases h : edge b.1 b.2 = a <;>
      simp [incidence, B, h, Matrix.conjTranspose_apply]
  have mapped : realification density = (1/24 : ℝ) • (B*Bᴴ) := by
    have cast (M : Matrix (CellLabel × Fin 3) (CellLabel × Fin 3) ℚ) :
        realification ((1/24 : ℚ) • M) = (1/24 : ℝ) • realification M := by
      ext a b
      change (((1/24 : ℚ) * M a b : ℚ) : ℂ) = (1/24 : ℝ) • ((M a b : ℚ) : ℂ)
      simp [Complex.real_smul]
    rw [density,cast]
    change (1/24 : ℝ) • ((incidence ℚ * (incidence ℚ)ᵀ).map (Rat.castHom ℂ)) = _
    rw [Matrix.map_mul,mapQ,mapT]
  rw [mapped]
  exact pos.smul (by norm_num)

private theorem normalized : trace (realification density) = 1 := by
  change (∑ a : CellLabel × Fin 3, (density a a : ℂ)) = 1
  simp_rw [density_entry, ite_true]
  norm_num [CellLabel]

private theorem edge_overlap (a b : CellLabel) :
    (∑ x : Fin 3, ∑ y : Fin 3, if edge a x = edge b y then (1:ℝ) else 0) =
    96 * parameterTable 0 a b := by
  obtain ⟨a,sa⟩ := a
  obtain ⟨b,sb⟩ := b
  simp only [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> cases sa <;> cases sb <;>
    norm_num [edge, parameterTable]

private theorem block_energy (a b : CellLabel) :
    frobeniusSquare (block (realification density) a b) = parameterTable 0 a b / 6 := by
  change (∑ x : Fin 3, ∑ y : Fin 3,
    Complex.normSq ((density (a,x) (b,y) : ℚ) : ℂ)) = _
  simp_rw [density_entry]
  have scale (x y : Fin 3) :
      Complex.normSq (((if edge a x = edge b y then 1/24 else 0) : ℚ) : ℂ) =
        (1/576 : ℝ) * (if edge a x = edge b y then 1 else 0) := by
    by_cases same : edge a x = edge b y <;> norm_num [same,Complex.normSq_apply]
  simp_rw [scale, ← Finset.mul_sum]
  rw [edge_overlap]
  ring

private theorem purity : (trace (realification density * realification density)).re = 1/6 := by
  have total : ∑ a : CellLabel, ∑ b : CellLabel, parameterTable 0 a b = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [parameterTable]
  have frobenius := frobenius_trace (realification density)
  rw [positive.isHermitian.eq] at frobenius
  rw [frobenius, ← squared_blocks_total]
  simp_rw [block_energy, ← Finset.sum_div]
  rw [total]

/-- The four-vertex incidence construction attains the tetrahedral table
by a trace-one density with real-rational entries and three child levels. -/
theorem rational_three_level_tetrahedral :
    ∃ Y : Matrix (CellLabel × Fin 3) (CellLabel × Fin 3) ℚ,
      (realification Y).PosSemidef ∧ trace (realification Y) = 1 ∧
      densityReading (realification Y) = parameterTable 0 := by
  refine ⟨density,positive,normalized,?_⟩
  funext a b
  rw [densityReading,block_energy,purity]
  ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end
