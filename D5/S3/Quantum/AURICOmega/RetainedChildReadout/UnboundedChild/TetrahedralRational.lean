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
import Mathlib.Analysis.Matrix.Order
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.RankTwoAxisObstruction
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower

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
private theorem gaussian_rational_two_level_tetrahedral :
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
private theorem rational_three_level_tetrahedral :
    ∃ Y : Matrix (CellLabel × Fin 3) (CellLabel × Fin 3) ℚ,
      (realification Y).PosSemidef ∧ trace (realification Y) = 1 ∧
      densityReading (realification Y) = parameterTable 0 := by
  refine ⟨density,positive,normalized,?_⟩
  funext a b
  rw [densityReading,block_energy,purity]
  ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open Module.End
open scoped ComplexOrder InnerProductSpace
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private theorem square_trace_nonzero (Y : TetraJoint (Fin 2) ℚ)
    (symm : Yᵀ = Y) (normal : trace Y = 1) : trace (Y*Y) ≠ 0 := by
  intro hz
  have squares : trace (Y*Y) = ∑ a, ∑ b, Y a b^2 := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    congr with a
    apply Finset.sum_congr rfl
    intro b _
    have transpose : Y b a = Y a b := congrFun₂ symm a b
    rw [transpose,pow_two]
  rw [squares] at hz
  have zero : Y = 0 := by
    ext a b
    change Y a b = 0
    have outer : (∑ j, Y a j^2) ≤ ∑ i, ∑ j, Y i j^2 :=
      Finset.single_le_sum (f := fun i => ∑ j, Y i j^2)
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (Y i j))) (Finset.mem_univ a)
    have inner : Y a b^2 ≤ ∑ j, Y a j^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (Y a j)) (Finset.mem_univ b)
    have zeroSq := (inner.trans outer).trans_eq hz
    have eq : Y a b^2 = 0 := le_antisymm zeroSq (sq_nonneg _)
    rw [pow_two,mul_eq_zero] at eq
    exact eq.elim id id
  simp [zero] at normal

/-- No trace-one two-level density with rational real entries reads the tetrahedral endpoint. -/
theorem real_two_level_obstruction (Y : TetraJoint (Fin 2) ℚ) (symm : Yᵀ = Y)
    (positive : (RationalTetraRead Y).PosSemidef) (normal : trace Y = 1) :
    densityReading (RationalTetraRead Y) ≠ parameterTable 0 := by
  intro read
  obtain ⟨P,hP,idem,py,yp,sameRank,capacity,prop,_,axioms,relations,moments⟩ :=
    rational_tetrahedral_axes_with_rank Y symm positive read
  have pp : P*P = P := by simpa only [pow_two] using idem
  let E (a : CellLabel) : TetraJoint (Fin 2) ℚ := (4:ℚ) • (P*rationalParentSelector a*P)
  let X (i : Fin 4) := tetraAxis P (fun i => E (i,false)) i
  have px (i) : P*X i = X i := (axioms i).1
  let axis (i : Fin 4) : AxisOp (realSupport P) := realOnSupport P (X i) (px i)
  let A := axis 1
  let B := axis 2
  let C := axis 3
  let T := realOnSupport P Y py
  have pyy : P*(Y*Y) = Y*Y := by rw [← mul_assoc,py]
  have traceT := support_trace P (Y*Y) pyy
  rw [realOnSupport_mul] at traceT
  change LinearMap.trace ℝ (realSupport P) (T*T) = _ at traceT
  have nzT : LinearMap.trace ℝ (realSupport P) (T^2) ≠ 0 := by
    rw [pow_two,traceT]
    exact_mod_cast square_trace_nonzero Y symm normal
  have hmoment (i : Fin 4) (hi : i ≠ 0) :
      LinearMap.trace ℝ (realSupport P) (T^2*axis i) = 0 ∧
      LinearMap.trace ℝ (realSupport P) (T^2*(axis i)^2) =
        LinearMap.trace ℝ (realSupport P) (T^2)/3 := by
    obtain ⟨mean,square⟩ := moments i hi
    have m := support_trace P ((Y*Y)*X i) (by rw [← mul_assoc,pyy])
    have n := support_trace P ((Y*Y)*(X i*X i)) (by rw [← mul_assoc,pyy])
    have pxx : P*(X i*X i) = X i*X i := by rw [← mul_assoc,px]
    rw [realOnSupport_mul P (Y*Y) (X i) pyy (px i), realOnSupport_mul P Y Y py py] at m
    rw [realOnSupport_mul P (Y*Y) (X i*X i) pyy pxx, realOnSupport_mul P Y Y py py,
      realOnSupport_mul P (X i) (X i) (px i) (px i)] at n
    change trace (Y*Y*X i) = 0 at mean
    rw [pow_two] at square
    change trace (Y*Y*(X i*X i)) = trace (Y*Y)/3 at square
    rw [mean] at m
    rw [square] at n
    push_cast at m n
    exact ⟨by simpa only [T,axis,pow_two] using m,
      by simpa only [T,axis,pow_two,traceT] using n⟩
  have hsym (i) : (axis i).IsSymmetric :=
    realOnSupport_symmetric P (X i) (px i) (axioms i).2.2.1
  have hT := realOnSupport_symmetric P Y py symm
  have tc (i) : Commute T (axis i) :=
    realOnSupport_commutes P Y (X i) py (px i) (axioms i).2.2.2.symm
  have dim : Module.finrank ℝ (realSupport P) ≤ 4 := by
    rw [real_support_finrank P pp]
    simpa only [Fintype.card_fin] using capacity
  obtain ⟨_Q,qy,_yq⟩ := support_inverse Y P idem py yp sameRank
  have tInj := real_support_injective P Y _Q pp py qy
  obtain ⟨uv,uw,vw,_squares⟩ := relations
  have ab : A*B+B*A=0 := realOnSupport_anticommutes P (X 1) (X 2) (px 1) (px 2) uv
  have ac : A*C+C*A=0 := realOnSupport_anticommutes P (X 1) (X 3) (px 1) (px 3) uw
  have bc : B*C+C*B=0 := realOnSupport_anticommutes P (X 2) (X 3) (px 2) (px 3) vw
  have noFull (s : Fin 4 → ℝ) (ha : s 0 ≠ 0) (hb : s 1 ≠ 0) (hc : s 2 ≠ 0) :
      jointAxisSpace A B C T s = ⊥ := by
    let S := jointAxisSpace A B C T s
    have stable : ∀ x ∈ S, A x ∈ S :=
      axis_preserves_joint_space A B C T ab ac (tc 1) s
    have data : ∀ x ∈ S,
        A (A x) = s 0 • x ∧ B (B x) = s 1 • x ∧
        C (C x) = s 2 • x ∧ T x = s 3 • x := by
      intro x hx
      change x ∈ (⨅ k, eigenspace (axisFamily A B C T k) (s k)) at hx
      rw [Submodule.mem_iInf] at hx
      exact ⟨mem_eigenspace_iff.mp (hx 0), mem_eigenspace_iff.mp (hx 1),
        mem_eigenspace_iff.mp (hx 2), mem_eigenspace_iff.mp (hx 3)⟩
    exact no_full_joint_axis Y P positive read normal hP pp py yp
      (by simpa only [Fintype.card_fin] using capacity) E (fun _ => rfl) prop
      (X 1) rfl (px 1) (axioms 1).2.1 B C (hsym 1) (hsym 2) (hsym 3)
      ab ac bc (tc 2) (tc 3) (hmoment 1 (by decide)).2
      S (s 0) (s 1) (s 2) (s 3) stable data ha hb hc
  have zero : A*B*C = 0 :=
    triple_vanishes_without_full_axis A B C T (hsym 1) (hsym 2) (hsym 3) hT
      ab ac bc (tc 1) (tc 2) (tc 3) noFull
  have sqNe (i : Fin 4) (hi : i ≠ 0) :
      LinearMap.trace ℝ (realSupport P) (T^2*(axis i)^2) ≠ 0 := by
    rw [(hmoment i hi).2]
    exact div_ne_zero nzT (by norm_num)
  have rankLower (i : Fin 4) (hi : i ≠ 0) : 2 ≤ Module.finrank ℝ (axis i).range := by
    apply weighted_zero_rank_lower (axis i) T (hsym i) hT (tc i) tInj (hmoment i hi).1
    intro dead
    apply sqNe i hi
    simp [dead]
  have choiceRank := rank_two_axis_of_triple_zero A B C
    (rankLower 1 (by decide)) (rankLower 2 (by decide)) (rankLower 3 (by decide)) dim zero
  have eliminated (i : Fin 4) (hi : i ≠ 0) (rank : Module.finrank ℝ (axis i).range = 2) : False :=
    physical_rank_two_axis_is_impossible Y P symm read hP pp py yp i hi E (fun _ => rfl) prop
      (X i) rfl (px i) (axioms i).2.1 (axioms i).2.2.1 (axioms i).2.2.2
      rank (hmoment i hi).1 (sqNe i hi)
  rcases choiceRank with a | b | c
  · exact eliminated 1 (by decide) a
  · exact eliminated 2 (by decide) b
  · exact eliminated 3 (by decide) c

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder Kronecker
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

private noncomputable def qCast {n : Type*} (A : Matrix n n ℚ) : Matrix n n ℂ := A.map (Rat.castHom ℂ)
private def firstCoordinate (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.diagonal ![1,0]

private theorem projection_power (K : Type*) [CommSemiring K] :
    firstCoordinate K * firstCoordinate K = firstCoordinate K := by
  unfold firstCoordinate
  rw [diagonal_mul_diagonal]
  congr
  funext i
  fin_cases i <;> simp

private theorem projection_trace (K : Type*) [AddCommMonoid K] [One K] :
    trace (firstCoordinate K) = 1 := by
  simp [firstCoordinate, Fin.sum_univ_two]

private theorem rational_real_one_level_obstruction (Y : TetraJoint (Fin 1) ℚ)
    (pos : (qCast Y).PosSemidef) (normal : Y.trace = 1) :
    densityReading (qCast Y) ≠ parameterTable 0 := by
  let parent : Matrix CellLabel CellLabel ℚ := Y.submatrix (fun a => (a,0)) (fun a => (a,0))
  let N := parent ⊗ₖ firstCoordinate ℚ
  let M := qCast parent
  let J := firstCoordinate ℂ
  have prod : RationalTetraRead N = M ⊗ₖ J := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change ((parent a b * firstCoordinate ℚ i j : ℚ) : ℂ) =
      ((parent a b : ℚ) : ℂ) * firstCoordinate ℂ i j
    rw [Rat.cast_mul]
    congr 1
    fin_cases i <;> fin_cases j <;> simp [firstCoordinate,Matrix.diagonal_apply]
  have pM : M.PosSemidef := pos.submatrix (fun a => (a,0))
  have pJ : J.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  have pN : (RationalTetraRead N).PosSemidef := by
    rw [prod]
    exact pM.kronecker pJ
  have nN : N.trace = 1 := by
    change trace (parent ⊗ₖ firstCoordinate ℚ) = 1
    rw [trace_kronecker,projection_trace,mul_one]
    simpa only [parent,Matrix.trace,Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type,
      Fin.sum_univ_one] using normal
  have nSym : Nᵀ = N := by
    ext i j
    have h := congrArg Complex.re (congrFun₂ pN.isHermitian.eq i j)
    change (star ((N j i : ℚ) : ℂ)).re = ((N i j : ℚ) : ℂ).re at h
    simp only [Complex.star_def, Complex.conj_re, Complex.ratCast_re] at h
    exact_mod_cast h
  have traceQ :
      trace (M*M) = trace (qCast Y * qCast Y) := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_one,M,parent,Matrix.submatrix_apply,qCast,Matrix.map_apply]
  have traceM :
      trace ((M ⊗ₖ J) * (M ⊗ₖ J)) = trace (qCast Y * qCast Y) := by
    rw [← mul_kronecker_mul,projection_power,trace_kronecker,projection_trace,mul_one,traceQ]
  have energy (a b : CellLabel) :
      frobeniusSquare (block (M ⊗ₖ J) a b) = frobeniusSquare (block (qCast Y) a b) := by
    simp only [frobeniusSquare,block, Matrix.submatrix_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    change (Complex.normSq (M a b * J 0 0) + Complex.normSq (M a b * J 0 1)) +
      (Complex.normSq (M a b * J 1 0) + Complex.normSq (M a b * J 1 1)) = Complex.normSq (M a b)
    simp [J,firstCoordinate]
  have read : densityReading (RationalTetraRead N) = densityReading (qCast Y) := by
    rw [prod]
    funext a b
    rw [densityReading,densityReading,traceM,energy]
  intro equal
  exact real_two_level_obstruction N nSym pN nN (read.trans equal)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

/-- Exact tetrahedral readings of trace-one Gaussian-rational densities. -/
def gaussianRationalTetrahedral (h : ℕ) : Prop :=
  ∃ (Y : TetraJoint (Fin h) ℂ) (G : TetraJoint (Fin h) GaussianInt) (d : ℕ),
    0 < d ∧ Y.PosSemidef ∧ Y.trace = 1 ∧
    Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex ∧
    densityReading Y = parameterTable 0

/-- Exact tetrahedral readings of trace-one real-rational densities. -/
def realRationalTetrahedral (h : ℕ) : Prop :=
  ∃ Y : TetraJoint (Fin h) ℚ,
    let Z := Y.map (Rat.castHom ℂ)
    Z.PosSemidef ∧ Y.trace = 1 ∧ densityReading Z = parameterTable 0

/-- The least Gaussian-rational child dimension is exactly two. -/
theorem gaussian_rational_tetrahedral_exact_cost :
    IsLeast {h : ℕ | gaussianRationalTetrahedral h} 2 := by
  constructor
  · obtain ⟨Y,G,pos,tr,quantized,read⟩ := gaussian_rational_two_level_tetrahedral
    exact ⟨Y,G,1296,by decide,pos,tr,quantized,read⟩
  · intro h witness
    change gaussianRationalTetrahedral h at witness
    by_contra! small
    have options : h = 0 ∨ h = 1 := by omega
    rcases options with rfl | rfl
    · obtain ⟨Y,_,_,_,_,trace,_,_⟩ := witness
      simp [Matrix.trace] at trace
    · obtain ⟨Y,G,d,dpos,pos,tr,grid,read⟩ := witness
      have bound := gaussian_density_error_lower Y pos tr G d d dpos le_rfl grid
      rw [read] at bound
      simp only [totalVariation,sub_self,abs_zero,Finset.sum_const_zero,mul_zero] at bound
      have hd : 0 < (d : ℝ) := by exact_mod_cast dpos
      exact (not_le_of_gt (by positivity : 0 < 2/(5*(d:ℝ)^2))) bound

/-- The least real-rational child dimension is exactly three. -/
theorem real_rational_tetrahedral_exact_cost :
    IsLeast {h : ℕ | realRationalTetrahedral h} 3 := by
  constructor
  · obtain ⟨Y,pos,tr,read⟩ := rational_three_level_tetrahedral
    refine ⟨Y,pos,?_⟩
    have realMass : ((trace Y : ℚ) : ℂ) = 1 := by
      change (∑ a, (Y a a : ℂ)) = 1 at tr
      unfold Matrix.trace Matrix.diag
      push_cast
      exact tr
    exact ⟨by exact_mod_cast realMass, read⟩
  · intro h witness
    change realRationalTetrahedral h at witness
    by_contra! small
    have options : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases options with rfl | rfl | rfl
    · obtain ⟨Y,_,trace,_⟩ := witness
      simp [Matrix.trace] at trace
    · obtain ⟨Y,pos,tr,read⟩ := witness
      exact rational_real_one_level_obstruction Y pos tr read
    · obtain ⟨Y,pos,tr,read⟩ := witness
      have symm : Yᵀ = Y := by
        ext i j
        have value := congrArg Complex.re (congrFun₂ pos.isHermitian.eq i j)
        change (star ((Y j i : ℚ) : ℂ)).re = ((Y i j : ℚ) : ℂ).re at value
        simp only [Complex.star_def,Complex.conj_re,Complex.ratCast_re] at value
        exact_mod_cast value
      exact real_two_level_obstruction Y symm pos tr read

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end
