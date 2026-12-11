/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six address readings constrain the leading eigenvalue of a trace-one positive matrix. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointFrames
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
import D5.S3.Quantum.Matrix.CartesianVariance
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability

namespace SideSwap
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open _root_.Matrix
open scoped ComplexOrder

private def swapAddress : Equiv.Perm Address :=
  (Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl Corner)

private def swapSlot : Equiv.Perm Slot :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

private theorem slot_swap (a b : Address) :
    slot (swapAddress a,swapAddress b) = swapSlot (slot (a,b)) := by
  rcases a with ⟨s,i⟩
  rcases b with ⟨t,j⟩
  fin_cases s <;> fin_cases t <;> by_cases h : i=j <;>
    norm_num [slot,swapAddress,swapSlot,Equiv.swap_apply_def,h]

private theorem mass_swap (ρ : StateMatrix) (k : Slot) :
    addressMass (ρ.submatrix swapAddress swapAddress) k = addressMass ρ (swapSlot k) := by
  let next := swapAddress.prodCongr swapAddress
  have weight : rawWeight (ρ.submatrix swapAddress swapAddress) = rawWeight ρ ∘ next := rfl
  have eq k : swapSlot (swapSlot k) = k := by
    fin_cases k <;> decide
  have num : combine (rawWeight ρ ∘ next) k = combine (rawWeight ρ) (swapSlot k) := by
    unfold combine
    have applied := Equiv.sum_comp next (fun c => if slot c=swapSlot k then rawWeight ρ c else 0)
    rw [← applied]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ _
    rw [show slot (next (a,b)) = swapSlot (slot (a,b)) by exact slot_swap _ _]
    simp only [Equiv.apply_eq_iff_eq]
    rw [← eq k]
    simp
  unfold addressMass denominator
  rw [weight,num]
  congr 1
  exact Equiv.sum_comp next (rawWeight ρ)

private theorem swapped_data (ρ : StateMatrix) :
    let σ := ρ.submatrix swapAddress swapAddress
    coarseMass σ 0 = coarseMass ρ 1 ∧
    coarseMass σ 1 = coarseMass ρ 0 ∧
    coarseMass σ 2 = coarseMass ρ 2 ∧
    addressMass σ 0 = addressMass ρ 2 ∧
    addressMass σ 2 = addressMass ρ 0 ∧
    addressMass σ 4 = addressMass ρ 4 := by
  let σ := ρ.submatrix swapAddress swapAddress
  obtain ⟨s0,s1,s2⟩ := coarse_masses_sum_slots σ
  obtain ⟨r0,r1,r2⟩ := coarse_masses_sum_slots ρ
  have h0 := mass_swap ρ 0
  have h1 := mass_swap ρ 1
  have h2 := mass_swap ρ 2
  have h3 := mass_swap ρ 3
  have h4 := mass_swap ρ 4
  have h5 := mass_swap ρ 5
  change addressMass σ 0 = addressMass ρ 2 at h0
  change addressMass σ 1 = addressMass ρ 3 at h1
  change addressMass σ 2 = addressMass ρ 0 at h2
  change addressMass σ 3 = addressMass ρ 1 at h3
  change addressMass σ 4 = addressMass ρ 4 at h4
  change addressMass σ 5 = addressMass ρ 5 at h5
  exact ⟨by rw [s0,r1,h0,h1],by rw [s1,r0,h2,h3],by rw [s2,r2,h4,h5],h0,h2,h4⟩

private theorem swapped_largest (ρ : StateMatrix) (pos : ρ.PosSemidef) :
    (pos.submatrix swapAddress).isHermitian.eigenvalues₀ 0 =
      pos.isHermitian.eigenvalues₀ 0 := by
  have ch : (ρ.submatrix swapAddress swapAddress).charpoly = ρ.charpoly :=
    charpoly_reindex swapAddress.symm ρ
  have hA := (pos.submatrix swapAddress).isHermitian
  have hB := pos.isHermitian
  have eq : hA.eigenvalues₀ = hB.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
      ← hB.sort_roots_charpoly_eq_eigenvalues₀, ch]
  exact congrFun eq 0

end SideSwap

open Matrix Finset Unitary
open scoped ComplexOrder

noncomputable section


open Matrix
open scoped ComplexOrder

namespace GramReadings

variable {K : Type*} [Fintype K]

private def rowOuter (u : K → ℂ) : Matrix K K ℂ := vecMulVec (star u) u

private theorem rowOuter_psd (u : K → ℂ) : (rowOuter u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_star_self u

private theorem rowOuter_rank (u : K → ℂ) : (rowOuter u).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le (star u) u

/-- The Hilbert–Schmidt pairing of two row outer products is the squared
modulus of the original Gram entry. -/
private theorem rowOuter_pair (u v : K → ℂ) :
    (trace (rowOuter u * rowOuter v)).re = Complex.normSq (u ⬝ᵥ star v) := by
  rw [rowOuter, rowOuter, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    dotProduct_comm (star u) v]
  rw [dotProduct_star v u, smul_eq_mul, Complex.mul_re, Complex.normSq_apply]
  simp

omit [Fintype K] in
/-- Summing the row outer products on a side gives its frame operator. -/
private theorem side_sum {I : Type*} [Fintype I] (F : Matrix I K ℂ) :
    (∑ i, rowOuter (F i)) = Fᴴ * F := by
  ext j k
  simp [rowOuter, Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

end GramReadings

namespace GramReadings

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open D5.S3.Quantum.AURICOmega.RetainedChildReadout (frobeniusSquare block)

noncomputable section

private abbrev Factor := Matrix Address (Fin 8) ℂ
private abbrev SideFrame := Matrix (Fin 8) (Fin 8) ℂ

private def rawSide (F : Factor) (s : Fin 2) : SideFrame :=
  ∑ i : Corner, rowOuter (F (s,i))

private theorem rawSide_pos (F : Factor) (s : Fin 2) : (rawSide F s).PosSemidef :=
  posSemidef_sum _ (fun i _ => rowOuter_psd _)

private theorem gram_entry (F : Factor) (i j : Address) :
    (F * Fᴴ) i j = F i ⬝ᵥ star (F j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]

/-- The side operator products recover exactly the three squared-entry
block totals of the Gram density used by the address measurement. -/
private theorem side_pair_block (F : Factor) (s t : Fin 2) :
    ((rawSide F s) * (rawSide F t)).trace.re = blockRaw (F * Fᴴ) s t := by
  unfold rawSide blockRaw frobeniusSquare block
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.submatrix_apply]
  rw [rowOuter_pair, gram_entry]

private theorem rawSide_frob (F : Factor) (s : Fin 2) :
    RHLinalg.frobSq (rawSide F s) = blockRaw (F * Fᴴ) s s := by
  change (((rawSide F s)ᴴ * rawSide F s).trace).re = _
  rw [(rawSide_pos F s).isHermitian.eq]
  exact side_pair_block F s s

private theorem rawSide_total (F : Factor) :
    rawSide F 0 + rawSide F 1 = Fᴴ * F := by
  rw [← side_sum F]
  simp only [rawSide, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem transpose_cross (F : Factor) (i j : Corner) :
    Complex.normSq ((F*Fᴴ) (1,i) (0,j)) =
      Complex.normSq ((F*Fᴴ) (0,j) (1,i)) := by
  have h : (F*Fᴴ).IsHermitian := isHermitian_mul_conjTranspose_self F
  rw [← h.apply (1,i) (0,j)]
  simp

/-- The three equal-corner numerators are the paired row outer products.
The cross-side slot records both orientations. -/
private theorem equal_corner_numerators (F : Factor) :
    (∑ i : Corner, RHLinalg.frobSq (rowOuter (F (0,i)))) =
      combine (rawWeight (F * Fᴴ)) 0 ∧
    (∑ i : Corner, RHLinalg.frobSq (rowOuter (F (1,i)))) =
      combine (rawWeight (F * Fᴴ)) 2 ∧
    2 * (∑ i : Corner, (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re) =
      combine (rawWeight (F * Fᴴ)) 4 := by
  have selfEntry (s : Fin 2) (i : Corner) :
      RHLinalg.frobSq (rowOuter (F (s,i))) = Complex.normSq ((F*Fᴴ) (s,i) (s,i)) := by
    change (((rowOuter (F (s,i)))ᴴ * rowOuter (F (s,i))).trace).re = _
    rw [(rowOuter_psd _).isHermitian.eq, rowOuter_pair, gram_entry]
  simp_rw [selfEntry, rowOuter_pair, ← gram_entry]
  unfold combine rawWeight slot
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  constructor
  · simp
  constructor
  · simp
  · norm_num [Prod.mk.injEq]
    simp_rw [transpose_cross]
    ring

end

end GramReadings

namespace GramReadings

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion

noncomputable section

private theorem raw_cross_symm (F : Factor) :
    blockRaw (F*Fᴴ) 1 0 = blockRaw (F*Fᴴ) 0 1 := by
  rw [← side_pair_block, ← side_pair_block, Matrix.trace_mul_comm (rawSide F 1) (rawSide F 0)]

private theorem raw_measurement_energy (ρ : StateMatrix) :
    denominator ρ = RHLinalg.frobSq ρ := by
  unfold denominator rawWeight
  rw [Fintype.sum_prod_type]
  simp only [RHLinalg.frobSq,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.re_to_complex, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.star_def]

private theorem complementary_gram_energy (F : Factor) :
    denominator (F*Fᴴ) = RHLinalg.frobSq (Fᴴ*F) := by
  rw [raw_measurement_energy]
  unfold RHLinalg.frobSq
  rw [(isHermitian_mul_conjTranspose_self F).eq, (isHermitian_conjTranspose_mul_self F).eq]
  have htrace : trace ((F * Fᴴ) * (F * Fᴴ)) = trace ((Fᴴ * F) * (Fᴴ * F)) := by
    calc
      _ = trace (F * (Fᴴ * (F * Fᴴ))) := by rw [Matrix.mul_assoc]
      _ = trace ((Fᴴ * (F * Fᴴ)) * F) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htrace]

private theorem normalized_side_mix_scale (u n : ℝ) (hu : 0 < u) (hn : 0 < n) :
    Real.sqrt (u/n) * (1/Real.sqrt u) = 1/Real.sqrt n := by
  rw [Real.sqrt_div hu.le]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hu), ne_of_gt (Real.sqrt_pos.mpr hn)]

/-- Normalizing each side separately and restoring the measured coarse
weights yields a single normalized complementary Gram operator. -/
private theorem sides_to_normalized_total (F : Factor)
    (hx : 0 < blockRaw (F*Fᴴ) 0 0) (hy : 0 < blockRaw (F*Fᴴ) 1 1)
    (hn : 0 < denominator (F*Fᴴ)) :
    let n := denominator (F*Fᴴ)
    let x := blockRaw (F*Fᴴ) 0 0
    let y := blockRaw (F*Fᴴ) 1 1
    Real.sqrt (x/n) • ((1/Real.sqrt x) • rawSide F 0) +
      Real.sqrt (y/n) • ((1/Real.sqrt y) • rawSide F 1) =
        (1/Real.sqrt n) • (Fᴴ*F) := by
  dsimp only
  rw [smul_smul, smul_smul, normalized_side_mix_scale _ _ hx hn,
    normalized_side_mix_scale _ _ hy hn, ← smul_add, rawSide_total]

end

end GramReadings

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

namespace AddressFactor
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Quantum.Matrix.CartesianVariance (frobSq_eq_sum)

abbrev Factor := Matrix Address (Fin 8) ℂ

private def addressEquiv : Address ≃ Fin 8 :=
  ((Equiv.refl (Fin 2)).prodCongr (finProdFinEquiv : Corner ≃ Fin 4)).trans
    (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8)

/-- Every positive address matrix has a Gram factor with exactly eight columns. -/
private theorem exists_factor (ρ : StateMatrix) (pos : ρ.PosSemidef) :
    ∃ F : Factor, F * Fᴴ = ρ := by
  let G := CFC.sqrt ρ
  have hG : G.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have squared : G * G = ρ := by
    simpa only [pow_two] using CFC.sq_sqrt ρ (Matrix.nonneg_iff_posSemidef.mpr pos)
  let F : Factor := G.submatrix id addressEquiv.symm
  refine ⟨F, ?_⟩
  have adj : Fᴴ = G.submatrix addressEquiv.symm id := by
    ext i j
    change star (G j (addressEquiv.symm i)) = G (addressEquiv.symm i) j
    exact hG.apply _ _
  rw [adj]
  change G.submatrix id addressEquiv.symm * G.submatrix addressEquiv.symm id = _
  rw [← Matrix.submatrix_mul G G id addressEquiv.symm id addressEquiv.symm.bijective,
    Matrix.submatrix_id_id, squared]

/-- Multiplying an eight-column frame by a real scalar rescales its squared
Frobenius norm by that scalar squared. -/
private theorem frob_real_scale (s : ℝ) (A : Matrix (Fin 8) (Fin 8) ℂ) :
    RHLinalg.frobSq (s • A) = s^2 * RHLinalg.frobSq A := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul, pow_two]

end AddressFactor

namespace GramReadings

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open AddressFactor (frob_real_scale)

noncomputable section

private def sideRoot (F : Factor) (s : Fin 2) : ℝ :=
  Real.sqrt (blockRaw (F*Fᴴ) s s)

private def frameRow (F : Factor) (s : Fin 2) (i : Corner) : SideFrame :=
  (1/sideRoot F s) • rowOuter (F (s,i))

private theorem frameRowSum (F : Factor) (s : Fin 2) :
    (∑ i : Corner, frameRow F s i) = (1/sideRoot F s) • rawSide F s := by
  simp only [frameRow, rawSide, Finset.smul_sum]

private theorem inv_root_sq (x : ℝ) (pos : 0 < x) :
    (1/Real.sqrt x)^2 = 1/x := by
  rw [div_pow, one_pow, Real.sq_sqrt pos.le]

private theorem frameRow_unit (F : Factor) (s : Fin 2)
    (positive : 0 < blockRaw (F*Fᴴ) s s) :
    RHLinalg.frobSq (∑ i : Corner, frameRow F s i) = 1 := by
  rw [frameRowSum, frob_real_scale, sideRoot, inv_root_sq _ positive, rawSide_frob]
  exact one_div_mul_cancel (ne_of_gt positive)

private theorem scaled_trace_pair (r s : ℝ) (A B : SideFrame) :
    (((r • A) * (s • B)).trace).re = (r*s) * (A*B).trace.re := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp [Complex.real_smul, Complex.mul_re, mul_assoc]

private theorem frameRow_norms (F : Factor) (s : Fin 2)
    (positive : 0 < blockRaw (F*Fᴴ) s s) :
    (∑ i : Corner, RHLinalg.frobSq (frameRow F s i)) =
      ((∑ i : Corner, RHLinalg.frobSq (rowOuter (F (s,i)))) /
        blockRaw (F*Fᴴ) s s) := by
  simp_rw [frameRow, frob_real_scale, sideRoot, inv_root_sq _ positive]
  rw [← Finset.mul_sum, one_div_mul_eq_div]

private theorem frameRow_cross (F : Factor) :
    (((∑ i : Corner, frameRow F 0 i) * (∑ i : Corner, frameRow F 1 i)).trace).re =
      blockRaw (F*Fᴴ) 0 1 / (sideRoot F 0 * sideRoot F 1) := by
  rw [frameRowSum, frameRowSum, scaled_trace_pair, side_pair_block]
  rw [div_mul_div_comm, one_mul, one_div_mul_eq_div]

private theorem frameRow_cross_diagonal (F : Factor) :
    ∑ i : Corner, ((frameRow F 0 i * frameRow F 1 i).trace).re =
      ((∑ i : Corner, (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re) /
        (sideRoot F 0 * sideRoot F 1)) := by
  simp_rw [frameRow, scaled_trace_pair]
  rw [← Finset.mul_sum, div_mul_div_comm, one_mul, one_div_mul_eq_div]

end

end GramReadings

namespace GramReadings

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open AddressFactor (frob_real_scale)
noncomputable section

private theorem normalize_share (u x n : ℝ) (hx : x ≠ 0) (hn : n ≠ 0) :
    (u/n)/(x/n) = u/x := by
  field_simp

private theorem cosine_scale (x y z n : ℝ) (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) :
    ((z+z)/n)/(2*Real.sqrt ((x/n)*(y/n))) = z/(Real.sqrt x*Real.sqrt y) := by
  rw [Real.sqrt_mul (div_nonneg hx.le hn.le), Real.sqrt_div hx.le, Real.sqrt_div hy.le]
  have root_sq := Real.sq_sqrt hn.le
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx), ne_of_gt (Real.sqrt_pos.mpr hy),
    ne_of_gt (Real.sqrt_pos.mpr hn), ne_of_gt hn]
  linear_combination 2*z*root_sq

/-- The normalized frame data coincide with the group masses and the
three equal-corner shares extracted by the six-outcome measurement. -/
private theorem normalized_readout_shares (F : Factor)
    (hx : 0 < blockRaw (F*Fᴴ) 0 0) (hy : 0 < blockRaw (F*Fᴴ) 1 1)
    (hz : 0 < blockRaw (F*Fᴴ) 0 1) (hn : 0 < denominator (F*Fᴴ)) :
    let ρ := F*Fᴴ
    let x := coarseMass ρ 0
    let y := coarseMass ρ 1
    let z := coarseMass ρ 2
    let α := addressMass ρ 0/x
    let β := addressMass ρ 2/y
    let γ := addressMass ρ 4/z
    let c := z/(2*Real.sqrt (x*y))
    let A := ∑ i : Corner, frameRow F 0 i
    let B := ∑ i : Corner, frameRow F 1 i
    let H := Real.sqrt x • A + Real.sqrt y • B
    RHLinalg.frobSq A = 1 ∧ RHLinalg.frobSq B = 1 ∧
    (∑ i : Corner, RHLinalg.frobSq (frameRow F 0 i)) = α ∧
    (∑ i : Corner, RHLinalg.frobSq (frameRow F 1 i)) = β ∧
    (A*B).trace.re = c ∧
    (∑ i : Corner, (frameRow F 0 i * frameRow F 1 i).trace.re) = c*γ ∧
    RHLinalg.frobSq H = 1 := by
  let ρ := F*Fᴴ
  let n := denominator ρ
  let u := blockRaw ρ 0 0
  let v := blockRaw ρ 1 1
  let w := blockRaw ρ 0 1
  let a := combine (rawWeight ρ) 0
  let b := combine (rawWeight ρ) 2
  let g := combine (rawWeight ρ) 4
  let c := ((w+w)/n)/(2*Real.sqrt ((u/n)*(v/n)))
  have coarseCross : coarseMass ρ 2 = (w+w)/n := by
    change (w + blockRaw ρ 1 0)/n = _
    rw [raw_cross_symm]
  have roots_eq : c = w/(sideRoot F 0 * sideRoot F 1) :=
    cosine_scale u v w n hx hy hn
  obtain ⟨eqA,eqB,eqG⟩ := equal_corner_numerators F
  dsimp only
  rw [coarseCross]
  refine ⟨frameRow_unit F 0 hx, frameRow_unit F 1 hy, ?_, ?_, ?_, ?_, ?_⟩
  · change _ = (a/n)/(u/n)
    rw [frameRow_norms F 0 hx, eqA, normalize_share _ _ _ (ne_of_gt hx) (ne_of_gt hn)]
  · change _ = (b/n)/(v/n)
    rw [frameRow_norms F 1 hy, eqB, normalize_share _ _ _ (ne_of_gt hy) (ne_of_gt hn)]
  · change _ = c
    rw [frameRow_cross, roots_eq]
  · change _ = c*((g/n)/((w+w)/n))
    change 2 * (∑ i : Corner, (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re) = g at eqG
    rw [frameRow_cross_diagonal, roots_eq, ← eqG,
      normalize_share _ _ _ (ne_of_gt (by positivity : 0 < w+w)) (ne_of_gt hn)]
    have hp : sideRoot F 0 * sideRoot F 1 ≠ 0 :=
      mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx)) (ne_of_gt (Real.sqrt_pos.mpr hy))
    field_simp [hp, ne_of_gt (show 0 < w from hz)]
    ring
  · change RHLinalg.frobSq (Real.sqrt (u/n) • (∑ i, frameRow F 0 i) +
      Real.sqrt (v/n) • (∑ i, frameRow F 1 i)) = 1
    rw [frameRowSum, frameRowSum]
    change RHLinalg.frobSq
      (Real.sqrt (u/n) • ((1/Real.sqrt u) • rawSide F 0) +
        Real.sqrt (v/n) • ((1/Real.sqrt v) • rawSide F 1)) = 1
    have mix := sides_to_normalized_total F hx hy hn
    change _ = (1/Real.sqrt n) • (Fᴴ*F) at mix
    rw [mix, frob_real_scale,
      inv_root_sq n hn, ← complementary_gram_energy]
    exact one_div_mul_cancel (ne_of_gt hn)

end
end GramReadings


open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open AddressFactor (exists_factor addressEquiv)
open GramReadings (sideRoot frameRow frameRowSum sides_to_normalized_total
  normalized_readout_shares raw_cross_symm rowOuter rowOuter_psd)
open FrameBound (normalized_frame_bound sortedEigen sortedEigen_smul_at)
noncomputable section

private def canonicalDensity (ρ : StateMatrix) : Matrix (Fin 8) (Fin 8) ℂ :=
  ρ.submatrix addressEquiv.symm addressEquiv.symm

private theorem original_largest (ρ : StateMatrix) (pos : ρ.PosSemidef) :
    sortedEigen (pos.submatrix addressEquiv.symm).isHermitian 0 =
      pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩ := by
  have ch : (canonicalDensity ρ).charpoly = ρ.charpoly := charpoly_reindex addressEquiv ρ
  have hA := (pos.submatrix addressEquiv.symm).isHermitian
  have hB := pos.isHermitian
  have hList := congrArg (fun p : Polynomial ℂ => (p.roots.map Complex.re).sort (· ≥ ·)) ch
  change ((ρ.submatrix addressEquiv.symm addressEquiv.symm).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
    (ρ.charpoly.roots.map RCLike.re).sort (· ≥ ·) at hList
  rw [hA.sort_roots_charpoly_eq_eigenvalues₀, hB.sort_roots_charpoly_eq_eigenvalues₀] at hList
  have h0 := congrArg (fun l : List ℝ => l[0]?) hList
  simpa [List.getElem?_ofFn, sortedEigen] using h0

private theorem gram_sorted_equality (F : Matrix Address (Fin 8) ℂ)
    (leftHerm : (canonicalDensity (F*Fᴴ)).IsHermitian) (rightHerm : (Fᴴ*F).IsHermitian) :
    sortedEigen leftHerm = sortedEigen rightHerm := by
  let E := addressEquiv.symm
  let Q := F.submatrix E id
  have a : Q*Qᴴ = canonicalDensity (F*Fᴴ) := by
    simp only [Q, conjTranspose_submatrix, canonicalDensity]
    rw [← submatrix_mul F Fᴴ E id E Function.bijective_id]
  have b : Qᴴ*Q = Fᴴ*F := by
    simp only [Q, conjTranspose_submatrix]
    rw [← submatrix_mul Fᴴ F id E id E.bijective, submatrix_id_id]
  have ch : (canonicalDensity (F*Fᴴ)).charpoly = (Fᴴ*F).charpoly := by
    rw [← a, ← b, charpoly_mul_comm]
  have ev : leftHerm.eigenvalues₀ = rightHerm.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← leftHerm.sort_roots_charpoly_eq_eigenvalues₀,
      ← rightHerm.sort_roots_charpoly_eq_eigenvalues₀, ch]
  unfold sortedEigen
  rw [ev]

set_option maxHeartbeats 1000000 in
/-- The six actual address readings give the residual and the trace-one
spectral concentration bound in the book. -/
theorem largest_eigenvalue_from_six_readings (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1) (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hx : 0 < coarseMass ρ 0) (hy : 0 < coarseMass ρ 1) (hz : 0 < coarseMass ρ 2) :
    let x := coarseMass ρ 0
    let y := coarseMass ρ 1
    let z := coarseMass ρ 2
    let α := addressMass ρ 0 / x
    let β := addressMass ρ 2 / y
    let γ := addressMass ρ 4 / z
    let c := z/(2*Real.sqrt (x*y))
    let D := β-1/4+t^2*(α-1/4)-2*t*c*(γ-1/4)
    let d := Real.sqrt (2*(1-c))
    let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
    0 ≤ D ∧ (e < 1 →
      Real.sqrt (1-e^2) / (Real.sqrt (1-e^2) + Real.sqrt 7 * e) ≤
        pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩) := by
  obtain ⟨F, rfl⟩ := exists_factor ρ pos
  let ρ : StateMatrix := F*Fᴴ
  let n := denominator ρ
  let x := coarseMass ρ 0
  let y := coarseMass ρ 1
  let z := coarseMass ρ 2
  let α := addressMass ρ 0/x
  let β := addressMass ρ 2/y
  let γ := addressMass ρ 4/z
  let c := z/(2*Real.sqrt (x*y))
  let D := β-1/4+t^2*(α-1/4)-2*t*c*(γ-1/4)
  let d := Real.sqrt (2*(1-c))
  let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
  have hn : 0 < n := denominator_positive ρ (by
    intro eq
    change F*Fᴴ = 0 at eq
    rw [eq, Matrix.trace_zero] at traceOne
    exact zero_ne_one traceOne)
  have u0 : 0 < blockRaw ρ 0 0 := by
    change 0 < blockRaw ρ 0 0 / n at hx
    exact (div_pos_iff_of_pos_right hn).mp hx
  have v0 : 0 < blockRaw ρ 1 1 := by
    change 0 < blockRaw ρ 1 1 / n at hy
    exact (div_pos_iff_of_pos_right hn).mp hy
  have w0 : 0 < blockRaw ρ 0 1 := by
    change 0 < (blockRaw ρ 0 1 + blockRaw ρ 1 0)/n at hz
    rw [raw_cross_symm F] at hz
    linarith [(div_pos_iff_of_pos_right hn).mp hz]
  obtain ⟨uUnit,vUnit,hα,hβ,hc,hγ,hH⟩ := normalized_readout_shares F u0 v0 w0 hn
  let cornerEq : Fin 4 ≃ Corner := (finProdFinEquiv : Corner ≃ Fin 4).symm
  let S (i : Fin 4) := frameRow F 0 (cornerEq i)
  let T (i : Fin 4) := frameRow F 1 (cornerEq i)
  have pS (i : Fin 4) : (S i).PosSemidef :=
    (rowOuter_psd _).smul (by unfold sideRoot; positivity)
  have pT (i : Fin 4) : (T i).PosSemidef :=
    (rowOuter_psd _).smul (by unfold sideRoot; positivity)
  have rT (i : Fin 4) : (T i).rank ≤ 1 := by
    dsimp [T, frameRow, rowOuter]
    rw [← smul_vecMulVec]
    exact rank_vecMulVec_le _ _
  have sSum : ∑ i, S i = ∑ i : Corner, frameRow F 0 i :=
    cornerEq.sum_comp (frameRow F 0)
  have tSum : ∑ i, T i = ∑ i : Corner, frameRow F 1 i :=
    cornerEq.sum_comp (frameRow F 1)
  have aSum : (∑ i, RHLinalg.frobSq (S i)) = α :=
    (cornerEq.sum_comp (fun j => RHLinalg.frobSq (frameRow F 0 j))).trans hα
  have bSum : (∑ i, RHLinalg.frobSq (T i)) = β :=
    (cornerEq.sum_comp (fun j => RHLinalg.frobSq (frameRow F 1 j))).trans hβ
  have cSum : ((∑ i, S i) * (∑ i, T i)).trace.re = c := by rw [sSum,tSum]; exact hc
  have pairSum : (∑ i, (S i * T i).trace.re) = c*γ :=
    (cornerEq.sum_comp (fun j => (frameRow F 0 j * frameRow F 1 j).trace.re)).trans hγ
  have sUnit : RHLinalg.frobSq (∑ i, S i) = 1 := by rw [sSum]; exact uUnit
  have tUnit : RHLinalg.frobSq (∑ i, T i) = 1 := by rw [tSum]; exact vUnit
  have combinedUnit :
      RHLinalg.frobSq (Real.sqrt x • (∑ i, S i) + Real.sqrt y • (∑ i, T i)) = 1 := by
    rw [sSum, tSum]
    exact hH
  obtain ⟨psd, D0, lower⟩ := normalized_frame_bound S T t x y α β c γ ht.le ht1 hx.le hy.le
    pS pT rT sUnit tUnit aSum bSum cSum pairSum combinedUnit
  refine ⟨D0, fun eSmall => ?_⟩
  let H : Matrix (Fin 8) (Fin 8) ℂ := Real.sqrt x • (∑ i, S i) + Real.sqrt y • (∑ i, T i)
  let f : ℝ := 1/Real.sqrt n
  have ident : H = f • (Fᴴ*F) := by
    dsimp only [H]
    rw [sSum,tSum,frameRowSum,frameRowSum]
    exact sides_to_normalized_total F u0 v0 hn
  have fp : 0 < f := one_div_pos.mpr (Real.sqrt_pos.mpr hn)
  have hG : (Fᴴ*F).IsHermitian := isHermitian_conjTranspose_mul_self F
  have hscaled : ((f:ℂ) • (Fᴴ*F)).IsHermitian := hG.smul (by simp [IsSelfAdjoint])
  have GTrace : (Fᴴ*F).trace = 1 := (Matrix.trace_mul_comm Fᴴ F).trans traceOne
  have hTrace : H.trace.re = f := by
    rw [ident, Matrix.trace_smul, GTrace]
    simp [Complex.real_smul]
  have scaleEig : sortedEigen psd.isHermitian 0 = f * sortedEigen hG 0 := by
    have hident : H = (f:ℂ) • (Fᴴ*F) := by
      rw [ident]
      ext i j
      simp [Complex.real_smul]
    exact (by simpa only [← hident] using sortedEigen_smul_at hG f fp.le hscaled 0)
  have pass := lower eSmall
  change _ ≤ sortedEigen psd.isHermitian 0 / H.trace.re at pass
  rw [scaleEig, hTrace, mul_comm f, mul_div_cancel_right₀ _ fp.ne'] at pass
  rw [← gram_sorted_equality F (pos.submatrix addressEquiv.symm).isHermitian hG] at pass
  exact pass.trans_eq (original_largest (F*Fᴴ) pos)


private theorem frameRow_as_outer (F : GramReadings.Factor) (side : Fin 2) (i : Corner) :
    let w := (Real.sqrt (1/sideRoot F side) : ℂ) • F (side,i)
    vecMulVec (star w) w = frameRow F side i := by
  let a := 1/sideRoot F side
  let r := Real.sqrt a
  have r2 : r^2 = a := Real.sq_sqrt (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  intro w
  ext x y
  simp only [w, frameRow, rowOuter, vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply,
    Complex.real_smul]
  change ((starRingEnd ℂ) (F (side,i) x) * (r:ℂ)) * ((r:ℂ) * F (side,i) y) =
    (a:ℂ) * ((starRingEnd ℂ) (F (side,i) x) * F (side,i) y)
  rw [show (a:ℂ) = (r:ℂ)^2 by exact_mod_cast r2.symm]
  ring

private theorem exact_coarse_normalized_rows (F : GramReadings.Factor)
    (traceOne : (F*Fᴴ).trace = 1)
    (hx : 0 < coarseMass (F*Fᴴ) 0) (hy : 0 < coarseMass (F*Fᴴ) 1)
    (boundary : coarseMass (F*Fᴴ) 2 =
      2 * Real.sqrt (coarseMass (F*Fᴴ) 0 * coarseMass (F*Fᴴ) 1)) :
    let ρ := F*Fᴴ
    let α := addressMass ρ 0 / coarseMass ρ 0
    let β := addressMass ρ 2 / coarseMass ρ 1
    let γ := addressMass ρ 4 / coarseMass ρ 2
    ∃ u v : Fin 4 → Fin 8 → ℂ,
    let S (i : Fin 4) := vecMulVec (star (u i)) (u i)
    let T (i : Fin 4) := vecMulVec (star (v i)) (v i)
    let A := ∑ i, S i
    let B := ∑ i, T i
    RHLinalg.frobSq A = 1 ∧ RHLinalg.frobSq B = 1 ∧
      (∑ i, RHLinalg.frobSq (S i)) = α ∧ (∑ i, RHLinalg.frobSq (T i)) = β ∧
      (A*B).trace.re = 1 ∧ (∑ i, (S i * T i).trace.re) = γ ∧
      ∃ f : ℝ, 0 < f ∧ (A = B → A = (f : ℂ) • (Fᴴ*F)) := by
  let ρ : StateMatrix := F*Fᴴ
  let n := denominator ρ
  let x := coarseMass ρ 0
  let y := coarseMass ρ 1
  let z := coarseMass ρ 2
  let α := addressMass ρ 0/x
  let β := addressMass ρ 2/y
  let γ := addressMass ρ 4/z
  change z = 2 * Real.sqrt (x*y) at boundary
  have hz : 0 < z := by rw [boundary]; positivity
  have hn : 0 < n := denominator_positive ρ (by
    intro eq
    change F*Fᴴ = 0 at eq
    rw [eq, Matrix.trace_zero] at traceOne
    exact zero_ne_one traceOne)
  have u0 : 0 < blockRaw ρ 0 0 := by
    change 0 < blockRaw ρ 0 0 / n at hx
    exact (div_pos_iff_of_pos_right hn).mp hx
  have v0 : 0 < blockRaw ρ 1 1 := by
    change 0 < blockRaw ρ 1 1 / n at hy
    exact (div_pos_iff_of_pos_right hn).mp hy
  have w0 : 0 < blockRaw ρ 0 1 := by
    change 0 < (blockRaw ρ 0 1 + blockRaw ρ 1 0)/n at hz
    rw [raw_cross_symm F] at hz
    linarith [(div_pos_iff_of_pos_right hn).mp hz]
  obtain ⟨uUnit,vUnit,hα,hβ,hc,hγ,_⟩ := normalized_readout_shares F u0 v0 w0 hn
  have cOne : z/(2*Real.sqrt (x*y)) = 1 := by
    rw [← boundary]
    exact div_self (by rw [boundary]; positivity)
  rw [cOne] at hc
  rw [cOne, one_mul] at hγ
  let cornerEq : Fin 4 ≃ Corner := (finProdFinEquiv : Corner ≃ Fin 4).symm
  let u (i : Fin 4) := (Real.sqrt (1/sideRoot F 0) : ℂ) • F (0,cornerEq i)
  let v (i : Fin 4) := (Real.sqrt (1/sideRoot F 1) : ℂ) • F (1,cornerEq i)
  let S (i : Fin 4) := vecMulVec (star (u i)) (u i)
  let T (i : Fin 4) := vecMulVec (star (v i)) (v i)
  have sRow (i : Fin 4) : S i = frameRow F 0 (cornerEq i) := frameRow_as_outer _ _ _
  have tRow (i : Fin 4) : T i = frameRow F 1 (cornerEq i) := frameRow_as_outer _ _ _
  let A := ∑ i, S i
  let B := ∑ i, T i
  have sSum : A = ∑ i : Corner, frameRow F 0 i := by
    simp only [A,sRow]
    exact cornerEq.sum_comp (frameRow F 0)
  have tSum : B = ∑ i : Corner, frameRow F 1 i := by
    simp only [B,tRow]
    exact cornerEq.sum_comp (frameRow F 1)
  have unitA : RHLinalg.frobSq A = 1 := by rw [sSum]; exact uUnit
  have unitB : RHLinalg.frobSq B = 1 := by rw [tSum]; exact vUnit
  have aSum : (∑ i, RHLinalg.frobSq (S i)) = α := by
    simp only [sRow]
    exact (cornerEq.sum_comp (fun j => RHLinalg.frobSq (frameRow F 0 j))).trans hα
  have bSum : (∑ i, RHLinalg.frobSq (T i)) = β := by
    simp only [tRow]
    exact (cornerEq.sum_comp (fun j => RHLinalg.frobSq (frameRow F 1 j))).trans hβ
  have cross : (A*B).trace.re = 1 := by rw [sSum,tSum]; exact hc
  have pair : (∑ i, (S i * T i).trace.re) = γ := by
    simp only [sRow,tRow]
    exact (cornerEq.sum_comp (fun j => (frameRow F 0 j * frameRow F 1 j).trace.re)).trans hγ
  let f : ℝ := 1/Real.sqrt n
  have fp : 0 < f := one_div_pos.mpr (Real.sqrt_pos.mpr hn)
  have mix : Real.sqrt x • A + Real.sqrt y • B = f • (Fᴴ*F) := by
    rw [sSum,tSum,frameRowSum,frameRowSum]
    exact sides_to_normalized_total F u0 v0 hn
  let q := Real.sqrt x + Real.sqrt y
  have qpos : 0 < q := add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  refine ⟨u, v, unitA, unitB, aSum, bSum, cross, pair, f/q, div_pos fp qpos, ?_⟩
  intro same
  change A = B at same
  change A = (↑(f/q) : ℂ) • (Fᴴ*F)
  have ascale : A = (f/q) • (Fᴴ*F) := by
    rw [← same, ← add_smul] at mix
    calc
      A = (1/q) • (q • A) := by rw [smul_smul, one_div_mul_cancel qpos.ne', one_smul]
      _ = (f/q) • (Fᴴ*F) := by rw [mix, smul_smul]; congr 1; ring
  rw [ascale]
  ext i j
  simp [Complex.real_smul]

/-- On the exact coarse boundary the linear deficit is controlled by
the measured half-step residual. -/
theorem largest_eigenvalue_exact_coarse_boundary
    (ρ : StateMatrix) (pos : ρ.PosSemidef) (traceOne : ρ.trace = 1)
    (hx : 0 < coarseMass ρ 0) (hy : 0 < coarseMass ρ 1)
    (boundary : coarseMass ρ 2 = 2 * Real.sqrt (coarseMass ρ 0 * coarseMass ρ 1)) :
    let D := addressMass ρ 2 / coarseMass ρ 1 + addressMass ρ 0 / coarseMass ρ 0 / 4 -
      addressMass ρ 4 / coarseMass ρ 2 - 1/16
    0 ≤ D ∧ 1 - pos.isHermitian.eigenvalues₀ 0 ≤ 1536*D := by
  obtain ⟨F, rfl⟩ := exists_factor ρ pos
  let ρ : StateMatrix := F*Fᴴ
  let α := addressMass ρ 0 / coarseMass ρ 0
  let β := addressMass ρ 2 / coarseMass ρ 1
  let γ := addressMass ρ 4 / coarseMass ρ 2
  let D := β + α/4 - γ - 1/16
  obtain ⟨u, v, unitA, unitB, aSum, bSum, cross, pair, f, fp, scale⟩ :=
    exact_coarse_normalized_rows F traceOne hx hy boundary
  obtain ⟨pA, same, nonnegative, estimate⟩ :=
    FrameBound.exact_coarse_boundary_frame_bound u v α β γ unitA unitB aSum bSum cross pair
  let A := ∑ i, vecMulVec (star (u i)) (u i)
  change 1 - sortedEigen pA.isHermitian 0 / A.trace.re ≤ 1536*D at estimate
  have aComplex : A = (f : ℂ) • (Fᴴ*F) := scale same
  have hG : (Fᴴ*F).IsHermitian := isHermitian_conjTranspose_mul_self F
  have aHerm : ((↑(f):ℂ) • (Fᴴ*F)).IsHermitian := hG.smul (by simp [IsSelfAdjoint])
  have GTrace : (Fᴴ*F).trace = 1 := (Matrix.trace_mul_comm Fᴴ F).trans traceOne
  have aTrace : A.trace.re = f := by
    rw [aComplex, Matrix.trace_smul, GTrace]
    simp
  have scaleEig : sortedEigen pA.isHermitian 0 = (f) * sortedEigen hG 0 := by
    simpa only [← aComplex] using sortedEigen_smul_at hG (f) fp.le aHerm 0
  rw [scaleEig, aTrace, mul_comm (f), mul_div_cancel_right₀ _ fp.ne'] at estimate
  have transported : sortedEigen hG 0 = pos.isHermitian.eigenvalues₀ 0 :=
    (congrFun (gram_sorted_equality F (pos.submatrix addressEquiv.symm).isHermitian hG).symm 0).trans
      (original_largest (F*Fᴴ) pos)
  exact ⟨nonnegative, by rwa [transported] at estimate⟩


/-- Saturation of the centred overlap bound constrains the rank of the
original density on the coarse boundary. -/
theorem centred_endpoint_density_rank_bounds
    (ρ : StateMatrix) (pos : ρ.PosSemidef) (traceOne : ρ.trace = 1)
    (hx : 0 < coarseMass ρ 0) (hy : 0 < coarseMass ρ 1)
    (boundary : coarseMass ρ 2 = 2 * Real.sqrt (coarseMass ρ 0 * coarseMass ρ 1)) :
    let α := addressMass ρ 0 / coarseMass ρ 0
    let β := addressMass ρ 2 / coarseMass ρ 1
    let γ := addressMass ρ 4 / coarseMass ρ 2
    (γ-1/4)^2 = (α-1/4)*(β-1/4) →
      ρ.rank ≤ 4 ∧ ((min α β = 1/4 ∨ α ≠ β) → ρ.rank ≤ 1) ∧ (γ < 1/4 → ρ.rank ≤ 2) := by
  intro α β γ endpoint
  obtain ⟨F, rfl⟩ := exists_factor ρ pos
  obtain ⟨u, v, unitA, unitB, aSum, bSum, cross, pair, f, fp, scale⟩ :=
    exact_coarse_normalized_rows F traceOne hx hy boundary
  obtain ⟨same, rankFour, rankOne, rankTwo⟩ :=
    CentredEndpointFrames.normalized_endpoint_rank_bounds u v α β γ
      unitA unitB aSum bSum cross pair endpoint
  let A := ∑ i, vecMulVec (star (u i)) (u i)
  have aComplex : A = (f : ℂ) • (Fᴴ*F) := scale same
  have rankA : A.rank = F.rank := by
    rw [aComplex, rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast fp.ne' : (↑f : ℂ) ≠ 0)),
      Matrix.rank_conjTranspose_mul_self]
  have rankDensity : (F*Fᴴ).rank = A.rank :=
    (Matrix.rank_self_mul_conjTranspose F).trans rankA.symm
  rw [rankDensity]
  exact ⟨rankFour, rankOne, rankTwo⟩


end


namespace NumericBounds

/-- The quantitative spectral estimate clears 0.97 at the specified
one-millionth error tolerances and parameter one half. -/
private theorem half_parameter_guarantee (x y D c : ℝ)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (sideMass : x + y ≤ 1)
    (d0 : 0 ≤ D) (d1 : D ≤ 1/1000000)
    (c0 : 1 - 1/1000000 ≤ c) (c1 : c ≤ 1) :
    let d := Real.sqrt (2*(1-c))
    let e := 2 * (Real.sqrt x + Real.sqrt y) * (2*Real.sqrt D+d) + Real.sqrt y*d
    e < 1 ∧ 97/100 < Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) := by
  dsimp
  let u := Real.sqrt x
  let v := Real.sqrt y
  let a := Real.sqrt D
  let d := Real.sqrt (2*(1-c))
  let e := 2*(u+v)*(2*a+d)+v*d
  change e < 1 ∧ 97/100 < Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have dist0 : 0 ≤ d := Real.sqrt_nonneg _
  have usq : u^2 = x := Real.sq_sqrt x0
  have vsq : v^2 = y := Real.sq_sqrt y0
  have abound : a ≤ 1/1000 := (sq_le_sq₀ a0 (by norm_num)).mp (by
    change (Real.sqrt D)^2 ≤ _
    rw [Real.sq_sqrt d0]
    linarith)
  have distBound : d ≤ 142/100000 := (sq_le_sq₀ dist0 (by norm_num)).mp (by
    change (Real.sqrt (2*(1-c)))^2 ≤ _
    rw [Real.sq_sqrt (by linarith)]
    linarith)
  have sideBound : u+v ≤ 142/100 := (sq_le_sq₀ (add_nonneg u0 v0) (by norm_num)).mp (by
    nlinarith [sq_nonneg (u-v)])
  have secondBound : v ≤ 1 := (sq_le_sq₀ v0 (by norm_num)).mp (by linarith)
  have uncertain := mul_le_mul (show 2*(u+v) ≤ 284/100 by linarith) (show 2*a+d ≤ 342/100000 by linarith)
    (by positivity : 0 ≤ 2*a+d) (by norm_num : 0 ≤ (284:ℝ)/100)
  have last := mul_le_mul secondBound distBound dist0 (by norm_num : 0 ≤ (1:ℝ))
  have e0 : 0 ≤ e := by positivity
  have eBound : e ≤ 112/10000 := by dsimp [e]; linarith
  have remain : 0 ≤ 1-e^2 := by nlinarith [mul_nonneg e0 (sub_nonneg.mpr eBound)]
  have leading : 999/1000 ≤ Real.sqrt (1-e^2) :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
      rw [Real.sq_sqrt remain]
      nlinarith [mul_nonneg e0 (sub_nonneg.mpr eBound)])
  have tailConstant : Real.sqrt 7 ≤ 8/3 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
      norm_num)
  have tail := mul_le_mul tailConstant eBound e0 (by norm_num : 0 ≤ (8:ℝ)/3)
  have positive : 0 < Real.sqrt (1-e^2)+Real.sqrt 7*e :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) e0)
  refine ⟨by linarith, (lt_div_iff₀ positive).mpr ?_⟩
  linarith

end NumericBounds

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open AddressFactor (addressEquiv)
open FrameBound (sortedEigen)
noncomputable section

/-- The actual six readings certify a leading eigenvalue strictly above 0.97
under the two one-part-per-million tolerances at parameter one half. -/
theorem half_parameter_certificate (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1)
    (hx : 0 < coarseMass ρ 0) (hy : 0 < coarseMass ρ 1) (hz : 0 < coarseMass ρ 2)
    (cosine : 1-1/1000000 ≤ coarseMass ρ 2/(2*Real.sqrt (coarseMass ρ 0*coarseMass ρ 1)))
    (residual :
      let α := addressMass ρ 0 / coarseMass ρ 0
      let β := addressMass ρ 2 / coarseMass ρ 1
      let γ := addressMass ρ 4 / coarseMass ρ 2
      let c := coarseMass ρ 2/(2*Real.sqrt (coarseMass ρ 0*coarseMass ρ 1))
      β-1/4+(1/2:ℝ)^2*(α-1/4)-2*(1/2:ℝ)*c*(γ-1/4) ≤ 1/1000000) :
    97/100 < pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩ := by
  let x := coarseMass ρ 0
  let y := coarseMass ρ 1
  let z := coarseMass ρ 2
  let α := addressMass ρ 0/x
  let β := addressMass ρ 2/y
  let γ := addressMass ρ 4/z
  let c := z/(2*Real.sqrt (x*y))
  let D := β-1/4+(1/2:ℝ)^2*(α-1/4)-2*(1/2:ℝ)*c*(γ-1/4)
  let d := Real.sqrt (2*(1-c))
  let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-(1/2:ℝ))+Real.sqrt y*d
  have course : coarseMass ρ = ![x,y,z] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨x0,y0,z0,mass,cSquare⟩ := (coarse_region_iff x y z).mp ⟨ρ,pos,traceOne,course⟩
  have c1 : c ≤ 1 := by
    have rootPos : 0 < Real.sqrt (x*y) := Real.sqrt_pos.mpr (mul_pos hx hy)
    unfold c
    apply (div_le_one (mul_pos (by norm_num) rootPos)).2
    apply (sq_le_sq₀ z0 (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg x0 y0)]
    nlinarith only [cSquare]
  obtain ⟨D0, bound⟩ := largest_eigenvalue_from_six_readings ρ pos traceOne (1/2)
    (by norm_num) (by norm_num) hx hy hz
  change 0 ≤ D at D0
  change D ≤ 1/1000000 at residual
  obtain ⟨small, high⟩ :=
    NumericBounds.half_parameter_guarantee x y D c x0 y0
      (by linarith) D0 residual cosine c1
  have eForm : e = 2*(Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)+Real.sqrt y*d := by
    dsimp [e]
    ring
  have eSmall : e < 1 := by rw [eForm]; exact small
  have actualBound := bound eSmall
  change Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) ≤ _ at actualBound
  have strict : 97/100 < Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) := by
    rw [eForm]
    exact high
  exact strict.trans_le actualBound

end
end
end
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open SideSwap (swapAddress swapped_data swapped_largest)
open _root_.Matrix

/-- The same spectral bound applies with the two sides interchanged.
Both inequalities concern the largest eigenvalue of the original density. -/
theorem largest_eigenvalue_from_six_readings_swapped (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1) (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hx : 0 < coarseMass ρ 0) (hy : 0 < coarseMass ρ 1) (hz : 0 < coarseMass ρ 2) :
    let x := coarseMass ρ 1
    let y := coarseMass ρ 0
    let z := coarseMass ρ 2
    let α := addressMass ρ 2 / x
    let β := addressMass ρ 0 / y
    let γ := addressMass ρ 4 / z
    let c := z/(2*Real.sqrt (x*y))
    let D := β-1/4+t^2*(α-1/4)-2*t*c*(γ-1/4)
    let d := Real.sqrt (2*(1-c))
    let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
    0 ≤ D ∧ (e < 1 →
      Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) ≤
        pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩) := by
  let σ := ρ.submatrix swapAddress swapAddress
  have posσ : σ.PosSemidef := pos.submatrix swapAddress
  have traceσ : σ.trace = 1 := by
    change (∑ i, ρ (swapAddress i) (swapAddress i)) = 1
    rw [Equiv.sum_comp swapAddress (fun i => ρ i i)]
    exact traceOne
  obtain ⟨x,y,z,a,b,c⟩ := swapped_data ρ
  change coarseMass σ 0 = coarseMass ρ 1 at x
  change coarseMass σ 1 = coarseMass ρ 0 at y
  change coarseMass σ 2 = coarseMass ρ 2 at z
  change addressMass σ 0 = addressMass ρ 2 at a
  change addressMass σ 2 = addressMass ρ 0 at b
  change addressMass σ 4 = addressMass ρ 4 at c
  have largest : posσ.isHermitian.eigenvalues₀ ⟨0, by decide⟩ =
      pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩ :=
    swapped_largest ρ pos
  have bound := largest_eigenvalue_from_six_readings σ posσ traceσ t ht ht1
    (by rwa [x]) (by rwa [y]) (by rwa [z])
  change 0 ≤ _ ∧ _ at bound ⊢
  simpa only [x,y,z,a,b,c,largest] using bound

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability
