/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/AxisDephasing
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The bilateral axis basis for two coherent calls. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.GateCoordinates
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
import D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Vec

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided)
open scoped Quaternion Kronecker
open Matrix
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates
open Matrix Finset
open D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall (Residues sideClass)

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing

abbrev Cell := Fin 4 × Fin 4
def moveAxis (s : ZMod 3) (i : Fin 4) : Fin 4 :=
  if i = 0 then 0 else Fin.succ (Fin.ofNat 3 ((i.val - 1 + s.val) % 3))

def move (s : Residues) (i : Cell) : Cell := (moveAxis s.1 i.1, moveAxis s.2 i.2)

def oneStep (s : Residues) : Bool := s.1 != 0 && s.2 != 0

def nonidentity (i : Cell) : Bool := i.1 != 0 && i.2 != 0

def separates (i j : Cell) : Prop :=
  ∀ r s : Residues, oneStep r = true → oneStep s = false → move r i ≠ move s j

private instance (i j : Cell) : Decidable (separates i j) := by
  unfold separates
  infer_instance

private theorem pair_separates_iff (i j : Cell) :
    (separates i i ∧ separates j j ∧ separates i j ∧ separates j i) ↔
      i = j ∧ nonidentity i = true := by
  have finite : ∀ pair : Cell × Cell,
      (separates pair.1 pair.1 ∧ separates pair.2 pair.2 ∧
        separates pair.1 pair.2 ∧ separates pair.2 pair.1) ↔
        pair.1 = pair.2 ∧ nonidentity pair.1 = true := by
    decide +kernel
  exact finite (i,j)

/-- The overlapping residue laws separate on all occupied cells exactly when
the support is a singleton with two nonidentity axis coordinates. -/
theorem separated_support_iff (C : Finset Cell) (hC : C.Nonempty) :
    (∀ i ∈ C, ∀ j ∈ C, separates i j) ↔
      ∃ i : Cell, C = {i} ∧ nonidentity i = true := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := hC
    have fibers (j k : Cell) (hj : j ∈ C) (hk : k ∈ C) :=
      (pair_separates_iff j k).mp ⟨h j hj j hj, h k hk k hk, h j hj k hk, h k hk j hj⟩
    refine ⟨i, ?_, (fibers i i hi hi).2⟩
    apply Finset.eq_singleton_iff_unique_mem.mpr
    exact ⟨hi, fun j hj => (fibers j i hj hi).1⟩
  · rintro ⟨i, rfl, h⟩ j hj k hk
    simp only [Finset.mem_singleton] at hj hk
    subst j
    subst k
    exact ((pair_separates_iff i i).2 ⟨rfl,h⟩).1

def axis (i : Fin 4) : ℍ[ℚ] := projectiveHurwitz (.inl i)

def axisImage (s : Side) (i : Fin 4) : ℍ[ℚ] :=
  twoSided (projectiveHurwitz s) (projectiveHurwitz s) (axis i)

private def coordinate (q : ℍ[ℚ]) (i : Fin 4) : ℚ :=
  (![q.re,q.imI,q.imJ,q.imK] : Fin 4 → ℚ) i

/-- The conjugation matrix entry on the one unsigned axis that can survive. -/
def axisSign (s : Side) (i : Fin 4) : ℚ :=
  coordinate (axisImage s i) (moveAxis (rotationResidue s) i)

private theorem axis_action :
    ∀ (s : Side) (i : Fin 4),
      axisImage s i = axisSign s i • axis (moveAxis (rotationResidue s) i) := by
  have finite : ∀ (s : Side) (i : Fin 4) (j : Fin 4),
      coordinate (axisImage s i) j =
        coordinate (axisSign s i • axis (moveAxis (rotationResidue s) i)) j := by
    decide +kernel
  intro s i
  exact Quaternion.ext _ _ (finite s i 0) (finite s i 1) (finite s i 2) (finite s i 3)

/-- Conditional on a residue, the four signs have mutually orthogonal axis characters. -/
private theorem axis_sign_mean : ∀ (r : ZMod 3) (i j : Fin 4),
    ∑ s ∈ univ.filter (fun s : Side => rotationResidue s = r), axisSign s i * axisSign s j =
      if i = j then 4 else 0 := by
  decide +kernel

/-- In the vectorized axis-pair basis, one bilateral action is a signed permutation. -/
def twoCallEntry (a b : Side) (out input : Cell) : ℚ :=
  if out = move (rotationResidue a, rotationResidue b) input then
    axisSign a input.1 * axisSign b input.2
  else 0

/-- Conditioning on a pair of residues erases every off-diagonal entry
and sends each axis-pair diagonal to its residue-shifted output cell. -/
theorem conditional_twoCall_coefficients (rs : Residues) (u v i j : Cell) :
    ∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2,
      twoCallEntry a b u i * twoCallEntry a b v j =
    if i = j ∧ u = move rs i ∧ v = move rs i then 16 else 0 := by
  have key :
      (∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2,
        twoCallEntry a b u i * twoCallEntry a b v j) =
      ∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2,
        if u = move rs i ∧ v = move rs j then
          (axisSign a i.1 * axisSign a j.1) * (axisSign b i.2 * axisSign b j.2)
        else 0 := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    have ha' : rotationResidue a = rs.1 := (mem_filter.mp ha).2
    have hb' : rotationResidue b = rs.2 := (mem_filter.mp hb).2
    simp only [twoCallEntry, ha', hb', Prod.mk.eta]
    by_cases hu : u = move rs i <;> by_cases hv : v = move rs j <;> simp [hu,hv] <;> ring
  rw [key]
  by_cases h : u = move rs i ∧ v = move rs j
  · simp only [h.1, h.2, true_and, ite_true]
    have factor :
        (∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2,
          (axisSign a i.1 * axisSign a j.1) * (axisSign b i.2 * axisSign b j.2)) =
        (∑ a ∈ sideClass rs.1, axisSign a i.1 * axisSign a j.1) *
        (∑ b ∈ sideClass rs.2, axisSign b i.2 * axisSign b j.2) := by
      rw [Finset.sum_mul_sum]
    rw [factor]
    simp only [sideClass, axis_sign_mean]
    by_cases hi : i.1 = j.1 <;> by_cases hj : i.2 = j.2
    · have hij := Prod.ext hi hj
      subst j
      norm_num [h]
    · have hij : i ≠ j := fun e => hj (congrArg Prod.snd e)
      simp [hi,hj,hij]
    · have hij : i ≠ j := fun e => hi (congrArg Prod.fst e)
      simp [hi,hj,hij]
    · have hij : i ≠ j := fun e => hi (congrArg Prod.fst e)
      simp [hi,hj,hij]
  · have h' : ¬ (i = j ∧ u = move rs i ∧ v = move rs i) := by
      rintro ⟨rfl,hu,hv⟩
      exact h ⟨hu,hv⟩
    simp [h,h']

private def matrixOf (ab : Side × Side) : Matrix (Fin 4) (Fin 4) ℚ :=
  bilateralMatrix (projectiveHurwitz ab.1) (projectiveHurwitz ab.2)

private theorem bilateral_transpose (a b : ℍ[ℚ]) :
    (bilateralMatrix a b)ᵀ = bilateralMatrix (star a) (star b) := by
  obtain ⟨ar,ai,aj,ak⟩ := a
  obtain ⟨br,bi,bj,bk⟩ := b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, bilateralMatrix, bilat, coord,
      D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates.axis] <;> ring

private theorem bilateralMatrix_smul (a b : ℍ[ℚ]) (x y : ℚ) :
    bilateralMatrix (x • a) (y • b) = (x*y) • bilateralMatrix a b := by
  obtain ⟨ar,ai,aj,ak⟩ := a
  obtain ⟨br,bi,bj,bk⟩ := b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bilateralMatrix, bilat, coord,
      D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates.axis] <;> ring

/-- Normalized vectorization of the bilateral matrix of one axis pair. -/
def axisPairInput (i : Cell) : Cell → ℚ :=
  (1/2 : ℚ) • vec (bilateralMatrix (axis i.1) (axis i.2))

/-- Two coherent calls to the same physical quaternion matrix implement exactly
the signed permutation of the sixteen vectorized bilateral basis vectors. -/
theorem physical_twoCall_axisPair (ab : Side × Side) (i : Cell) :
    (matrixOf ab ⊗ₖ matrixOf ab) *ᵥ axisPairInput i =
      (axisSign ab.1 i.1 * axisSign ab.2 i.2) •
        axisPairInput (move (rotationResidue ab.1, rotationResidue ab.2) i) := by
  unfold axisPairInput
  rw [Matrix.mulVec_smul, Matrix.kronecker_mulVec_vec]
  unfold matrixOf
  rw [bilateral_transpose, bilateralMatrix_mul, bilateralMatrix_mul]
  change (1/2 : ℚ) • vec (bilateralMatrix (axisImage ab.1 i.1) (axisImage ab.2 i.2)) = _
  rw [axis_action ab.1 i.1, axis_action ab.2 i.2, bilateralMatrix_smul, Matrix.vec_smul]
  rw [smul_comm]
  rfl

/-- The existing normalized sixteen bilateral axes form an orthonormal basis
of the rational two-register coordinate space. -/
theorem axisPairInput_inner (i j : Cell) :
    (∑ x : Cell, axisPairInput i x * axisPairInput j x) = if i = j then 1 else 0 := by
  have entry : ∀ p : Cell × Cell, axisPairInput p.1 p.2 = basis p.1 p.2.swap := by
    decide +kernel
  simp only [show ∀ k x : Cell, axisPairInput k x = basis k x.swap from fun k x => entry (k,x)]
  have swap_sum := Equiv.sum_comp (Equiv.prodComm (Fin 4) (Fin 4))
    (fun x : Cell => basis i x * basis j x)
  exact swap_sum.trans (basis_orthonormal i j)

/-- Matrix whose columns are the normalized bilateral axis-pair inputs. -/
def axisBasisMatrix : Matrix Cell Cell ℚ := fun x i => axisPairInput i x

private theorem axisBasisMatrix_left_inverse : axisBasisMatrixᵀ * axisBasisMatrix = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, axisBasisMatrix, Matrix.one_apply] using
    axisPairInput_inner i j

theorem axisBasisMatrix_right_inverse : axisBasisMatrix * axisBasisMatrixᵀ = 1 :=
  mul_eq_one_comm.mp axisBasisMatrix_left_inverse

/-- The real orthogonal axis basis, acting on complex amplitudes. -/
def complexBasis : Matrix Cell Cell ℂ := axisBasisMatrix.map (Rat.castHom ℂ)

def amplitudes (ψ : Cell → ℂ) : Cell → ℂ := complexBasisᵀ *ᵥ ψ

private theorem cast_one_matrix : (1 : Matrix Cell Cell ℚ).map (Rat.castHom ℂ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

private theorem basis_inverse (ψ : Cell → ℂ) :
    complexBasis *ᵥ amplitudes ψ = ψ := by
  have h : complexBasis * complexBasisᵀ = 1 := by
    have hr := congrArg (fun M : Matrix Cell Cell ℚ => M.map (Rat.castHom ℂ)) axisBasisMatrix_right_inverse
    simpa only [complexBasis, Matrix.map_mul, Matrix.transpose_map, cast_one_matrix] using hr
  rw [amplitudes, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private theorem coefficient_inverse (coeff : Cell → ℂ) :
    amplitudes (complexBasis *ᵥ coeff) = coeff := by
  have h : complexBasisᵀ * complexBasis = 1 := by
    have hr := congrArg (fun M : Matrix Cell Cell ℚ => M.map (Rat.castHom ℂ)) axisBasisMatrix_left_inverse
    simpa only [complexBasis, Matrix.map_mul, Matrix.transpose_map, cast_one_matrix] using hr
  rw [amplitudes, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- The pure input has a single positive squared amplitude exactly when its
projective line is the corresponding axis-pair line. -/
theorem support_singleton_iff_axis_line (ψ : Cell → ℂ) (i : Cell) :
    (univ.filter (fun j => 0 < Complex.normSq (amplitudes ψ j))) = {i} ↔
      ∃ z : ℂ, z ≠ 0 ∧ ψ = z • (fun x : Cell => (axisPairInput i x : ℂ)) := by
  classical
  have only (z : ℂ) (a : Cell) :
      complexBasis *ᵥ (fun j => if j = a then z else 0) =
        z • (fun x : Cell => (axisPairInput a x : ℂ)) := by
    funext x
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true,
      complexBasis, Matrix.map_apply, axisBasisMatrix, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  constructor
  · intro h
    have hmem : i ∈ univ.filter (fun j => 0 < Complex.normSq (amplitudes ψ j)) :=
      h.symm ▸ mem_singleton_self i
    have hi : 0 < Complex.normSq (amplitudes ψ i) := (mem_filter.mp hmem).2
    let z := amplitudes ψ i
    have hz : z ≠ 0 := by
      intro hz
      simp [z] at hz
      simp [hz] at hi
    have coeff : amplitudes ψ = fun j => if j = i then z else 0 := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [z]
      · have hn : ¬ (0 < Complex.normSq (amplitudes ψ j)) := fun hp => by
          have hm : j ∈ univ.filter (fun a => 0 < Complex.normSq (amplitudes ψ a)) :=
            mem_filter.mpr ⟨mem_univ _, hp⟩
          exact hj (mem_singleton.mp (h ▸ hm))
        have hzero : Complex.normSq (amplitudes ψ j) = 0 :=
          le_antisymm (le_of_not_gt hn) (Complex.normSq_nonneg _)
        simpa [hj] using Complex.normSq_eq_zero.mp hzero
    refine ⟨z,hz,?_⟩
    rw [← basis_inverse ψ, coeff, only]
  · rintro ⟨z,hz,rfl⟩
    rw [← only z i, coefficient_inverse]
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h : j = i <;> simp [h, Complex.normSq_pos.mpr hz]

end D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
