/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/TwoLevelNormalizedSquareControl
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/TwoLevelNormalizedSquareControl
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sector purity bounds the real two-level readout after a normalized-square update. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (retainMatrix nextMatrix retainMatrix_apply)

abbrev Frame (ι : Type*) := Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ

noncomputable def zReadout {ι : Type*} [Fintype ι] (A : Frame ι) : ℝ :=
  (∑ i, A (0, i) (0, i)) - ∑ i, A (1, i) (1, i)

def sector {ι : Type*} (A : Frame ι) (b : Fin 2) : Matrix ι ι ℝ :=
  A.submatrix (fun i => (b, i)) (fun i => (b, i))

private noncomputable def offEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Frame ι) (b : Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, A (b, i) (b, j) ^ 2

private noncomputable def crossEnergy {ι : Type*} [Fintype ι] (A : Frame ι) : ℝ :=
  ∑ i, ∑ j, A (0, i) (1, j) ^ 2

private theorem retain_symm {ι : Type*} [DecidableEq ι] (c : ℝ) {A : Frame ι}
    (hA : ∀ i j, A j i = A i j) (i j : Fin 2 × ι) :
    retainMatrix c A j i = retainMatrix c A i j := by
  rw [retainMatrix_apply, retainMatrix_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h, hA i j]

private theorem sector_square_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Frame ι} (hA : ∀ i j, A j i = A i j) {a : ℝ} (hdiag : ∀ i, A i i = a)
    (b : Fin 2) :
    (sector A b * sector A b).trace =
      (Fintype.card ι : ℝ) * a ^ 2 + offEnergy A b := by
  calc
    _ = ∑ i, ∑ j, A (b, i) (b, j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sector, Matrix.submatrix_apply]
      simp only [hA, ← pow_two]
    _ = ∑ i, (a ^ 2 + ∑ j ∈ Finset.univ.erase i, A (b, i) (b, j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag, add_comm]
    _ = _ := by
      simp only [offEnergy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem within_retained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Frame ι) {a : ℝ} (hdiag : ∀ i, A i i = a) (b : Fin 2) :
    (∑ i, ∑ j, retainMatrix c A (b, i) (b, j) ^ 2) =
      (Fintype.card ι : ℝ) * a ^ 2 + c ^ 2 * offEnergy A b := by
  calc
    _ = ∑ i, (a ^ 2 + c ^ 2 * ∑ j ∈ Finset.univ.erase i, A (b, i) (b, j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [retainMatrix_apply, ite_eq_left rfl, hdiag, add_comm]
      rw [Finset.mul_sum]
      refine congrArg (a ^ 2 + ·) (Finset.sum_congr rfl fun j hj => ?_)
      have hij : (b, i) ≠ (b, j) :=
        fun h => (Finset.mem_erase.mp hj).1 ((congrArg Prod.snd h).symm)
      rw [retainMatrix_apply, ite_eq_right hij, mul_pow]
    _ = _ := by
      simp only [offEnergy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.mul_sum]

private theorem cross_retained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Frame ι) :
    (∑ i, ∑ j, retainMatrix c A (0, i) (1, j) ^ 2) = c ^ 2 * crossEnergy A := by
  simp only [crossEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : ((0 : Fin 2), i) ≠ (1, j) := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
  rw [retainMatrix_apply, ite_eq_right hij, mul_pow]

private theorem zReadout_nextFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (hA : ∀ i j, A j i = A i j)
    {a : ℝ} (hdiag : ∀ i, A i i = a) :
    zReadout (nextMatrix c A) =
      c ^ 2 * (offEnergy A 0 - offEnergy A 1) /
        (2 * (Fintype.card ι : ℝ) * a ^ 2 +
          c ^ 2 * (offEnergy A 0 + offEnergy A 1 + 2 * crossEnergy A)) := by
  let R := retainMatrix c A
  let S := R * R
  have hsector (b : Fin 2) :
      (∑ i, S (b, i) (b, i)) =
        (∑ i, ∑ j, R (b, i) (0, j) ^ 2) + ∑ i, ∑ j, R (b, i) (1, j) ^ 2 := by
    simp only [S, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
    simp only [R, retain_symm c hA, ← pow_two]
  have hcross : (∑ i, ∑ j, R (1, i) (0, j) ^ 2) = ∑ i, ∑ j, R (0, i) (1, j) ^ 2 := by
    rw [Finset.sum_comm]
    simp only [R, retain_symm c hA (0, _) (1, _)]
  have h0 := hsector 0
  have h1 := hsector 1
  simp only [R, within_retained c A hdiag, cross_retained c A] at h0
  rw [hcross] at h1
  simp only [R, within_retained c A hdiag, cross_retained c A] at h1
  have ht : S.trace =
      2 * (Fintype.card ι : ℝ) * a ^ 2 +
        c ^ 2 * (offEnergy A 0 + offEnergy A 1 + 2 * crossEnergy A) := by
    rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.diag_apply]
    rw [h0, h1]
    ring
  change zReadout (S.trace⁻¹ • S) = _
  simp only [zReadout, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← mul_sub, h0, h1]
  rw [div_eq_inv_mul, ← ht]
  congr 1
  ring

private theorem abs_energy_ratio_le (c baseline cap p q e : ℝ)
    (hd : 0 < baseline) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hpmax : p ≤ cap) (hqmax : q ≤ cap) :
    |c ^ 2 * (p - q) / (baseline + c ^ 2 * (p + q + e))| ≤
      c ^ 2 * cap / (baseline + c ^ 2 * cap) := by
  have hcap : 0 ≤ cap := hp.trans hpmax
  have hpos : 0 < baseline + c ^ 2 * (p + q + e) := by positivity
  have hpos' : 0 < baseline + c ^ 2 * cap := by positivity
  have hmax : |p - q| ≤ cap := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : |p - q| ≤ p + q + e := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_of_pos hpos, abs_mul, abs_of_nonneg (sq_nonneg c)]
  apply (div_le_div_iff₀ hpos hpos').2
  calc
    c ^ 2 * |p - q| * (baseline + c ^ 2 * cap) =
        c ^ 2 * baseline * |p - q| + c ^ 2 * (c ^ 2 * cap) * |p - q| := by ring
    _ ≤ c ^ 2 * baseline * cap + c ^ 2 * (c ^ 2 * cap) * (p + q + e) :=
      add_le_add (mul_le_mul_of_nonneg_left hmax (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by ring

private theorem within_off_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Frame ι) (b : Fin 2) : 0 ≤ offEnergy A b := by
  unfold offEnergy
  positivity

/-- A bound on the purity of both conditional blocks gives a sharp-form bound
on the normalized-square control readout. The same formula yields the endpoint
if one block reaches that purity and the other is uniform. -/
theorem next_z_bounded_by_sector_purity {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (hA : A.PosSemidef)
    {a U : ℝ} (ha : 0 < a) (hdiag : ∀ i, A i i = a)
    (hcap : ∀ b, (sector A b * sector A b).trace ≤ U) :
    let baseEnergy := (Fintype.card ι : ℝ) * a ^ 2
    let radius := c ^ 2 * (U - baseEnergy) / (2 * baseEnergy + c ^ 2 * (U - baseEnergy))
    let readout := zReadout (nextMatrix c A)
    |readout| ≤ radius ∧
      ((sector A 0 * sector A 0).trace = U →
        sector A 1 = a • (1 : Matrix ι ι ℝ) →
        (∀ i j, A (0, i) (1, j) = 0) → readout = radius) := by
  let baseEnergy := (Fintype.card ι : ℝ) * a ^ 2
  have hb : 0 < baseEnergy := by positivity
  have hs (i j : Fin 2 × ι) : A j i = A i j := by simpa using hA.isHermitian.apply i j
  have hOff (b : Fin 2) : offEnergy A b ≤ U - baseEnergy := by
    have h := hcap b
    rw [sector_square_trace hs hdiag b] at h
    exact le_sub_iff_add_le'.2 h
  have hCross : 0 ≤ 2 * crossEnergy A := by
    unfold crossEnergy
    positivity
  dsimp only
  rw [zReadout_nextFrame c hs hdiag]
  rw [show 2 * (Fintype.card ι : ℝ) * a ^ 2 = 2 * baseEnergy by
    dsimp [baseEnergy]
    ring]
  constructor
  · exact abs_energy_ratio_le c (2 * baseEnergy) (U - baseEnergy)
      (offEnergy A 0) (offEnergy A 1) (2 * crossEnergy A) (by positivity)
      (within_off_nonneg A 0) (within_off_nonneg A 1) hCross (hOff 0) (hOff 1)
  · intro h0 h1 hc
    have hE0 : offEnergy A 0 = U - baseEnergy := by
      rw [sector_square_trace hs hdiag 0] at h0
      change baseEnergy + offEnergy A 0 = U at h0
      linarith
    have hE1 : offEnergy A 1 = 0 := by
      unfold offEnergy
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      have opposite : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have h := congrFun (congrFun h1 i) j
      have hoff : A (1, i) (1, j) = 0 := by
        simpa [sector, Matrix.one_apply, opposite] using h
      simp [hoff]
    have hEcross : crossEnergy A = 0 := by simp [crossEnergy, hc]
    simp [hE0, hE1, hEcross, baseEnergy]

def localLift {ι : Type*} [DecidableEq ι] (O : Matrix (Fin 2) (Fin 2) ℝ) :
    Frame ι := O ⊗ₖ (1 : Matrix ι ι ℝ)

theorem localLift_transpose {ι : Type*} [DecidableEq ι]
    (O : Matrix (Fin 2) (Fin 2) ℝ) :
    let lifted := localLift (ι := ι) O
    liftedᵀ = localLift Oᵀ := by
  dsimp only
  unfold localLift
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

theorem localLift_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    let lifted := localLift (ι := ι) O
    lifted * liftedᵀ = 1 := by
  dsimp only
  rw [localLift_transpose]
  unfold localLift
  rw [← Matrix.mul_kronecker_mul, hO, Matrix.mul_one, Matrix.one_kronecker_one]

noncomputable def contract {ι : Type*} [Fintype ι] (A : Frame ι) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun b d => ∑ w, A (b, w) (d, w)

private theorem contract_mul_localLift {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Frame ι)
    (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract (A * localLift O) = contract A * O := by
  classical
  ext b d
  simp only [contract, localLift, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem contract_localLift_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Frame ι)
    (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract (localLift O * A) = O * contract A := by
  classical
  ext b d
  simp only [contract, localLift, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- A first-site congruence commutes with tracing out the other sites. -/
private theorem contract_local_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Frame ι) (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract (localLift O * A * (localLift O)ᵀ) = O * contract A * Oᵀ := by
  rw [localLift_transpose, contract_mul_localLift, contract_localLift_mul]

private theorem retain_eq_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} {a : ℝ} (hA : ∀ i, A i i = a) :
    retainMatrix c A = c • A + ((1 - c) * a) • 1 := by
  have hD : diagonal A.diag = a • (1 : Frame ι) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.one_apply, hA, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  rw [retainMatrix, hD, smul_smul]

private theorem retain_local_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1)
    {a : ℝ} (hA : ∀ i, A i i = a)
    (hrot : ∀ i : Fin 2 × ι, ((localLift O * A * (localLift O)ᵀ : Frame ι) i i = a)) :
    retainMatrix c (localLift O * A * (localLift O)ᵀ) =
      localLift O * retainMatrix c A * (localLift O)ᵀ := by
  rw [retain_eq_of_diag c hrot, retain_eq_of_diag c hA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    localLift_mul_transpose O hO]

/-- On the flat product-statistics fiber, the normalized-square update is equivariant
under first-site orthogonal changes, for every real retention parameter. -/
private theorem nextFrame_local_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1)
    {a : ℝ} (hA : ∀ i, A i i = a)
    (hrot : ∀ i : Fin 2 × ι, ((localLift O * A * (localLift O)ᵀ : Frame ι) i i = a)) :
    nextMatrix c (localLift O * A * (localLift O)ᵀ) =
      localLift O * nextMatrix c A * (localLift O)ᵀ := by
  let L : Frame ι := localLift O
  let R := retainMatrix c A
  have hL : Lᵀ * L = 1 := mul_eq_one_comm.mp (localLift_mul_transpose O hO)
  have hsquare : (L * R * Lᵀ) * (L * R * Lᵀ) = L * (R * R) * Lᵀ := by
    calc
      _ = L * (R * ((Lᵀ * L) * R)) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hL, Matrix.one_mul]
  have htrace : (L * (R * R) * Lᵀ).trace = (R * R).trace := by
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  unfold nextMatrix
  rw [retain_local_conj c O hO hA hrot]
  change ((L * R * Lᵀ) * (L * R * Lᵀ)).trace⁻¹ • ((L * R * Lᵀ) * (L * R * Lᵀ)) =
    L * ((R * R).trace⁻¹ • (R * R)) * Lᵀ
  rw [hsquare, htrace, Matrix.mul_smul, Matrix.smul_mul]

/-- The updated one-rebit reduced matrix conjugates by the original two-dimensional matrix. -/
theorem contract_nextFrame_local_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1)
    {a : ℝ} (hA : ∀ i, A i i = a)
    (hrot : ∀ i : Fin 2 × ι, ((localLift O * A * (localLift O)ᵀ : Frame ι) i i = a)) :
    let readout := fun M : Frame ι =>
      contract (nextMatrix c (localLift O * M * (localLift O)ᵀ))
    readout A = O * contract (nextMatrix c A) * Oᵀ := by
  dsimp only
  rw [nextFrame_local_conj c O hO hA hrot, contract_local_conj]

def rotation (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![s, -t; t, s]

theorem rotation_orthogonal (s t : ℝ) (hn : s^2+t^2=1) :
    let R := rotation s t
    R * Rᵀ = 1 := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

def xComponent (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 1 + M 1 0
def zComponent (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0 - M 1 1

theorem rotate_x (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    let readout := fun A => xComponent (rotation s t * A * (rotation s t)ᵀ)
    readout M = (s^2-t^2) * xComponent M + (2*s*t) * zComponent M := by
  dsimp only
  simp [rotation, xComponent, zComponent, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  ring

theorem rotate_z (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    let readout := fun A => zComponent (rotation s t * A * (rotation s t)ᵀ)
    readout M = (s^2-t^2) * zComponent M - (2*s*t) * xComponent M := by
  dsimp only
  simp [rotation, xComponent, zComponent, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  ring

def mix {ι : Type*} [DecidableEq ι] (t a : ℝ) (A : Frame ι) :
    Frame ι := t • A + (1 - t) • (a • 1)

private theorem mix_retain {ι : Type*} [DecidableEq ι]
    (c t a : ℝ) {A : Frame ι} (ha : ∀ i, A i i = a) :
    retainMatrix c (mix t a A) = retainMatrix (c*t) A := by
  ext i j
  simp only [retainMatrix_apply, mix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, ha]
  by_cases h : i = j <;> simp [h] <;> ring

theorem next_mix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c t a : ℝ) {A : Frame ι} (ha : ∀ i, A i i = a) :
    let readout := nextMatrix c (mix t a A)
    readout = nextMatrix (c*t) A := by
  dsimp only
  unfold nextMatrix
  rw [mix_retain c t a ha]

private theorem next_cross_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι}
    (h : ∀ i j : Fin 2 × ι, i.1 ≠ j.1 → A i j = 0)
    (i j : Fin 2 × ι) (hij : i.1 ≠ j.1) :
    nextMatrix c A i j = 0 := by
  let R := retainMatrix c A
  have hR (u v : Fin 2 × ι) (hne : u.1 ≠ v.1) : R u v = 0 := by
    have hpair : u ≠ v := fun e => hne (congrArg Prod.fst e)
    simp [R, retainMatrix_apply, hpair, h u v hne]
  have hS : (R * R) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : i.1 = k.1
    · have hk : k.1 ≠ j.1 := fun hh => hij (e.trans hh)
      rw [hR k j hk, mul_zero]
    · rw [hR i k e, zero_mul]
  change (((R*R).trace)⁻¹ • (R*R)) i j = _
  simp [hS]

theorem next_x_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (h : ∀ i j : Fin 2 × ι, i.1 ≠ j.1 → A i j = 0) :
    let readout := xComponent (contract (nextMatrix c A))
    readout = 0 := by
  dsimp only
  simp only [xComponent, contract]
  have hne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have hplus (i : ι) := next_cross_eq_zero c h (0,i) (1,i) hne
  have hminus (i : ι) := next_cross_eq_zero c h (1,i) (0,i) hne.symm
  simp [hplus, hminus]

/-- The positive control-axis readout can take every value up to the endpoint
as retention changes from zero to a fixed final value. -/
theorem interpolated_ratio (c d cap : ℝ) (hd : 0 < d) (hcap : 0 ≤ cap)
    (r : ℝ) (hr : r ∈ Set.Icc 0 (c^2 * cap / (d + c^2 * cap))) :
    let readout := fun t => (c*t)^2 * cap / (d + (c*t)^2 * cap)
    ∃ t ∈ Set.Icc (0 : ℝ) 1, readout t = r := by
  dsimp only
  let s := c^2 * cap
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg c) hcap
  have hds : 0 < d + s := add_pos_of_pos_of_nonneg hd hs
  have hmax : r ≤ s / (d + s) := hr.2
  have hlt : r < 1 := hmax.trans_lt ((div_lt_iff₀ hds).2 (by linarith))
  have hr0 := hr.1
  by_cases hz : s = 0
  · have hrz : r = 0 := le_antisymm (by simpa [hz] using hmax) hr0
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hrz]⟩
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
    have hpos : 0 < s * (1-r) := mul_pos hs' (sub_pos.mpr hlt)
    let q := d*r/(s*(1-r))
    have hq : 0 ≤ q := div_nonneg (mul_nonneg hd.le hr0) hpos.le
    have hq1 : q ≤ 1 := by
      have h := (le_div_iff₀ hds).1 hmax
      apply (div_le_iff₀ hpos).2
      nlinarith
    let t := Real.sqrt q
    have ht : t^2 = q := Real.sq_sqrt hq
    have ht0 : 0 ≤ t := Real.sqrt_nonneg q
    have ht1 : t ≤ 1 := by nlinarith
    refine ⟨t, ⟨ht0,ht1⟩, ?_⟩
    have hst : (c*t)^2*cap = s*q := by
      rw [mul_pow, ht]
      dsimp [s]
      ring
    have hsq : s*q = d*r / (1-r) := by
      dsimp [q]
      field_simp
    rw [hst, hsq]
    have hd' : 0 < d + d*r/(1-r) := by positivity
    apply (div_eq_iff hd'.ne').2
    field_simp
    ring

private theorem real_rotation_for_axis (x z : ℝ) (hzx : x^2+z^2=1) :
    ∃ s t : ℝ, s^2+t^2=1 ∧ 2*s*t=x ∧ s^2-t^2=z := by
  have hzmin : -1 ≤ z := by nlinarith
  by_cases h : z = -1
  · have hx0 : x = 0 := by rw [h] at hzx; nlinarith
    exact ⟨0, 1, by norm_num, by simp [hx0], by simp [h]⟩
  · have hlt : 0 < (1+z)/2 := by
      have hz' := lt_of_le_of_ne hzmin (Ne.symm h)
      linarith
    let s := Real.sqrt ((1+z)/2)
    have hs2 : s^2=(1+z)/2 := Real.sq_sqrt hlt.le
    have hs : 0<s := Real.sqrt_pos.2 hlt
    let t := x/(2*s)
    have hst : 2*s*t=x := by
      dsimp [t]
      field_simp
    have ht2 : t^2=(1-z)/2 := by
      have hd : (2*s)^2 ≠ 0 := by positivity
      show (x/(2*s))^2 = _
      rw [div_pow]
      apply (div_eq_iff hd).2
      rw [mul_pow, hs2]
      nlinarith
    exact ⟨s, t, by linarith, hst, by linarith⟩


private theorem realize_axis (x z r : ℝ) (hr : 0 < r) (h : r^2 = x^2+z^2) :
    ∃ s t : ℝ, s^2+t^2=1 ∧ 2*s*t=x/r ∧ s^2-t^2=z/r := by
  apply real_rotation_for_axis
  rw [div_pow, div_pow, ← add_div, ← h, div_self (pow_ne_zero _ hr.ne')]

/-- A real two-coordinate reading has a closed disk as its attainable set if its
state domain is rotation invariant, its vertical reading is bounded, and every
radius is already attained along the positive vertical axis. -/
theorem reaches_iff_disk {α : Type*} (domain : Set α) (x z : α → ℝ)
    (rotate : ℝ → ℝ → α → α) {R : ℝ} (hR : 0 ≤ R)
    (rotation_law : ∀ s t a, s^2+t^2=1 → a ∈ domain →
      let b := rotate s t a
      b ∈ domain ∧ x b = (s^2-t^2) * x a + (2*s*t) * z a ∧
        z b = (s^2-t^2) * z a - (2*s*t) * x a)
    (vertical_cap : ∀ a ∈ domain, |z a| ≤ R)
    (vertical_attainment : ∀ r ∈ Set.Icc 0 R,
      ∃ a ∈ domain, x a = 0 ∧ z a = r)
    (u v : ℝ) :
    let readout := fun a => (x a, z a)
    (∃ a ∈ domain, (readout a).1 = u ∧ (readout a).2 = v) ↔ u^2+v^2 ≤ R^2 := by
  dsimp only
  let r := Real.sqrt (u^2+v^2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=u^2+v^2 := Real.sq_sqrt (by positivity)
  constructor
  · rintro ⟨a, ha, hxa, hza⟩
    by_cases hr : r = 0
    · nlinarith [sq_nonneg R]
    have hrpos := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hsigned : r^2=(-u)^2+v^2 := by rw [neg_sq, hr2]
    obtain ⟨s,t,hn,hs,ht⟩ := realize_axis (-u) v r hrpos hsigned
    obtain ⟨hb, _, hzb⟩ := rotation_law s t a hn ha
    have hread : z (rotate s t a) = r := by
      rw [hzb, hxa, hza, hs, ht]
      field_simp
      nlinarith
    have hbound := vertical_cap (rotate s t a) hb
    rw [hread, abs_of_nonneg hr0] at hbound
    nlinarith
  · intro h
    have hrbound : r ≤ R := by nlinarith
    obtain ⟨a, ha, hxa, hza⟩ := vertical_attainment r ⟨hr0, hrbound⟩
    by_cases hr : r = 0
    · have hu0 : u=0 := by nlinarith [sq_nonneg v]
      have hv0 : v=0 := by nlinarith [sq_nonneg u]
      exact ⟨a, ha, hxa.trans hu0.symm, hza.trans (hr.trans hv0.symm)⟩
    have hrpos := lt_of_le_of_ne hr0 (Ne.symm hr)
    obtain ⟨s,t,hn,hs,ht⟩ := realize_axis u v r hrpos hr2
    obtain ⟨hb, hxb, hzb⟩ := rotation_law s t a hn ha
    refine ⟨rotate s t a, hb, ?_, ?_⟩
    · rw [hxb, hxa, hza, hs]
      field_simp
      ring
    · rw [hzb, hxa, hza, ht]
      field_simp
      ring

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
