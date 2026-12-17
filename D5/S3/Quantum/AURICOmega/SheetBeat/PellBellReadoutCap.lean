/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational terminal Bell cross bound for every finite Pell history. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport
import D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap

/-! The normalized Pell fold bounds the finite laboratory Bell score at retention 9 / 10. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap

namespace BlockAlgebra

/-- The block coordinates (P, X, S₊, D, H) in the R552 proof. -/
@[ext] structure Blocks where
  P : ℚ
  X : ℚ
  S : ℚ
  D : ℚ
  H : ℚ

namespace Blocks

def IsPSD (p : Blocks) : Prop :=
  p.X ^ 2 + p.S ^ 2 ≤ p.P ^ 2 ∧ |p.H| ≤ p.D

noncomputable def squared (p : Blocks) : Blocks :=
  ⟨p.P ^ 2 + p.X ^ 2 + p.S ^ 2, 2 * p.P * p.X, 2 * p.P * p.S,
    p.D ^ 2 + p.H ^ 2, 2 * p.D * p.H⟩

def scale (k : ℚ) (p : Blocks) : Blocks :=
  ⟨k * p.P, k * p.X, k * p.S, k * p.D, k * p.H⟩

/-- The trace of the raw square in block coordinates. -/
noncomputable def squareTrace (p : Blocks) : ℚ :=
  2 * (p.P ^ 2 + p.X ^ 2 + p.S ^ 2 + p.D ^ 2 + p.H ^ 2)

noncomputable def normalizedSquare (p : Blocks) : Blocks :=
  p.squared.scale p.squareTrace⁻¹

theorem squared_plus_gap (p : Blocks) :
    p.squared.P ^ 2 - (p.squared.X ^ 2 + p.squared.S ^ 2) =
      (p.P ^ 2 - p.X ^ 2 - p.S ^ 2) ^ 2 := by
  simp only [squared]
  ring

theorem squared_minus_add (p : Blocks) :
    p.squared.D + p.squared.H = (p.D + p.H) ^ 2 := by
  simp only [squared]
  ring

theorem squared_minus_sub (p : Blocks) :
    p.squared.D - p.squared.H = (p.D - p.H) ^ 2 := by
  simp only [squared]
  ring

/-- The raw square establishes both inequalities for any rational input. -/
theorem squared_isPSD (p : Blocks) : p.squared.IsPSD := by
  refine ⟨sub_nonneg.mp ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [squared_plus_gap]
    exact sq_nonneg _
  · have h := sq_nonneg (p.D + p.H)
    rw [← squared_minus_add] at h
    linarith only [h]
  · exact sub_nonneg.mp (by rw [squared_minus_sub]; exact sq_nonneg _)

theorem scale_isPSD {p : Blocks} (hp : p.IsPSD) {k : ℚ} (hk : 0 ≤ k) :
    (p.scale k).IsPSD := by
  unfold IsPSD scale
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [mul_pow, mul_add] using mul_le_mul_of_nonneg_left hp.1 (sq_nonneg k)
  · simpa only [abs_mul, abs_of_nonneg hk] using mul_le_mul_of_nonneg_left hp.2 hk

theorem squareTrace_nonneg (p : Blocks) : 0 ≤ p.squareTrace := by
  unfold squareTrace
  positivity

theorem squareTrace_pos {p : Blocks} (hP : p.P ≠ 0) : 0 < p.squareTrace := by
  have hP2 : 0 < p.P ^ 2 := pow_pos (abs_pos.mpr hP) 2 |>.trans_eq (sq_abs p.P)
  unfold squareTrace
  positivity

theorem normalizedSquare_isPSD (p : Blocks) : p.normalizedSquare.IsPSD :=
  scale_isPSD (squared_isPSD p) (inv_nonneg.mpr p.squareTrace_nonneg)

theorem projective_isPSD {p : Blocks} (hp : p.IsPSD) (hP : 0 < p.P) :
    (p.X / p.P) ^ 2 + (p.S / p.P) ^ 2 ≤ 1 ∧ |p.H / p.P| ≤ p.D / p.P := by
  constructor
  · rw [div_pow, div_pow, ← add_div]
    apply (div_le_iff₀ (sq_pos_of_pos hP)).mpr
    simpa only [one_mul] using hp.1
  · rw [abs_div, abs_of_pos hP]
    exact (div_le_div_iff_of_pos_right hP).mpr hp.2

/-- R552 equation (1) for the normalized square of the last pinched tuple. -/
theorem normalized_square_readout {p : Blocks} (hP : p.P ≠ 0) :
    let U := p.X / p.P
    let V := p.S / p.P
    let J := p.D / p.P
    let L := p.H / p.P
    4 * (p.normalizedSquare.X + p.normalizedSquare.S) =
      4 * (U + V) / (1 + U ^ 2 + V ^ 2 + J ^ 2 + L ^ 2) := by
  have hnorm : 0 < 1 + (p.X / p.P) ^ 2 + (p.S / p.P) ^ 2 +
      (p.D / p.P) ^ 2 + (p.H / p.P) ^ 2 := by positivity
  have hTrace := squareTrace_pos hP
  simp only [normalizedSquare, squared, scale]
  field_simp [hP, hnorm.ne', hTrace.ne']
  unfold squareTrace
  ring

end Blocks
end BlockAlgebra

namespace BlockPropagation

open BlockAlgebra
open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
open D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap

noncomputable section
-- The adapter reads the actual private operations from the prior compiled module.
open private pinch squared scale in Coefficients.step

def blockCoordinates (p : Coefficients) : Blocks :=
  ⟨p.w + p.z, 2 * p.x, p.a + p.b, p.w - p.z, p.a - p.b⟩

def HasBlockPSD (p : Coefficients) : Prop := (blockCoordinates p).IsPSD

/-- The terminal chart uses the coefficients immediately after the last pinch. -/
def pinchedBlocks (c : ℚ) (r : Fin 3) (p : Coefficients) : Blocks :=
  blockCoordinates (pinch c r p)

private theorem blockCoordinates_squared (p : Coefficients) :
    blockCoordinates (squared p) = (blockCoordinates p).squared := by
  ext <;> simp only [blockCoordinates, squared, Blocks.squared] <;> ring

private theorem blockCoordinates_scale (s : ℚ) (p : Coefficients) :
    blockCoordinates (scale s p) = (blockCoordinates p).scale s := by
  ext <;> simp only [blockCoordinates, scale, Blocks.scale] <;> ring

private theorem squareTrace_eq (p : Coefficients) :
    (blockCoordinates p).squareTrace = 4 * (squared p).w := by
  simp only [blockCoordinates, Blocks.squareTrace, squared]
  ring

theorem step_blockCoordinates (c : ℚ) (r : Fin 3) (p : Coefficients) :
    blockCoordinates (p.step c r) = (pinchedBlocks c r p).normalizedSquare := by
  unfold Coefficients.step pinchedBlocks Blocks.normalizedSquare
  rw [blockCoordinates_scale, blockCoordinates_squared, squareTrace_eq]

theorem step_hasBlockPSD (c : ℚ) (r : Fin 3) (p : Coefficients) :
    HasBlockPSD (p.step c r) := by
  unfold HasBlockPSD
  rw [step_blockCoordinates]
  exact Blocks.normalizedSquare_isPSD _

theorem pinchedBlocks_P_pos (r : Fin 3) {c : ℚ} {p : Coefficients}
    (hc : 0 ≤ c) (hw : 0 < p.w) (hz : 0 ≤ p.z) :
    0 < (pinchedBlocks c r p).P := by
  simp only [pinchedBlocks, blockCoordinates, pinch]
  split <;> positivity

theorem step_squareTrace_pos (r : Fin 3) {c : ℚ} {p : Coefficients}
    (hc : 0 ≤ c) (hw : 0 < p.w) (hz : 0 ≤ p.z) :
    0 < (pinchedBlocks c r p).squareTrace :=
  Blocks.squareTrace_pos (pinchedBlocks_P_pos r hc hw hz).ne'

theorem step_w_eq (c : ℚ) (r : Fin 3) {p : Coefficients} (hw : 0 < p.w) :
    (p.step c r).w = 1 / 4 := by
  let q := squared (pinch c r p)
  have hq : 0 < q.w := by
    dsimp [q, squared, pinch]
    positivity
  change (4 * q.w)⁻¹ * q.w = 1 / 4
  field_simp [hq.ne']

/-- The exact normalized matching-cross envelope in the terminal chart. -/
theorem step_readout (r : Fin 3) {c : ℚ} {p : Coefficients}
    (hc : 0 ≤ c) (hw : 0 < p.w) (hz : 0 ≤ p.z) :
    let b := pinchedBlocks c r p
    let U := b.X / b.P
    let V := b.S / b.P
    let J := b.D / b.P
    let L := b.H / b.P
    4 * (2 * (p.step c r).x + ((p.step c r).a + (p.step c r).b)) =
      4 * (U + V) / (1 + U ^ 2 + V ^ 2 + J ^ 2 + L ^ 2) := by
  have hP := pinchedBlocks_P_pos r hc hw hz
  change 4 * ((blockCoordinates (p.step c r)).X + (blockCoordinates (p.step c r)).S) = _
  rw [step_blockCoordinates]
  exact Blocks.normalized_square_readout hP.ne'

end

theorem projective_hasBlockPSD {p : Coefficients} (hp : HasBlockPSD p)
    (hP : 0 < p.w + p.z) :
    let P := p.w + p.z
    (2 * p.x / P) ^ 2 + ((p.a + p.b) / P) ^ 2 ≤ 1 ∧
      |(p.a - p.b) / P| ≤ (p.w - p.z) / P := by
  have h := Blocks.projective_isPSD (p := blockCoordinates p) hp hP
  simpa only [blockCoordinates] using h

theorem foldl_hasBlockPSD (rows : List (Fin 3)) (c : ℚ) {p : Coefficients}
    (hp : HasBlockPSD p) : HasBlockPSD (rows.foldl (fun q r => q.step c r) p) := by
  induction rows generalizing p with
  | nil => exact hp
  | cons r rows ih => exact ih (step_hasBlockPSD c r p)

theorem seed_hasBlockPSD : HasBlockPSD ⟨1 / 4, 1 / 5, 3 / 20, 3 / 20, 1 / 4⟩ := by
  norm_num [HasBlockPSD, blockCoordinates, Blocks.IsPSD]

/-- The native matrix and coefficient folds share the cap and the two block bounds. -/
theorem native_cap_block_foldl (rows : List (Fin 3)) {c : ℚ} {p : Coefficients}
    (hc : 0 < c) (hc1 : c ≤ 1) (he : retentionParameter c ≤ 3743 / 36257)
    (hw : 0 < p.w) (hz : 0 ≤ p.z) (hp : HasCap (137 / 10000) p.chart)
    (hPSD : HasBlockPSD p) :
    let q := rows.foldl (fun q r => q.step c r) p
    rows.foldl (fun Y r => normalizedSquare (frameDephase c r Y)) p.payload = q.payload ∧
      0 < q.w ∧ 0 ≤ q.z ∧ HasCap (137 / 10000) q.chart ∧ HasBlockPSD q := by
  obtain ⟨hfold, hw', hz', hcap⟩ := native_cap_foldl rows hc hc1 he hw hz hp
  exact ⟨hfold, hw', hz', hcap, foldl_hasBlockPSD rows c hPSD⟩

end BlockPropagation

namespace LastRowCertificate


private abbrev bound : ℚ := 14121 / 5000

private theorem centerDisk (u v : ℚ) (hd : u ^ 2 + v ^ 2 ≤ 1) :
    4 * (u + 9 / 10 * v) ≤ bound * (1 + u ^ 2 + (9 / 10 * v) ^ 2) := by
  have h1 := sq_nonneg (9 / 10 * v - 2 / (bound + (3 / 20) / (9 / 10 : ℚ) ^ 2))
  have h2 := sq_nonneg (u - 2 / (bound + 3 / 20))
  have h3 : 0 ≤ (3 / 20 : ℚ) * (1 - u ^ 2 - v ^ 2) := by
    exact mul_nonneg (by norm_num) (by linarith)
  calc
    4 * (u + 9 / 10 * v) ≤ 4 * (u + 9 / 10 * v)
      + (bound + (3 / 20) / (9 / 10 : ℚ) ^ 2) *
          (9 / 10 * v - 2 / (bound + (3 / 20) / (9 / 10 : ℚ) ^ 2)) ^ 2
      + (bound + 3 / 20) * (u - 2 / (bound + 3 / 20)) ^ 2
      + (3 / 20) * (1 - u ^ 2 - v ^ 2) := by
        have h4 := mul_nonneg (by norm_num : 0 ≤ bound + (3 / 20) / (9 / 10 : ℚ) ^ 2) h1
        have h5 := mul_nonneg (by norm_num : 0 ≤ bound + 3 / 20) h2
        exact (le_add_of_nonneg_right h4).trans
          ((le_add_of_nonneg_right h5).trans (le_add_of_nonneg_right h3))
    _ ≤ bound * (1 + u ^ 2 + (9 / 10 * v) ^ 2) := by
      norm_num [bound]
      ring_nf
      linarith

private theorem sideDisk (u v : ℚ) (hd : u ^ 2 + v ^ 2 ≤ 1) :
    4 * (18 / 19 * u + v) ≤
      bound * (1 + (1 / 19 : ℚ) ^ 2 + (18 / 19 * u) ^ 2 + v ^ 2) := by
  let side := (18 / 19 : ℚ)
  let multiplier := (3 / 40 : ℚ)
  have h1 := sq_nonneg (side * u - 2 / (bound + multiplier / side ^ 2))
  have h2 := sq_nonneg (v - 2 / (bound + multiplier))
  have h3 : 0 ≤ multiplier * (1 - u ^ 2 - v ^ 2) := by
    exact mul_nonneg (by norm_num [multiplier]) (by linarith)
  calc
    4 * (18 / 19 * u + v) ≤ 4 * (18 / 19 * u + v)
      + (bound + multiplier / side ^ 2) * (side * u - 2 / (bound + multiplier / side ^ 2)) ^ 2
      + (bound + multiplier) * (v - 2 / (bound + multiplier)) ^ 2
      + multiplier * (1 - u ^ 2 - v ^ 2) := by
        have h4 := mul_nonneg
          (by norm_num [side, multiplier] : 0 ≤ bound + multiplier / side ^ 2) h1
        have h5 := mul_nonneg (by norm_num [multiplier] : 0 ≤ bound + multiplier) h2
        exact (le_add_of_nonneg_right h4).trans
          ((le_add_of_nonneg_right h5).trans (le_add_of_nonneg_right h3))
    _ ≤ bound * (1 + (1 / 19 : ℚ) ^ 2 + (18 / 19 * u) ^ 2 + v ^ 2) := by
      norm_num [side, multiplier, bound]
      ring_nf
      linarith

/-- The center last row satisfies the rational Bell cap on the closed unit disk. -/
theorem centerRow (u v j ell : ℚ) (hd : u ^ 2 + v ^ 2 ≤ 1) :
    4 * (u + 9 / 10 * v) ≤
      bound * (1 + u ^ 2 + (9 / 10 * v) ^ 2 + j ^ 2 + ell ^ 2) := by
  have h := centerDisk u v hd
  have hJ := mul_nonneg (by norm_num : 0 ≤ bound) (sq_nonneg j)
  have hL := mul_nonneg (by norm_num : 0 ≤ bound) (sq_nonneg ell)
  norm_num [bound] at h hJ hL ⊢
  nlinarith only [h, hJ, hL]

/-- Either side last row satisfies the rational Bell cap after clearing its
positive inlet scale. The signed displacement is controlled by the second block. -/
theorem sideRow (u v t ξ ell : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hd : u ^ 2 + v ^ 2 ≤ 1) (hξ : |ξ| ≤ t / 19) :
    4 * (1 + t / 19) * (18 / 19 * u + v + ξ) ≤
      bound * ((1 + t / 19) ^ 2 + (18 / 19 * u) ^ 2
        + (v + ξ) ^ 2 + (1 / 19 + t) ^ 2 + ell ^ 2) := by
  let A := 1 + t / 19
  let y := (18 / 19 : ℚ) * u
  have hDisk := sideDisk u v hd
  change 4 * (y + v) ≤ bound * (1 + (1 / 19 : ℚ) ^ 2 + y ^ 2 + v ^ 2) at hDisk
  change 4 * A * (y + v + ξ) ≤
    bound * (A ^ 2 + y ^ 2 + (v + ξ) ^ 2 + (1 / 19 + t) ^ 2 + ell ^ 2)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hv1 : v ≤ 1 := by nlinarith only [hd, sq_nonneg u, sq_nonneg (v - 1)]
  have huv : u + v ≤ 17 / 12 := by
    nlinarith only [hd, sq_nonneg (u - 3 / 4), sq_nonneg (v - 3 / 4)]
  have hyv : y + v ≤ 3 / 2 := by dsimp [y]; linarith only [hu, huv]
  have hClower : -(4 * A) ≤ 2 * bound * v - 4 * A := by
    norm_num [bound]
    linarith only [hv]
  have hCupper : 2 * bound * v - 4 * A ≤ 4 * A := by
    norm_num [bound]
    linarith only [hv1, hA]
  have hCross : -(4 * A * (t / 19)) ≤ (2 * bound * v - 4 * A) * ξ := by
    have hC : |2 * bound * v - 4 * A| ≤ 4 * A := abs_le.mpr ⟨hClower, hCupper⟩
    have hMul := mul_le_mul hC hξ (abs_nonneg ξ) (show 0 ≤ 4 * A by linarith)
    rw [← abs_mul] at hMul
    exact (abs_le.mp hMul).1
  have hLinear : 0 ≤ (t / 19) * (3 / 2 - (y + v)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hyv)
  have hQuadratic : 0 ≤ (2545901 / 902500 : ℚ) * t ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg t)
  have hShift : 0 ≤ bound * ξ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg ξ)
  have hLast : 0 ≤ bound * ell ^ 2 := mul_nonneg (by norm_num) (sq_nonneg ell)
  dsimp [A] at hCross ⊢
  norm_num [bound] at hDisk hShift hLast ⊢
  nlinarith only [hDisk, hCross, hLinear, hQuadratic, hShift, hLast, ht]


/-- The center certificate bounds the normalized four-arm readout. -/
theorem centerRatio (u v j ell : ℚ) (hd : u ^ 2 + v ^ 2 ≤ 1) :
    4 * (u + 9 / 10 * v) / (1 + u ^ 2 + (9 / 10 * v) ^ 2 + j ^ 2 + ell ^ 2) ≤
      bound := by
  apply (div_le_iff₀ (by positivity)).mpr
  exact centerRow u v j ell hd

/-- The side certificate applies to the exact post-pinch coordinates after
dividing each coordinate by the same positive inlet scale. -/
theorem sideRatio (u v t ξ ell : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hd : u ^ 2 + v ^ 2 ≤ 1) (hξ : |ξ| ≤ t / 19) :
    let A := 1 + t / 19
    let y := (18 / 19 : ℚ) * u
    4 * (y / A + (v + ξ) / A) /
      (1 + (y / A) ^ 2 + ((v + ξ) / A) ^ 2 + ((1 / 19 + t) / A) ^ 2 +
        (ell / A) ^ 2) ≤ bound := by
  dsimp only
  let A := 1 + t / 19
  let y := (18 / 19 : ℚ) * u
  change 4 * (y / A + (v + ξ) / A) /
    (1 + (y / A) ^ 2 + ((v + ξ) / A) ^ 2 + ((1 / 19 + t) / A) ^ 2 +
      (ell / A) ^ 2) ≤ bound
  have hA : 0 < A := by dsimp [A]; positivity
  apply (div_le_iff₀ (by positivity)).mpr
  have h := sideRow u v t ξ ell hu hv ht hd hξ
  change 4 * A * (y + v + ξ) ≤
    bound * (A ^ 2 + y ^ 2 + (v + ξ) ^ 2 + (1 / 19 + t) ^ 2 + ell ^ 2) at h
  calc
    4 * (y / A + (v + ξ) / A) = (4 * A * (y + v + ξ)) / A ^ 2 := by
      field_simp [hA.ne']
      ring
    _ ≤ bound * (A ^ 2 + y ^ 2 + (v + ξ) ^ 2 + (1 / 19 + t) ^ 2 + ell ^ 2) /
        A ^ 2 := (div_le_div_iff_of_pos_right (by positivity)).mpr h
    _ = bound * (1 + (y / A) ^ 2 + ((v + ξ) / A) ^ 2 + ((1 / 19 + t) / A) ^ 2 +
        (ell / A) ^ 2) := by
      field_simp [hA.ne']

end LastRowCertificate

namespace BellTrace

open D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Mat)
open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap


open scoped BigOperators

/-- The signed laboratory Bell axis in the real Pell carrier. -/
def labBell : Mat := square 0 2 + square 2 0 + square 2 1 - square 1 2

set_option maxHeartbeats 2500000 in
-- Expanding the nine axes and four matrix entries uses repeated ring normalization.
/-- The conserved five-coefficient support gives the only possible contributions
to the trace against a linear combination of the frozen nine axes. -/
theorem trace_comb (p : Coefficients) (k : Fin 3 → Fin 3 → ℚ) :
    Matrix.trace (p.payload * comb k) =
      4 * (p.x * (k 2 0 + k 2 1) + p.a * k 0 2 - p.b * k 1 2 + p.z * k 2 2) := by
  simp only [comb, Coefficients.payload, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp [square]
  ring

set_option maxHeartbeats 1000000 in
-- The direct laboratory trace expands four products before ring normalization.
/-- The fixed laboratory Bell readout pairs with the four supported arms. -/
theorem trace_labBell (p : Coefficients) :
    Matrix.trace (p.payload * labBell) = 4 * (2 * p.x + p.a + p.b) := by
  simp [labBell, Coefficients.payload, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_four, square, Matrix.one_apply]
  ring

end BellTrace

namespace CrossEnvelope


/-- An arm shares exactly one coordinate with the cross center. -/
def OnArm (r c i j : Fin 3) : Prop := (r = i ∧ c ≠ j) ∨ (r ≠ i ∧ c = j)

instance (r c i j : Fin 3) : Decidable (OnArm r c i j) := by
  unfold OnArm
  infer_instance

private theorem weighted_le (r c i j : Fin 3) (k : Fin 3 → Fin 3 → ℚ)
    (hk : ∀ i j, |k i j| ≤ 1) (hzero : ∀ i j, ¬ OnArm r c i j → k i j = 0)
    (s : ℚ) (hs : 0 ≤ s) :
    |s * k i j| ≤ if OnArm r c i j then s else 0 := by
  by_cases h : OnArm r c i j
  · simpa only [h, ite_true, abs_mul, abs_of_nonneg hs, mul_one] using
      mul_le_mul_of_nonneg_left (hk i j) hs
  · simp only [h, ite_false, hzero i j h, mul_zero, abs_zero, le_refl]

/-- A unit-weight cross centered on the payload's center reads its four arms.
Other centers can intersect the payload at just two occupied axes. -/
theorem abs_weighted_cross_le (r c : Fin 3) (k : Fin 3 → Fin 3 → ℚ) (x a b z : ℚ)
    (hk : ∀ i j, |k i j| ≤ 1) (hzero : ∀ i j, ¬ OnArm r c i j → k i j = 0)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hx1 : 4 * x ≤ 1) (ha1 : 4 * a ≤ 1) (hb1 : 4 * b ≤ 1) (hz1 : 4 * z ≤ 1) :
    |4 * (x * (k 2 0 + k 2 1) + a * k 0 2 - b * k 1 2 + z * k 2 2)| ≤
      max (4 * (2 * x + a + b)) 2 := by
  have h20 := weighted_le r c 2 0 k hk hzero x hx
  have h21 := weighted_le r c 2 1 k hk hzero x hx
  have h02 := weighted_le r c 0 2 k hk hzero a ha
  have h12 := weighted_le r c 1 2 k hk hzero b hb
  have h22 := weighted_le r c 2 2 k hk hzero z hz
  have htriangle :
      |x * (k 2 0 + k 2 1) + a * k 0 2 - b * k 1 2 + z * k 2 2| ≤
      |x * k 2 0| + |x * k 2 1| + |a * k 0 2| + |b * k 1 2| + |z * k 2 2| := by
    rw [mul_add, sub_eq_add_neg]
    calc
      _ ≤ |x * k 2 0 + x * k 2 1 + a * k 0 2 + -(b * k 1 2)| + |z * k 2 2| := abs_add_le _ _
      _ ≤ _ := by
        rw [← abs_neg (b * k 1 2)]
        gcongr
        apply (abs_add_le _ _).trans
        gcongr
        apply (abs_add_le _ _).trans
        gcongr
        exact abs_add_le _ _
  have hl := le_max_left (4 * (2 * x + a + b)) (2 : ℚ)
  have hr := le_max_right (4 * (2 * x + a + b)) (2 : ℚ)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 4)]
  simp only [abs_mul, abs_of_nonneg hx, abs_of_nonneg ha, abs_of_nonneg hb,
    abs_of_nonneg hz] at htriangle
  fin_cases r <;> fin_cases c <;>
    norm_num [OnArm, Fin.isValue, abs_of_nonneg hx, abs_of_nonneg ha,
      abs_of_nonneg hb, abs_of_nonneg hz] at h20 h21 h02 h12 h22 <;>
    linarith only [h20, h21, h02, h12, h22, htriangle, hx1, ha1, hb1, hz1, hl, hr]

end CrossEnvelope

namespace TerminalRow

open BlockAlgebra BlockPropagation
open D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
open LastRowCertificate


noncomputable section

open private pinch in Coefficients.step

private abbrev c : ℚ := 9 / 10

private def projective (p : Blocks) : Blocks :=
  ⟨1, p.X / p.P, p.S / p.P, p.D / p.P, p.H / p.P⟩

private def center (b : Blocks) : Blocks := ⟨1, b.X, c * b.S, b.D, c * b.H⟩

private def side (sign : ℚ) (b : Blocks) : Blocks :=
  let A := 1 + b.D / 19
  ⟨1, ((18 / 19 : ℚ) * b.X) / A, (b.S + sign * b.H / 19) / A,
    (1 / 19 + b.D) / A, (b.H + sign * b.S / 19) / A⟩

private theorem center_eq (p : Coefficients) :
    projective (pinchedBlocks c 2 p) = center (projective (blockCoordinates p)) := by
  ext <;> simp [projective, pinchedBlocks, blockCoordinates, pinch, center, c] <;> ring

private theorem side_eq (r : Fin 3) (hr : r ≠ 2) (p : Coefficients)
    (hw : 0 < p.w) (hz : 0 ≤ p.z) (ht : 0 ≤ (p.w - p.z) / (p.w + p.z)) :
    projective (pinchedBlocks c r p) =
      side (if r = 0 then 1 else -1) (projective (blockCoordinates p)) := by
  have hP : 0 < p.w + p.z := by positivity
  have hPinch : 0 < p.w + c * p.z := by norm_num [c]; positivity
  have hA : 0 < 1 + ((p.w - p.z) / (p.w + p.z)) / 19 := by positivity
  have hScaled : 0 < p.w * 20 + p.z * 18 := by positivity
  fin_cases r
  · ext <;> simp [projective, pinchedBlocks, blockCoordinates, pinch, side, c] <;>
      field_simp [hP.ne', hPinch.ne', hA.ne'] <;> ring_nf <;>
      field_simp [hScaled.ne'] <;> ring
  · ext <;> simp [projective, pinchedBlocks, blockCoordinates, pinch, side, c] <;>
      field_simp [hP.ne', hPinch.ne', hA.ne'] <;> ring_nf <;>
      field_simp [hScaled.ne'] <;> ring
  · exact (hr rfl).elim

/-- All three possible last rows satisfy the same matching-cross bound. -/
theorem step_matching_bound (r : Fin 3) {p : Coefficients}
    (hw : 0 < p.w) (hz : 0 ≤ p.z) (hx : 0 ≤ p.x) (hS : 0 ≤ p.a + p.b)
    (hPSD : HasBlockPSD p) :
    4 * (2 * (p.step c r).x + ((p.step c r).a + (p.step c r).b)) ≤ 14121 / 5000 := by
  have hP : 0 < p.w + p.z := by positivity
  let b := projective (blockCoordinates p)
  have hDisk : b.X ^ 2 + b.S ^ 2 ≤ 1 := (projective_hasBlockPSD hPSD hP).1
  have hHalf : |b.H| ≤ b.D := (projective_hasBlockPSD hPSD hP).2
  have hu : 0 ≤ b.X := by dsimp [b, projective, blockCoordinates]; positivity
  have hv : 0 ≤ b.S := by dsimp [b, projective, blockCoordinates]; positivity
  have ht : 0 ≤ b.D := (abs_nonneg b.H).trans hHalf
  have h := step_readout r (by norm_num [c] : 0 ≤ c) hw hz
  let z := projective (pinchedBlocks c r p)
  change 4 * (2 * (p.step c r).x + ((p.step c r).a + (p.step c r).b)) =
    4 * (z.X + z.S) / (1 + z.X ^ 2 + z.S ^ 2 + z.D ^ 2 + z.H ^ 2) at h
  rw [h]
  by_cases hr : r = 2
  · subst r
    have hz' : z = center b := center_eq p
    rw [hz']
    exact centerRatio b.X b.S b.D (c * b.H) hDisk
  · have hz' : z = side (if r = 0 then 1 else -1) b := side_eq r hr p hw hz ht
    rw [hz']
    by_cases h0 : r = 0
    · simp only [h0, ite_true, side, one_mul]
      have hξ : |b.H / 19| ≤ b.D / 19 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 19)]
        exact (div_le_div_iff_of_pos_right (by norm_num)).mpr hHalf
      exact sideRatio b.X b.S b.D (b.H / 19) (b.H + b.S / 19) hu hv ht hDisk hξ
    · simp only [h0, ite_false, side, neg_one_mul, neg_div]
      have hξ : |-(b.H / 19)| ≤ b.D / 19 := by
        rw [abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 19)]
        exact (div_le_div_iff_of_pos_right (by norm_num)).mpr hHalf
      exact sideRatio b.X b.S b.D (-(b.H / 19)) (b.H + -(b.S / 19)) hu hv ht hDisk hξ

end

end TerminalRow


open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
open BellTrace
open CrossEnvelope
open BlockAlgebra BlockPropagation TerminalRow


noncomputable section

private abbrev c : ℚ := 9 / 10
private def seed : Coefficients := ⟨1 / 4, 1 / 5, 3 / 20, 3 / 20, 1 / 4⟩

private theorem chartPositive {p : Coefficients} (hw : 0 < p.w) (hz : 0 ≤ p.z)
    (hp : HasCap (137 / 10000) p.chart) : 0 < p.x ∧ 0 < p.a ∧ 0 < p.b := by
  have hP : 0 < p.w + p.z := by positivity
  have hx := (div_pos_iff_of_pos_right hP).mp hp.1
  have hab := positiveSideCoefficients (by norm_num) hP hp
  exact ⟨by linarith [hx], hab.1, hab.2⟩

private theorem coefficientCaps {p : Coefficients} (hw : p.w = 1 / 4)
    (hx : 0 ≤ p.x) (ha : 0 ≤ p.a) (hb : 0 ≤ p.b) (hz : 0 ≤ p.z)
    (hp : HasBlockPSD p) :
    4 * p.x ≤ 1 ∧ 4 * p.a ≤ 1 ∧ 4 * p.b ≤ 1 ∧ 4 * p.z ≤ 1 := by
  obtain ⟨hDisk, hBand⟩ := hp
  change (2 * p.x) ^ 2 + (p.a + p.b) ^ 2 ≤ (p.w + p.z) ^ 2 at hDisk
  change |p.a - p.b| ≤ p.w - p.z at hBand
  have hab := abs_le.mp hBand
  have hwpos : 0 < p.w := by linarith
  have hxP : 2 * p.x ≤ p.w + p.z := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < 2 * p.x + (p.w + p.z) by positivity)
    nlinarith only [hDisk, sq_nonneg (p.a + p.b), hprod]
  have hSP : p.a + p.b ≤ p.w + p.z := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < p.a + p.b + (p.w + p.z) by positivity)
    nlinarith only [hDisk, sq_nonneg (2 * p.x), hprod]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [hw, hxP, hSP, hab.1, hab.2, abs_nonneg (p.a - p.b), hBand]

/-- Every finite chronological comoving Pell history at retention 9 / 10
obeys the bound against every unit-weight signed cross. -/
private theorem native_cross_bound_coefficients (rows : List (Fin 3)) (r s : Fin 3)
    (k : Fin 3 → Fin 3 → ℚ)
    (hk : ∀ i j, |k i j| ≤ 1) (hzero : ∀ i j, ¬ OnArm r s i j → k i j = 0) :
    |Matrix.trace ((rows.foldl (fun Y row => normalizedSquare (frameDephase c row Y))
      seed.payload) * comb k)| ≤ 14121 / 5000 := by
  have hc : 0 < c := by norm_num [c]
  have hc1 : c ≤ 1 := by norm_num [c]
  have he : retentionParameter c ≤ 3743 / 36257 := by norm_num [retentionParameter, c]
  have hw : 0 < seed.w := by norm_num [seed]
  have hz : 0 ≤ seed.z := by norm_num [seed]
  have hcap : HasCap (137 / 10000) seed.chart := by
    norm_num [HasCap, Coefficients.chart, seed]
  have hPSD : HasBlockPSD seed := seed_hasBlockPSD
  rcases List.eq_nil_or_concat' rows with hnil | ⟨earlier, row, happ⟩
  · subst rows
    rw [List.foldl_nil, trace_comb]
    refine (abs_weighted_cross_le r s k seed.x seed.a seed.b seed.z hk hzero
      (by norm_num [seed]) (by norm_num [seed]) (by norm_num [seed]) (by norm_num [seed])
      (by norm_num [seed]) (by norm_num [seed]) (by norm_num [seed]) (by norm_num [seed])).trans ?_
    norm_num [seed, max_def]
  · subst rows
    let p := earlier.foldl (fun q row => q.step c row) seed
    have hp := native_cap_block_foldl earlier hc hc1 he hw hz hcap hPSD
    change _ = p.payload ∧ 0 < p.w ∧ 0 ≤ p.z ∧
      HasCap (137 / 10000) p.chart ∧ HasBlockPSD p at hp
    obtain ⟨hmat, hwP, hzP, hcapP, hpsdP⟩ := hp
    obtain ⟨hxP, haP, hbP⟩ := chartPositive hwP hzP hcapP
    have hread := step_matching_bound row hwP hzP hxP.le (by positivity) hpsdP
    have hstep := native_cap_block_foldl [row] hc hc1 he hwP hzP hcapP hpsdP
    simp only [List.foldl_cons, List.foldl_nil] at hstep
    obtain ⟨hmatF, hwF, hzF, hcapF, hpsdF⟩ := hstep
    obtain ⟨hxF, haF, hbF⟩ := chartPositive hwF hzF hcapF
    obtain ⟨hcX, hcA, hcB, hcZ⟩ :=
      coefficientCaps (step_w_eq c row hwP) hxF.le haF.le hbF.le hzF hpsdF
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hmat, hmatF, trace_comb]
    refine (abs_weighted_cross_le r s k (p.step c row).x (p.step c row).a
      (p.step c row).b (p.step c row).z hk hzero hxF.le haF.le hbF.le hzF hcX hcA hcB hcZ).trans ?_
    exact max_le (by linarith only [hread]) (by norm_num)

/-- Every finite chronological Pell word at retention 9 / 10 bounds the trace
against a cross with unit-bounded weights. The input is the fixed trace-one
outer product of (2, 1, 1, −2) divided by ten. -/
theorem native_cross_bound (rows : List (Fin 3)) (r s : Fin 3) (k : Fin 3 → Fin 3 → ℚ)
    (hk : ∀ i j, |k i j| ≤ 1)
    (hzero : ∀ i j, ¬ CrossEnvelope.OnArm r s i j → k i j = 0) :
    |Matrix.trace ((rows.foldl (fun Y row => normalizedSquare (frameDephase c row Y))
      (fun i j : Fin 4 => (![(2 : ℚ), 1, 1, -2] i) * (![(2 : ℚ), 1, 1, -2] j) / 10))
      * comb k)| ≤ 14121 / 5000 := by
  have hseed : seed.payload =
      (fun i j : Fin 4 => (![(2 : ℚ), 1, 1, -2] i) * (![(2 : ℚ), 1, 1, -2] j) / 10) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [← hseed]
  exact native_cross_bound_coefficients rows r s k hk hzero

end

end D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap.Transport

open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
open D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap
open scoped Matrix


private def laboratorySigns (i j : Fin 3) : Bool := decide (i = 1 ∧ j = 2)

private theorem bell_signedCross : BellTrace.labBell = signedCross 2 2 laboratorySigns := by
  simp [BellTrace.labBell, signedCross, comb, crossCoeff, laboratorySigns,
    crossSign, Fin.sum_univ_three]
  abel

/-- Every product of native gates gives a terminal pullback to which
the fixed-seed Pell trace bound applies. -/
theorem terminalGateProduct_bound (rows : List (Fin 3)) (gs : List (Fin 64)) :
    let Gamma := gateProduct gs
    let Y := rows.foldl (fun Y row => normalizedSquare (frameDephase (9 / 10) row Y))
      (fun i j : Fin 4 => (![(2 : ℚ), 1, 1, -2] i) * (![(2 : ℚ), 1, 1, -2] j) / 10)
    |Matrix.trace (Y * (Gammaᵀ * BellTrace.labBell * Gamma))| ≤ 14121 / 5000 := by
  dsimp only
  rw [bell_signedCross, gateProduct_signedCross]
  unfold signedCross
  apply native_cross_bound
  · intro i j
    unfold crossCoeff
    split
    · unfold crossSign
      split <;> norm_num
    · norm_num
  · intro i j h
    unfold crossCoeff
    apply ite_eq_right
    intro hArm
    apply h
    rcases hArm with hL | hR
    · exact Or.inl ⟨hL.1.symm, fun he => hL.2 he.symm⟩
    · exact Or.inr ⟨fun he => hR.1 he.symm, hR.2.symm⟩

end D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap.Transport

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap

open RationalLabTransfer
open Transport


noncomputable section

/-- The definite-sheet Pell laboratory input. -/
def laboratorySeed : Mat :=
  fun i j : Fin 4 => (![(2 : ℚ), 1, 1, -2] i) * (![(2 : ℚ), 1, 1, -2] j) / 10

private theorem sameBell : laboratoryBell = BellTrace.labBell := by
  unfold laboratoryBell BellTrace.labBell
  abel

/-- The fixed four-setting laboratory Bell score is bounded for every finite
native gate list at shared rational retention 9 / 10, including the empty list. -/
theorem laboratory_bound (gs : List (Fin 64)) :
    |(laboratoryFold (9 / 10) gs laboratorySeed * laboratoryBell).trace| ≤ 14121 / 5000 := by
  rw [PellLaboratoryTransport.terminal_trace, sameBell]
  exact terminalGateProduct_bound (chronologicalRows gs) gs.reverse

theorem realLaboratory_bound (gs : List (Fin 64)) :
    |(LabelledQubit.Laboratory.laboratoryFold (9 / 10) gs (castMat laboratorySeed) *
      LabelledQubit.Laboratory.laboratoryBell).trace| ≤ (14121 / 5000 : ℝ) := by
  rw [← show castMat (laboratoryFold (9 / 10) gs laboratorySeed) =
    LabelledQubit.Laboratory.laboratoryFold (9 / 10) gs (castMat laboratorySeed) by
      simpa using cast_laboratoryFold (9 / 10) gs laboratorySeed,
    ← cast_laboratoryBell, ← map_mul]
  have castTr (A : Mat) : (castMat A).trace = ((A.trace : ℚ) : ℝ) := by
    simp [Matrix.trace, Matrix.diag, castMat]
  rw [castTr]
  have h : ((|(laboratoryFold (9 / 10) gs laboratorySeed * laboratoryBell).trace| : ℚ) : ℝ) ≤
      ((14121 / 5000 : ℚ) : ℝ) := Rat.cast_le.mpr (laboratory_bound gs)
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using h

end

end D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap
