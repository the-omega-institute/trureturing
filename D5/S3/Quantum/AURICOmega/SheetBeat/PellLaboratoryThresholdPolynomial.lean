/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryThresholdPolynomial
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryThresholdPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite Pell threshold hit implies divisibility of one signed integer polynomial. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial

open Matrix Polynomial
open scoped Matrix
open LabelledQubit.Laboratory (beatMatrix laboratoryBell)
open LaboratoryKernelWeight (lastPinch pinch)
open PellLaboratoryBellGap (projectiveFold score score_sq_eq_threshold_iff)

open private gateTable gate_eq_table from
  D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open private seedVector bell_entries from
  D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap

noncomputable section

private abbrev IntMat := Matrix (Fin 4) (Fin 4) ℤ
private abbrev PolyMat := Matrix (Fin 4) (Fin 4) (Polynomial ℤ)
private abbrev constant := (Polynomial.C : ℤ →+* Polynomial ℤ)
private abbrev evaluate (c : ℝ) := Polynomial.eval₂RingHom (Int.castRingHom ℝ) c

private def doubledGate (g : Fin 64) : IntMat :=
  fun i j => (2 * gateTable g i j).num

set_option maxRecDepth 8192 in
private theorem doubledGate_den : ∀ (g : Fin 64) (i j : Fin 4),
    (2 * gateTable g i j).den = 1 := by
  decide +kernel

private theorem doubledGate_cast (g : Fin 64) :
    (Int.castRingHom ℝ).mapMatrix (doubledGate g) = (2 : ℝ) • beatMatrix g := by
  have h : (Rat.castHom ℝ).mapMatrix (Klein64NineMatrixSquare.gate g) = beatMatrix g := rfl
  rw [← h, gate_eq_table]
  ext i j
  change ((2 * gateTable g i j).num : ℝ) = 2 * (gateTable g i j : ℝ)
  calc
    _ = ((2 * gateTable g i j : ℚ) : ℝ) := by
      rw [Rat.cast_def, doubledGate_den, Nat.cast_one, div_one]
    _ = _ := by rw [Rat.cast_mul, Rat.cast_ofNat]

private def seedInt : IntMat :=
  vecMulVec (![2, 1, 1, -2] : Fin 4 → ℤ) ![2, 1, 1, -2]

private def readerInt : IntMat :=
  !![1, 1, 1, -1; 1, -1, -1, -1; 1, -1, -1, -1; -1, -1, -1, 1]

private theorem constant_eval (c : ℝ) (M : IntMat) :
    (evaluate c).mapMatrix (constant.mapMatrix M) = (Int.castRingHom ℝ).mapMatrix M := by
  ext i j
  exact Polynomial.eval₂_C (Int.castRingHom ℝ) c

private theorem seed_cast :
    (Int.castRingHom ℝ).mapMatrix seedInt = vecMulVec seedVector seedVector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedInt, seedVector, vecMulVec, RingHom.mapMatrix_apply]

private theorem reader_cast :
    (Int.castRingHom ℝ).mapMatrix readerInt = laboratoryBell := by
  rw [bell_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [readerInt, RingHom.mapMatrix_apply]

private def projectivePolynomialStep (X : PolyMat) (g : Fin 64) : PolyMat :=
  let A := constant.mapMatrix (doubledGate g)
  let V := A * X * Aᵀ
  let D := diagonal V.diag
  let Y := D + (Polynomial.X : Polynomial ℤ) • (V - D)
  Y * Y

private def projectivePolynomialFold (gs : List (Fin 64)) : PolyMat :=
  gs.foldl projectivePolynomialStep (constant.mapMatrix seedInt)

private theorem eval_transpose (c : ℝ) (M : PolyMat) :
    (evaluate c).mapMatrix Mᵀ = ((evaluate c).mapMatrix M)ᵀ := rfl

private theorem eval_diagonal (c : ℝ) (M : PolyMat) :
    (evaluate c).mapMatrix (diagonal M.diag) = diagonal ((evaluate c).mapMatrix M).diag := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [RingHom.mapMatrix_apply]
  · simp [RingHom.mapMatrix_apply, diagonal_apply_ne _ h]

private theorem eval_X_smul (c : ℝ) (M : PolyMat) :
    (evaluate c).mapMatrix ((Polynomial.X : Polynomial ℤ) • M) =
      c • (evaluate c).mapMatrix M := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul]

private theorem eval_pinch (c : ℝ) (V : PolyMat) :
    (evaluate c).mapMatrix (diagonal V.diag + (Polynomial.X : Polynomial ℤ) •
      (V - diagonal V.diag)) = lastPinch c ((evaluate c).mapMatrix V) := by
  rw [map_add, eval_X_smul, map_sub, eval_diagonal, lastPinch, pinch]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem eval_projectivePolynomialFold (c : ℝ) (gs : List (Fin 64)) :
    (evaluate c).mapMatrix (projectivePolynomialFold gs) = projectiveFold c gs := by
  induction gs using List.reverseRecOn with
  | nil =>
      change (evaluate c).mapMatrix (constant.mapMatrix seedInt) = _
      rw [constant_eval, seed_cast]
      rfl
  | append_singleton gs g ih =>
      simp only [projectivePolynomialFold, projectivePolynomialStep, projectiveFold,
        List.foldl_append, List.foldl_cons, List.foldl_nil, map_mul, eval_pinch, eval_transpose,
        constant_eval, doubledGate_cast]
      unfold projectivePolynomialFold at ih
      unfold projectiveFold at ih
      rw [ih]

private def scoreNumerator (gs : List (Fin 64)) : Polynomial ℤ :=
  (projectivePolynomialFold gs * constant.mapMatrix readerInt).trace

private def scoreDenominator (gs : List (Fin 64)) : Polynomial ℤ :=
  (projectivePolynomialFold gs).trace

/-- The signed numerator of the fixed-seed Pell threshold equation. -/
def signedThresholdPolynomial (gs : List (Fin 64)) (s : ℤ) : Polynomial ℤ :=
  5 * scoreNumerator gs - constant (14 * s) * scoreDenominator gs

private theorem eval_scoreNumerator (c : ℝ) (gs : List (Fin 64)) :
    evaluate c (scoreNumerator gs) = (projectiveFold c gs * laboratoryBell).trace := by
  rw [scoreNumerator]
  change (evaluate c).toAddMonoidHom _ = _
  rw [AddMonoidHom.map_trace]
  change ((evaluate c).mapMatrix _).trace = _
  rw [map_mul, eval_projectivePolynomialFold, constant_eval, reader_cast]

private theorem eval_scoreDenominator (c : ℝ) (gs : List (Fin 64)) :
    evaluate c (scoreDenominator gs) = (projectiveFold c gs).trace := by
  rw [scoreDenominator]
  change (evaluate c).toAddMonoidHom _ = _
  rw [AddMonoidHom.map_trace]
  change ((evaluate c).mapMatrix _).trace = _
  rw [eval_projectivePolynomialFold]

private theorem dvd_of_real_eval_zero
    {p q : Polynomial ℤ} {x : ℝ} (hp : p.IsPrimitive)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ)))
    (hx : p.eval₂ (Int.castRingHom ℝ) x = 0)
    (hq : q.eval₂ (Int.castRingHom ℝ) x = 0) : p ∣ q := by
  have hcast : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    exact Subsingleton.elim _ _
  have hmap (r : Polynomial ℤ) :
      aeval x (r.map (Int.castRingHom ℚ)) = r.eval₂ (Int.castRingHom ℝ) x := by
    rw [aeval_def, eval₂_map, hcast]
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast p q hp).mpr
  exact (hirr.dvd_iff_aeval_eq_zero ((hmap p).trans hx)).mp ((hmap q).trans hq)

private theorem one_signed_factor_dvd
    {p N T : Polynomial ℤ} {x : ℝ}
    (hp : p.IsPrimitive) (hirr : Irreducible (p.map (Int.castRingHom ℚ)))
    (hx : p.eval₂ (Int.castRingHom ℝ) x = 0)
    (hh : 25 * (N.eval₂ (Int.castRingHom ℝ) x) ^ 2 -
      196 * (T.eval₂ (Int.castRingHom ℝ) x) ^ 2 = 0) :
    p ∣ (5 * N - 14 * T) ∨ p ∣ (5 * N + 14 * T) := by
  have hprod : (5 * N.eval₂ (Int.castRingHom ℝ) x -
        14 * T.eval₂ (Int.castRingHom ℝ) x) *
      (5 * N.eval₂ (Int.castRingHom ℝ) x +
        14 * T.eval₂ (Int.castRingHom ℝ) x) = 0 := by
    convert hh using 1
    ring
  rcases mul_eq_zero.mp hprod with h | h
  · left
    apply dvd_of_real_eval_zero hp hirr hx
    simpa using h
  · right
    apply dvd_of_real_eval_zero hp hirr hx
    simpa using h

/-- A finite squared-score hit makes one signed Pell polynomial divisible by
any primitive irreducible integer relation of the same retention. -/
theorem exists_signed_threshold_dvd_of_score_sq_eq_threshold
    {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (gs : List (Fin 64))
    {M : Polynomial ℤ} (hprim : M.IsPrimitive)
    (hirr : Irreducible (M.map (Int.castRingHom ℚ)))
    (hroot : M.eval₂ (Int.castRingHom ℝ) c = 0)
    (hhit : score c gs ^ 2 = 196 / 25) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ M ∣ signedThresholdPolynomial gs s := by
  have h : 25 * (evaluate c (scoreNumerator gs)) ^ 2 -
      196 * (evaluate c (scoreDenominator gs)) ^ 2 = 0 := by
    rw [eval_scoreNumerator, eval_scoreDenominator]
    exact (score_sq_eq_threshold_iff hc hc₁ gs).mp hhit
  rcases one_signed_factor_dvd hprim hirr hroot h with hd | hd
  · exact ⟨1, Or.inl rfl, by simpa [signedThresholdPolynomial] using hd⟩
  · exact ⟨-1, Or.inr rfl, by simpa [signedThresholdPolynomial, sub_neg_eq_add] using hd⟩

end

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
