/- GID: D5/S3/Quantum/Measurement/Dephasing/WalshSideClockProjective
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/WalshSideClockProjective
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A projective spectral threshold for a balanced side-register measurement. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.HermitianMat.Order
import D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect

/-! Projective acceptance for general positive definite side states. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect (BalancedAcceptance)
open scoped ComplexOrder MatrixOrder

noncomputable section

namespace D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective

private abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private def read {d : ℕ} (X Y : Op d) : ℝ := (trace (X * Y)).re

private lemma diag_pair {d : ℕ} (a : Fin d → ℝ) (X : Op d) :
    read (diagonal fun j => (a j : ℂ)) X = ∑ j, a j * (X j j).re := by
  simp [read, trace, Matrix.diagonal_mul, Complex.mul_re]

private lemma trace_scaled_two {d : ℕ} (C X Y : Op d) (s t : ℝ) :
    read C (s • X + t • Y) = s * read C X + t * read C Y := by
  simp [read, Matrix.mul_add, trace_add]

private lemma diag_test {d : ℕ} [NeZero d] (a : Fin d → ℝ) (F : Op d) (hF : F.PosSemidef) :
    let m := (Finset.univ.image a).min' (by simp)
    let M := (Finset.univ.image a).max' (by simp)
    m * (trace F).re ≤ read (diagonal fun i => (a i : ℂ)) F ∧
      read (diagonal fun i => (a i : ℂ)) F ≤ M * (trace F).re := by
  dsimp only
  rw [diag_pair]
  simp only [trace, Complex.re_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Finset.min'_le _ _ (by simp)) hF.diag_nonneg.1
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Finset.le_max' _ _ (by simp)) hF.diag_nonneg.1

private lemma read_congr {d : ℕ} (C F R : Op d) :
    read C (R * F * Rᴴ) = read (Rᴴ * C * R) F := by
  unfold read
  congr 1
  calc
    trace (C * (R * F * Rᴴ)) = trace ((C * R * F) * Rᴴ) := by simp [mul_assoc]
    _ = trace (Rᴴ * (C * R * F)) := trace_mul_comm _ _
    _ = _ := by simp [mul_assoc]

private def relativeMatrix {d : ℕ} (A B : Op d) : Op d :=
  (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹

private lemma relative_posDef {d : ℕ} {A B : Op d} (hA : A.PosDef) (hB : B.PosDef) :
    (relativeMatrix A B).PosDef := by
  let C := CFC.sqrt B
  have hC : C.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hCh : Cᴴ = C := hC.isHermitian.eq
  have hCinv : (C⁻¹)ᴴ = C⁻¹ := by rw [conjTranspose_nonsing_inv, hCh]
  convert hA.conjTranspose_mul_mul_same (B := C⁻¹) hC.inv.mulVec_injective using 1
  simp [relativeMatrix, C, hCinv, mul_assoc]

/-- The generalized spectrum on the positive definite side-state domain. -/
def relativeEigenvalues {d : ℕ} (A B : Op d) : Fin d → ℝ := by
  classical
  exact if h : (relativeMatrix A B).IsHermitian then h.eigenvalues else 0

private lemma eig_posDef {d : ℕ} {A B : Op d} (hA : A.PosDef) (hB : B.PosDef) :
    relativeEigenvalues A B = (relative_posDef hA hB).isHermitian.eigenvalues := by
  classical
  simp [relativeEigenvalues, (relative_posDef hA hB).isHermitian]

private lemma pair_decomposition {d : ℕ} {A B : Op d} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ R : Op d, IsUnit R ∧
      A = R * (diagonal fun i => (relativeEigenvalues A B i : ℂ)) * Rᴴ ∧ B = R * Rᴴ := by
  let C := CFC.sqrt B
  have hC : C.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hCh : Cᴴ = C := hC.isHermitian.eq
  have hCunit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hCd : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv _ hCunit
  have hCd' : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul _ hCunit
  have hBroot : C * C = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  let D := relativeMatrix A B
  have hD : D.PosDef := relative_posDef hA hB
  let V : Op d := hD.isHermitian.eigenvectorUnitary
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hD.isHermitian.eigenvectorUnitary).property
  have hVV : V * Vᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hV)
  have hVunit : IsUnit V := by
    exact Unitary.isUnit_coe
  let a := relativeEigenvalues A B
  have hspec : D = V * (diagonal fun i => (a i : ℂ)) * Vᴴ := by
    dsimp [a]
    rw [eig_posDef hA hB]
    exact hD.isHermitian.spectral_theorem
  refine ⟨C * V, hC.isUnit.mul hVunit, ?_, ?_⟩
  · calc
      A = C * D * C := by
        change A = C * (C⁻¹ * A * C⁻¹) * C
        symm
        calc
          _ = (C * C⁻¹) * A * (C⁻¹ * C) := by simp [mul_assoc]
          _ = A := by rw [hCd, hCd', one_mul, mul_one]
      _ = _ := by rw [hspec, conjTranspose_mul, hCh]; simp [a, mul_assoc]
  · rw [conjTranspose_mul, hCh, ← hBroot]
    calc
      C * C = C * (V * Vᴴ) * C := by rw [hVV, mul_one]
      _ = _ := by simp [mul_assoc]

private lemma dual_pair {d : ℕ} {A B : Op d} (R F : Op d) (a : Fin d → ℝ)
    (hA : A = R * (diagonal fun i => (a i : ℂ)) * Rᴴ) (hB : B = R * Rᴴ) :
    let G := Rᴴ * F * R
    read A F = read (diagonal fun i => (a i : ℂ)) G ∧ read B F = (trace G).re := by
  dsimp only
  constructor
  · rw [hA]
    simpa only [conjTranspose_conjTranspose] using
      (read_congr (diagonal fun i => (a i : ℂ)) F Rᴴ).symm
  · rw [hB]
    unfold read
    rw [mul_assoc, trace_mul_comm R (Rᴴ * F)]

private lemma with_residual {d : ℕ} {A B F G : Op d} {L : ℝ}
    (hF : F.PosSemidef) (hG : G.PosSemidef)
    (hAf : 0 < read A F) (hBg : 0 < read B G)
    (h₁ : read A G = L * read A F) (h₂ : read B F = L * read B G) :
    BalancedAcceptance A B L := by
  have hsum := hF.add hG
  let t : ℝ := (1 + (trace (F + G)).re)⁻¹
  have htr : 0 ≤ (trace (F + G)).re := hsum.trace_nonneg.1
  have ht : 0 < t := inv_pos.mpr (by positivity)
  have hscale : t * (trace (F + G)).re ≤ 1 := by
    dsimp [t]
    rw [inv_mul_eq_div, div_le_one (by positivity)]
    linarith
  let H : HermitianMat (Fin d) ℂ := ⟨F + G, hsum.isHermitian⟩
  have hH := HermitianMat.le_trace_smul_one (HermitianMat.zero_le_iff.mpr hsum : 0 ≤ H)
  change F + G ≤ (trace (F + G)).re • (1 : Op d) at hH
  have hFG : t • F + t • G ≤ 1 := by
    calc
      t • F + t • G = t • (F + G) := by rw [smul_add]
      _ ≤ t • ((trace (F + G)).re • (1 : Op d)) := smul_le_smul_of_nonneg_left hH ht.le
      _ = (t * (trace (F + G)).re) • (1 : Op d) := by rw [smul_smul]
      _ ≤ (1 : ℝ) • (1 : Op d) := by
        exact smul_le_smul_of_nonneg_right hscale (show (0 : Op d) ≤ 1 from Matrix.PosSemidef.one.nonneg)
      _ = 1 := one_smul _ _
  have hread (C W : Op d) : read C (t • W) = t * read C W := by
    simp [read, trace_smul, Complex.real_smul, Complex.mul_re]
  refine ⟨t • F, t • G, hF.smul ht.le, hG.smul ht.le, Matrix.le_iff.mp hFG, ?_, ?_, ?_, ?_⟩
  · change 0 < read A (t • F)
    rw [hread]
    exact mul_pos ht hAf
  · change 0 < read B (t • G)
    rw [hread]
    exact mul_pos ht hBg
  · change read A (t • G) = L * read A (t • F)
    rw [hread, hread, h₁]
    ring
  · change read B (t • F) = L * read B (t • G)
    rw [hread, hread, h₂]
    ring

private lemma diagonal_needle {d : ℕ} (a : Fin d → ℝ) (i : Fin d) :
    ∃ F : Op d, F.PosSemidef ∧ (trace F).re = 1 ∧
      read (diagonal fun j => (a j : ℂ)) F = a i := by
  classical
  let F : Op d := diagonal fun j => if j = i then 1 else 0
  refine ⟨F, Matrix.PosSemidef.diagonal (fun j => by split <;> simp), ?_, ?_⟩
  · simp [F, trace_diagonal, Finset.sum_ite_eq']
  · rw [diag_pair]
    rw [Finset.sum_eq_single i]
    · simp [F]
    · intro j _ hj
      simp [F, hj]
    · simp

private lemma diagonal_feasible {d : ℕ} (a : Fin d → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (ha : ∀ i, 0 < a i) {i j : Fin d} (h : L ^ 2 * a i ≤ a j) :
    ∃ F G : Op d, F.PosSemidef ∧ G.PosSemidef ∧
      0 < read (diagonal fun k => (a k : ℂ)) F ∧ 0 < G.trace.re ∧
      read (diagonal fun k => (a k : ℂ)) G = L * read (diagonal fun k => (a k : ℂ)) F ∧
      F.trace.re = L * G.trace.re := by
  let D : Op d := diagonal fun k => (a k : ℂ)
  obtain ⟨F, hF, hFt, hFa⟩ := diagonal_needle a i
  obtain ⟨G, hG, hGt, hGa⟩ := diagonal_needle a j
  rcases hL.eq_or_lt with heq | hstrict
  · subst L
    exact ⟨F, F, hF, hF, by simpa [hFa] using ha i, by linarith,
      by simp, by simp⟩
  let u := L ^ 2 * a i - a i
  let v := a j - L ^ 2 * a i
  have hu : 0 < u := by
    dsimp [u]
    nlinarith [mul_pos (sub_pos.mpr hstrict) (ha i),
      mul_pos (sub_pos.mpr hstrict) (mul_pos (by linarith : 0 < L) (ha i))]
  have hv : 0 ≤ v := sub_nonneg.mpr h
  let F₀ := (u + v) • F
  let F₁ := (v / L) • F + (u / L) • G
  have hLpos : 0 < L := by linarith
  have hr0 : read D F₀ = (u + v) * a i := by
    simp [F₀, read, trace_smul, Complex.real_smul, Complex.mul_re,
      show (trace (D * F)).re = a i from hFa]
  have ht0 : F₀.trace.re = u + v := by
    simp [F₀, trace_smul, Complex.real_smul, Complex.mul_re, hFt]
  have hr1 : read D F₁ = (v / L) * a i + (u / L) * a j := by
    rw [show F₁ = (v / L) • F + (u / L) • G from rfl, trace_scaled_two]
    rw [show read D F = a i from hFa, show read D G = a j from hGa]
  have ht1 : F₁.trace.re = (u + v) / L := by
    simp [F₁, trace_add, trace_smul, Complex.add_re, Complex.real_smul, Complex.mul_re, hFt, hGt]
    ring
  refine ⟨F₀, F₁, hF.smul (by positivity),
    (hF.smul (div_nonneg hv hLpos.le)).add (hG.smul (div_nonneg hu.le hLpos.le)),
    ?_, ?_, ?_, ?_⟩
  · change 0 < read D F₀
    rw [hr0]
    exact mul_pos (add_pos_of_pos_of_nonneg hu hv) (ha i)
  · rw [ht1]
    exact div_pos (add_pos_of_pos_of_nonneg hu hv) hLpos
  · change read D F₁ = L * read D F₀
    rw [hr1, hr0]
    dsimp [u, v]
    field_simp
    ring
  · rw [ht0, ht1]
    field_simp

private lemma untilt {d : ℕ} {R : Op d} (hR : IsUnit R) (F : Op d) :
    let S := (R⁻¹)ᴴ
    Rᴴ * (S * F * Sᴴ) * R = F := by
  dsimp only
  rw [conjTranspose_conjTranspose]
  have h1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have h2 := congrArg Matrix.conjTranspose h1
  simp only [conjTranspose_mul, conjTranspose_one] at h2
  calc
    _ = (Rᴴ * (R⁻¹)ᴴ) * F * (R⁻¹ * R) := by simp [mul_assoc]
    _ = F := by rw [h2, h1, one_mul, mul_one]

/-- Some pair of indexed values spans the required squared likelihood ratio. -/
def SpectralWidth {d : ℕ} (L : ℝ) (a : Fin d → ℝ) : Prop :=
  ∃ i j, L ^ 2 * a i ≤ a j

/-- A general full-rank side pair permits balanced acceptance exactly at the projective threshold. -/
theorem feasible_iff {d : ℕ} (L : ℝ) (B A : Op d)
    (hA : A.PosDef) (hB : B.PosDef) (hL : 1 ≤ L) :
    BalancedAcceptance A B L ↔ SpectralWidth L (relativeEigenvalues A B) := by
  by_cases hd : d = 0
  · subst d
    constructor
    · rintro ⟨_, _, _, _, _, _, hp, _, _⟩
      simp [Matrix.trace] at hp
    · rintro ⟨i, _, _⟩
      exact Fin.elim0 i
  let _ : NeZero d := ⟨hd⟩
  obtain ⟨R, hR, hRA, hRB⟩ := pair_decomposition hA hB
  let a := relativeEigenvalues A B
  let D : Op d := diagonal fun i => (a i : ℂ)
  have ha (i : Fin d) : 0 < a i := by
    dsimp [a]
    rw [eig_posDef hA hB]
    exact (relative_posDef hA hB).eigenvalues_pos i
  have hdual (E : Op d) :
      read A E = read D (Rᴴ * E * R) ∧ read B E = (trace (Rᴴ * E * R)).re :=
    dual_pair R E a hRA hRB
  constructor
  · rintro ⟨F, G, hF, hG, _, hAf, hBg, hAg, hBf⟩
    change 0 < read B G at hBg
    change read A G = L * read A F at hAg
    change read B F = L * read B G at hBf
    let t := Finset.univ.image a
    have ht : t.Nonempty := by simp [t]
    let lo := t.min' ht
    let hi := t.max' ht
    have hlot : lo ∈ t := Finset.min'_mem t ht
    have hhit : hi ∈ t := Finset.max'_mem t ht
    obtain ⟨i, _, hiLo⟩ := Finset.mem_image.mp hlot
    obtain ⟨j, _, hjHi⟩ := Finset.mem_image.mp hhit
    have hlo : lo * read B F ≤ read A F := by
      rw [(hdual F).1, (hdual F).2]
      exact (diag_test a _ (hF.conjTranspose_mul_mul_same R)).1
    have hhi : read A G ≤ hi * read B G := by
      rw [(hdual G).1, (hdual G).2]
      exact (diag_test a _ (hG.conjTranspose_mul_mul_same R)).2
    rw [hBf] at hlo
    rw [hAg] at hhi
    have hmul := (mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ L)).trans hhi
    have hh : (L ^ 2 * lo) * read B G ≤ hi * read B G := by
      convert hmul using 1
      ring
    refine ⟨i, j, ?_⟩
    change L ^ 2 * a i ≤ a j
    rw [hiLo, hjHi]
    exact le_of_not_gt (fun hlt => (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hlt hBg))
  · rintro ⟨i, j, h⟩
    obtain ⟨F, G, hF, hG, hAf, hBg, hAg, hBf⟩ := diagonal_feasible a L hL ha h
    let S := (R⁻¹)ᴴ
    let F' := S * F * Sᴴ
    let G' := S * G * Sᴴ
    have hF' : F'.PosSemidef := hF.mul_mul_conjTranspose_same S
    have hG' : G'.PosSemidef := hG.mul_mul_conjTranspose_same S
    have hf := hdual F'
    have hg := hdual G'
    rw [show Rᴴ * F' * R = F from untilt hR F] at hf
    rw [show Rᴴ * G' * R = G from untilt hR G] at hg
    apply with_residual hF' hG'
    · rwa [hf.1]
    · rwa [hg.2]
    · rwa [hf.1, hg.1]
    · rwa [hf.2, hg.2]

end D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective
