/- GID: D5/S3/Quantum/Semigroups/WuSpectatorMixedPower
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuSpectatorMixedPower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed trace-power inequality and its equality condition for Wu's spectator energy. -/

import D5.S3.Quantum.Semigroups.WuCubicConditionalTensorization
import D5.S3.Resource.LogDet.PathSpectralClassical

/-! The mixed trace term in Wu's spectator energy admits a sharp real-power bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Semigroups.WuSpectatorMixedPower

open WuCubicConditionalTensorization (trace_diagonal_overlap)
open private row_overlap column_overlap from
  D5.S3.Quantum.Semigroups.WuCubicConditionalTensorization
open D5.S3.Resource.LogDet.PathSpectralClassical (trace_cfc_eq_sum)

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem normalized_overlap {x y : n → ℝ} {s : ℝ} (hs : 1 < s)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxsum : ∑ i, x i ^ s = 1) (hysum : ∑ j, y j ^ s = 1)
    {W : Matrix n n ℂ} (hrow : W * Wᴴ = 1) (hcol : Wᴴ * W = 1) :
    (∑ i, ∑ j, x i ^ (s - 1) * y j * Complex.normSq (W i j)) ≤ 1 ∧
      ((∑ i, ∑ j, x i ^ (s - 1) * y j * Complex.normSq (W i j)) = 1 ↔
        ∀ i j, 0 < Complex.normSq (W i j) → x i = y j) := by
  let p := s / (s - 1)
  have hs0 : 0 < s := by linarith
  have hp : p.HolderConjugate s := (Real.HolderConjugate.conjExponent hs).symm
  have hpower (i : n) : (x i ^ (s - 1)) ^ p = x i ^ s := by
    rw [← Real.rpow_mul (hx i)]
    congr 1
    dsimp [p]
    field_simp [ne_of_gt (sub_pos.mpr hs)]
  let l (i j : n) := x i ^ (s - 1) * y j * Complex.normSq (W i j)
  let r (i j : n) := (x i ^ s / p + y j ^ s / s) * Complex.normSq (W i j)
  have hpoint (i j : n) : l i j ≤ r i j := by
    have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg (hx i) (s - 1)) (hy j) hp
    rw [hpower i] at h
    exact mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg _)
  have heq (i j : n) : l i j = r i j ↔
      (0 < Complex.normSq (W i j) → x i = y j) := by
    have hYoung : x i ^ (s - 1) * y j = x i ^ s / p + y j ^ s / s ↔ x i = y j := by
      simpa only [hpower i, Real.rpow_left_inj (hx i) (hy j) hs0.ne'] using
        Real.young_inequality_eq_iff_of_nonneg (Real.rpow_nonneg (hx i) (s - 1)) (hy j) hp
    by_cases hw : 0 < Complex.normSq (W i j)
    · simpa only [l, r, mul_left_inj' hw.ne', hw, true_implies] using hYoung
    · have hz : Complex.normSq (W i j) = 0 :=
        le_antisymm (le_of_not_gt hw) (Complex.normSq_nonneg _)
      simp [l, r, hz]
  have htotal : ∑ i, ∑ j, r i j = 1 := by
    simp only [r, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => y j ^ s / s * Complex.normSq (W i j))]
    simp only [← Finset.mul_sum, row_overlap W hrow, column_overlap W hcol, mul_one,
      ← Finset.sum_div, hxsum, hysum]
    simpa only [one_div] using hp.inv_add_inv_eq_one
  have hrowle (i : n) : ∑ j, l i j ≤ ∑ j, r i j :=
    Finset.sum_le_sum fun j _ => hpoint i j
  have hle : ∑ i, ∑ j, l i j ≤ ∑ i, ∑ j, r i j :=
    Finset.sum_le_sum fun i _ => hrowle i
  change (∑ i, ∑ j, l i j) ≤ 1 ∧
    ((∑ i, ∑ j, l i j) = 1 ↔ _)
  rw [← htotal]
  refine ⟨hle, ?_⟩
  constructor
  · intro h i j
    have hi := (Finset.sum_eq_sum_iff_of_le (fun i _ => hrowle i)).mp h i
      (Finset.mem_univ i)
    have hij := (Finset.sum_eq_sum_iff_of_le (fun j _ => hpoint i j)).mp hi j
      (Finset.mem_univ j)
    exact (heq i j).mp hij
  · intro h
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => (heq i j).mpr (h i j)

private theorem weighted_power {u v : n → ℝ} {s : ℝ} (hs : 1 < s)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    {W : Matrix n n ℂ} (hrow : W * Wᴴ = 1) (hcol : Wᴴ * W = 1) :
    let M := ∑ i, u i ^ s
    let N := ∑ j, v j ^ s
    let L := ∑ i, ∑ j, u i ^ (s - 1) * v j * Complex.normSq (W i j)
    let D := M ^ ((s - 1) / s) * N ^ (1 / s)
    L ≤ D ∧ (0 < M → 0 < N → (L = D ↔
      ∀ i j, 0 < Complex.normSq (W i j) →
        u i / M ^ (1 / s) = v j / N ^ (1 / s))) := by
  dsimp only
  set M := ∑ i, u i ^ s with hM
  set N := ∑ j, v j ^ s with hN
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hu i) s
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hv j) s
  by_cases hm : 0 < M
  · by_cases hn : 0 < N
    · let x (i : n) := u i / M ^ (1 / s)
      let y (j : n) := v j / N ^ (1 / s)
      have hx (i : n) : 0 ≤ x i := div_nonneg (hu i) (Real.rpow_nonneg hM0 _)
      have hy (j : n) : 0 ≤ y j := div_nonneg (hv j) (Real.rpow_nonneg hN0 _)
      have hxpow (i : n) : x i ^ s = u i ^ s / M := by
        dsimp only [x]
        rw [Real.div_rpow (hu i) (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0,
          one_div_mul_cancel hs0.ne', Real.rpow_one]
      have hypow (j : n) : y j ^ s = v j ^ s / N := by
        dsimp only [y]
        rw [Real.div_rpow (hv j) (Real.rpow_nonneg hN0 _), ← Real.rpow_mul hN0,
          one_div_mul_cancel hs0.ne', Real.rpow_one]
      have hxsum : ∑ i, x i ^ s = 1 := by
        simp_rw [hxpow]
        rw [← Finset.sum_div, ← hM, div_self hm.ne']
      have hysum : ∑ j, y j ^ s = 1 := by
        simp_rw [hypow]
        rw [← Finset.sum_div, ← hN, div_self hn.ne']
      obtain ⟨hle, heq⟩ := normalized_overlap hs hx hy hxsum hysum hrow hcol
      have hxp (i : n) : x i ^ (s - 1) = u i ^ (s - 1) / M ^ ((s - 1) / s) := by
        dsimp only [x]
        rw [Real.div_rpow (hu i) (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0]
        congr 2
        ring
      have ha := Real.rpow_pos_of_pos hm ((s - 1) / s)
      have hb := Real.rpow_pos_of_pos hn (1 / s)
      let D := M ^ ((s - 1) / s) * N ^ (1 / s)
      have hD : 0 < D := mul_pos ha hb
      have hscale : ∑ i, ∑ j, u i ^ (s - 1) * v j * Complex.normSq (W i j) =
          (∑ i, ∑ j, x i ^ (s - 1) * y j * Complex.normSq (W i j)) * D := by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hxp i]
        dsimp [y, D]
        field_simp [ha.ne', hb.ne'] <;> ring
      change _ ≤ D ∧ (0 < M → 0 < N → (_ = D ↔ _))
      rw [hscale]
      refine ⟨?_, fun _ _ => ?_⟩
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hD.le
      · simpa only [one_mul] using (mul_left_inj' hD.ne').trans heq
    · have hz : N = 0 := le_antisymm (le_of_not_gt hn) hN0
      have hvzero (j : n) : v j = 0 := by
        apply (Real.rpow_eq_zero (hv j) hs0.ne').mp
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Real.rpow_nonneg (hv j) s)).mp (hN.symm.trans hz) j (Finset.mem_univ j)
      refine ⟨?_, fun _ hn' => (hn hn').elim⟩
      simp [hvzero, hz, Real.zero_rpow (inv_ne_zero hs0.ne')]
  · have hz : M = 0 := le_antisymm (le_of_not_gt hm) hM0
    have huzero (i : n) : u i = 0 := by
      apply (Real.rpow_eq_zero (hu i) hs0.ne').mp
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Real.rpow_nonneg (hu i) s)).mp (hM.symm.trans hz) i (Finset.mem_univ i)
    refine ⟨?_, fun hm' _ => (hm hm').elim⟩
    simp [huzero, hz, Real.zero_rpow hs1.ne', Real.zero_rpow (div_ne_zero hs1.ne' hs0.ne')]

private theorem rpow_spectral {P : Matrix n n ℂ} (hP : P.PosSemidef) (s : ℝ) :
    CFC.rpow P s = (hP.1.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hP.1.eigenvalues i ^ s : ℝ) : ℂ)) *
      (hP.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hP.nonneg, hP.1.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  simp only [RCLike.ofReal_eq_complex_ofReal, Function.comp_def, Matrix.star_eq_conjTranspose]

private theorem trace_rpow_sum {P : Matrix n n ℂ} (hP : P.PosSemidef) (s : ℝ) :
    (CFC.rpow P s).trace.re = ∑ i, hP.1.eigenvalues i ^ s := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hP.nonneg, trace_cfc_eq_sum P hP.1]

/-- The mixed trace bound with its spectral equality condition at positive trace masses. -/
private theorem trace_rpow_mul_bound {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {s : ℝ} (hs : 1 < s) :
    let M := (CFC.rpow P s).trace.re
    let N := (CFC.rpow Q s).trace.re
    let L := (CFC.rpow P (s - 1) * Q).trace.re
    let D := M ^ ((s - 1) / s) * N ^ (1 / s)
    let W := (hP.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hQ.1.eigenvectorUnitary : Matrix n n ℂ)
    L ≤ D ∧ (0 < M → 0 < N → (L = D ↔
      ∀ i j, 0 < Complex.normSq (W i j) →
        hP.1.eigenvalues i / M ^ (1 / s) = hQ.1.eigenvalues j / N ^ (1 / s))) := by
  dsimp only
  let U : Matrix n n ℂ := hP.1.eigenvectorUnitary
  let V : Matrix n n ℂ := hQ.1.eigenvectorUnitary
  let W := Uᴴ * V
  have hW : W ∈ Matrix.unitaryGroup n ℂ :=
    mul_mem (Unitary.star_mem hP.1.eigenvectorUnitary.2) hQ.1.eigenvectorUnitary.2
  have hrow : W * Wᴴ = 1 := Unitary.mul_star_self_of_mem hW
  have hcol : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hW
  let A := diagonal (fun i => ((hP.1.eigenvalues i ^ (s - 1) : ℝ) : ℂ))
  let B := diagonal (fun j => (hQ.1.eigenvalues j : ℂ))
  have hA : CFC.rpow P (s - 1) = U * A * Uᴴ := rpow_spectral hP _
  have hB : Q = V * B * Vᴴ := by
    simpa only [U, V, B, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
      Matrix.star_eq_conjTranspose, Function.comp_def] using hQ.1.spectral_theorem
  have htrace : (CFC.rpow P (s - 1) * Q).trace.re =
      ∑ i, ∑ j, hP.1.eigenvalues i ^ (s - 1) * hQ.1.eigenvalues j *
        Complex.normSq (W i j) := by
    calc
      _ = (A * W * B * Wᴴ).trace.re := by
        rw [hA, hB]
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm U]
        simp only [Matrix.mul_assoc]
      _ = _ := trace_diagonal_overlap _ _ _
  rw [htrace, trace_rpow_sum hP s, trace_rpow_sum hQ s]
  exact weighted_power hs hP.eigenvalues_nonneg hQ.eigenvalues_nonneg hrow hcol

/-- Hölder's mixed trace inequality for arbitrary finite complex PSD blocks and real
exponents above one, including singular blocks and zero trace masses. -/
theorem trace_rpow_mul_le {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {s : ℝ} (hs : 1 < s) :
    (CFC.rpow P (s - 1) * Q).trace.re ≤
      (CFC.rpow P s).trace.re ^ ((s - 1) / s) * (CFC.rpow Q s).trace.re ^ (1 / s) :=
  (trace_rpow_mul_bound hP hQ hs).1

/-- At positive trace masses, equality holds exactly when eigenvectors of positive
overlap carry equal eigenvalues after normalization by the trace-power roots. -/
theorem trace_rpow_mul_eq_iff {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {s : ℝ} (hs : 1 < s)
    (hM : 0 < (CFC.rpow P s).trace.re) (hN : 0 < (CFC.rpow Q s).trace.re) :
    (CFC.rpow P (s - 1) * Q).trace.re =
      (CFC.rpow P s).trace.re ^ ((s - 1) / s) * (CFC.rpow Q s).trace.re ^ (1 / s) ↔
      ∀ i j, 0 < Complex.normSq
        (((hP.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hQ.1.eigenvectorUnitary : Matrix n n ℂ)) i j) →
        hP.1.eigenvalues i / (CFC.rpow P s).trace.re ^ (1 / s) =
          hQ.1.eigenvalues j / (CFC.rpow Q s).trace.re ^ (1 / s) :=
  (trace_rpow_mul_bound hP hQ hs).2 hM hN

end D5.S3.Quantum.Semigroups.WuSpectatorMixedPower
