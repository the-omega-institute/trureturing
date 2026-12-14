/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite Pell fold preserves a fixed cap and computes the normalized payload. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap

open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The common minus cap absorbs every one-row bound on the native interval. -/
private theorem native_rowCap_le (r : Fin 3) {c : ℚ} (hc : 0 < c) (hc1 : c ≤ 1)
    (he : retentionParameter c ≤ 3743 / 36257) :
    rowCap c r (137 / 10000) ≤ 137 / 10000 := by
  have he0 : 0 ≤ retentionParameter c :=
    div_nonneg (sub_nonneg.mpr hc1) (by positivity)
  by_cases hr : r = 2
  · simp only [rowCap, hr, ite_true]
    norm_num
  · simp only [rowCap, hr, ite_false]
    have heden : 0 < 1 + retentionParameter c * (137 / 10000) := by positivity
    have hφ0 : 0 ≤ mobius (retentionParameter c) (137 / 10000) := by
      unfold mobius
      positivity
    have hφ : mobius (retentionParameter c) (137 / 10000) ≤ 117 / 1000 := by
      unfold mobius
      apply (div_le_iff₀ heden).mpr
      linarith only [he, he0]
    have hsq := mul_le_mul_of_nonneg_left hφ hφ0
    have hsq' := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ (117 : ℚ) / 1000)
    nlinarith only [hsq, hsq']

/-- A fixed rational retention in the native cap range preserves the cap
through every finite chronological sequence of coefficient updates. -/
theorem native_cap_foldl (rows : List (Fin 3)) {c : ℚ} {p : Coefficients}
    (hc : 0 < c) (hc1 : c ≤ 1) (he : retentionParameter c ≤ 3743 / 36257)
    (hw : 0 < p.w) (hz : 0 ≤ p.z) (hp : HasCap (137 / 10000) p.chart) :
    let q := rows.foldl (fun q r => q.step c r) p
    rows.foldl (fun Y r => normalizedSquare (frameDephase c r Y)) p.payload = q.payload ∧
      0 < q.w ∧ 0 ≤ q.z ∧ HasCap (137 / 10000) q.chart := by
  induction rows generalizing p with
  | nil => exact ⟨rfl, hw, hz, hp⟩
  | cons r rows ih =>
    have hP : 0 < p.w + p.z := by positivity
    have hx : 0 < p.x := by
      have h := (div_pos_iff_of_pos_right hP).mp hp.1
      linarith only [h]
    obtain ⟨ha, hb⟩ := positiveSideCoefficients (by norm_num) hP hp
    obtain ⟨hw', hz', _, _⟩ := Coefficients.step_positive r hc hw hx ha hb hz
    obtain ⟨hmat, hp'⟩ := frameDephase_normalizedSquare_relativeMinusCap
      r hc hc1 (by norm_num) hw hz hp
    have hbnd := native_rowCap_le r hc hc1 he
    simp only [List.foldl_cons]
    rw [hmat]
    exact ih hw' hz' ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1.trans hbnd,
      hp'.2.2.2.2.trans hbnd⟩



/-- The definite-sheet Pell density is in the invariant positive chart,
so every finite comoving row history has the same cap. -/
theorem native_seed_foldl (rows : List (Fin 3)) {c : ℚ}
    (hc : 0 < c) (hc1 : c ≤ 1) (he : retentionParameter c ≤ 3743 / 36257) :
    ∃ q : Coefficients,
      rows.foldl (fun Y r => normalizedSquare (frameDephase c r Y))
        (fun i j : Fin 4 => (![(2 : ℚ), 1, 1, -2] i) * (![(2 : ℚ), 1, 1, -2] j) / 10) =
        q.payload ∧ 0 < q.w ∧ 0 ≤ q.z ∧ HasCap (137 / 10000) q.chart := by
  let p : Coefficients := ⟨1 / 4, 1 / 5, 3 / 20, 3 / 20, 1 / 4⟩
  have hseed : p.payload =
      (fun i j : Fin 4 => (![(2 : ℚ), 1, 1, -2] i) * (![(2 : ℚ), 1, 1, -2] j) / 10) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hp : HasCap (137 / 10000) p.chart := by norm_num [HasCap, Coefficients.chart, p]
  refine ⟨rows.foldl (fun q r => q.step c r) p, ?_⟩
  rw [← hseed]
  exact native_cap_foldl rows hc hc1 he (by norm_num [p]) (by norm_num [p]) hp

end

end D5.S3.Quantum.AURICOmega.SheetBeat.PellPrefixCap
