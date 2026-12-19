/- GID: D5/S3/Quantum/BlockNorm/BilinearRectangle
   generality: G
   mirror-B: D5/B/S3/Quantum/BlockNorm/BilinearRectangle
   mirror-E: none(waiver:kernel-checked-inner-product-proof)
   anchors: []
   utility: none
   digest: Simultaneous sign averaging and independent phases bound two opposite corners of a complex bilinear contraction. -/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

namespace D5.S3.Quantum.BlockNorm.BilinearRectangle

private theorem unit_square_root (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ 2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  refine ⟨w, ?_, hw⟩
  have h := congrArg norm hw
  rw [norm_pow, hz] at h
  nlinarith [norm_nonneg w]

private theorem unit_phase (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), div_self hn]
  · rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re, pow_two,
      mul_div_cancel_right₀ _ hn]

/-- The product and conjugate product of the two input phases are independently
prescribable on the unit circle. -/
private theorem independent_phases (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ ξ η : ℂ, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧ ξ * η = u ∧ conj η * ξ = v := by
  obtain ⟨p, hp, hp2⟩ := unit_square_root u hu
  obtain ⟨q, hq, hq2⟩ := unit_square_root v hv
  have unit_mul_conj (w : ℂ) (hw : ‖w‖ = 1) : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  refine ⟨p * q, p * conj q, by simp [hp, hq],
    by simp [hp, hq], ?_, ?_⟩
  · calc
      (p * q) * (p * conj q) = p ^ 2 * (q * conj q) := by ring
      _ = u := by rw [hp2, unit_mul_conj q hq, mul_one]
  · rw [map_mul, starRingEnd_self_apply]
    calc
      conj p * q * (p * q) = q ^ 2 * (p * conj p) := by ring
      _ = v := by rw [hq2, unit_mul_conj p hp, mul_one]

/-- Approximate the geometric-mean value with a positive radius, including
either zero coefficient. -/
private theorem approximate_geometric_mean {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ A / p + D * p ≤ 2 * Real.sqrt (A * D) + ε := by
  let a := Real.sqrt A
  let d := Real.sqrt D
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA
  have hd2 : d ^ 2 = D := Real.sq_sqrt hD
  let k := ε / (1 + a + d)
  have hk : 0 < k := by dsimp [k]; positivity
  have hak : 0 < a + k := by positivity
  have hdk : 0 < d + k := by positivity
  refine ⟨(a + k) / (d + k), div_pos hak hdk, ?_⟩
  have ha' : A / (a + k) ≤ a := (div_le_iff₀ hak).2 (by nlinarith)
  have hd' : D / (d + k) ≤ d := (div_le_iff₀ hdk).2 (by nlinarith)
  rw [Real.sqrt_mul hA]
  change A / ((a + k) / (d + k)) + D * ((a + k) / (d + k)) ≤ 2 * (a * d) + ε
  calc
    _ = A / (a + k) * (d + k) + D / (d + k) * (a + k) := by
      field_simp
    _ ≤ a * (d + k) + d * (a + k) := by gcongr
    _ ≤ 2 * (a * d) + ε := by
      have he : k * (1 + a + d) = ε := by
        dsimp [k]
        field_simp
      nlinarith

private theorem optimize_radii {A B C D M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ r t : ℝ, 0 < r → 0 < t →
      2 * (r * t) * M ≤ A + B * t ^ 2 + C * r ^ 2 + D * (r * t) ^ 2) :
    M ≤ Real.sqrt (A * D) + Real.sqrt (B * C) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, hp, hAD⟩ := approximate_geometric_mean hA hD hε
  obtain ⟨q, hq, hBC⟩ := approximate_geometric_mean hB hC hε
  let r := Real.sqrt (p * q)
  let t := p / r
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < t := div_pos hp hr
  have hr2 : r ^ 2 = p * q := Real.sq_sqrt (by positivity)
  have hrt : r * t = p := by dsimp [t]; field_simp
  have ht2 : t ^ 2 = p / q := by
    dsimp [t]
    rw [div_pow, hr2]
    field_simp
  have hscaled := h r t hr ht
  rw [hrt, hr2, ht2] at hscaled
  have heq : p * (A / p + D * p + (B / q + C * q)) =
      A + B * (p / q) + C * (p * q) + D * p ^ 2 := by
    field_simp
    ring
  rw [← heq, mul_comm 2 p, mul_assoc] at hscaled
  have hsum := le_of_mul_le_mul_left hscaled hp
  linarith

section Rectangle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem phase_aligned_radii (a b c d : H)
    (hcap : ∀ x y : ℂ,
      ‖(a + (x * y) • d) + (y • b + x • c)‖ ^ 2 ≤
        (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2))
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    2 * (r * t) * (‖⟪a, d⟫_ℂ‖ + ‖⟪b, c⟫_ℂ‖) ≤
      (1 - ‖a‖ ^ 2) + (1 - ‖b‖ ^ 2) * t ^ 2 +
        (1 - ‖c‖ ^ 2) * r ^ 2 + (1 - ‖d‖ ^ 2) * (r * t) ^ 2 := by
  obtain ⟨u, hu, had⟩ := unit_phase ⟪a, d⟫_ℂ
  obtain ⟨v, hv, hbc⟩ := unit_phase ⟪b, c⟫_ℂ
  obtain ⟨ξ, η, hξ, hη, hprod, hquot⟩ := independent_phases u v hu hv
  let x : ℂ := (r : ℂ) * ξ
  let y : ℂ := (t : ℂ) * η
  have hx : ‖x‖ = r := by simp [x, Real.norm_of_nonneg hr, hξ]
  have hy : ‖y‖ = t := by simp [y, Real.norm_of_nonneg ht, hη]
  have heven : x * y = ((r * t : ℝ) : ℂ) * u := by
    simp only [x, y, Complex.ofReal_mul, ← hprod]
    ring
  have hodd : conj y * x = ((r * t : ℝ) : ℂ) * v := by
    simp only [x, y, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, ← hquot]
    ring
  let even := a + (x * y) • d
  let odd := y • b + x • c
  have hplus : ‖even + odd‖ ^ 2 ≤ (1 + r ^ 2) * (1 + t ^ 2) := by
    simpa only [even, odd, hx, hy] using hcap x y
  have hminus : ‖even - odd‖ ^ 2 ≤ (1 + r ^ 2) * (1 + t ^ 2) := by
    have hn := hcap (-x) (-y)
    rw [neg_mul_neg, neg_smul, neg_smul, ← neg_add, ← sub_eq_add_neg,
      norm_neg, norm_neg, hx, hy] at hn
    exact hn
  have hpar := parallelogram_law_with_norm ℂ even odd
  have he : ‖even‖ ^ 2 = ‖a‖ ^ 2 + 2 * (r * t) * ‖⟪a, d⟫_ℂ‖ +
      ((r * t) * ‖d‖) ^ 2 := by
    dsimp only [even]
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_mul, hx, hy, inner_smul_right]
    change ‖a‖ ^ 2 + 2 * ((x * y) * ⟪a, d⟫_ℂ).re + _ = _
    rw [heven, mul_assoc, Complex.re_ofReal_mul, had]
    ring
  have ho : ‖odd‖ ^ 2 = (t * ‖b‖) ^ 2 + 2 * (r * t) * ‖⟪b, c⟫_ℂ‖ +
      (r * ‖c‖) ^ 2 := by
    dsimp only [odd]
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
      norm_smul, norm_smul, hx, hy]
    change _ + 2 * (conj y * (x * ⟪b, c⟫_ℂ)).re + _ = _
    rw [← mul_assoc, hodd, mul_assoc, Complex.re_ofReal_mul, hbc]
    ring
  rw [he, ho] at hpar
  linarith only [hpar, hplus, hminus]

/-- Four corners satisfying the complex product cap obey the balanced bound and
its all-radius strengthening. The corner norm caps allow zero deficits. -/
private theorem rectangle_cap (a b c d : H)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hcap : ∀ x y : ℂ,
      ‖(a + (x * y) • d) + (y • b + x • c)‖ ^ 2 ≤
        (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 +
        2 * (‖⟪a, d⟫_ℂ‖ + ‖⟪b, c⟫_ℂ‖) ≤ 4) ∧
    (‖⟪a, d⟫_ℂ‖ + ‖⟪b, c⟫_ℂ‖ ≤
      Real.sqrt ((1 - ‖a‖ ^ 2) * (1 - ‖d‖ ^ 2)) +
      Real.sqrt ((1 - ‖b‖ ^ 2) * (1 - ‖c‖ ^ 2))) := by
  constructor
  · have h := phase_aligned_radii a b c d hcap zero_le_one zero_le_one
    norm_num at h
    linarith
  · have deficit {z : H} (hz : ‖z‖ ≤ 1) : 0 ≤ 1 - ‖z‖ ^ 2 := by
      nlinarith [norm_nonneg z]
    exact optimize_radii (deficit ha) (deficit hb) (deficit hc) (deficit hd)
      (fun _ _ hr ht => phase_aligned_radii a b c d hcap hr.le ht.le)

private theorem orthonormal_pair_norm_sq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {v : Fin 2 → V} (hv : Orthonormal ℂ v) (z : ℂ) :
    ‖v 0 + z • v 1‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
  have hzero := hv.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, hzero]
  simp [hv.norm_eq_one, norm_smul]

/-- Apply the two bounds to any two orthonormal input pairs of a contractive
complex bilinear map. -/
theorem bilinear_cap {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (F : E →ₗ[ℂ] G →ₗ[ℂ] H) (hF : ∀ e g, ‖F e g‖ ≤ ‖e‖ * ‖g‖)
    (e : Fin 2 → E) (g : Fin 2 → G) (he : Orthonormal ℂ e) (hg : Orthonormal ℂ g) :
    let a := F (e 0) (g 0)
    let b := F (e 0) (g 1)
    let c := F (e 1) (g 0)
    let d := F (e 1) (g 1)
    (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 +
        2 * (‖⟪a, d⟫_ℂ‖ + ‖⟪b, c⟫_ℂ‖) ≤ 4) ∧
    (‖⟪a, d⟫_ℂ‖ + ‖⟪b, c⟫_ℂ‖ ≤
      Real.sqrt ((1 - ‖a‖ ^ 2) * (1 - ‖d‖ ^ 2)) +
      Real.sqrt ((1 - ‖b‖ ^ 2) * (1 - ‖c‖ ^ 2))) := by
  dsimp only
  have hcorner (i j : Fin 2) : ‖F (e i) (g j)‖ ≤ 1 := by
    simpa [he.norm_eq_one i, hg.norm_eq_one j] using hF (e i) (g j)
  refine rectangle_cap _ _ _ _ (hcorner 0 0) (hcorner 0 1) (hcorner 1 0) (hcorner 1 1) ?_
  intro x y
  have hp := hF (e 0 + x • e 1) (g 0 + y • g 1)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow, orthonormal_pair_norm_sq he x, orthonormal_pair_norm_sq hg y] at hs
  simpa only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
    smul_smul, mul_comm y x, add_assoc, add_left_comm, add_comm] using hs

end Rectangle

end D5.S3.Quantum.BlockNorm.BilinearRectangle
