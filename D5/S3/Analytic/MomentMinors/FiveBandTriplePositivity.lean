/- GID: D5/S3/Analytic/MomentMinors/FiveBandTriplePositivity
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/FiveBandTriplePositivity
   mirror-E: none(waiver:five-band-triple-positivity)
   anchors: []
   utility: none
   digest: Three coefficient inequalities detect positivity for all real triples of a five-band autocorrelation. -/
import D5.S3.Analytic.MomentMinors.MultibandProbePositivity

/-! # Three-probe positivity of five-band autocorrelations -/

namespace D5.S3.Analytic.MomentMinors.FiveBandTriplePositivity

noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix

open D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
open D5.S3.Analytic.MomentMinors.MultibandProbePositivity

private theorem psd_pair_iff (p q : ℝ) (z : ℂ) :
    (!![(p : ℂ), z; conj z, (q : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ↔
      0 ≤ p ∧ 0 ≤ q ∧ ‖z‖ ^ 2 ≤ p * q := by
  constructor
  · intro h
    have hp : (0 : ℂ) ≤ (p : ℂ) := h.diag_nonneg (i := 0)
    have hq : (0 : ℂ) ≤ (q : ℂ) := h.diag_nonneg (i := 1)
    have hd := h.det_nonneg
    rw [Matrix.det_fin_two] at hd
    change (0 : ℂ) ≤ (p : ℂ) * (q : ℂ) - z * conj z at hd
    rw [Complex.mul_conj', ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub] at hd
    exact ⟨by exact_mod_cast hp, by exact_mod_cast hq, sub_nonneg.mp (by exact_mod_cast hd)⟩
  · rintro ⟨hp, hq, hd⟩
    rcases eq_or_lt_of_le hp with hp0 | hp
    · have hz : z = 0 := by
        rw [← hp0, zero_mul] at hd
        have hn : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
        exact norm_eq_zero.mp hn
      subst z
      rw [← hp0]
      convert Matrix.PosSemidef.diagonal (d := ![0, (q : ℂ)])
        (by intro i; fin_cases i <;> simp [Complex.zero_le_real.mpr hq]) using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    · let v : Fin 2 → ℂ := ![(p : ℂ), conj z]
      have hr : 0 ≤ q - ‖z‖ ^ 2 / p := by
        apply sub_nonneg.mpr
        apply (div_le_iff₀ hp).2
        linarith
      have hR := (Matrix.posSemidef_vecMulVec_self_star v).smul
        (show (0 : ℝ) ≤ 1 / p by positivity)
      have hD := Matrix.PosSemidef.diagonal (d := ![0, ((q - ‖z‖ ^ 2 / p : ℝ) : ℂ)])
        (by
          intro i
          fin_cases i
          · exact le_rfl
          · exact Complex.zero_le_real.mpr hr)
      convert hR.add hD using 1
      ext i j
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, v,
          Pi.star_apply, Matrix.diagonal_apply, Complex.real_smul] <;>
        simp [Complex.conj_mul', hpC] <;>
        field_simp; ring

private def triangle (x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, x, z; conj x, 1, y; conj z, conj y, 1]

private theorem triangle_pos_iff (x y z : ℂ) :
    (triangle x y z).PosSemidef ↔
      0 ≤ 1 - ‖x‖ ^ 2 ∧ 0 ≤ 1 - ‖y‖ ^ 2 ∧
        ‖z - x * y‖ ^ 2 ≤ (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 :=
    finSumFinEquiv.trans (Equiv.swap (0 : Fin 3) 1)
  let B : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ => ![conj x, y]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, z; conj z, 1]
  have he : (triangle x y z).submatrix e e = fromBlocks 1 B Bᴴ D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [e, B, D, triangle, finSumFinEquiv, Equiv.swap_apply_def, Matrix.conjTranspose_apply]
  let : Invertible (1 : Matrix (Fin 1) (Fin 1) ℂ) := invertibleOne
  rw [← Matrix.posSemidef_submatrix_equiv e, he, Matrix.PosDef.fromBlocks₁₁ B D .one]
  have hs :
      D - Bᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * B =
        !![((1 - ‖x‖ ^ 2 : ℝ) : ℂ), z - x * y;
           conj (z - x * y), ((1 - ‖y‖ ^ 2 : ℝ) : ℂ)] := by
    rw [inv_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, D, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.mul_conj', map_mul, mul_comm]
  rw [hs, psd_pair_iff]

private theorem triangle_equal_gap_iff (x z : ℂ) :
    (triangle x x z).PosSemidef ↔ ‖z - x ^ 2‖ ≤ 1 - ‖x‖ ^ 2 := by
  rw [triangle_pos_iff, pow_two x]
  constructor
  · rintro ⟨hx, _, h⟩
    apply (sq_le_sq₀ (norm_nonneg _) hx).mp
    simpa only [pow_two (1 - ‖x‖ ^ 2)] using h
  · intro h
    have hx := (norm_nonneg _).trans h
    refine ⟨hx, hx, ?_⟩
    simpa only [pow_two x, pow_two (1 - ‖x‖ ^ 2)] using
      (sq_le_sq₀ (norm_nonneg _) hx).mpr h

private theorem triangle_zero_far_iff (x y : ℂ) :
    (triangle x y 0).PosSemidef ↔ ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1 := by
  rw [triangle_pos_iff, zero_sub, norm_neg, norm_mul, mul_pow]
  constructor
  · rintro ⟨_, _, h⟩
    nlinarith only [h]
  · intro h
    exact ⟨by linarith only [h, sq_nonneg ‖y‖], by linarith only [h, sq_nonneg ‖x‖],
      by nlinarith only [h]⟩

private theorem section_eq_triangle (a : ℤ → ℂ) (h0 : a 0 = 1)
    (hconj : ∀ j, a (-j) = conj (a j)) (p : Fin 3 → ℤ) :
    sectionMatrix a p =
      triangle (a (p 1 - p 0)) (a (p 2 - p 1)) (a ((p 1 - p 0) + (p 2 - p 1))) := by
  have h01 : a (p 0 - p 1) = conj (a (p 1 - p 0)) := by rw [← hconj, neg_sub]
  have h02 : a (p 0 - p 2) = conj (a (p 2 - p 0)) := by rw [← hconj, neg_sub]
  have h12 : a (p 1 - p 2) = conj (a (p 2 - p 1)) := by rw [← hconj, neg_sub]
  have hgap : p 1 - p 0 + (p 2 - p 1) = p 2 - p 0 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sectionMatrix, triangle, h0, h01, h02, h12, hgap]

private theorem triangle_of_patterns (a : ℤ → ℂ) (h0 : a 0 = 1)
    (hconj : ∀ j, a (-j) = conj (a j))
    (h : ∀ p : Fin 3 → ℤ, p 0 = 0 → StrictMono p →
      (∀ i j : Fin 3, j.val = i.val + 1 → p j - p i ≤ (2 : ℤ) + 1) →
      (sectionMatrix a p).PosSemidef)
    (g d : ℤ) (hg : 1 ≤ g ∧ g ≤ 3) (hd : 1 ≤ d ∧ d ≤ 3) :
    (triangle (a g) (a d) (a (g + d))).PosSemidef := by
  let p : Fin 3 → ℤ := ![0, g, g + d]
  have hm : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [p] at * <;> omega
  have hb (i j : Fin 3) (hij : j.val = i.val + 1) : p j - p i ≤ (2 : ℤ) + 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [p] at * <;> omega
  simpa [section_eq_triangle a h0 hconj p, p] using h p rfl hm hb

/-- With central coefficient one and exactly two allowed positive band offsets,
three explicit coefficient inequalities characterize positivity on every real probe triple. -/
theorem three_probes_posSemidef_iff {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (a : ℤ → ℂ) (h0 : a 0 = 1) (ha : ∀ j, 2 < |j| → a j = 0)
    (hconj : ∀ j, a (-j) = conj (a j)) :
    (∀ t : Fin 3 → ℝ, (gram u L 2 a t).PosSemidef) ↔
      ‖a 2 - (a 1) ^ 2‖ ≤ 1 - ‖a 1‖ ^ 2 ∧
      2 * ‖a 2‖ ^ 2 ≤ 1 ∧ ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 ≤ 1 := by
  have ha3 := ha 3 (by norm_num)
  have ha4 := ha 4 (by norm_num)
  have ha5 := ha 5 (by norm_num)
  have ha6 := ha 6 (by norm_num)
  rw [all_probes_posSemidef_iff_bounded_patterns
    (by decide : 0 < 3) hu hU hL hw hsupp 2 a ha hconj]
  constructor
  · intro h
    have h11 := triangle_of_patterns a h0 hconj h 1 1 (by decide) (by decide)
    have h22 := triangle_of_patterns a h0 hconj h 2 2 (by decide) (by decide)
    have h12 := triangle_of_patterns a h0 hconj h 1 2 (by decide) (by decide)
    exact ⟨(triangle_equal_gap_iff (a 1) (a 2)).mp h11,
      by simpa [ha4, ← two_mul, triangle_zero_far_iff] using h22,
      by simpa [ha3, triangle_zero_far_iff] using h12⟩
  · rintro ⟨h11, h22, h12⟩ p _ hm hb
    rw [section_eq_triangle a h0 hconj p]
    set g : ℤ := p 1 - p 0
    set d : ℤ := p 2 - p 1
    have hg₀ : 1 ≤ g := by
      have h := hm (show (0 : Fin 3) < 1 by decide)
      omega
    have hd₀ : 1 ≤ d := by
      have h := hm (show (1 : Fin 3) < 2 by decide)
      omega
    have hg₁ : g ≤ 3 := hb 0 1 rfl
    have hd₁ : d ≤ 3 := hb 1 2 rfl
    have h1 : ‖a 1‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
      linarith only [h12, sq_nonneg ‖a 2‖])
    have h2 : ‖a 2‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
      linarith only [h12, sq_nonneg ‖a 1‖])
    interval_cases g <;> interval_cases d <;>
      simp [ha3, ha4, ha5, ha6, triangle_equal_gap_iff, triangle_zero_far_iff, h1, h2] <;>
      first | exact h11 | exact h12 | simpa [add_comm] using h12 | linarith only [h22]

end

end D5.S3.Analytic.MomentMinors.FiveBandTriplePositivity
