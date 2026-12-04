/- GID: D5/S3/Analytic/MomentMinors/FiveBandFiveProbeSharpSymbol
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/FiveBandFiveProbeSharpSymbol
   mirror-E: none(waiver:five-band-five-probe-sharp-symbol)
   anchors: []
   utility: none
   digest: An attained sharp five-band symbol floor from five-probe positivity. -/
import D5.S3.Analytic.MomentMinors.FiveBandFourProbeSharpSymbol

/-! # The sharp five-band symbol floor at five probes -/

namespace D5.S3.Analytic.MomentMinors.FiveBandFiveProbeSharpSymbol

open Finset Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder
open MultibandProbePositivity MultibandSymbolLowerBound
open FiveBandFourProbeSharpSymbol (attainingCoefficients weighted_rows_posSemidef)
open ThreeBandProbePositivity (normalization)

private theorem palindromic_probe (a : ℤ → ℂ) (h0 : a 0 = 1)
    (ha : ∀ d, 2 < |d| → a d = 0) (hc : ∀ d, a (-d) = conj (a d))
    (z : ℂ) (hz : ‖z‖ = 1) (p q t : ℝ) (ht : 0 < t)
    (hPSD : (sectionMatrix a (fun i : Fin 5 => (i.val : ℤ))).PosSemidef) :
    0 ≤ p ^ 2 + q ^ 2 + t ^ 2 / 2 + 2 * q * (p + t) * (a 1 * z).re +
      (2 * p * t + q ^ 2) * (a 2 * z ^ 2).re := by
  let s := Real.sqrt (2 * p ^ 2 + 2 * q ^ 2 + t ^ 2)
  have hn : 0 < 2 * p ^ 2 + 2 * q ^ 2 + t ^ 2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hn
  have hss : s ^ 2 = 2 * p ^ 2 + 2 * q ^ 2 + t ^ 2 := Real.sq_sqrt hn.le
  let v : Fin 5 → ℝ := ![p / s, q / s, t / s, q / s, p / s]
  have hv : (∑ i, v i ^ 2) = 1 := by
    norm_num [v, Fin.sum_univ_five]
    field_simp [hs.ne']
    nlinarith
  have hlag1 : s ^ 2 * lag v 1 = 2 * q * (p + t) := by
    norm_num [lag, v, Fin.sum_univ_five, Fin.isValue]
    field_simp [hs.ne']
    ring
  have hlag2 : s ^ 2 * lag v 2 = 2 * p * t + q ^ 2 := by
    norm_num [lag, v, Fin.sum_univ_five, Fin.isValue]
    field_simp [hs.ne']
    ring
  have h := weighted_lags_nonneg 2 a ha hc z hz v hv hPSD
  rw [h0, show Icc 1 2 = {1, 2} by decide] at h
  have hsmall : 0 ≤ 1 + 2 * (lag v 1 * (a 1 * z).re + lag v 2 * (a 2 * z ^ 2).re) := by
    simpa only [sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton,
      Complex.one_re, pow_one, Nat.cast_one, Nat.cast_ofNat] using h
  have hscaled := mul_nonneg (sq_nonneg s) hsmall
  rw [show s ^ 2 * (1 + 2 * (lag v 1 * (a 1 * z).re + lag v 2 * (a 2 * z ^ 2).re)) =
    s ^ 2 + 2 * ((s ^ 2 * lag v 1) * (a 1 * z).re +
      (s ^ 2 * lag v 2) * (a 2 * z ^ 2).re) by ring,
    hlag1, hlag2, hss] at hscaled
  linarith only [hscaled]

private theorem phase_floor (a : ℤ → ℂ) (h0 : a 0 = 1)
    (ha : ∀ d, 2 < |d| → a d = 0) (hc : ∀ d, a (-d) = conj (a d))
    (z : ℂ) (hz : ‖z‖ = 1) (r p q x : ℝ) (hr : 0 < r) (hr_sq : r ^ 2 = 1 / 3)
    (hp : p = x * q + r) (hq : q = x * (p + 1) + r * q)
    (ht : 1 = 2 * (x * q) + 2 * (r * p))
    (hweight : 2 * p + q ^ 2 ≤ 2 * q * (p + 1)) (hweight_pos : 0 < 2 * q * (p + 1))
    (hconsecutive : (sectionMatrix a (fun i : Fin 5 => (i.val : ℤ))).PosSemidef)
    (hdoubled : (sectionMatrix a (fun i : Fin 5 => 2 * (i.val : ℤ))).PosSemidef) :
    1 - 2 * (x + r) ≤ 1 + 2 * (a 1 * z + a 2 * z ^ 2).re := by
  let b : ℤ → ℂ := fun j => a (2 * j)
  have ha_scale : ∀ d, 2 < |d| → b d = 0 := by
    intro d hd
    apply ha
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    omega
  have hc_scale : ∀ d, b (-d) = conj (b d) := by
    intro d
    simp [b, mul_neg, hc]
  have hscaled : (sectionMatrix b (fun i : Fin 5 => (i.val : ℤ))).PosSemidef := by
    have he : sectionMatrix b (fun i : Fin 5 => (i.val : ℤ)) =
        sectionMatrix a (fun i : Fin 5 => 2 * (i.val : ℤ)) := by
      ext i j
      simp [sectionMatrix, b, mul_sub]
    exact he ▸ hdoubled
  have hzen : ‖z ^ 2‖ = 1 := by simp [norm_pow, hz]
  have hb_two : b 2 = 0 := ha 4 (by decide)
  have hdouble := palindromic_probe b (by simpa [b] using h0) ha_scale hc_scale
    (z ^ 2) hzen r 1 (2 * r) (by positivity) hscaled
  rw [hb_two, zero_mul, Complex.zero_re, mul_zero, add_zero] at hdouble
  change 0 ≤ r ^ 2 + 1 ^ 2 + (2 * r) ^ 2 / 2 + 2 * 1 * (r + 2 * r) * (a 2 * z ^ 2).re
    at hdouble
  have hy : -r ≤ (a 2 * z ^ 2).re := by
    by_contra! h
    have hf := mul_neg_of_pos_of_neg (show 0 < 6 * r by linarith) (sub_neg.mpr h)
    nlinarith
  have hmain := palindromic_probe a h0 ha hc z hz p q 1 (by positivity) hconsecutive
  have heq : p ^ 2 + q ^ 2 + 1 / 2 =
      2 * q * (p + 1) * x + (2 * p + q ^ 2) * r := by
    linear_combination p * hp + q * hq + ht / 2
  have hgain := mul_nonneg (sub_nonneg.mpr hweight) (show 0 ≤ (a 2 * z ^ 2).re + r by linarith)
  have hcombined : 0 ≤ 2 * q * (p + 1) * ((a 1 * z).re + (a 2 * z ^ 2).re + (x + r)) := by
    nlinarith only [hmain, heq, hgain]
  have hsum := nonneg_of_mul_nonneg_right hcombined hweight_pos
  rw [Complex.add_re]
  linarith

private def gapPoints (g : Fin 4 → Fin 3) : Fin 5 → ℤ :=
  ![0, 1 + (g 0).val, 2 + (g 0).val + (g 1).val,
    3 + (g 0).val + (g 1).val + (g 2).val,
    4 + (g 0).val + (g 1).val + (g 2).val + (g 3).val]

private theorem gapPoints_cover (p : Fin 5 → ℤ) (h0 : p 0 = 0) (hm : StrictMono p)
    (hb : ∀ i j : Fin 5, j.val = i.val + 1 → p j - p i ≤ 3) :
    ∃ g, p = gapPoints g := by
  have hlo (i : Fin 4) : p i.castSucc < p i.succ := hm (by simp)
  have hhi (i : Fin 4) : p i.succ - p i.castSucc ≤ 3 := hb _ _ rfl
  let g (i : Fin 4) : Fin 3 :=
    ⟨(p i.succ - p i.castSucc - 1).toNat, by specialize hlo i; specialize hhi i; omega⟩
  have hstep (i : Fin 4) : ((g i).val : ℤ) = p i.succ - p i.castSucc - 1 := by
    dsimp [g]
    rw [Int.toNat_of_nonneg]
    specialize hlo i
    omega
  have h₀ : ((g 0).val : ℤ) = p 1 - p 0 - 1 := hstep 0
  have h₁ : ((g 1).val : ℤ) = p 2 - p 1 - 1 := hstep 1
  have h₂ : ((g 2).val : ℤ) = p 3 - p 2 - 1 := hstep 2
  have h₃ : ((g 3).val : ℤ) = p 4 - p 3 - 1 := hstep 3
  refine ⟨g, ?_⟩
  funext i
  fin_cases i <;> norm_num [gapPoints] <;> omega

private def adjacency (x r : ℝ) (p : Fin 5 → ℤ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    if |p j - p i| = 1 then x else if |p j - p i| = 2 then r else 0

private def integerAdjacency (p : Fin 5 → ℤ) (i j : Fin 5) : ℕ :=
  if |p j - p i| = 1 then 2 else if |p j - p i| = 2 then 7 else 0

/-- Integer weights for the mixed patterns requiring a nonconstant row certificate. -/
private def mixedWeight (g : Fin 4 → Fin 3) : Fin 5 → ℕ :=
  match (g 0).val, (g 1).val, (g 2).val, (g 3).val with
  | 0, 0, 0, 1 => ![5, 7, 6, 8, 5]
  | 0, 0, 1, 0 | 0, 0, 1, 2 => ![2, 1, 3, 2, 1]
  | 0, 0, 1, 1 => ![7, 3, 11, 10, 6]
  | 0, 1, 0, 0 => ![1, 2, 3, 1, 2]
  | 0, 1, 1, 0 | 0, 1, 1, 2 | 2, 1, 1, 0 | 2, 1, 1, 2 => ![1, 2, 3, 2, 1]
  | 0, 1, 1, 1 => ![1, 2, 3, 3, 2]
  | 0, 2, 1, 1 | 1, 0, 1, 1 | 1, 2, 1, 1
  | 2, 0, 1, 1 | 2, 2, 1, 1 => ![1, 1, 2, 3, 2]
  | 1, 0, 0, 0 => ![5, 8, 6, 7, 5]
  | 1, 0, 0, 1 => ![3, 5, 2, 5, 3]
  | 1, 0, 0, 2 => ![2, 3, 1, 2, 1]
  | 1, 1, 0, 0 => ![6, 10, 11, 3, 7]
  | 1, 1, 0, 1 | 1, 1, 0, 2 | 1, 1, 2, 0
  | 1, 1, 2, 1 | 1, 1, 2, 2 => ![2, 3, 2, 1, 1]
  | 1, 1, 1, 0 | 1, 1, 1, 2 => ![2, 3, 3, 2, 1]
  | 2, 0, 0, 1 => ![1, 2, 1, 3, 2]
  | 2, 1, 0, 0 => ![1, 2, 3, 1, 2]
  | 2, 1, 1, 1 => ![1, 2, 3, 3, 2]
  | _, _, _, _ => fun _ => 1

private theorem mixedWeight_pos : ∀ (g : Fin 4 → Fin 3) (i : Fin 5), 0 < mixedWeight g i := by
  decide

private theorem mixedWeight_rows :
    ∀ g : Fin 4 → Fin 3, g ≠ (fun _ => 0) → g ≠ (fun _ => 1) →
    ∀ i, ∑ j, integerAdjacency (gapPoints g) i j * mixedWeight g j ≤ 12 * mixedWeight g i := by
  decide

private theorem optimizer_pattern (g : Fin 4 → Fin 3) {x r p q : ℝ}
    (hx : 0 ≤ x) (hxmax : x ≤ 1 / 6) (hr : 0 < r) (hrmax : r ≤ 7 / 12)
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hr_sq : r ^ 2 = 1 / 3)
    (hp : p = x * q + r) (hq : q = x * (p + 1) + r * q)
    (ht : 1 = 2 * (x * q) + 2 * (r * p)) :
    (1 - (adjacency x r (gapPoints g)).map Complex.ofReal).PosSemidef := by
  let A := adjacency x r (gapPoints g)
  have hsym : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A, adjacency, Matrix.of_apply, abs_sub_comm]
  have hA : ∀ i j, 0 ≤ A i j := by
    intro i j
    simp only [A, adjacency, Matrix.of_apply]
    split_ifs <;> positivity
  suffices h : ∃ w : Fin 5 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, ∑ j, A i j * w j ≤ w i) by
    obtain ⟨w, hw, hrow⟩ := h
    exact weighted_rows_posSemidef A hsym hA w hw hrow
  by_cases consecutive : g = (fun _ => 0)
  · let w : Fin 5 → ℝ := ![p, q, 1, q, p]
    refine ⟨w, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [w] <;> positivity
    · intro i
      fin_cases i <;> norm_num [A, adjacency, gapPoints, consecutive, w, Fin.sum_univ_five] <;>
        nlinarith
  by_cases doubled : g = (fun _ => 1)
  · let w : Fin 5 → ℝ := ![r, 1, 2 * r, 1, r]
    refine ⟨w, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [w] <;> positivity
    · intro i
      fin_cases i <;> norm_num [A, adjacency, gapPoints, doubled, w, Fin.sum_univ_five] <;>
        nlinarith
  · refine ⟨fun i => (mixedWeight g i : ℝ), ?_, ?_⟩
    · intro i
      change 0 < (mixedWeight g i : ℝ)
      exact_mod_cast mixedWeight_pos g i
    · intro i
      have hupper (j : Fin 5) :
          A i j ≤ (integerAdjacency (gapPoints g) i j : ℝ) / 12 := by
        simp only [A, adjacency, Matrix.of_apply, integerAdjacency]
        split_ifs <;> norm_num <;> assumption
      calc
        _ ≤ ∑ j, ((integerAdjacency (gapPoints g) i j : ℝ) / 12) * mixedWeight g j := by
          exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hupper j) (by positivity)
        _ = (∑ j, (integerAdjacency (gapPoints g) i j : ℝ) * mixedWeight g j) / 12 := by
          rw [sum_div]
          apply sum_congr rfl
          intro j _
          ring
        _ ≤ (mixedWeight g i : ℝ) := by
          apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 12)).2
          rw [mul_comm]
          exact_mod_cast mixedWeight_rows g consecutive doubled i

private theorem attainingSection (x r : ℝ) (p : Fin 5 → ℤ) (hp : Function.Injective p) :
    sectionMatrix (attainingCoefficients x r) p = 1 - (adjacency x r p).map Complex.ofReal := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [sectionMatrix, attainingCoefficients, adjacency]
  · have hdiff : p j - p i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hp h.symm))
    simp only [sectionMatrix, attainingCoefficients, adjacency, Matrix.of_apply,
      Matrix.sub_apply, map_apply, Matrix.one_apply, hij, ite_false, hdiff, zero_sub]
    split_ifs <;> simp

/-- Five-probe positivity yields the least normalized five-band symbol for each eligible
generator, with an explicit attaining pair at phase one. -/
theorem sharp_five_probe_symbol_floor {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0) :
    let r := 1 / Real.sqrt 3
    let p := (1 + 2 * r) / (2 * (1 + r))
    let x := Real.sqrt ((p - r) * (1 - r) / (p + 1))
    let admissible (a : ℤ → ℂ) :=
      a 0 = 1 ∧ (∀ j, 2 < |j| → a j = 0) ∧ (∀ j, a (-j) = conj (a j)) ∧
      (∀ t : Fin 5 → ℝ, (gram u L 2 a t).PosSemidef)
    (∃ a, admissible a ∧ a 1 = ((-x : ℝ) : ℂ) ∧ a 2 = ((-r : ℝ) : ℂ) ∧
      1 + 2 * (a 1 + a 2).re = 1 - 2 * (x + r)) ∧
    (∀ a z, admissible a → ‖z‖ = 1 →
      1 - 2 * (x + r) ≤ 1 + 2 * (a 1 * z + a 2 * z ^ 2).re) := by
  dsimp only
  let r := 1 / Real.sqrt 3
  let p := (1 + 2 * r) / (2 * (1 + r))
  let x := Real.sqrt ((p - r) * (1 - r) / (p + 1))
  let q := Real.sqrt (p + 1) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = 1 / 3 := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr_max : r ≤ 7 / 12 := by nlinarith
  have hr_min : 23 / 40 ≤ r := by nlinarith
  have hr_one : 0 < 1 - r := by linarith
  have hp_linear : p = (1 + 3 * r) / 4 := by
    dsimp only [p]
    field_simp
    nlinarith
  have hp_pos : 0 < p := by linarith
  have hp_sub : p - r = (1 - r) / 4 := by linarith
  have hp1 : 0 < p + 1 := by positivity
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = (p - r) * (1 - r) / (p + 1) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hr_one.le) hp1.le)
  have hq_pos : 0 < q := div_pos (Real.sqrt_pos.2 hp1) (by norm_num)
  have hq_sq : q ^ 2 = (p + 1) / 4 := by
    dsimp only [q]
    rw [div_pow, Real.sq_sqrt hp1.le]
    norm_num
  have hxq : x * q = (1 - r) / 4 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity : 0 ≤ (1 - r) / 4)).mp
    rw [mul_pow, hx_sq, hq_sq, hp_sub]
    field_simp [hp1.ne']
  have hp_row : p = x * q + r := by linarith
  have hq_row : q = x * (p + 1) + r * q := by
    apply mul_right_cancel₀ hq_pos.ne'
    calc
      q * q = (p + 1) / 4 := by nlinarith
      _ = (x * q) * (p + 1) + r * q ^ 2 := by rw [hxq, hq_sq]; ring
      _ = (x * (p + 1) + r * q) * q := by ring
  have ht_row : 1 = 2 * (x * q) + 2 * (r * p) := by
    rw [hxq, hp_linear]
    nlinarith
  have hq_min : 16 / 25 ≤ q := by nlinarith
  have hx_max : x ≤ 1 / 6 := by
    have h := mul_le_mul_of_nonneg_left hq_min hx
    rw [hxq] at h
    linarith
  have hweight : 2 * p + q ^ 2 ≤ 2 * q * (p + 1) := by
    have h := mul_le_mul_of_nonneg_right hq_min hp1.le
    nlinarith [hq_sq]
  have hweight_pos : 0 < 2 * q * (p + 1) := by positivity
  refine ⟨?_, ?_⟩
  · let a := attainingCoefficients x r
    have ha₀ : a 0 = 1 := by simp [a, attainingCoefficients]
    have ha₁ : a 1 = ((-x : ℝ) : ℂ) := by norm_num [a, attainingCoefficients]
    have ha₂ : a 2 = ((-r : ℝ) : ℂ) := by norm_num [a, attainingCoefficients]
    have ha : ∀ d, 2 < |d| → a d = 0 := by
      intro d hd
      have h₀ : d ≠ 0 := by rintro rfl; norm_num at hd
      have h₁ : |d| ≠ 1 := by omega
      simp [a, attainingCoefficients, h₀, h₁, ne_of_gt hd]
    have hc : ∀ d, a (-d) = conj (a d) := by
      intro d
      simp only [a, attainingCoefficients, abs_neg, neg_eq_zero]
      split_ifs <;> simp
    refine ⟨a, ⟨ha₀, ha, hc, ?_⟩, ha₁, ha₂, ?_⟩
    · apply (all_probes_posSemidef_iff_bounded_patterns (by decide : 0 < 5)
        hu hU hL hw hsupp 2 a ha hc).2
      intro sites hs₀ hmono hbounded
      obtain ⟨g, rfl⟩ := gapPoints_cover sites hs₀ hmono (by simpa using hbounded)
      rw [show sectionMatrix a (gapPoints g) =
        1 - (adjacency x r (gapPoints g)).map Complex.ofReal from
        attainingSection x r (gapPoints g) hmono.injective]
      exact optimizer_pattern g hx hx_max hr hr_max hp_pos hq_pos hr_sq hp_row hq_row ht_row
    · simp only [ha₁, ha₂, Complex.add_re, Complex.ofReal_re]
      ring
  · rintro a z ⟨h0, ha, hc, hPSD⟩ hz
    have hpatterns := (all_probes_posSemidef_iff_bounded_patterns (by decide : 0 < 5)
        hu hU hL hw hsupp 2 a ha hc).1 hPSD
    have hconsecutive := hpatterns (fun i : Fin 5 => (i.val : ℤ)) rfl
      (by
        intro i j hij
        change (i.val : ℤ) < j.val
        exact_mod_cast (show i.val < j.val from hij))
      (by intro i j hij; omega)
    have hdoubled := hpatterns (fun i : Fin 5 => 2 * (i.val : ℤ)) rfl
      (by
        intro i j hij
        change 2 * (i.val : ℤ) < 2 * (j.val : ℤ)
        change i.val < j.val at hij
        omega)
      (by intro i j hij; omega)
    exact phase_floor a h0 ha hc z hz r p q x hr hr_sq hp_row hq_row ht_row hweight hweight_pos
      hconsecutive hdoubled

end D5.S3.Analytic.MomentMinors.FiveBandFiveProbeSharpSymbol
