/- GID: D5/S3/Analytic/MomentMinors/FiveBandFourProbeSharpSymbol
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/FiveBandFourProbeSharpSymbol
   mirror-E: none(waiver:five-band-four-probe-sharp-symbol)
   anchors: []
   utility: none
   digest: An attained sharp five-band symbol floor from four-probe positivity. -/
import D5.S3.Analytic.MomentMinors.MultibandSymbolLowerBound

/-! # The sharp five-band symbol floor at four probes -/

namespace D5.S3.Analytic.MomentMinors.FiveBandFourProbeSharpSymbol
open Finset Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder
open D5.S3.Analytic.MomentMinors.MultibandProbePositivity
open D5.S3.Analytic.MomentMinors.MultibandSymbolLowerBound
open D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity (normalization)

private theorem palindromic_probe (a : ℤ → ℂ) (h0 : a 0 = 1)
    (ha : ∀ d, 2 < |d| → a d = 0) (hc : ∀ d, a (-d) = conj (a d))
    (z : ℂ) (hz : ‖z‖ = 1) (p : ℝ)
    (hPSD : (sectionMatrix a (fun i : Fin 4 => (i.val : ℤ))).PosSemidef) :
    0 ≤ p ^ 2 + 1 + (2 * p + 1) * (a 1 * z).re + (2 * p) * (a 2 * z ^ 2).re := by
  let s := Real.sqrt (2 * p ^ 2 + 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = 2 * p ^ 2 + 2 := Real.sq_sqrt (by positivity)
  let v : Fin 4 → ℝ := ![p / s, 1 / s, 1 / s, p / s]
  have hv : (∑ i, v i ^ 2) = 1 := by
    norm_num [v, Fin.sum_univ_four]
    field_simp [hs.ne']
    nlinarith
  have hlag1 : s ^ 2 * lag v 1 = 2 * p + 1 := by
    norm_num [lag, v, Fin.sum_univ_four, Fin.isValue]
    field_simp [hs.ne']
    ring
  have hlag2 : s ^ 2 * lag v 2 = 2 * p := by
    norm_num [lag, v, Fin.sum_univ_four, Fin.isValue]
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
    (z : ℂ) (hz : ‖z‖ = 1) (r m : ℝ) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hr_eq : r ^ 2 + r = 1) (hm_eq : m ^ 2 + m = 1 + r)
    (hconsecutive : (sectionMatrix a (fun i : Fin 4 => (i.val : ℤ))).PosSemidef)
    (hdoubled : (sectionMatrix a (fun i : Fin 4 => 2 * (i.val : ℤ))).PosSemidef) :
    1 - 2 * m ≤ 1 + 2 * (a 1 * z + a 2 * z ^ 2).re := by
  let b : ℤ → ℂ := fun j => a (2 * j)
  have ha_scale : ∀ d, 2 < |d| → b d = 0 := by
    intro d hd
    apply ha
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    omega
  have hc_scale : ∀ d, b (-d) = conj (b d) := by
    intro d
    simp [b, mul_neg, hc]
  have hscaled : (sectionMatrix b (fun i : Fin 4 => (i.val : ℤ))).PosSemidef := by
    have he : sectionMatrix b (fun i : Fin 4 => (i.val : ℤ)) =
        sectionMatrix a (fun i : Fin 4 => 2 * (i.val : ℤ)) := by
      ext i j
      simp [sectionMatrix, b, mul_sub]
    exact he ▸ hdoubled
  have hzen : ‖z ^ 2‖ = 1 := by simp [norm_pow, hz]
  have hb_two : b 2 = 0 := ha 4 (by decide)
  have hdouble := palindromic_probe b (by simpa [b] using h0) ha_scale hc_scale
    (z ^ 2) hzen r hscaled
  rw [hb_two, zero_mul, Complex.zero_re, mul_zero, add_zero] at hdouble
  change 0 ≤ r ^ 2 + 1 + (2 * r + 1) * (a 2 * z ^ 2).re at hdouble
  have hr_factor : 0 < 2 * r + 1 := by linarith
  have hy : -r ≤ (a 2 * z ^ 2).re := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg hr_factor (sub_neg.mpr h)
    nlinarith
  let p := -((a 1 * z).re + (a 2 * z ^ 2).re)
  have hfull := palindromic_probe a h0 ha hc z hz p hconsecutive
  have hp : p ^ 2 + p ≤ 1 + r := by
    dsimp [p] at hfull ⊢
    nlinarith
  have hpm : p ≤ m := by
    by_contra! h
    have hpos : 0 < p + m + 1 := by linarith
    have hmul := mul_pos (sub_pos.mpr h) hpos
    nlinarith
  rw [Complex.add_re]
  linarith [show p = -((a 1 * z).re + (a 2 * z ^ 2).re) from rfl]

private theorem weighted_rows_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hsym : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hrow : ∀ i, ∑ j, A i j * w j ≤ w i) :
    (1 - A.map Complex.ofReal).PosSemidef := by
  let M : Matrix ι ι ℂ := 1 - A.map Complex.ofReal
  have hH : M.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [M]
    · simp [M, hij, Ne.symm hij, hsym i j]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro c
  have hself : IsSelfAdjoint (star c ⬝ᵥ M *ᵥ c) :=
    hH.star_dotProduct_mulVec_comm c c
  apply (Complex.re_nonneg_iff_nonneg hself).mp
  have hdiag (i : ι) : (star (c i) * c i).re = ‖c i‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hterm (i j : ι) :
      (star (c i) * ((A i j : ℂ) * c j)).re ≤ A i j * (‖c i‖ * ‖c j‖) := by
    rw [show star (c i) * ((A i j : ℂ) * c j) =
      (A i j : ℂ) * (star (c i) * c j) by ring, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (hA i j)
    simpa using Complex.re_le_norm (star (c i) * c j)
  let v : ι → ℝ := fun i => ‖c i‖ / w i
  have hv (i : ι) : w i * v i = ‖c i‖ := by
    dsimp [v]
    field_simp [(hw i).ne']
  have hprod (i j : ι) :
      A i j * (‖c i‖ * ‖c j‖) ≤
        A i j * w i * w j * ((v i ^ 2 + v j ^ 2) / 2) := by
    rw [← hv i, ← hv j]
    have hsq : v i * v j ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      nlinarith [sq_nonneg (v i - v j)]
    calc
      _ = (A i j * w i * w j) * (v i * v j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity [hA i j, hw i, hw j])
  have split (i j : ι) :
      A i j * w i * w j * ((v i ^ 2 + v j ^ 2) / 2) =
        (v i ^ 2 * w i * (A i j * w j) + v j ^ 2 * w j * (A j i * w i)) / 2 := by
    rw [← hsym i j]
    ring
  have hsum :
      (∑ i, ∑ j, A i j * w i * w j * ((v i ^ 2 + v j ^ 2) / 2)) =
        ∑ i, v i ^ 2 * w i * (∑ j, A i j * w j) := by
    have hswap : (∑ i, ∑ j, v j ^ 2 * w j * (A j i * w i)) =
        ∑ i, ∑ j, v i ^ 2 * w i * (A i j * w j) := sum_comm
    simp_rw [split, ← sum_div, sum_add_distrib, hswap, ← mul_sum]
    ring
  change 0 ≤ (star c ⬝ᵥ ((1 - A.map Complex.ofReal) *ᵥ c)).re
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, map_apply, hdiag]
  apply sub_nonneg.mpr
  calc
    _ ≤ (∑ i, ∑ j, A i j * w i * w j * ((v i ^ 2 + v j ^ 2) / 2)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => (hterm i j).trans (hprod i j)
    _ = ∑ i, v i ^ 2 * w i * (∑ j, A i j * w j) := hsum
    _ ≤ ∑ i, ‖c i‖ ^ 2 := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ v i ^ 2 * w i * w i := mul_le_mul_of_nonneg_left (hrow i) (by positivity [hw i])
        _ = (w i * v i) ^ 2 := by ring
        _ = _ := by rw [hv i]

private def gapPoints (g : Fin 3 → Fin 3) : Fin 4 → ℤ :=
  ![0, 1 + (g 0).val, 2 + (g 0).val + (g 1).val,
    3 + (g 0).val + (g 1).val + (g 2).val]

private theorem gapPoints_cover (p : Fin 4 → ℤ) (h0 : p 0 = 0) (hm : StrictMono p)
    (hb : ∀ i j : Fin 4, j.val = i.val + 1 → p j - p i ≤ 3) :
    ∃ g, p = gapPoints g := by
  have hlo (i : Fin 3) : p i.castSucc < p i.succ := hm (by simp)
  have hhi (i : Fin 3) : p i.succ - p i.castSucc ≤ 3 := hb _ _ rfl
  let g (i : Fin 3) : Fin 3 :=
    ⟨(p i.succ - p i.castSucc - 1).toNat, by specialize hlo i; specialize hhi i; omega⟩
  have hstep (i : Fin 3) : ((g i).val : ℤ) = p i.succ - p i.castSucc - 1 := by
    dsimp [g]
    rw [Int.toNat_of_nonneg]
    specialize hlo i
    omega
  have h₀ : ((g 0).val : ℤ) = p 1 - p 0 - 1 := hstep 0
  have h₁ : ((g 1).val : ℤ) = p 2 - p 1 - 1 := hstep 1
  have h₂ : ((g 2).val : ℤ) = p 3 - p 2 - 1 := hstep 2
  refine ⟨g, ?_⟩
  funext i
  fin_cases i <;> norm_num [gapPoints] <;> omega

private def adjacency (x r : ℝ) (p : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if |p j - p i| = 1 then x else if |p j - p i| = 2 then r else 0

private def integerAdjacency (p : Fin 4 → ℤ) (i j : Fin 4) : ℕ :=
  if |p j - p i| = 1 then 2 else if |p j - p i| = 2 then 5 else 0

/-- Integer weights for the mixed patterns with a row needing more than unit weight. -/
private def mixedWeight (g : Fin 3 → Fin 3) : Fin 4 → ℕ :=
  match (g 0).val, (g 1).val, (g 2).val with
  | 0, 0, 1 => ![6, 4, 8, 5]
  | 1, 0, 0 => ![5, 8, 4, 6]
  | 0, 1, 1 => ![1, 3, 4, 3]
  | 1, 1, 0 => ![3, 4, 3, 1]
  | 1, 1, 2 => ![2, 3, 2, 1]
  | 2, 1, 1 => ![1, 2, 3, 2]
  | _, _, _ => fun _ => 1

private theorem mixedWeight_pos : ∀ (g : Fin 3 → Fin 3) (i : Fin 4), 0 < mixedWeight g i := by
  decide

private theorem mixedWeight_rows :
    ∀ g : Fin 3 → Fin 3, g ≠ (fun _ => 0) → g ≠ (fun _ => 1) →
    ∀ i, ∑ j, integerAdjacency (gapPoints g) i j * mixedWeight g j ≤ 8 * mixedWeight g i := by
  decide

private theorem optimizer_pattern (g : Fin 3 → Fin 3) {x r m : ℝ}
    (hx : 0 ≤ x) (hxmax : x ≤ 1 / 4) (hr : 0 < r) (hrmax : r ≤ 5 / 8)
    (hm : 0 < m) (hx_eq : x = m - r) (hr_eq : r ^ 2 + r = 1)
    (hm_eq : m ^ 2 + m = 1 + r) :
    (1 - (adjacency x r (gapPoints g)).map Complex.ofReal).PosSemidef := by
  let A := adjacency x r (gapPoints g)
  have hsym : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A, adjacency, Matrix.of_apply, abs_sub_comm]
  have hA : ∀ i j, 0 ≤ A i j := by
    intro i j
    simp only [A, adjacency, Matrix.of_apply]
    split_ifs <;> positivity
  suffices h : ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, ∑ j, A i j * w j ≤ w i) by
    obtain ⟨w, hw, hrow⟩ := h
    exact weighted_rows_posSemidef A hsym hA w hw hrow
  by_cases consecutive : g = (fun _ => 0)
  · let w : Fin 4 → ℝ := ![m, 1, 1, m]
    refine ⟨w, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [w] <;> positivity
    · intro i
      fin_cases i <;> norm_num [A, adjacency, gapPoints, consecutive, w, Fin.sum_univ_four] <;>
        nlinarith [show (m - r) * m + r * m = m ^ 2 by ring]
  by_cases doubled : g = (fun _ => 1)
  · let w : Fin 4 → ℝ := ![r, 1, 1, r]
    refine ⟨w, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [w] <;> positivity
    · intro i
      fin_cases i <;> norm_num [A, adjacency, gapPoints, doubled, w, Fin.sum_univ_four] <;>
        nlinarith
  · refine ⟨fun i => (mixedWeight g i : ℝ), ?_, ?_⟩
    · intro i
      change 0 < (mixedWeight g i : ℝ)
      exact_mod_cast mixedWeight_pos g i
    · intro i
      have hupper (j : Fin 4) :
          A i j ≤ (integerAdjacency (gapPoints g) i j : ℝ) / 8 := by
        simp only [A, adjacency, Matrix.of_apply, integerAdjacency]
        split_ifs <;> norm_num <;> assumption
      calc
        _ ≤ ∑ j, ((integerAdjacency (gapPoints g) i j : ℝ) / 8) * mixedWeight g j := by
          exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hupper j) (by positivity)
        _ = (∑ j, (integerAdjacency (gapPoints g) i j : ℝ) * mixedWeight g j) / 8 := by
          rw [sum_div]
          apply sum_congr rfl
          intro j _
          ring
        _ ≤ (mixedWeight g i : ℝ) := by
          apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).2
          rw [mul_comm]
          exact_mod_cast mixedWeight_rows g consecutive doubled i

private def attainingCoefficients (x r : ℝ) (j : ℤ) : ℂ :=
  if j = 0 then 1 else if |j| = 1 then (-x : ℝ) else if |j| = 2 then (-r : ℝ) else 0

private theorem attainingSection (x r : ℝ) (p : Fin 4 → ℤ) (hp : Function.Injective p) :
    sectionMatrix (attainingCoefficients x r) p = 1 - (adjacency x r p).map Complex.ofReal := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [sectionMatrix, attainingCoefficients, adjacency]
  · have hdiff : p j - p i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hp h.symm))
    simp only [sectionMatrix, attainingCoefficients, adjacency, Matrix.of_apply,
      Matrix.sub_apply, map_apply, Matrix.one_apply, hij, ite_false, hdiff, zero_sub]
    split_ifs <;> simp

/-- Four-probe positivity yields the least normalized five-band symbol for each eligible
generator, with an explicit attaining pair at phase one. -/
theorem sharp_four_probe_symbol_floor {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0) :
    let r := (Real.sqrt 5 - 1) / 2
    let m := (Real.sqrt (5 + 4 * r) - 1) / 2
    let admissible (a : ℤ → ℂ) :=
      a 0 = 1 ∧ (∀ j, 2 < |j| → a j = 0) ∧ (∀ j, a (-j) = conj (a j)) ∧
      (∀ t : Fin 4 → ℝ, (gram u L 2 a t).PosSemidef)
    (∃ a, admissible a ∧ a 1 = ((-(m - r) : ℝ) : ℂ) ∧ a 2 = ((-r : ℝ) : ℂ) ∧
      1 + 2 * (a 1 + a 2).re = 1 - 2 * m) ∧
    (∀ a z, admissible a → ‖z‖ = 1 →
      1 - 2 * m ≤ 1 + 2 * (a 1 * z + a 2 * z ^ 2).re) := by
  dsimp only
  let r := (Real.sqrt 5 - 1) / 2
  let m := (Real.sqrt (5 + 4 * r) - 1) / 2
  let x := m - r
  have hr_sqrt : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : 0 < r := by
    dsimp [r]
    nlinarith [Real.sqrt_nonneg 5]
  have hr_eq : r ^ 2 + r = 1 := by
    dsimp only [r]
    nlinarith
  have hm_sqrt : Real.sqrt (5 + 4 * r) ^ 2 = 5 + 4 * r :=
    Real.sq_sqrt (by positivity)
  have hm : 0 < m := by
    dsimp [m]
    nlinarith [Real.sqrt_nonneg (5 + 4 * r)]
  have hm_eq : m ^ 2 + m = 1 + r := by
    dsimp only [m]
    nlinarith
  have hx : 0 ≤ x := by
    apply sub_nonneg.mpr
    by_contra! hc
    have hneg := mul_pos (sub_pos.mpr hc) (show 0 < r + m + 1 by positivity)
    nlinarith
  have hrmax : r ≤ 5 / 8 := by nlinarith
  have hx_eq : x ^ 2 + (2 * r + 1) * x = r := by
    dsimp only [x]
    nlinarith
  have hxmax : x ≤ 1 / 4 := by
    by_contra! hc
    have hpos := mul_pos (sub_pos.mpr hc) (show 0 < x + 1 / 4 + (2 * r + 1) by positivity)
    nlinarith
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
    · apply (all_probes_posSemidef_iff_bounded_patterns (by decide : 0 < 4)
        hu hU hL hw hsupp 2 a ha hc).2
      intro p hp₀ hmono hbounded
      obtain ⟨g, rfl⟩ := gapPoints_cover p hp₀ hmono (by simpa using hbounded)
      rw [show sectionMatrix a (gapPoints g) =
        1 - (adjacency x r (gapPoints g)).map Complex.ofReal from
        attainingSection x r (gapPoints g) hmono.injective]
      exact optimizer_pattern g hx hxmax hr hrmax hm rfl hr_eq hm_eq
    · simp only [ha₁, ha₂, Complex.add_re, Complex.ofReal_re, x]
      ring
  · rintro a z ⟨h0, ha, hc, hPSD⟩ hz
    have hp := (all_probes_posSemidef_iff_bounded_patterns (by decide : 0 < 4)
        hu hU hL hw hsupp 2 a ha hc).1 hPSD
    have hconsecutive := hp (fun i : Fin 4 => (i.val : ℤ)) rfl
      (by
        intro i j hij
        change (i.val : ℤ) < j.val
        exact_mod_cast (show i.val < j.val from hij))
      (by intro i j hij; omega)
    have hdoubled := hp (fun i : Fin 4 => 2 * (i.val : ℤ)) rfl
      (by
        intro i j hij
        change 2 * (i.val : ℤ) < 2 * (j.val : ℤ)
        change i.val < j.val at hij
        omega)
      (by intro i j hij; omega)
    exact phase_floor a h0 ha hc z hz r m hr.le hm.le hr_eq hm_eq hconsecutive hdoubled

end D5.S3.Analytic.MomentMinors.FiveBandFourProbeSharpSymbol
