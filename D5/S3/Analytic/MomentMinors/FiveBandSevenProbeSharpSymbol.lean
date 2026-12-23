/- GID: D5/S3/Analytic/MomentMinors/FiveBandSevenProbeSharpSymbol
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/FiveBandSevenProbeSharpSymbol
   mirror-E: none(waiver:five-band-seven-probe-sharp-symbol)
   anchors: []
   utility: none
   digest: An attained sharp five-band symbol floor from seven-probe positivity. -/
import D5.S3.Analytic.MomentMinors.FiveBandGapCompression

/-! # The sharp five-band symbol floor at seven probes -/

open Finset Matrix Set MeasureTheory
open scoped ComplexConjugate ComplexOrder
namespace D5.S3.Analytic.MomentMinors.FiveBandSevenProbeSharpSymbol
open MultibandProbePositivity MultibandSymbolLowerBound FiveBandGapCompression
open FiveBandFourProbeSharpSymbol (attainingCoefficients weighted_rows_posSemidef)
open ThreeBandProbePositivity (normalization)

private theorem sum_univ_seven {R : Type*} [AddCommMonoid R] (v : Fin 7 → R) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_six]
  simp only [Fin.succ]
  abel

private def sites (g : Fin 6 → Fin 2) (i : Fin 7) : ℤ :=
  let d (k : Fin 6) : ℤ := (g k).val + 1
  ![0, d 0, d 0 + d 1, d 0 + d 1 + d 2,
    d 0 + d 1 + d 2 + d 3, d 0 + d 1 + d 2 + d 3 + d 4,
    d 0 + d 1 + d 2 + d 3 + d 4 + d 5] i

private def admissible (g : Fin 6 → Fin 2) : Prop :=
  (∀ i : Fin 6, g i = 0 →
    ∃ j : Fin 6, g j = 0 ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val)) ∧
  (∃ i : Fin 6, g i = 1) ∧ (∃ i : Fin 6, g i = 0)

private instance (g : Fin 6 → Fin 2) : Decidable (admissible g) := by
  unfold admissible
  infer_instance

private def edgeBound (d : ℤ) : ℕ :=
  if |d| = 1 then 47 else if |d| = 2 then 271 else 0

private def gapCode (g : Fin 6 → Fin 2) : ℕ :=
  ∑ i : Fin 6, 2 ^ i.val * (g i).val

private def certificate (g : Fin 6 → Fin 2) : Fin 7 → ℕ :=
  match gapCode g with
  | 1 => ![9, 16, 11, 18, 14, 12, 9]
  | 3 => ![10, 17, 21, 9, 20, 8, 12]
  | 4 => ![6, 2, 9, 9, 4, 6, 3]
  | 7 => ![9, 16, 19, 17, 6, 11, 5]
  | 8 => ![3, 6, 4, 9, 9, 2, 6]
  | 9 => ![9, 16, 4, 18, 16, 3, 9]
  | 12 => ![3, 1, 5, 6, 5, 1, 3]
  | 15 => ![16, 29, 36, 36, 30, 5, 17]
  | 32 => ![9, 12, 14, 18, 11, 16, 9]
  | 33 => ![12, 21, 10, 25, 10, 21, 12]
  | 35 => ![4, 6, 7, 4, 5, 5, 3]
  | 36 => ![9, 3, 16, 18, 4, 16, 9]
  | 39 => ![14, 25, 32, 33, 6, 27, 15]
  | 48 => ![12, 8, 20, 9, 21, 17, 10]
  | 49 => ![3, 5, 5, 4, 7, 6, 4]
  | 51 => ![7, 12, 15, 3, 15, 12, 7]
  | 56 => ![5, 11, 6, 17, 19, 16, 9]
  | 57 => ![15, 27, 6, 33, 32, 25, 14]
  | 60 => ![17, 5, 30, 36, 36, 29, 16]
  | _ => fun _ => 1

private def adjacency (x r : ℝ) (g : Fin 6 → Fin 2) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    if |sites g j - sites g i| = 1 then x else if |sites g j - sites g i| = 2 then r else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
-- Kernel reduction checks the finite table of seven-site row certificates.
private theorem mixed_psd (g : Fin 6 → Fin 2) (hg : admissible g) {x r : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 47 / 500) (hr : 0 ≤ r) (hr' : r ≤ 271 / 500) :
    (1 - (adjacency x r g).map Complex.ofReal).PosSemidef := by
  have hcertificate :
      ∀ (g : Fin 6 → Fin 2), admissible g →
        ∀ i : Fin 7, 0 < certificate g i ∧
          ∑ j : Fin 7, edgeBound (sites g j - sites g i) * certificate g j ≤
            500 * certificate g i := by
    decide +kernel
  have hsym (i j : Fin 7) : adjacency x r g i j = adjacency x r g j i := by
    simp [adjacency, abs_sub_comm]
  have hnonneg (i j : Fin 7) : 0 ≤ adjacency x r g i j := by
    simp only [adjacency, Matrix.of_apply]
    split_ifs <;> first | assumption | exact le_rfl
  apply D5.S3.Analytic.MomentMinors.FiveBandFourProbeSharpSymbol.weighted_rows_posSemidef
    _ hsym hnonneg (fun i => (certificate g i : ℝ))
  · intro i
    exact_mod_cast (hcertificate g hg i).1
  · intro i
    have hentry (j : Fin 7) :
        adjacency x r g i j ≤ (edgeBound (sites g j - sites g i) : ℝ) / 500 := by
      simp only [adjacency, Matrix.of_apply, edgeBound]
      split_ifs <;> norm_num <;> linarith
    have hcast :
        (∑ j : Fin 7, (edgeBound (sites g j - sites g i) : ℝ) * (certificate g j : ℝ))
          ≤ 500 * (certificate g i : ℝ) := by
      exact_mod_cast (hcertificate g hg i).2
    calc
      _ ≤ ∑ j : Fin 7, ((edgeBound (sites g j - sites g i) : ℝ) *
          (certificate g j : ℝ)) / 500 := by
        apply sum_le_sum
        intro j _
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (hentry j) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← sum_div]
        exact (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using hcast)

private theorem gap_word_cover (p : Fin 7 → ℤ) (hzero : p 0 = 0) (hp : StrictMono p)
    (hg : ∀ k, k + 1 < 7 → successiveGap p k ≤ 2)
    (hn : ∀ k, successiveGap p k = 1 → belongsToUnitPair (successiveGap p) k) :
    ∃ g : Fin 6 → Fin 2, p = sites g ∧
      (∀ i : Fin 6, g i = 0 → ∃ j : Fin 6, g j = 0 ∧
        (j.val + 1 = i.val ∨ i.val + 1 = j.val)) := by
  let g (i : Fin 6) : Fin 2 := ⟨(successiveGap p i.val - 1).toNat, by
    have hlo : p i.castSucc < p i.succ := hp (by simp)
    have hhi := hg i.val (by omega)
    have hgap : successiveGap p i.val = p i.succ - p i.castSucc := by
      rw [successiveGap, dite_eq_left (show i.val + 1<7 by omega)]
      rfl
    omega⟩
  have hstep (i : Fin 6) : ((g i).val : ℤ) + 1 = p i.succ - p i.castSucc := by
    have hlo : p i.castSucc < p i.succ := hp (by simp)
    have hgap : successiveGap p i.val = p i.succ - p i.castSucc := by
      rw [successiveGap, dite_eq_left (show i.val + 1<7 by omega)]
      rfl
    change ((successiveGap p i.val - 1).toNat : ℤ) + 1 = p i.succ - p i.castSucc
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hgap' (i : Fin 6) : successiveGap p i.val = ((g i).val : ℤ) + 1 := by
    rw [successiveGap, dite_eq_left (show i.val + 1<7 by omega)]
    exact (hstep i).symm
  refine ⟨g,?_,?_⟩
  · have h0 := hstep 0
    have h1 := hstep 1
    have h2 := hstep 2
    have h3 := hstep 3
    have h4 := hstep 4
    have h5 := hstep 5
    norm_num [Fin.castSucc, Fin.succ, Fin.isValue] at h0 h1 h2 h3 h4 h5
    funext i
    fin_cases i <;> norm_num [sites, Fin.isValue] <;> omega
  · intro i hi
    have hi' : successiveGap p i.val = 1 := by simp [hgap', hi]
    obtain ⟨_, ⟨hipos, hl⟩ | hr⟩ := hn i.val hi'
    · let j : Fin 6 := ⟨i.val - 1, by omega⟩
      have hgj := hgap' j
      have hj0 : g j = 0 := by
        change successiveGap p j.val = 1 at hl
        apply Fin.ext
        simp only [Fin.val_zero]
        omega
      exact ⟨j,hj0,Or.inl (by dsimp [j]; omega)⟩
    · have hjlt : i.val + 1 < 6 := by
        by_contra hh
        have hbad : ¬ i.val + 1 + 1<7 := by omega
        simp [successiveGap, hbad] at hr
      let j : Fin 6 := ⟨i.val + 1, hjlt⟩
      have hgj := hgap' j
      have hj0 : g j = 0 := by
        change successiveGap p j.val = 1 at hr
        apply Fin.ext
        simp only [Fin.val_zero]
        omega
      exact ⟨j,hj0,Or.inr rfl⟩

private theorem section_eq_identity_complement {x r : ℝ} {g : Fin 6 → Fin 2}
    (hm : Function.Injective (sites g)) :
    sectionMatrix (attainingCoefficients x r) (sites g) =
      1 - (adjacency x r g).map Complex.ofReal := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [sectionMatrix, attainingCoefficients, adjacency]
  · have hdiff : sites g j - sites g i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij (hm h.symm))
    simp only [sectionMatrix, attainingCoefficients, adjacency, Matrix.of_apply,
      Matrix.sub_apply, map_apply, Matrix.one_apply, hij, ite_false, hdiff, zero_sub]
    split_ifs <;> simp

private theorem consecutive_psd {x r p q s : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hp' : 0 < p) (hq' : 0 < q) (hs' : 0 < s)
    (hp : p = x * q + r * s) (hq : q = x * (p + s) + r)
    (hs : s = x * (q + 1) + r * (p + s)) (hc : 1 = 2 * x * s + 2 * r * q) :
    (1 - (adjacency x r (fun _ => 0)).map Complex.ofReal).PosSemidef := by
  let A := adjacency x r (fun _ => 0)
  have hsym (i j : Fin 7) : A i j = A j i := by simp [A, adjacency, abs_sub_comm]
  have hnonneg (i j : Fin 7) : 0 ≤ A i j := by
    simp only [A, adjacency, Matrix.of_apply]
    split_ifs <;> first | assumption | exact le_rfl
  let weight : Fin 7 → ℝ := ![p,q,s,1,s,q,p]
  apply weighted_rows_posSemidef A hsym hnonneg weight
  · intro i
    fin_cases i <;> norm_num [weight, Fin.isValue, hp', hq', hs']
  · intro i
    fin_cases i <;> norm_num [A, adjacency, sites, weight, sum_univ_seven, Fin.isValue] <;> linarith only [hp,hq,hs,hc]

private theorem doubled_psd {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hr' : r < 1)
    (hrzero : 2 * r^4 - 4 * r^2 + 1 = 0) :
    (1 - (adjacency x r (fun _ => 1)).map Complex.ofReal).PosSemidef := by
  let A := adjacency x r (fun _ => 1)
  have hsym (i j : Fin 7) : A i j = A j i := by simp [A, adjacency, abs_sub_comm]
  have hnonneg (i j : Fin 7) : 0 ≤ A i j := by
    simp only [A, adjacency, Matrix.of_apply]
    split_ifs <;> first | exact hx | exact hr.le | exact le_rfl
  let weight : Fin 7 → ℝ := ![r^2,r,1 - r^2,2 * r * (1 - r^2),1 - r^2,r,r^2]
  have hsub : 0 < 1 - r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1 + r by positivity)]
  apply weighted_rows_posSemidef A hsym hnonneg weight
  · intro i
    have hsquare : 0 < r^2 := by positivity
    have hcenter : 0 < 2 * r * (1 - r^2) := by positivity
    fin_cases i <;> first | exact hsquare | exact hr | exact hsub | exact hcenter
  · intro i
    fin_cases i <;> norm_num [A, adjacency, sites, weight, sum_univ_seven, Fin.isValue] <;> linarith only [hrzero]

private theorem feasible_candidate {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0)
    {x r p q s : ℝ} (hx : 0 < x) (hx' : x ≤ 47 / 500) (hr : 5411 / 10000 < r) (hr' : r ≤ 5412 / 10000)
    (hrzero : 2 * r^4 - 4 * r^2 + 1 = 0) (hp' : 0 < p) (hq' : 0 < q) (hs' : 0 < s)
    (hp : p = x * q + r * s) (hq : q = x * (p + s) + r)
    (hs : s = x * (q + 1) + r * (p + s)) (hc : 1 = 2 * x * s + 2 * r * q) :
    ∀ t : Fin 7 → ℝ, (gram u L 2 (attainingCoefficients x r) t).PosSemidef := by
  have hxr : x ≤ r := by linarith
  apply (all_probes_posSemidef_iff_no_isolated_unit_gap (by decide : 0<7)
    hu hU hL hw hsupp hx.le hxr).2
  intro sites' hzero hm hgap hno
  obtain ⟨g,rfl,hpairs⟩ := gap_word_cover sites' hzero hm hgap hno
  rw [section_eq_identity_complement hm.injective]
  classical
  by_cases hall0 : g = fun _ => 0
  · rw [hall0]
    exact consecutive_psd hx.le (by linarith) hp' hq' hs' hp hq hs hc
  by_cases hall1 : g = fun _ => 1
  · rw [hall1]
    exact doubled_psd hx.le (by linarith) (by linarith) hrzero
  have hmissing (k : Fin 2) (h : g ≠ fun _ => k) : ∃ i : Fin 6, g i ≠ k := by
    by_contra! hf
    exact h (funext hf)
  obtain ⟨i,hi⟩ := hmissing 0 hall0
  obtain ⟨j,hj⟩ := hmissing 1 hall1
  have hi' : g i = 1 := by
    apply Fin.ext
    have hi0 : (g i).val ≠ 0 := fun h => hi (Fin.ext h)
    have hi2 := (g i).isLt
    simpa using (show (g i).val = 1 by omega)
  have hj' : g j = 0 := by
    apply Fin.ext
    have hj1 : (g j).val ≠ 1 := fun h => hj (Fin.ext h)
    have hj2 := (g j).isLt
    simpa using (show (g j).val = 0 by omega)
  apply mixed_psd g ⟨hpairs,⟨i,hi'⟩,⟨j,hj'⟩⟩ hx.le hx' (by linarith) (by linarith)


private def secondBandPolynomial (r : ℝ) : ℝ := 2 * r^4 - 4 * r^2 + 1

private def consecutivePolynomial (r x : ℝ) : ℝ :=
  (1 - r - r^2) * (1 - 2 * r^2) - (4 + 5 * r + 4 * r^2) * x^2 + 2 * x^4

private theorem second_band_exists :
    ∃ r : ℝ, 5411 / 10000 < r ∧ r < 5412 / 10000 ∧ secondBandPolynomial r = 0 := by
  let f := fun r : ℝ => -secondBandPolynomial r
  have hc : Continuous f := by unfold f secondBandPolynomial; fun_prop
  have h := intermediate_value_Icc (a := (5411 / 10000 : ℝ)) (b := 5412 / 10000)
    (by norm_num) hc.continuousOn
  obtain ⟨r, hr, hz⟩ := h (show (0 : ℝ) ∈ Icc (f (5411 / 10000)) (f (5412 / 10000)) by
    constructor <;> norm_num [f, secondBandPolynomial])
  change - secondBandPolynomial r = 0 at hz
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, by linarith⟩
  · intro heq
    rw [← heq] at hz
    norm_num [secondBandPolynomial] at hz
  · intro heq
    rw [heq] at hz
    norm_num [secondBandPolynomial] at hz

private theorem consecutive_decreasing_radius {r s x : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hs : s ≤ 5412 / 10000) :
    consecutivePolynomial s x ≤ consecutivePolynomial r x := by
  have hs2 : s^2 ≤ (5412 / 10000 : ℝ)^2 :=
    pow_le_pow_left₀ (hr.trans hrs) hs 2
  have hsq := pow_le_pow_left₀ hr hrs 2
  have hprod := mul_le_mul
    (show 1 - s - s^2 ≤ 1 - r - r^2 by linarith)
    (show 1 - 2 * s^2 ≤ 1 - 2 * r^2 by linarith)
    (show 0 ≤ 1 - 2 * s^2 by nlinarith only [hs2])
    (show 0 ≤ 1 - r - r^2 by nlinarith only [hs, hrs, hsq, hs2])
  have hcoef := mul_le_mul_of_nonneg_right
    (show 4 + 5 * r + 4 * r^2 ≤ 4 + 5 * s + 4 * s^2 by linarith) (sq_nonneg x)
  unfold consecutivePolynomial
  linarith only [hprod,hcoef]

private theorem first_band_exists {r : ℝ} (hrlo : 5411 / 10000 < r) (hrhi : r < 5412 / 10000) :
    ∃ x : ℝ, 93 / 1000 < x ∧ x < 47 / 500 ∧ consecutivePolynomial r x = 0 := by
  let f := fun x : ℝ => -consecutivePolynomial r x
  have hc : Continuous f := by unfold f consecutivePolynomial; fun_prop
  have hlow : 0 < consecutivePolynomial r (93 / 1000) :=
    lt_of_lt_of_le (by norm_num [consecutivePolynomial])
      (consecutive_decreasing_radius (by linarith) hrhi.le le_rfl)
  have hhigh : consecutivePolynomial r (47 / 500) < 0 :=
    lt_of_le_of_lt
      (consecutive_decreasing_radius (by norm_num) hrlo.le hrhi.le)
      (by norm_num [consecutivePolynomial])
  have h := intermediate_value_Icc (a := (93 / 1000 : ℝ)) (b := 47 / 500)
    (by norm_num) hc.continuousOn
  obtain ⟨x, hx, hz⟩ := h (show (0 : ℝ) ∈ Icc (f (93 / 1000)) (f (47 / 500)) by
    constructor <;> dsimp [f] <;> linarith)
  change - consecutivePolynomial r x = 0 at hz
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, by linarith⟩
  · intro heq
    rw [← heq] at hz
    linarith
  · intro heq
    rw [heq] at hz
    linarith

private theorem second_band_eq_cos {r : ℝ} (hr : 0 < r) (hrhi : r < 1)
    (hz : secondBandPolynomial r = 0) : r = 1 / (2 * Real.cos (Real.pi / 8)) := by
  let c := Real.cos (Real.pi / 8)
  have hc : 1 / 2 < c := by
    dsimp [c]
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hdouble : 2 * c^2 - 1 = Real.sqrt 2 / 2 := by
    dsimp [c]
    rw [← Real.cos_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hquartic : 16 * c^4 - 16 * c^2 + 2 = 0 := by
    have h := congrArg (fun t : ℝ => t^2) hdouble
    change (2 * c^2 - 1)^2 = (Real.sqrt 2 / 2)^2 at h
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h
    nlinarith only [h]
  let s := 1 / (2 * c)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s < 1 := (div_lt_iff₀ (by linarith : 0 < 2 * c)).2 (by linarith)
  have hszero : secondBandPolynomial s = 0 := by
    dsimp [s, secondBandPolynomial]
    field_simp
    nlinarith only [hquartic]
  have hfactor : (r^2 - s^2) * (2 * (r^2 + s^2) - 4) = 0 := by
    unfold secondBandPolynomial at hz hszero
    linear_combination hz - hszero
  have hnegative : 2 * (r^2 + s^2) - 4 < 0 := by
    nlinarith only [mul_pos hr (sub_pos.mpr hrhi), mul_pos hs (sub_pos.mpr hs'), hrhi, hs']
  have hsq := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (ne_of_lt hnegative))
  exact (sq_eq_sq₀ hr.le hs.le).mp hsq

private theorem consecutive_row_parameters {r x : ℝ}
    (hrlo : 5411 / 10000 < r) (hrhi : r < 5412 / 10000)
    (hxlo : 93 / 1000 < x) (hxhi : x < 47 / 500) (hxzero : consecutivePolynomial r x = 0) :
    ∃ p q s : ℝ, 0 < p ∧ 0 < q ∧ 0 < s ∧
      p = x * q + r * s ∧ q = x * (p + s) + r ∧ s = x * (q + 1) + r * (p + s) ∧
      1 = 2 * x * s + 2 * r * q ∧ 2 * p * s + 2 * q + s^2 ≤ 2 * p * q + 2 * q * s + 2 * s := by
  let c := 1 - r - r^2
  let d := c - (2 + r) * x^2
  let a := 1 - x^2
  let b := (1 + r) * x
  have hr : 0 < r := by linarith
  have hx : 0 < x := by linarith
  have hr2lo : (5411 / 10000 : ℝ)^2 ≤ r^2 := pow_le_pow_left₀ (by norm_num) hrlo.le 2
  have hr2hi : r^2 ≤ (5412 / 10000 : ℝ)^2 := pow_le_pow_left₀ hr.le hrhi.le 2
  have hx2lo : (93 / 1000 : ℝ)^2 ≤ x^2 := pow_le_pow_left₀ (by norm_num) hxlo.le 2
  have hx2hi : x^2 ≤ (47 / 500 : ℝ)^2 := pow_le_pow_left₀ hx.le hxhi.le 2
  have hclo : 1 - (5412 / 10000 : ℝ) - (5412 / 10000)^2 ≤ c := by dsimp [c]; linarith
  have hchi : c ≤ 1 - (5411 / 10000 : ℝ) - (5411 / 10000)^2 := by dsimp [c]; linarith
  have hdlo : 1 - (5412 / 10000 : ℝ) - (5412 / 10000)^2 - (2 + 5412 / 10000) * (47 / 500)^2 ≤ d := by
    dsimp [d]
    have hprod : (2 + r) * x^2 ≤ (2 + 5412 / 10000) * (47 / 500)^2 :=
      mul_le_mul (by linarith) hx2hi (sq_nonneg x) (by norm_num)
    linarith only [hclo,hprod]
  have hdhi : d ≤ 1 - (5411 / 10000 : ℝ) - (5411 / 10000)^2 - (2 + 5411 / 10000) * (93 / 1000)^2 := by
    dsimp [d]
    have hprod : (2 + 5411 / 10000) * (93 / 1000)^2 ≤ (2 + r) * x^2 :=
      mul_le_mul (by linarith) hx2lo (by norm_num) (by positivity)
    linarith only [hchi,hprod]
  have hd : 0 < d := by linarith only [hdlo]
  have halo : 1 - (47 / 500 : ℝ)^2 ≤ a := by dsimp [a]; linarith
  have hahi : a ≤ 1 - (93 / 1000 : ℝ)^2 := by dsimp [a]; linarith
  have hblo : (1 + 5411 / 10000) * (93 / 1000) ≤ b := by
    exact mul_le_mul (by linarith) hxlo.le (by norm_num) (by positivity)
  have hbhi : b ≤ (1 + 5412 / 10000) * (47 / 500) := by
    exact mul_le_mul (by linarith) hxhi.le hx.le (by norm_num)
  let q := (r * c + b * x) / d
  let s := (a * x + b * r) / d
  let p := x * q + r * s
  have hlo_q : 71 / 100 ≤ q := by
    apply (le_div_iff₀ hd).2
    have h₁ := mul_le_mul hrlo.le hclo (by norm_num) hr.le
    have h₂ := mul_le_mul hblo hxlo.le (by norm_num) (by dsimp [b]; positivity)
    linarith only [hdhi,h₁,h₂]
  have hhi_q : q ≤ 73 / 100 := by
    apply (div_le_iff₀ hd).2
    have h₁ := mul_le_mul hrhi.le hchi (by linarith only [hclo]) (by norm_num)
    have h₂ := mul_le_mul hbhi hxhi.le hx.le (by norm_num)
    linarith only [hdlo,h₁,h₂]
  have hlo_s : 117 / 100 ≤ s := by
    apply (le_div_iff₀ hd).2
    have h₁ := mul_le_mul halo hxlo.le (by norm_num) (by linarith only [halo])
    have h₂ := mul_le_mul hblo hrlo.le (by norm_num) (by dsimp [b]; positivity)
    linarith only [hdhi,h₁,h₂]
  have hhi_s : s ≤ 121 / 100 := by
    apply (div_le_iff₀ hd).2
    have h₁ := mul_le_mul hahi hxhi.le hx.le (by norm_num)
    have h₂ := mul_le_mul hbhi hrhi.le hr.le (by norm_num)
    linarith only [hdlo,h₁,h₂]
  have hq' : 0 < q := by linarith
  have hs' : 0 < s := by linarith
  have hlo_p : 69 / 100 ≤ p := by
    dsimp [p]
    have h₁ := mul_le_mul hxlo.le hlo_q (by norm_num) hx.le
    have h₂ := mul_le_mul hrlo.le hlo_s (by norm_num) hr.le
    linarith only [h₁,h₂]
  have hhi_p : p ≤ 73 / 100 := by
    dsimp [p]
    have h₁ := mul_le_mul hxhi.le hhi_q hq'.le (by norm_num)
    have h₂ := mul_le_mul hrhi.le hhi_s hs'.le (by norm_num)
    linarith only [h₁,h₂]
  have hp' : 0 < p := by linarith
  have hq : q = x * (p + s) + r := by
    dsimp [p,q,s]
    field_simp [hd.ne']
    dsimp [a,b,c,d]
    ring
  have hs : s = x * (q + 1) + r * (p + s) := by
    dsimp [p,q,s]
    field_simp [hd.ne']
    dsimp [a,b,c,d]
    ring
  have hcenter : 1 = 2 * x * s + 2 * r * q := by
    dsimp [q,s]
    field_simp [hd.ne']
    dsimp [a,b,c,d]
    unfold consecutivePolynomial at hxzero
    linear_combination hxzero
  have hL₁ := mul_le_mul hlo_p hlo_q (by norm_num) hp'.le
  have hL₂ := mul_le_mul hlo_q hlo_s (by norm_num) hq'.le
  have hU₁ := mul_le_mul hhi_p hhi_s hs'.le (by norm_num)
  have hU₂ := pow_le_pow_left₀ hs'.le hhi_s 2
  exact ⟨p,q,s,hp',hq',hs',rfl,hq,hs,hcenter,
    by linarith only [hL₁,hL₂,hU₁,hU₂,hlo_s,hhi_q]⟩

private theorem palindromic_probe (a : ℤ → ℂ) (h0 : a 0 = 1)
    (ha : ∀ d, 2 < |d| → a d = 0) (hc : ∀ d, a (-d) = conj (a d))
    (z : ℂ) (hz : ‖z‖ = 1) (p q w t : ℝ) (ht : 0 < t)
    (hPSD : (sectionMatrix a (fun i : Fin 7 => (i.val : ℤ))).PosSemidef) :
    0 ≤ p ^ 2 + q ^ 2 + w ^ 2 + t ^ 2 / 2 + (2 * p * q + 2 * q * w + 2 * w * t) * (a 1 * z).re +
      (2 * p * w + 2 * q * t + w ^ 2) * (a 2 * z ^ 2).re := by
  let s := Real.sqrt (2 * p ^ 2 + 2 * q ^ 2 + 2 * w ^ 2 + t ^ 2)
  have hsquare : 0 < 2 * p ^ 2 + 2 * q ^ 2 + 2 * w ^ 2 + t ^ 2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hsquare
  have hss : s ^ 2 = 2 * p ^ 2 + 2 * q ^ 2 + 2 * w ^ 2 + t ^ 2 := Real.sq_sqrt hsquare.le
  let v : Fin 7 → ℝ := ![p / s, q / s, w / s, t / s, w / s, q / s, p / s]
  have hv : (∑ i, v i ^ 2) = 1 := by
    norm_num [v, sum_univ_seven]
    field_simp [hs.ne']
    nlinarith
  have hlag1 : s ^ 2 * lag v 1 = 2 * p * q + 2 * q * w + 2 * w * t := by
    norm_num [lag, v, sum_univ_seven, Fin.isValue]
    field_simp [hs.ne']
    ring
  have hlag2 : s ^ 2 * lag v 2 = 2 * p * w + 2 * q * t + w ^ 2 := by
    norm_num [lag, v, sum_univ_seven, Fin.isValue]
    field_simp [hs.ne']
    ring
  have h := weighted_lags_nonneg 2 a ha hc z hz v hv hPSD
  rw [h0, show Finset.Icc 1 2 = {1, 2} by decide] at h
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
    (z : ℂ) (hz : ‖z‖ = 1) (r x p q s : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hrzero : 2 * r^4 - 4 * r^2 + 1 = 0) (hp' : 0 < p) (hq' : 0 < q) (hs' : 0 < s)
    (hp : p = x * q + r * s) (hq : q = x * (p + s) + r)
    (hs : s = x * (q + 1) + r * (p + s)) (hcenter : 1 = 2 * x * s + 2 * r * q)
    (hweight : 2 * p * s + 2 * q + s^2 ≤ 2 * p * q + 2 * q * s + 2 * s)
    (hconsecutive : (sectionMatrix a (fun i : Fin 7 => (i.val : ℤ))).PosSemidef)
    (hdoubled : (sectionMatrix a (fun i : Fin 7 => 2 * (i.val : ℤ))).PosSemidef) :
    1 - 2 * (x + r) ≤ 1 + 2 * (a 1 * z + a 2 * z^2).re := by
  let b : ℤ → ℂ := fun j => a (2 * j)
  have hb0 : b 0 = 1 := by simpa [b] using h0
  have hba : ∀ d, 2 < |d| → b d = 0 := by
    intro d hd
    apply ha
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    omega
  have hbc : ∀ d, b (-d) = conj (b d) := by simp [b, mul_neg, hc]
  have hb2 : b 2 = 0 := ha 4 (by decide)
  have hbPSD : (sectionMatrix b (fun i : Fin 7 => (i.val : ℤ))).PosSemidef := by
    have heq : sectionMatrix b (fun i : Fin 7 => (i.val : ℤ)) =
        sectionMatrix a (fun i : Fin 7 => 2 * (i.val : ℤ)) := by
      ext i j
      simp [sectionMatrix, b, mul_sub]
    exact heq ▸ hdoubled
  let p₂ := r^2
  let q₂ := r
  let s₂ := 1 - r^2
  let t₂ := 2 * r * s₂
  have hs₂' : 0 < s₂ := by
    dsimp [s₂]
    nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1 + r by positivity)]
  have ht₂' : 0 < t₂ := by dsimp [t₂]; positivity
  have hp₂ : p₂ = r * q₂ := by dsimp [p₂,q₂]; ring
  have hq₂ : q₂ = r * (p₂ + s₂) := by dsimp [p₂,q₂,s₂]; ring
  have hs₂ : s₂ = r * (q₂ + t₂) := by
    dsimp [s₂,q₂,t₂]
    nlinarith only [hrzero]
  have ht₂ : t₂ = 2 * r * s₂ := rfl
  have hz₂ : ‖z^2‖ = 1 := by simp [norm_pow,hz]
  have hdouble := palindromic_probe b hb0 hba hbc (z^2) hz₂ p₂ q₂ s₂ t₂ ht₂' hbPSD
  rw [hb2, zero_mul, Complex.zero_re, mul_zero, add_zero] at hdouble
  change 0 ≤ p₂^2 + q₂^2 + s₂^2 + t₂^2 / 2 +
    (2 * p₂ * q₂ + 2 * q₂ * s₂ + 2 * s₂ * t₂) * (a 2 * z^2).re at hdouble
  have hdouble_sat :
      p₂^2 + q₂^2 + s₂^2 + t₂^2 / 2 = (2 * p₂ * q₂ + 2 * q₂ * s₂ + 2 * s₂ * t₂) * r := by
    linear_combination p₂ * hp₂ + q₂ * hq₂ + s₂ * hs₂ + t₂ / 2 * ht₂
  have hdouble_weight : 0 < 2 * p₂ * q₂ + 2 * q₂ * s₂ + 2 * s₂ * t₂ := by dsimp [p₂,q₂]; positivity
  have hbeta : 0 ≤ (a 2 * z^2).re + r := by
    apply nonneg_of_mul_nonneg_right _ hdouble_weight
    linarith only [hdouble,hdouble_sat]
  have hmain := palindromic_probe a h0 ha hc z hz p q s 1 (by norm_num) hconsecutive
  simp only [one_pow, mul_one] at hmain
  have hmain_sat :
      p^2 + q^2 + s^2 + 1 / 2 = (2 * p * q + 2 * q * s + 2 * s) * x + (2 * p * s + 2 * q + s^2) * r := by
    linear_combination p * hp + q * hq + s * hs + hcenter / 2
  have hgain := mul_nonneg (sub_nonneg.mpr hweight) hbeta
  have ht : 0 ≤ (2 * p * q + 2 * q * s + 2 * s) * ((a 1 * z).re + (a 2 * z^2).re + (x + r)) := by
    nlinarith only [hmain,hmain_sat,hgain]
  have hsign : 0 < 2 * p * q + 2 * q * s + 2 * s := by positivity
  have hsum := nonneg_of_mul_nonneg_right ht hsign
  rw [Complex.add_re]
  linarith

private theorem consecutive_optimum {r x p q s : ℝ}
    (hx : 0 ≤ x) (hxr : x ≤ r) (hp' : 0 < p) (hq' : 0 < q) (hs' : 0 < s)
    (hp : p = x * q + r * s) (hq : q = x * (p + s) + r) (hs : s = x * (q + 1) + r * (p + s))
    (hcenter : 1 = 2 * x * s + 2 * r * q) :
    IsGreatest {x' : ℝ |
      (sectionMatrix (attainingCoefficients x' r) (fun i : Fin 7 => (i.val : ℤ))).PosSemidef} x := by
  have heq : sites (fun _ => 0) = fun i : Fin 7 => (i.val : ℤ) := by
    funext i
    fin_cases i <;> norm_num [sites, Fin.isValue]
  have hinj : Function.Injective (sites (fun _ => 0)) := by
    rw [heq]
    intro i j hij
    change (i.val : ℤ) = (j.val : ℤ) at hij
    exact Fin.ext (by exact_mod_cast hij)
  refine ⟨?_, ?_⟩
  · change (sectionMatrix (attainingCoefficients x r) (fun i : Fin 7 => (i.val : ℤ))).PosSemidef
    rw [← heq, section_eq_identity_complement hinj]
    exact consecutive_psd hx (hx.trans hxr) hp' hq' hs' hp hq hs hcenter
  · intro x' hx'
    let a := attainingCoefficients x' r
    have h0 : a 0 = 1 := by simp [a,attainingCoefficients]
    have hband : ∀ d, 2 < |d| → a d = 0 := by
      intro d hd
      have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd
      have hd1 : |d| ≠ 1 := by omega
      simp [a,attainingCoefficients,hd0,hd1,ne_of_gt hd]
    have hc : ∀ d, a (-d) = conj (a d) := by
      intro d
      simp only [a,attainingCoefficients,abs_neg,neg_eq_zero]
      split_ifs <;> simp
    have htest := palindromic_probe a h0 hband hc 1 (by norm_num) p q s 1 (by norm_num) hx'
    have hsat : p^2 + q^2 + s^2 + 1 / 2 = (2 * p * q + 2 * q * s + 2 * s) * x + (2 * p * s + 2 * q + s^2) * r := by
      linear_combination p * hp + q * hq + s * hs + hcenter / 2
    have hw : 0 < 2 * p * q + 2 * q * s + 2 * s := by positivity
    norm_num [a,attainingCoefficients] at htest
    have hprod : 0 ≤ (2 * p * q + 2 * q * s + 2 * s) * (x - x') := by
      nlinarith only [htest,hsat]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hw)

/-- Seven-probe positivity yields an attained lower bound for the full five-band symbol. -/
theorem sharp_seven_probe_symbol_floor {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b : ℝ} (hw : w < L)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0) :
    let feasible (a : ℤ → ℂ) := a 0 = 1 ∧ (∀ d, 2 < |d| → a d = 0) ∧
      (∀ d, a (-d) = conj (a d)) ∧ (∀ t : Fin 7 → ℝ, (gram u L 2 a t).PosSemidef)
    ∃ r x : ℝ, r = 1 / (2 * Real.cos (Real.pi / 8)) ∧
      5411 / 10000 < r ∧ r < 5412 / 10000 ∧ 2 * r^4 - 4 * r^2 + 1 = 0 ∧
      93 / 1000 < x ∧ x < 47 / 500 ∧
      (1 - r - r^2) * (1 - 2 * r^2) - (4 + 5 * r + 4 * r^2) * x^2 + 2 * x^4 = 0 ∧
      IsGreatest {x' : ℝ |
        (sectionMatrix (attainingCoefficients x' r) (fun i : Fin 7 => (i.val : ℤ))).PosSemidef} x ∧
      (∃ a, feasible a ∧ a 1 = ((-x : ℝ) : ℂ) ∧ a 2 = ((-r : ℝ) : ℂ) ∧
        1 + 2 * (a 1 + a 2).re = 1 - 2 * (x + r)) ∧
      (∀ a z, feasible a → ‖z‖ = 1 → 1 - 2 * (x + r) ≤ 1 + 2 * (a 1 * z + a 2 * z^2).re) := by
  have hL : 0 < L := by
    by_contra! h
    have he : Icc b (b + w) = ∅ := Set.Icc_eq_empty_of_lt (by linarith)
    have hz : u =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hsupp] with y hy
      exact hy (by simp [he])
    rw [ThreeBandProbePositivity.normalization_ae_eq hz] at hU
    simp [normalization] at hU
  obtain ⟨r, hr, hr', hrzero⟩ := second_band_exists
  obtain ⟨x,hx,hx',hxzero⟩ := first_band_exists hr hr'
  obtain ⟨p,q,s,hp',hq',hs',hp,hq,hs,hcenter,hweight⟩ :=
    consecutive_row_parameters hr hr' hx hx' hxzero
  refine ⟨r,x,second_band_eq_cos (by linarith) (by linarith) hrzero,
    hr,hr',hrzero,hx,hx',hxzero,
    consecutive_optimum (by linarith) (by linarith) hp' hq' hs' hp hq hs hcenter,?_,?_⟩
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
    refine ⟨a,⟨ha₀,ha,hc,?_⟩,ha₁,ha₂,?_⟩
    · exact feasible_candidate hu hU hL hw hsupp (by linarith) hx'.le hr hr'.le hrzero hp' hq' hs' hp hq hs hcenter
    · simp only [ha₁, ha₂, Complex.add_re, Complex.ofReal_re]
      ring
  · rintro a z ⟨h0,ha,hc,hPSD⟩ hz
    have hpatterns := (all_probes_posSemidef_iff_bounded_patterns (by decide : 0<7)
      hu hU hL hw hsupp 2 a ha hc).1 hPSD
    have hconsecutive := hpatterns (fun i : Fin 7 => (i.val : ℤ)) rfl
      (by intro i j hij; change (i.val : ℤ) < j.val; exact_mod_cast (show i.val < j.val from hij))
      (by intro i j hij; omega)
    have hdoubled := hpatterns (fun i : Fin 7 => 2 * (i.val : ℤ)) rfl
      (by intro i j hij; change 2 * (i.val : ℤ) < 2 * (j.val : ℤ); change i.val < j.val at hij; omega)
      (by intro i j hij; omega)
    exact phase_floor a h0 ha hc z hz r x p q s (by linarith) (by linarith) hrzero hp' hq' hs'
      hp hq hs hcenter hweight hconsecutive hdoubled

end D5.S3.Analytic.MomentMinors.FiveBandSevenProbeSharpSymbol
