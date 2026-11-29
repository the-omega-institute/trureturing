/- GID: D5/S3/AnalyticClosure/OeisA229049ExactConstant
   generality: I
   mirror-B: D5/B/S3/AnalyticClosure/OeisA229049ExactConstant
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact positive leading constant for the six-factor binomial sum OEIS A229049. -/

/- result
   proof_shape: content
   escape_witness: the six tilted masses and their weighted Gaussian comparison
     yield the square u^3(u+5)^2/192 after scaling the limit by π^(5/2).
   admission_basis: open-problem-resolution, issue #35817
   Direct frozen dependencies: BinomialLocalGaussian.binomialMass,
     local_gaussian_window, binomial_power_tail, gaussian_window_sum_limit
     (sha256:f7735b4e8158b43097ae5d814c94fffd99d85375cfdcfea3a86ee1317349ccb4).
-/

import D5.S3.AnalyticClosure.BinomialLocalGaussian
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

compile_only_with_mathlib

open Filter Finset
open scoped Topology

namespace D5.S3.AnalyticClosure.OeisA229049ExactConstant

def a (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), ∏ j ∈ range 6, (n + j * k).choose k

def growthPolynomial (d : ℝ) : ℝ := (d - 1)^6 - 46656 * d^5

private def squaredPolynomial (z : ℝ) : ℝ :=
  231928233984*z^6 - 43486543872*z^5 - 43694161920*z^4 + 8414167040*z^3 +
    1199808000*z^2 + 521166720*z - 141420761

def constantPolynomial (r : ℝ) : ℝ := squaredPolynomial (r^2)

open D5.S3.AnalyticClosure.BinomialLocalGaussian

private def residual (r : ℝ) : ℝ := (1-r)^6 - 46656*r

private theorem residual_decreasing : StrictAntiOn residual (Set.Icc (0 : ℝ) 1) := by
  intro r hr s hs hrs
  have hpow : (1-s)^6 ≤ (1-r)^6 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (by linarith) _
  unfold residual
  linarith

private theorem residual_root : ∃ r ∈ Set.Ioo (0 : ℝ) 1, residual r = 0 := by
  have hcont : Continuous residual := by unfold residual; fun_prop
  have hleft : residual 0 = 1 := by norm_num [residual]
  have hright : residual 1 = -46656 := by norm_num [residual]
  have hval : (0 : ℝ) ∈ Set.Icc (residual 1) (residual 0) := by
    rw [hleft, hright]
    norm_num
  obtain ⟨r, hr, hre⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont.continuousOn hval
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hre⟩
  · intro he
    rw [← he, hleft] at hre
    norm_num at hre
  · intro he
    rw [he, hright] at hre
    norm_num at hre

private theorem growth_eq_residual (d : ℝ) (hd : d ≠ 0) :
    growthPolynomial d = d^6 * residual (1/d) := by
  unfold growthPolynomial residual
  field_simp

private theorem unique_growth_root : ∃! d : ℝ, 1 < d ∧ growthPolynomial d = 0 := by
  obtain ⟨r, hr, hr0⟩ := residual_root
  have hd : 1 < 1 / r := (lt_div_iff₀ hr.1).2 (by linarith [hr.2])
  have hd0 : 0 < 1 / r := by linarith
  refine ⟨1 / r, ⟨hd, ?_⟩, ?_⟩
  · rw [growth_eq_residual _ hd0.ne', one_div_one_div, hr0, mul_zero]
  · intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    have hzr : 1 / z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(one_div_pos.mpr hz0).le, (div_le_one hz0).2 hz.1.le⟩
    have hzres : residual (1/z) = 0 := by
      have h := hz.2
      rw [growth_eq_residual _ hz0.ne', mul_eq_zero] at h
      exact h.resolve_left (pow_ne_zero _ hz0.ne')
    have he : 1 / z = r := residual_decreasing.injOn hzr ⟨hr.1.le, hr.2.le⟩
      (hzres.trans hr0.symm)
    rw [← he, one_div_one_div]

private noncomputable def tilt (d : ℝ) : ℝ := (d - 1) / (d + 5)

/-- The shifted index `j` represents the level `1 + (j - 1)x`. -/
private def level (x : ℝ) (j : ℕ) : ℝ := 1 - x + j*x

private theorem level_zero (x : ℝ) : level x 0 = 1-x := by simp [level]

private theorem level_six (x : ℝ) : level x 6 = 1+5*x := by simp [level]; ring

private noncomputable def parameter (x : ℝ) (j : ℕ) : ℝ := x / level x (j+1)

private theorem level_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (j : ℕ) :
    0 < level x j :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hx1) (mul_nonneg (Nat.cast_nonneg _) hx.le)

private theorem level_succ (x : ℝ) (j : ℕ) : level x (j+1) = level x j + x := by
  simp only [level, Nat.cast_add, Nat.cast_one]
  ring

private theorem parameter_complement {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (j : ℕ) :
    1 - parameter x j = level x j / level x (j+1) := by
  unfold parameter
  rw [sub_div' (level_pos hx hx1 (j+1)).ne', level_succ]
  ring

private theorem parameter_bounds {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (j : ℕ) :
    0 < parameter x j ∧ parameter x j < 1 := by
  refine ⟨div_pos hx (level_pos hx hx1 _), sub_pos.mp ?_⟩
  rw [parameter_complement hx hx1]
  exact div_pos (level_pos hx hx1 _) (level_pos hx hx1 _)

private theorem tilt_saddle {d : ℝ} (hd : 1 < d) (hp : growthPolynomial d = 0) :
    0 < tilt d ∧ tilt d < 1 ∧
    (1 + 5 * tilt d) / (1 - tilt d) = d ∧
    tilt d ^ 6 = (1 - tilt d) * (1 + 5 * tilt d)^5 := by
  have hd5 : 0 < d+5 := by linarith
  have hx0 : 0 < tilt d := div_pos (sub_pos.mpr hd) hd5
  have hx1 : tilt d < 1 := (div_lt_one hd5).2 (by linarith)
  have h0 : 1 - tilt d = 6 / (d+5) := by unfold tilt; field_simp; ring
  have h5 : 1 + 5 * tilt d = 6*d / (d+5) := by unfold tilt; field_simp; ring
  refine ⟨hx0, hx1, ?_, ?_⟩
  · rw [h0, h5]
    field_simp
  · rw [h0,h5,tilt]
    unfold growthPolynomial at hp
    field_simp
    linear_combination hp

private noncomputable def tiltedMass (x : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ range 6, binomialMass (parameter x j) (n+j*k) k

private theorem telescope_weights {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {n k : ℕ} (hk : k ≤ n) (l : ℕ) :
    (∏ j ∈ range l, parameter x j ^ k * (1 - parameter x j) ^ (n+j*k-k)) =
      x^(l*k) * level x 0^(n-k) / level x l^(n-k+l*k) := by
  induction l with
  | zero => simp [div_self (pow_ne_zero _ (level_pos hx hx1 0).ne')]
  | succ l ih =>
    have hsub : n+l*k-k = n-k+l*k := by omega
    have hsample : n-k+(l+1)*k = (n-k+l*k)+k := by rw [Nat.add_mul]; omega
    rw [prod_range_succ, ih, parameter_complement hx hx1, parameter, hsub,
      hsample, Nat.add_mul, Nat.one_mul, pow_add x, pow_add (level x (l+1)), div_pow, div_pow]
    have hl := (level_pos hx hx1 l).ne'
    have hs := (level_pos hx hx1 (l+1)).ne'
    have hx0 := hx.ne'
    field_simp

private theorem finite_tilt_identity {d : ℝ} (hd : 1 < d) (hp : growthPolynomial d = 0) (n : ℕ) :
    (a n : ℝ) / d^n = ∑ k ∈ range (n+1), tiltedMass (tilt d) n k := by
  obtain ⟨hx, hx1, hratio, hp6⟩ := tilt_saddle hd hp
  let x := tilt d
  have hratio' : level x 6 / level x 0 = d := by rwa [level_zero, level_six]
  have hp6' : x^6 = level x 0 * level x 6^5 := by rwa [level_zero, level_six]
  have hweight (k : ℕ) (hk : k ≤ n) :
      (∏ j ∈ range 6, parameter x j ^ k * (1 - parameter x j) ^ (n+j*k-k)) = 1 / d^n := by
    have he : n-k+6*k = n+5*k := by omega
    have hnk : n-k+k = n := by omega
    have hl0 := (level_pos (x := x) hx hx1 0).ne'
    have hl6 := (level_pos (x := x) hx hx1 6).ne'
    rw [telescope_weights (x := x) hx hx1 hk, he, pow_mul, hp6', mul_pow, ← pow_mul,
      pow_add]
    calc
      _ = level x 0^n / level x 6^n := by
        rw [← hnk]
        rw [pow_add (level x 0)]
        rw [hnk]
        field_simp
      _ = 1 / d^n := by
        rw [← div_pow, ← inv_div, hratio', one_div, inv_pow]
  push_cast [a]
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  change _ = tiltedMass x n k
  simp only [tiltedMass, binomialMass, mul_assoc, prod_mul_distrib]
  rw [← prod_mul_distrib (f := fun j : ℕ => parameter x j ^ k), hweight k hk', one_div]

open Real

private def deviation (x : ℝ) (n k : ℕ) : ℝ := (k : ℝ) - n*x

private noncomputable def window (x : ℝ) (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun k => |deviation x n k| ≤ (n : ℝ)^(7/12 : ℝ))

private noncomputable def tail (x : ℝ) (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun k => (n : ℝ)^(7/12 : ℝ) < |deviation x n k|)

private theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ binomialMass p n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

private theorem mass_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {n k : ℕ} (hk : k ≤ n) :
    binomialMass p n k ≤ 1 := by
  have hsum : ∑ k ∈ range (n+1), binomialMass p n k = 1 := by
    simpa [binomialMass, mul_comm, mul_left_comm, mul_assoc] using (add_pow p (1-p) n).symm
  rw [← hsum]
  exact single_le_sum (fun i _ => mass_nonneg hp hp1 n i) (mem_range.mpr (Nat.lt_succ_of_le hk))

private theorem tilted_nonneg {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (n k : ℕ) :
    0 ≤ tiltedMass x n k :=
  prod_nonneg fun j _ =>
    mass_nonneg (parameter_bounds hx hx1 j).1.le (parameter_bounds hx hx1 j).2.le _ _

private theorem tilted_le_first {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {n k : ℕ} (hk : k ≤ n) :
    tiltedMass x n k ≤ binomialMass x n k := by
  have hp0 : parameter x 0 = x := by simp [parameter, level]
  unfold tiltedMass
  rw [show 6 = 5+1 by decide, prod_range_succ', hp0, zero_mul, add_zero]
  refine mul_le_of_le_one_left (mass_nonneg hx.le hx1.le _ _) ?_
  calc
    _ ≤ ∏ _j ∈ range 5, (1 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
      · exact mass_nonneg (parameter_bounds hx hx1 _).1.le (parameter_bounds hx hx1 _).2.le _ _
      · exact mass_le_one (parameter_bounds hx hx1 _).1.le (parameter_bounds hx hx1 _).2.le
          (hk.trans (Nat.le_add_right _ _))
    _ = 1 := prod_const_one

private theorem scaled_tail {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (n : ℝ)^(5/2 : ℝ) * ∑ k ∈ tail x n, tiltedMass x n k) atTop (𝓝 0) := by
  have hb := binomial_power_tail x hx hx1 1 (by decide) (5/2 : ℝ)
  simp only [pow_one] at hb
  apply squeeze_zero (fun n => mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (sum_nonneg
    (fun k _ => tilted_nonneg hx hx1 n k))) _ hb
  intro n
  apply mul_le_mul_of_nonneg_left (sum_le_sum ?_) (rpow_nonneg (Nat.cast_nonneg _) _)
  intro k hk
  exact tilted_le_first hx hx1 (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))

/-- Eventual bounds on the pairs in this filter are uniform over the finite window. -/
private noncomputable def windowFilter (x : ℝ) : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ 𝓟 {a | a.2 ∈ window x a.1}

private theorem window_eventually {x : ℝ} {P : ℕ × ℕ → Prop} :
    (∀ᶠ a in windowFilter x, P a) ↔
      ∃ N : ℕ, ∀ n ≥ N, ∀ k ∈ window x n, P (n,k) := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, he⟩ := mem_inf_iff.mp h
    obtain ⟨s, hs, hsu⟩ := mem_comap.mp hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp hs
    refine ⟨N, fun n hn k hk => ?_⟩
    have huv : (n,k) ∈ u ∩ v := ⟨hsu (hN n hn), mem_principal.mp hv hk⟩
    rwa [← he] at huv
  · rintro ⟨N, hN⟩
    apply Filter.mem_of_superset (inter_mem
      ((show windowFilter x ≤ comap Prod.fst atTop from inf_le_left)
        (mem_comap.mpr ⟨Set.Ici N, Ici_mem_atTop N, Set.Subset.rfl⟩))
      ((show windowFilter x ≤ 𝓟 {a | a.2 ∈ window x a.1} from inf_le_right)
        (mem_principal.mpr Set.Subset.rfl)))
    rintro ⟨n,k⟩ ⟨hn,hk⟩
    exact hN n hn k hk

private theorem window_n (x : ℝ) : Tendsto Prod.fst (windowFilter x) atTop :=
  tendsto_comap.mono_left inf_le_left

private theorem window_deviation (x : ℝ) :
    ∀ᶠ a in windowFilter x, |deviation x a.1 a.2| ≤ (a.1 : ℝ)^(7/12 : ℝ) :=
  window_eventually.mpr ⟨0, fun _ _ _ hk => (mem_filter.mp hk).2⟩

private theorem moment_tends_to_zero (x : ℝ) (l q : ℕ) (he : (7/12 : ℝ)*l < q) :
    Tendsto (fun a : ℕ × ℕ => deviation x a.1 a.2 ^ l / (a.1 : ℝ)^q)
      (windowFilter x) (𝓝 0) := by
  have hn : Tendsto (fun a : ℕ × ℕ => (a.1 : ℝ)) (windowFilter x) atTop :=
    tendsto_natCast_atTop_atTop.comp (window_n x)
  have hlim := (tendsto_rpow_neg_atTop (show 0 < (q : ℝ)-(7/12 : ℝ)*l by linarith)).comp hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hn.eventually (eventually_gt_atTop 0), window_deviation x,
    hlim.eventually (gt_mem_nhds hε)] with a ha hw hb
  rw [Real.dist_eq, sub_zero, abs_div, abs_pow, abs_of_pos (pow_pos ha q)]
  refine lt_of_le_of_lt ?_ hb
  calc
    _ ≤ ((a.1 : ℝ)^(7/12 : ℝ))^l / (a.1 : ℝ)^q :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw l) (pow_nonneg ha.le q)
    _ = (a.1 : ℝ)^(-((q : ℝ)-(7/12 : ℝ)*l)) := by
      rw [← rpow_mul_natCast ha.le, ← Real.rpow_natCast (a.1 : ℝ) q, ← rpow_sub ha]
      congr 1
      ring

private noncomputable def variance (x : ℝ) (j : ℕ) : ℝ := x * level x j / level x (j+1)

private noncomputable def curvature (x : ℝ) (j : ℕ) : ℝ := 1 / (x * level x j * level x (j+1))

private noncomputable def perturbation (x : ℝ) (n k j : ℕ) : ℝ :=
  (j : ℝ) / level x (j+1) * (deviation x n k / n)

/-- The difference between the fixed and moving Gaussian exponents before negation. -/
private noncomputable def correction (x : ℝ) (n k j : ℕ) : ℝ :=
  (curvature x j * j / (2 * level x (j+1))) *
    (deviation x n k ^ 3 / (n : ℝ)^2) / (1 + perturbation x n k j)

private theorem variance_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (j : ℕ) :
    0 < variance x j :=
  div_pos (mul_pos hx (level_pos hx hx1 _)) (level_pos hx hx1 _)

private theorem deviation_rewrite {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (n k j : ℕ) :
    (k : ℝ) - (↑(n+j*k) : ℝ) * parameter x j = deviation x n k / level x (j+1) := by
  have hu := (level_pos hx hx1 (j+1)).ne'
  unfold parameter deviation
  push_cast
  field_simp
  unfold level
  push_cast
  ring

private theorem variance_rewrite {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {n : ℕ} (hn : 0 < n) (k j : ℕ) :
    (↑(n+j*k) : ℝ) * parameter x j * (1 - parameter x j) =
      n * variance x j * (1 + perturbation x n k j) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu := (level_pos hx hx1 (j+1)).ne'
  rw [parameter_complement hx hx1]
  unfold parameter variance perturbation deviation
  push_cast
  field_simp
  unfold level
  push_cast
  ring

private theorem perturbation_tends_to_zero (x : ℝ) (j : ℕ) :
    Tendsto (fun a : ℕ × ℕ => perturbation x a.1 a.2 j) (windowFilter x) (𝓝 0) := by
  simpa [perturbation] using
    (moment_tends_to_zero x 1 1 (by norm_num)).const_mul ((j : ℝ) / level x (j+1))

private theorem correction_tends_to_zero (x : ℝ) (j : ℕ) :
    Tendsto (fun a : ℕ × ℕ => correction x a.1 a.2 j) (windowFilter x) (𝓝 0) := by
  have h := (moment_tends_to_zero x 3 2 (by norm_num)).const_mul
    (curvature x j * j / (2 * level x (j+1)))
  have hden := (perturbation_tends_to_zero x j).const_add 1
  have h' := h.div hden (by norm_num)
  simp only [mul_zero, add_zero, zero_div] at h'
  apply h'.congr'
  filter_upwards with a
  rfl

private noncomputable def movingRatio (x : ℝ) (n k j : ℕ) : ℝ :=
  let m := n+j*k
  let p := parameter x j
  binomialMass p m k * sqrt (2*π*m*p*(1-p)) *
    exp (((k : ℝ)-m*p)^2 / (2*m*p*(1-p)))

private theorem moving_ratio_tends_to_one {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (j : ℕ) :
    Tendsto (fun a : ℕ × ℕ => movingRatio x a.1 a.2 j) (windowFilter x) (𝓝 1) := by
  obtain ⟨hp, hp1⟩ := parameter_bounds hx hx1 j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := local_gaussian_window _ hp hp1 ε hε
  apply window_eventually.mpr
  refine ⟨N, fun n hn k hk => ?_⟩
  rw [Real.dist_eq]
  apply hN _ (hn.trans (Nat.le_add_right _ _)) _
  rw [deviation_rewrite hx hx1, abs_div, abs_of_pos (level_pos hx hx1 (j+1))]
  have hu : 1 ≤ level x (j+1) := by
    unfold level
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hx.le]
  exact ((div_le_self (abs_nonneg _) hu).trans (mem_filter.mp hk).2).trans
    (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right n (j*k)) (by norm_num))

private noncomputable def fixedRatio (x : ℝ) (n k j : ℕ) : ℝ :=
  binomialMass (parameter x j) (n+j*k) k * sqrt (2*π*n*variance x j) *
    exp (curvature x j * deviation x n k ^ 2 / (2*n))

private theorem fixed_ratio_rewrite {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {n : ℕ} (hn : 0 < n) (k j : ℕ) :
    fixedRatio x n k j =
      movingRatio x n k j * exp (correction x n k j) / sqrt (1 + perturbation x n k j) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (0 : ℝ) < (↑(n+j*k) : ℝ) := by
    exact_mod_cast hn.trans_le (Nat.le_add_right n (j*k))
  have hu := (level_pos hx hx1 (j+1)).ne'
  have hul := (level_pos hx hx1 j).ne'
  have hv := variance_pos hx hx1 j
  have hvEq := variance_rewrite hx hx1 hn k j
  obtain ⟨hp, hp1⟩ := parameter_bounds hx hx1 j
  have hη : 0 < 1 + perturbation x n k j := by
    apply pos_of_mul_pos_left _ (mul_nonneg hnR.le hv.le)
    rw [mul_comm, ← hvEq]
    exact mul_pos (mul_pos hm hp) (sub_pos.mpr hp1)
  have hExp :
      (((k : ℝ) - (↑(n+j*k) : ℝ) * parameter x j)^2 /
        (2 * (↑(n+j*k) : ℝ) * parameter x j * (1-parameter x j))) + correction x n k j =
        curvature x j * deviation x n k ^ 2 / (2*n) := by
    rw [deviation_rewrite hx hx1,
      show 2 * (↑(n+j*k) : ℝ) * parameter x j * (1-parameter x j) =
        2 * ((↑(n+j*k) : ℝ) * parameter x j * (1-parameter x j)) by ring, hvEq]
    have hηne := hη.ne'
    unfold variance correction curvature
    field_simp [hx.ne']
    unfold perturbation
    field_simp
  have hsqrt :
      sqrt (2*π*(↑(n+j*k) : ℝ)*parameter x j*(1-parameter x j)) =
      sqrt (2*π*n*variance x j) * sqrt (1+perturbation x n k j) := by
    rw [show 2*π*(↑(n+j*k) : ℝ)*parameter x j*(1-parameter x j) =
      2*π*((↑(n+j*k) : ℝ)*parameter x j*(1-parameter x j)) by ring, hvEq]
    rw [show 2*π*((n : ℝ)*variance x j*(1+perturbation x n k j)) =
      (2*π*n*variance x j)*(1+perturbation x n k j) by ring]
    exact sqrt_mul (by positivity) _
  unfold fixedRatio movingRatio
  dsimp only
  rw [hsqrt, mul_assoc _ (exp _) (exp _),
    ← exp_add, hExp]
  rw [eq_div_iff (sqrt_pos.mpr hη).ne']
  ring

private theorem fixed_ratio_tends_to_one {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (j : ℕ) :
    Tendsto (fun a : ℕ × ℕ => fixedRatio x a.1 a.2 j) (windowFilter x) (𝓝 1) := by
  have hden := ((perturbation_tends_to_zero x j).const_add 1).sqrt
  have h := ((moving_ratio_tends_to_one hx hx1 j).mul
    (correction_tends_to_zero x j).rexp).div hden (by simp)
  simp only [exp_zero, mul_one, add_zero, sqrt_one, div_one] at h
  apply h.congr'
  filter_upwards [(window_n x).eventually (eventually_gt_atTop 0)] with a ha
  exact (fixed_ratio_rewrite hx hx1 ha a.2 j).symm

private noncomputable def productRatio (x : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ range 6, fixedRatio x n k j

private theorem product_ratio_uniform {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ k ∈ window x n, |productRatio x n k - 1| < ε := by
  have h := tendsto_finsetProd (range 6) (fun j _ => fixed_ratio_tends_to_one hx hx1 j)
  simp only [prod_const_one] at h
  intro ε hε
  simpa [Real.dist_eq, productRatio] using
    window_eventually.mp (Metric.tendsto_nhds.mp h ε hε)

private noncomputable def gaussianRate (x : ℝ) : ℝ :=
  (∑ j ∈ range 6, curvature x j) / 2

private noncomputable def prefactor (x : ℝ) : ℝ :=
  ∏ j ∈ range 6, sqrt (2*π*variance x j)

private noncomputable def gaussianWeight (x : ℝ) (n k : ℕ) : ℝ :=
  exp (-gaussianRate x * (deviation x n k / sqrt n)^2)

private theorem gaussianRate_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < gaussianRate x := by
  apply div_pos _ (by norm_num)
  exact sum_pos (fun j _ => one_div_pos.mpr
    (mul_pos (mul_pos hx (level_pos hx hx1 j)) (level_pos hx hx1 _))) (by simp)

private theorem prefactor_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < prefactor x := by
  apply prod_pos
  intro j _
  have hv := variance_pos hx hx1 j
  positivity

private theorem gaussian_sum {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (∑ k ∈ window x n, gaussianWeight x n k) / sqrt n)
      atTop (𝓝 (sqrt (π / gaussianRate x))) :=
  gaussian_window_sum_limit x _ hx hx1 (gaussianRate_pos hx hx1)

private theorem scaled_mass_rewrite {x : ℝ}
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    prefactor x * ((n : ℝ)^(5/2 : ℝ) * tiltedMass x n k) =
      productRatio x n k * gaussianWeight x n k / sqrt n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := (sqrt_pos.mpr hnR).ne'
  have hsq := sq_sqrt hnR.le
  have hprod :
      (∏ j ∈ range 6, sqrt (2*π*n*variance x j)) = sqrt n ^ 6 * prefactor x := by
    rw [prefactor, show sqrt (n : ℝ) ^ 6 = ∏ _j ∈ range 6, sqrt (n : ℝ) by
      rw [prod_const, card_range], ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← sqrt_mul hnR.le]
    congr 1
    ring
  have he :
      (∑ j ∈ range 6, curvature x j * deviation x n k ^ 2 / (2*n)) =
        gaussianRate x * (deviation x n k / sqrt n)^2 := by
    rw [gaussianRate, div_pow, hsq]
    simp only [← sum_mul, ← sum_div]
    ring
  have hR : productRatio x n k =
      tiltedMass x n k * (sqrt n ^ 6 * prefactor x) *
        exp (gaussianRate x * (deviation x n k / sqrt n)^2) := by
    simp only [productRatio, fixedRatio, prod_mul_distrib, ← exp_sum, hprod, he, tiltedMass]
  rw [hR, gaussianWeight, neg_mul, mul_assoc _ (exp _) (exp _), ← exp_add, add_neg_cancel,
    exp_zero, mul_one, eq_div_iff hs]
  rw [rpow_div_two_eq_sqrt (5 : ℝ) hnR.le, ← rpow_natCast (sqrt (n : ℝ)) 5]
  norm_num
  ring

private theorem weighted_error {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (∑ k ∈ window x n,
      (productRatio x n k - 1) * gaussianWeight x n k) / sqrt n)
      atTop (𝓝 0) := by
  let B := sqrt (π / gaussianRate x) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : ∀ᶠ n : ℕ in atTop, (∑ k ∈ window x n, gaussianWeight x n k) / sqrt n < B :=
    (gaussian_sum hx hx1).eventually (gt_mem_nhds (by dsimp [B]; linarith))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := product_ratio_uniform hx hx1 (ε/B) (div_pos hε hB)
  filter_upwards [eventually_ge_atTop N, hb] with n hn hbn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sqrt_nonneg _)]
  have hbound : |∑ k ∈ window x n, (productRatio x n k - 1) * gaussianWeight x n k| ≤
      (ε/B) * ∑ k ∈ window x n, gaussianWeight x n k := by
    calc
      _ ≤ ∑ k ∈ window x n, |(productRatio x n k - 1) * gaussianWeight x n k| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ window x n, (ε/B) * gaussianWeight x n k := by
        refine sum_le_sum fun k hk => ?_
        have hG : 0 ≤ gaussianWeight x n k := (exp_pos _).le
        rw [abs_mul, abs_of_nonneg hG]
        exact mul_le_mul_of_nonneg_right (hN n hn k hk).le hG
      _ = _ := (mul_sum _ _ _).symm
  calc
    _ ≤ ((ε/B) * ∑ k ∈ window x n, gaussianWeight x n k) / sqrt n :=
      div_le_div_of_nonneg_right hbound (sqrt_nonneg _)
    _ = (ε/B) * ((∑ k ∈ window x n, gaussianWeight x n k) / sqrt n) := by ring
    _ < (ε/B)*B := mul_lt_mul_of_pos_left hbn (div_pos hε hB)
    _ = ε := div_mul_cancel₀ _ hB.ne'

private theorem scaled_central {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (n : ℝ)^(5/2 : ℝ) * ∑ k ∈ window x n, tiltedMass x n k)
      atTop (𝓝 (sqrt (π / gaussianRate x) / prefactor x)) := by
  have h := ((weighted_error hx hx1).add (gaussian_sum hx hx1)).div_const (prefactor x)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hK := (prefactor_pos hx hx1).ne'
  apply (div_eq_iff hK).2
  rw [← add_div, ← sum_add_distrib, mul_comm _ (prefactor x)]
  simp only [mul_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [scaled_mass_rewrite hn]
  congr 1
  ring

private theorem scaled_tilt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (n : ℝ)^(5/2 : ℝ) * ∑ k ∈ range (n+1), tiltedMass x n k)
      atTop (𝓝 (sqrt (π / gaussianRate x) / prefactor x)) := by
  have h := (scaled_central hx hx1).add (scaled_tail hx hx1)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with n
  have hp := sum_filter_add_sum_filter_not (range (n+1))
    (fun k => |deviation x n k| ≤ (n : ℝ)^(7/12 : ℝ)) (tiltedMass x n)
  simp only [not_le] at hp
  rw [← mul_add]
  exact congrArg ((n : ℝ)^(5/2 : ℝ) * ·) hp

private theorem gaussianRate_exact {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    gaussianRate x = 6 / (2*x*(1-x)*(1+5*x)) := by
  have hterm (j : ℕ) : curvature x j = ((level x j)⁻¹ - (level x (j+1))⁻¹) / x^2 := by
    have hj := (level_pos hx hx1 j).ne'
    have hj1 := (level_pos hx hx1 (j+1)).ne'
    unfold curvature
    field_simp [hx.ne']
    rw [level_succ]
    ring
  have hl : (∑ j ∈ range 6, ((level x j)⁻¹ - (level x (j+1))⁻¹)) =
      (level x 0)⁻¹ - (level x 6)⁻¹ := by
    calc
      _ = -(∑ j ∈ range 6, ((level x (j+1))⁻¹ - (level x j)⁻¹)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by rw [sum_range_sub (fun j => (level x j)⁻¹) 6]; ring
  have hs : (∑ j ∈ range 6, curvature x j) =
      ((level x 0)⁻¹ - (level x 6)⁻¹) / x^2 := by
    simp only [hterm, ← sum_div, hl]
  have h1 : 0 < 1-x := sub_pos.mpr hx1
  have h5 : 0 < 1+5*x := by positivity
  rw [gaussianRate, hs, level_zero, level_six]
  field_simp [hx.ne', h1.ne', h5.ne']
  ring

private theorem variance_product {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (l : ℕ) :
    (∏ j ∈ range l, variance x j) = x^l * level x 0 / level x l := by
  induction l with
  | zero => simp [(level_pos hx hx1 0).ne']
  | succ j ih =>
    have hj := (level_pos hx hx1 j).ne'
    have hj1 := (level_pos hx hx1 (j+1)).ne'
    rw [prod_range_succ, ih, variance, pow_succ]
    field_simp

private theorem prefactor_sq {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    prefactor x ^ 2 = (2*π)^6 * (x^6 * (1-x) / (1+5*x)) := by
  rw [prefactor, ← Finset.prod_pow]
  calc
    _ = ∏ j ∈ range 6, 2*π*variance x j := by
      refine prod_congr rfl fun j _ => ?_
      have hv := variance_pos hx hx1 j
      exact sq_sqrt (by positivity)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, variance_product hx hx1,
        level_zero, level_six]


private noncomputable def normalizedRoot (x : ℝ) : ℝ :=
  π ^ (5 / 2 : ℝ) * (sqrt (π / gaussianRate x) / prefactor x)

private theorem normalizedRoot_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < normalizedRoot x := by
  have := prefactor_pos hx hx1
  have := gaussianRate_pos hx hx1
  unfold normalizedRoot
  positivity

private theorem normalizedRoot_sq {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    normalizedRoot x ^ 2 = (1 / x)^3 * (1 / x + 5)^2 / 192 := by
  have hg := gaussianRate_pos hx hx1
  have h₁ := sub_pos.mpr hx1
  have h₆ : 0 < 1 + 5*x := by positivity
  have hπ : (π ^ (5 / 2 : ℝ)) ^ 2 = π ^ (5 : ℕ) := by
    rw [← rpow_mul_natCast pi_pos.le]
    norm_num [rpow_natCast]
  rw [normalizedRoot, mul_pow, hπ, div_pow, sq_sqrt (by positivity),
    gaussianRate_exact hx hx1, prefactor_sq hx hx1]
  field_simp [hx.ne', h₁.ne', h₆.ne', pi_pos.ne']
  ring

private theorem reciprocal_saddle {x : ℝ} (hx : 0 < x)
    (hs : x^6 = (1-x)*(1+5*x)^5) :
    (1/x - 1)*(1/x + 5)^5 - 1 = 0 := by
  field_simp [hx.ne']
  linear_combination -hs

private def eliminationQuotient (u : ℝ) : ℝ :=
  231928233984*u^24 + 8349416423424*u^23 + 130111739265024*u^22 +
    1144797762945024*u^21 + 6218227881345024*u^20 + 21430168820121600*u^19 +
    46588815929769984*u^18 + 62623406314487808*u^17 + 52194985201631232*u^16 +
    26111408294854656*u^15 - 1582910196940800*u^14 - 25744033972224000*u^13 -
    146549420920406016*u^12 - 347895134114807808*u^11 - 347866606942027776*u^10 -
    288541915899494400*u^9 + 9306120388608000*u^8 + 12176232284160000*u^7 -
    17394385620566016*u^6 + 191332443620376576*u^5 + 543494825312256000*u^4 -
    362503829716992000*u^3 + 1359389361438720000*u^2 + 2266373943390633984

/-- Integer polynomial division after clearing the powers of 192. -/
private theorem squaredPolynomial_certificate (u : ℝ) :
    (192 : ℝ)^6 * squaredPolynomial (u^3*(u+5)^2/192) =
      ((u-1)*(u+5)^5-1) * eliminationQuotient u := by
  unfold squaredPolynomial eliminationQuotient
  ring

private theorem constructed_root {d : ℝ} (hd : 1 < d) (hp : growthPolynomial d = 0) :
    0 < normalizedRoot (tilt d) ∧ constantPolynomial (normalizedRoot (tilt d)) = 0 := by
  obtain ⟨hx, hx1, _, hs⟩ := tilt_saddle hd hp
  have hc := squaredPolynomial_certificate (1 / tilt d)
  rw [reciprocal_saddle hx hs, zero_mul, mul_eq_zero] at hc
  refine ⟨normalizedRoot_pos hx hx1, ?_⟩
  rw [constantPolynomial, normalizedRoot_sq hx hx1]
  exact hc.resolve_left (by norm_num)

private theorem squaredPolynomial_positive_of_ge {z : ℝ} (hz : 1/3 ≤ z) :
    0 < squaredPolynomial z := by
  let t := z - 1/3
  have ht : 0 ≤ t := sub_nonneg.mpr hz
  have hz' : z = t + 1/3 := by dsimp [t]; ring
  have hcert :
      27 * squaredPolynomial z =
        6262062317568*t^6 + 11349987950592*t^5 + 7300133683200*t^4 +
        1988161044480*t^3 + 197858142720*t^2 + 18760150656*t + 2079106717 := by
    rw [hz']
    unfold squaredPolynomial
    ring
  have hpos : 0 < 27 * squaredPolynomial z := by rw [hcert]; positivity
  exact pos_of_mul_pos_right hpos (by norm_num)

private def mobiusPolynomial (t : ℝ) : ℝ :=
  2079106717*t^6 + 6221256750*t^5 + 21903921075*t^4 - 6650343100*t^3 -
    30223481805*t^2 - 18219662802*t - 3818360547

private theorem mobius_identity {t : ℝ} (ht : 0 < t) :
    27 * (1+t)^6 * squaredPolynomial (t/(3*(1+t))) = mobiusPolynomial t := by
  have h : 0 < 1+t := by positivity
  unfold squaredPolynomial mobiusPolynomial
  field_simp [h.ne']
  ring

private theorem mobius_strictMono :
    StrictMonoOn (fun t : ℝ => mobiusPolynomial t / t^3) (Set.Ioi 0) := by
  have form (t : ℝ) (ht : 0 < t) :
      mobiusPolynomial t / t^3 =
        2079106717*t^3 + 6221256750*t^2 + 21903921075*t - 6650343100 -
        30223481805*(1/t) - 18219662802*(1/t^2) - 3818360547*(1/t^3) := by
    unfold mobiusPolynomial
    field_simp [ht.ne'] <;> ring
  intro s hs t ht hst
  have hs' : 0 < s := hs
  have ht' : 0 < t := ht
  have h₂ : s^2 < t^2 := pow_lt_pow_left₀ hst hs'.le (by decide)
  have h₃ : s^3 < t^3 := pow_lt_pow_left₀ hst hs'.le (by decide)
  have h₁i := one_div_lt_one_div_of_lt hs' hst
  have h₂i := one_div_lt_one_div_of_lt (pow_pos hs' 2) h₂
  have h₃i := one_div_lt_one_div_of_lt (pow_pos hs' 3) h₃
  change mobiusPolynomial s / s^3 < mobiusPolynomial t / t^3
  rw [form s hs', form t ht']
  linarith

private theorem mobius_root {z : ℝ} (hz : 0 < z) (h : squaredPolynomial z = 0) :
    ∃ t : ℝ, 0 < t ∧ z = t/(3*(1+t)) ∧ mobiusPolynomial t = 0 := by
  have hb : z < 1/3 := lt_of_not_ge
    (fun hb => (squaredPolynomial_positive_of_ge hb).ne' h)
  have hd : 0 < 1-3*z := by linarith
  let t := 3*z/(1-3*z)
  have ht : 0 < t := div_pos (by positivity) hd
  have hden : 0 < 3*(1+t) := by positivity
  have he : z = t/(3*(1+t)) := by
    have ht' : t * (1-3*z) = 3*z := div_mul_cancel₀ _ hd.ne'
    apply (eq_div_iff hden.ne').2
    linear_combination -ht'
  refine ⟨t, ht, he, ?_⟩
  rw [← mobius_identity ht, ← he, h, mul_zero]

private theorem positive_root_unique {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hr₀ : constantPolynomial r = 0)
    (hs₀ : constantPolynomial s = 0) : r = s := by
  obtain ⟨t, ht, hrt, ht₀⟩ := mobius_root (sq_pos_of_pos hr) hr₀
  obtain ⟨v, hv, hsv, hv₀⟩ := mobius_root (sq_pos_of_pos hs) hs₀
  have htv : t = v := mobius_strictMono.injOn ht hv (by rw [ht₀, hv₀, zero_div, zero_div])
  rw [htv, ← hsv] at hrt
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hrt).resolve_right (by linarith)

/-- The six-factor A229049 limit and the two root branches in the OEIS formula. -/
theorem result :
    (∃! d : ℝ, 1 < d ∧ growthPolynomial d = 0) ∧
    (∃! r : ℝ, 0 < r ∧ constantPolynomial r = 0) ∧
    ∀ d r : ℝ, 1 < d → growthPolynomial d = 0 → 0 < r → constantPolynomial r = 0 →
      Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 2 : ℝ) * (a n : ℝ) / d ^ n)
        atTop (𝓝 (r / π ^ (5 / 2 : ℝ))) := by
  refine ⟨unique_growth_root, ?_, ?_⟩
  · obtain ⟨d, hd, _⟩ := unique_growth_root
    obtain ⟨hpos, hp⟩ := constructed_root hd.1 hd.2
    exact ⟨normalizedRoot (tilt d), ⟨hpos, hp⟩,
      fun r hr => positive_root_unique hr.1 hpos hr.2 hp⟩
  intro d r hd hp hr hq
  obtain ⟨hpos, hzero⟩ := constructed_root hd hp
  have he := positive_root_unique hr hpos hq hzero
  obtain ⟨hx, hx1, _, _⟩ := tilt_saddle hd hp
  have hc : r / π ^ (5 / 2 : ℝ) = sqrt (π / gaussianRate (tilt d)) / prefactor (tilt d) := by
    rw [he, normalizedRoot]
    exact (mul_div_cancel_left₀ _ (by positivity))
  rw [hc]
  apply (scaled_tilt hx hx1).congr'
  filter_upwards with n
  rw [← finite_tilt_identity hd hp n, mul_div_assoc]

end D5.S3.AnalyticClosure.OeisA229049ExactConstant
