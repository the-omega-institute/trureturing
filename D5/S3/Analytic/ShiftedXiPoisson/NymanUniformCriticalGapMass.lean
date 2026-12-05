/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanUniformCriticalGapMass
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanUniformCriticalGapMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.GeomSum]
   utility: none
   digest: Integrate the uniform remainder estimates at the paired critical spectral arguments. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapFixedTail
import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit
import Mathlib.Algebra.Ring.GeomSum

/-! # Uniform finite-cutoff bound for the fourth-gap critical mass -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass

open NymanFiniteGapMovingDepth (positiveRemainder reciprocalProduct)
open NymanCriticalPairing (positiveRemainder_scale positiveRemainder_perm criticalKernel_integral)
open NymanThreeGapSplitting (homogeneous_cons homogeneous_triple_le envelope rate)
open NymanFiniteScaleTail (tetrahedronAverage tetrahedronAverage_eq tetrahedronExp)
open NymanFourthGapSpectralTransfer (fourthGap_uniform_spectral_error)
open MeasureTheory Set
open scoped BigOperators

private theorem weighted_tetrahedronAverage_bound (a b c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ 1 →
      let lam := (k : ℝ) * (1 - r)
      (1 + lam) * (tetrahedronAverage a b c (-lam) / 6) ≤ M := by
  obtain ⟨C, hC, h⟩ := fourthGap_uniform_spectral_error a b c
  let E := envelope a b c
  have hE : 0 ≤ E := Real.exp_nonneg _
  refine ⟨C + 12 * E, by positivity, ?_⟩
  intro k r hk hr hr'
  let w := 1 + (k : ℝ) * (1 - r)
  let G := ∑ j ∈ Finset.range (k + 1), r ^ j
  let B := [r, rate a k, rate b k, rate c k]
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hg : G ≤ (k : ℝ) + 1 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => pow_le_one₀ hr hr'
      _ = _ := by simp
  have hgeom : G * (1 - r) ≤ 1 := by
    dsimp [G]
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hr _)
  have hG : w * G ≤ 3 * (k : ℝ) := by
    calc
      _ = G + (k : ℝ) * (G * (1 - r)) := by dsimp [w]; ring
      _ ≤ (k : ℝ) + 1 + (k : ℝ) * 1 :=
        add_le_add hg (mul_le_mul_of_nonneg_left hgeom hk0.le)
      _ ≤ _ := by linarith
  have hR : positiveRemainder B k 0 ≤ G * (4 * (k : ℝ) ^ 2 * E) := by
    dsimp only [B]
    rw [homogeneous_cons]
    calc
      _ ≤ ∑ j ∈ Finset.range (k + 1), r ^ j * (4 * (k : ℝ) ^ 2 * E) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
        refine (homogeneous_triple_le a b c (Nat.sub_le k j)).trans ?_
        have hsub : ((k - j : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
        have hsq : (((k - j : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((2 * (k : ℝ)) - (((k - j : ℕ) : ℝ) + 1)),
            mul_nonneg (show 0 ≤ ((2 * (k : ℝ)) - (((k - j : ℕ) : ℝ) + 1)) by linarith)
              (show 0 ≤ ((k - j : ℕ) : ℝ) + 1 by positivity)]
        exact mul_le_mul_of_nonneg_right hsq hE
      _ = _ := by rw [Finset.sum_mul]
  have hwR : w * (positiveRemainder B k 0 / (k : ℝ) ^ 3) ≤ 12 * E := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hk0 _)).2
    calc
      _ ≤ w * (G * (4 * (k : ℝ) ^ 2 * E)) := mul_le_mul_of_nonneg_left hR hw
      _ = (w * G) * (4 * (k : ℝ) ^ 2 * E) := by ring
      _ ≤ (3 * (k : ℝ)) * (4 * (k : ℝ) ^ 2 * E) := by
        apply mul_le_mul_of_nonneg_right hG
        positivity
      _ = _ := by ring
  have herr := h k r 0 hk hr hr' le_rfl
  have hdist :
      w * |positiveRemainder B k 0 / (k : ℝ) ^ 3 -
          tetrahedronAverage a b c (-((k : ℝ) * (1 - r))) / 6| ≤ C / k := by
    simpa [w, B] using herr
  have habs := mul_le_mul_of_nonneg_left
    (neg_le_abs (positiveRemainder B k 0 / (k : ℝ) ^ 3 -
      tetrahedronAverage a b c (-((k : ℝ) * (1 - r))) / 6)) hw
  have hCk := div_le_self hC hk1
  change w * (tetrahedronAverage a b c (-((k : ℝ) * (1 - r))) / 6) ≤ C + 12 * E
  nlinarith only [habs, hdist, hCk, hwR]

private theorem weighted_product_error {k w A B x y C₁ C₂ M : ℝ}
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hxA : x ≤ A)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : |x - A| ≤ C₁ / k)
    (hg : w * |y - B| ≤ C₂ / k)
    (hB' : w * B ≤ M) :
    w * |x * y - A * B| ≤ (A * C₂ + M * C₁) / k := by
  have hsplit : x * y - A * B = x * (y - B) + B * (x - A) := by ring
  rw [hsplit]
  calc
    _ ≤ w * (|x * (y - B)| + |B * (x - A)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ = x * (w * |y - B|) + (w * B) * |x - A| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hB]
      ring
    _ ≤ A * (C₂ / k) + M * (C₁ / k) := by
      refine add_le_add (mul_le_mul hxA hg (mul_nonneg hw (abs_nonneg _)) hA) ?_
      refine mul_le_mul hB' hd (abs_nonneg _) (le_trans (mul_nonneg hw hB) hB')
    _ = _ := by ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass

open NymanCriticalPairing (criticalKernel_integral)
open MeasureTheory Set

private noncomputable def criticalKernel (b v u : ℝ) : ℝ :=
  (1 + b * u ^ 2)⁻¹ * (1 + v * (u ^ 2)⁻¹)⁻¹

private theorem criticalKernel_nonneg {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (u : ℝ) :
    0 ≤ criticalKernel b v u := by
  unfold criticalKernel
  positivity

private theorem integrable_criticalKernel {b v : ℝ} (hb : 1 ≤ b) (hv : 0 ≤ v) :
    IntegrableOn (criticalKernel b v) (Ioi (0 : ℝ)) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  refine integrable_inv_one_add_sq.integrableOn.mono' (Measurable.aestronglyMeasurable (by
    unfold criticalKernel
    fun_prop)) ?_
  filter_upwards [] with u
  rw [Real.norm_of_nonneg (criticalKernel_nonneg hb0 hv u)]
  unfold criticalKernel
  have hK : (1 + v * (u ^ 2)⁻¹)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).2 (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ (1 + b * u ^ 2)⁻¹ := mul_le_of_le_one_right (by positivity) hK
    _ ≤ _ := by
      apply inv_anti₀ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg u)]

private theorem integrate_weighted_error {b v w M Z : ℝ} (hb : 1 ≤ b)
    (hv : 0 ≤ v) (hcrit : b * v = 1) (hw : 0 ≤ w)
    (F : ℝ → ℝ) (hF : IntegrableOn F (Ioi (0 : ℝ)))
    (herror : ∀ u > 0, w * |F u - Z * criticalKernel b v u| ≤ M * criticalKernel b v u) :
    w * |(4 / Real.pi) * (∫ u in Ioi (0 : ℝ), F u) - Z * (Real.sqrt b)⁻¹|
      ≤ M * (Real.sqrt b)⁻¹ := by
  let K := criticalKernel b v
  have hK : IntegrableOn K (Ioi (0 : ℝ)) := integrable_criticalKernel hb hv
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hmass : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), K u) = (Real.sqrt b)⁻¹ :=
    criticalKernel_integral hb' hcrit
  let D : ℝ → ℝ := fun u => w * (F u - Z * K u)
  have hm : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ‖D u‖ ≤ M * K u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, show D u = w * (F u - Z * K u) by rfl, abs_mul, abs_of_nonneg hw]
    exact herror u (mem_Ioi.mp hu)
  have hnorm := norm_integral_le_of_norm_le (hK.const_mul M) hm
  have hD : (∫ u in Ioi (0 : ℝ), D u) =
      w * ((∫ u in Ioi (0 : ℝ), F u) - Z * ∫ u in Ioi (0 : ℝ), K u) := by
    dsimp only [D]
    rw [integral_const_mul, integral_sub hF (hK.const_mul Z), integral_const_mul]
  rw [hD, integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw] at hnorm
  have hπ : 0 ≤ 4 / Real.pi := by positivity [Real.pi_pos]
  calc
    _ = (4 / Real.pi) *
        (w * |(∫ u in Ioi (0 : ℝ), F u) - Z * (∫ u in Ioi (0 : ℝ), K u)|) := by
      rw [← hmass, show (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), F u) -
          Z * ((4 / Real.pi) * (∫ u in Ioi (0 : ℝ), K u)) =
            (4 / Real.pi) * ((∫ u in Ioi (0 : ℝ), F u) -
              Z * (∫ u in Ioi (0 : ℝ), K u)) by ring, abs_mul, abs_of_nonneg hπ]
      ring
    _ ≤ (4 / Real.pi) * (M * (∫ u in Ioi (0 : ℝ), K u)) :=
      mul_le_mul_of_nonneg_left hnorm hπ
    _ = _ := by rw [← hmass]; ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass

open NymanFiniteGapMovingDepth
open NymanCriticalPairing
open NymanThreeGapSplitting (splitTripleGapVector_rates rate)
open NymanApproachingTail (approachingTripleGapVector)
open NymanFiniteScaleTail (tetrahedronAverage tetrahedronAverage_eq tetrahedronExp)
open NymanHigherGapCorrections (higherRemainderMass higherRemainder_integrable gapRemainder)
open NymanUniformDepthDeficit (normalizedRemainder_uniform_deficit)
open NymanFourthGapFixedTail (fourthGap_uniform_fixedTail_error)
open MeasureTheory Set

local notation "P" => positiveRemainder

private theorem gap_scale_at_cutoff {N : ℕ} {v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r)
    (a b c : ℝ) (q : Fin N → ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    P (List.ofFn fun j => (approachingTripleGapVector v a b c (fun _ => r) q k j)^2) k s =
      v ^ k * P ((List.ofFn fun j => (q j)^2 / v) ++ [r, rate a k, rate b k, rate c k])
        k (v * s) := by
  let T := List.ofFn fun j => (q j)^2
  let U := List.ofFn fun j => (q j)^2 / v
  have hmap : (U ++ [r, rate a k, rate b k, rate c k]).map (v * ·) =
      T ++ [v * r, v * rate a k, v * rate b k, v * rate c k] := by
    have hcancel (x : ℝ) : v * (x / v) = x := by field_simp
    simp only [T, U, List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
    congr 1
    exact congrArg List.ofFn (funext fun i => hcancel (q i ^ 2))
  change P (List.ofFn fun j =>
    (NymanThreeGapSplitting.splitTripleGapVector v a b c
      (Fin.cons (Real.sqrt (v * r)) q) k j)^2) k s = _
  rw [splitTripleGapVector_rates hv.le]
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Real.sq_sqrt (mul_nonneg hv.le hr)]
  have hp : ([v * rate a k, v * rate b k, v * rate c k] ++ v * r :: T).Perm
      (T ++ [v * r, v * rate a k, v * rate b k, v * rate c k]) := by
    exact (List.perm_middle (a := v * r) (l₁ := [v * rate a k, v * rate b k, v * rate c k])
      (l₂ := T)).trans (List.perm_append_comm
        (l₁ := [v * r, v * rate a k, v * rate b k, v * rate c k]) (l₂ := T))
  rw [positiveRemainder_perm hp (by
    intro x hx
    obtain hx | hx := List.mem_append.mp hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact mul_nonneg hv.le (Real.exp_nonneg _)
    · obtain rfl | hx := List.mem_cons.mp hx
      · exact mul_nonneg hv.le hr
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        positivity) s hs k]
  rw [← hmap, positiveRemainder_scale]

/-- An integrable critical kernel transfers the two spectral bounds to a cutoff-uniform
weighted estimate for the normalized critical mass. -/
theorem critical_mass_uniform_bound (m N : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (hcrit : b * v = 1)
    (d : ℕ) {D : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ D))
    (hD : ∀ t ∈ D, 0 ≤ t ∧ t < b)
    (α β γ : ℝ) (q : Fin N → ℝ) (hq : ∀ j, (q j)^2 < v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ 1 →
      let n := N + 3
      let lam := (k : ℝ) * (1 - r)
      let p := approachingTripleGapVector v α β γ (fun _ => r) q k
      let HD := reciprocalProduct (D.map (· / b)) (-1)
      let HG := reciprocalProduct (List.ofFn fun j => (q j)^2 / v) (-1)
      (1 + lam) * |higherRemainderMass m k n a p /
          (binomialWeight d (n + k + 1) * (k : ℝ)^3) -
        (a^m)⁻¹ * b^(n + 1) * HD * HG / (6 * Real.sqrt b) *
          tetrahedronAverage α β γ (-lam)| ≤ C / k := by
  let n := N + 3
  let U := List.ofFn fun j => (q j)^2 / v
  let HD := reciprocalProduct (D.map (· / b)) (-1)
  let HG := reciprocalProduct U (-1)
  let c := (a ^ m)⁻¹ * b ^ (n + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hU : ∀ t ∈ U, 0 ≤ t ∧ t < 1 := by
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨div_nonneg (sq_nonneg _) hv.le, (div_lt_one hv).2 (hq j)⟩
  have hHD : 0 < HD := reciprocalProduct_subcritical_pos (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact (div_lt_one hb).2 (hD x hx).2)
  have hHG : 0 < HG := reciprocalProduct_subcritical_pos fun t ht => (hU t ht).2
  have hb1 : 1 ≤ b := by
    have hmem : (1 : ℝ) ∈ depthRates m a := by simp [depthRates]
    rcases List.mem_append.mp (hdepth.mem_iff.mp hmem) with hmax | htail
    · exact (List.eq_of_mem_replicate hmax).le
    · exact (hD 1 htail).2.le
  obtain ⟨Cd, _, _, hCd, _, _, _, hdepthBound⟩ := normalizedRemainder_uniform_deficit hb hD d
  obtain ⟨Cg, hCg, hgapBound⟩ := fourthGap_uniform_fixedTail_error α β γ U hU
  obtain ⟨M, hM, hTetraBound⟩ := weighted_tetrahedronAverage_bound α β γ
  let L := HD * Cg + (M * HG) * Cd
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨c * L * (Real.sqrt b)⁻¹, by positivity, ?_⟩
  intro k r hk hr hr'
  let j := n + k + 1
  let w := 1 + (k : ℝ) * (1 - r)
  let G := tetrahedronAverage α β γ (-((k : ℝ) * (1 - r))) / 6 * HG
  let p := approachingTripleGapVector v α β γ (fun _ => r) q k
  let Q := [r, rate α k, rate β k, rate γ k]
  let den := binomialWeight d j * (k : ℝ)^3
  let F : ℝ → ℝ := fun u =>
    (gapRemainder k n p u * depthRemainder m j a (u^2)) / den
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hbin : 0 < binomialWeight d j := lt_of_lt_of_le zero_lt_one (binomialWeight_one_le _ _)
  have hden : 0 < den := by dsimp only [den]; positivity
  have hG : 0 ≤ G := by
    have hA : 0 ≤ tetrahedronAverage α β γ (-((k : ℝ) * (1 - r))) := by
      rw [tetrahedronAverage_eq]
      apply mul_nonneg (by norm_num)
      exact integral_nonneg fun x => Real.exp_nonneg _
    exact mul_nonneg (div_nonneg hA (by norm_num)) hHG.le
  have hGw : w * G ≤ M * HG := by
    dsimp only [G]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hTetraBound k r hk hr hr') hHG.le
  have hF : IntegrableOn F (Ioi (0 : ℝ)) :=
    (higherRemainder_integrable m k n ha p).div_const _
  have hpoint : ∀ u > 0, w * |F u - (c * (HD * G)) * criticalKernel b v u|
      ≤ (c * (L / k)) * criticalKernel b v u := by
    intro u hu
    let sd := u^2
    let sg := (u^2)⁻¹
    let xd := P (depthRates m a) j sd / (b^j * binomialWeight d j)
    let yg := P (U ++ Q) k (v * sg) / (k : ℝ)^3
    let x := (1 + b * sd) * xd
    let y := (1 + v * sg) * yg
    have hsd : 0 ≤ sd := sq_nonneg _
    have hsg : 0 ≤ sg := inv_nonneg.mpr (sq_nonneg _)
    have hxd := ((normalizedRemainder_limit_and_bound hb hD d hdepth sd hsd).2 j)
    change 0 ≤ xd ∧ xd ≤ HD / (1 + b * sd) at hxd
    have hpd : 0 < 1 + b * sd := by positivity
    have hpg : 0 < 1 + v * sg := by positivity
    have hx : 0 ≤ x := mul_nonneg hpd.le hxd.1
    have hxA : x ≤ HD := by
      change (1 + b * sd) * xd ≤ HD
      rw [mul_comm]
      exact (le_div_iff₀ hpd).1 hxd.2
    have hd := hdepthBound _ hdepth j sd hsd
    obtain ⟨hd0, hdBound, _⟩ := hd
    have hkj : (k : ℝ) ≤ (j : ℝ) + 1 := by
      have hnk : k ≤ j := by dsimp [j]; omega
      have hcast : (k : ℝ) ≤ j := by exact_mod_cast hnk
      linarith
    have hdx : |x - HD| ≤ Cd / k := by
      rw [abs_sub_comm, abs_of_nonneg hd0]
      exact hdBound.trans (div_le_div_of_nonneg_left hCd hk0 hkj)
    have hgg := hgapBound k 0 r (v * sg) hk (Nat.zero_le _) hr hr' (mul_nonneg hv.le hsg)
    have hgy : w * |y - G| ≤ Cg / k := by
      have heq : (U.map fun t => (1 - t)⁻¹).prod = HG := by
        simp [HG, reciprocalProduct, sub_eq_add_neg]
      dsimp only at hgg
      rw [heq] at hgg
      have hy_eq : y = (1 + v * sg) * P (U ++ Q) k (v * sg) / (k : ℝ)^3 := by
        dsimp only [y, yg]
        rw [mul_div_assoc]
      have hG_eq : G = tetrahedronAverage α β γ (-((k : ℝ) * (1 - r))) * HG / 6 := by
        dsimp only [G]
        ring
      rw [hy_eq, hG_eq]
      simpa only [w, Q, Nat.sub_zero, Nat.cast_zero, add_zero, mul_one] using hgg
    have hprod := weighted_product_error hw hx hxA hHD.le hG hdx hgy hGw
    have heq : F u = c * (xd * yg) := by
      have hrate : b ^ j * v ^ k = b ^ (n + 1) := by
        dsimp only [j]
        rw [show n + k + 1 = (n + 1) + k by omega, pow_add, mul_assoc, ← mul_pow, hcrit,
          one_pow, mul_one]
      have hscale : v ^ k = b ^ (n + 1) / b ^ j :=
        (eq_div_iff (pow_ne_zero _ hb.ne')).mpr (by rw [mul_comm, hrate])
      dsimp only [F, xd, yg, den, c, sd, sg]
      rw [gapRemainder_eq_positiveRemainder k n p u hu,
        gap_scale_at_cutoff hv hr α β γ q k hsg, depthRemainder, hscale]
      ring
    have heq' : F u - (c * (HD * G)) * criticalKernel b v u =
        (c * criticalKernel b v u) * (x * y - HD * G) := by
      rw [heq]
      dsimp [criticalKernel, x, y, sd, sg] at hpd hpg ⊢
      field_simp [hpd.ne', hpg.ne']
    rw [heq', abs_mul, abs_of_nonneg (mul_nonneg hc (criticalKernel_nonneg hb.le hv.le u))]
    calc
      _ = (c * criticalKernel b v u) * (w * |x * y - HD * G|) := by ring
      _ ≤ (c * criticalKernel b v u) * (L / k) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hc (criticalKernel_nonneg hb.le hv.le u))
      _ = _ := by ring
  have hi := integrate_weighted_error hb1 hv.le hcrit hw F hF hpoint
  have hFmass : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), F u) = higherRemainderMass m k n a p / den := by
    rw [higherRemainderMass]
    dsimp only [F]
    rw [integral_div]
    ring
  rw [hFmass] at hi
  dsimp only
  change w * |higherRemainderMass m k n a p / den -
        c * HD * HG / (6 * Real.sqrt b) * tetrahedronAverage α β γ (-((k : ℝ) * (1 - r)))| ≤ _
  have hleading : c * (HD * G) * (Real.sqrt b)⁻¹ =
      c * HD * HG / (6 * Real.sqrt b) * tetrahedronAverage α β γ (-((k : ℝ) * (1 - r))) := by
    dsimp only [G]
    ring
  rw [hleading] at hi
  exact hi.trans_eq (by ring)

end D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
