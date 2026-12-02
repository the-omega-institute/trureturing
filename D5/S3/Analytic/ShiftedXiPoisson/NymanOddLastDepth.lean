/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Classify interior last depths that admit singular odd Nyman sampling grids. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! For an odd number of nodes, the corresponding even derivative at the
prescribed last depth decides whether any distinct positive grid is singular.
The equality case uses the fixed-tail decay of the interpolation coefficient. -/

set_option autoImplicit false

open Polynomial Set

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth

open D5.S3.Analytic.Interpolation.UniformCoefficientBudget (interpolate_coeff_mean)
open D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth (confluent_fixed_tail)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
  (kernel contDiffAt_kernel iteratedDeriv_kernel iteratedDeriv_term_nonneg)
open D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient (fixed_tail_slope)

private def coefficient (n : ℕ) (s : Finset ℝ) : ℝ :=
  (Lagrange.interpolate s id kernel).coeff n

private def admissible (n : ℕ) (b : ℝ) (s : Finset ℝ) : Prop :=
  s.card = n+1 ∧ b ∈ s ∧ ∀ x ∈ s, x ∈ Ioc (0 : ℝ) b

private theorem continuous_derivative (n : ℕ) :
    ContinuousOn (iteratedDeriv n kernel) (Ioo (0 : ℝ) 1) := by
  have hSmooth : ContDiffOn ℝ (n : WithTop ℕ∞) kernel (Ioo (0 : ℝ) 1) :=
    fun _ hx => (contDiffAt_kernel hx).contDiffWithinAt
  exact (hSmooth.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr
    fun _ hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

private theorem derivative_strictAnti {n : ℕ} (hn : Even n) :
    StrictAntiOn (iteratedDeriv n kernel) (Ioo (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1) (continuous_derivative n)
  intro x hx
  rw [isOpen_Ioo.interior_eq] at hx
  rw [← iteratedDeriv_succ, iteratedDeriv_kernel (n+1) hx]
  have hOdd : Odd (n+1) := Nat.odd_add_one.2 (Nat.not_odd_iff_even.2 hn)
  rw [hOdd.neg_pow, one_pow]
  have hp : 0 < ((n+1).factorial : ℝ) * x ^ (-2-(↑(n+1) : ℤ)) *
      (4 * (↑(n+1) + 1) - 2*x) := by
    refine mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos (n+1)) (zpow_pos hx.1 _)) ?_
    have : (0 : ℝ) ≤ (n+1 : ℕ) := by positivity
    linarith [hx.2]
  linarith [iteratedDeriv_term_nonneg (n+1) 0 2 hx.2]

private theorem split_grid {n : ℕ} {b : ℝ} {s : Finset ℝ} (hn : 2 ≤ n)
    (hs : admissible n b s) :
    ∃ (t a : ℝ) (B : Finset ℝ), t ∈ Ioo (0 : ℝ) a ∧ a < b ∧ b ∈ B ∧
      (∀ x ∈ B, a < x ∧ x ≤ b) ∧ (insert a B).card = n ∧ s = insert t (insert a B) := by
  obtain ⟨hcard, hb, hDom⟩ := hs
  have hS : s.Nonempty := Finset.card_pos.mp (by omega)
  let t := s.min' hS
  have ht : t ∈ s := Finset.min'_mem _ _
  let T := s.erase t
  have hTcard : T.card = n := by dsimp [T]; rw [Finset.card_erase_of_mem ht, hcard]; omega
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  let a := T.min' hT
  have ha : a ∈ T := Finset.min'_mem _ _
  have haS := Finset.mem_of_mem_erase ha
  have hta : t < a := lt_of_le_of_ne (s.min'_le a haS) (Finset.ne_of_mem_erase ha).symm
  let B := T.erase a
  have hBcard : B.card = n-1 := by dsimp [B]; rw [Finset.card_erase_of_mem ha, hTcard]
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  have hBounds (x : ℝ) (hx : x ∈ B) : a < x ∧ x ≤ b := by
    have hxT := Finset.mem_of_mem_erase hx
    exact ⟨lt_of_le_of_ne (T.min'_le x hxT) (Finset.ne_of_mem_erase hx).symm,
      (hDom x (Finset.mem_of_mem_erase hxT)).2⟩
  obtain ⟨c, hc⟩ := hB
  have hab := (hBounds c hc).1.trans_le (hBounds c hc).2
  have hbB : b ∈ B := by
    apply Finset.mem_erase.mpr
    refine ⟨hab.ne', Finset.mem_erase.mpr ⟨(hta.trans hab).ne', hb⟩⟩
  have hTail : insert a B = T := Finset.insert_erase ha
  exact ⟨t, a, B, ⟨(hDom t ht).1, hta⟩, hab, hbB, hBounds, hTail ▸ hTcard,
    by rw [hTail, show insert t T = s from Finset.insert_erase ht]⟩

private theorem coeff_nonnegative {n : ℕ} (hn : Even n) {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (hDeriv : 0 ≤ iteratedDeriv n kernel b)
    {s : Finset ℝ} (hs : admissible n b s) : 0 ≤ coefficient n s := by
  have hS : s.Nonempty := ⟨b, hs.2.1⟩
  let a := s.min' hS
  have ha := (hs.2.2 a (Finset.min'_mem _ _)).1
  obtain ⟨x, hx, hEq⟩ := interpolate_coeff_mean s n hs.1 a b kernel
    (fun r hr => ⟨s.min'_le r hr, (hs.2.2 r hr).2⟩)
    (fun _ hc => contDiffAt_kernel ⟨ha.trans_le hc.1, hc.2.trans_lt hb.2⟩)
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hx.1, hx.2.trans_lt hb.2⟩
  have hle := (derivative_strictAnti hn).antitoneOn hx' hb hx.2
  have hprod : 0 ≤ (n.factorial : ℝ) * coefficient n s := by
    rw [show (n.factorial : ℝ) * coefficient n s = iteratedDeriv n kernel x from hEq]
    exact hDeriv.trans hle
  exact nonneg_of_mul_nonneg_right hprod (by exact_mod_cast Nat.factorial_pos n)

private theorem coeff_positive {n : ℕ} (hn : Even n) (hn₂ : 2 ≤ n) {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (hDeriv : 0 ≤ iteratedDeriv n kernel b)
    {s : Finset ℝ} (hs : admissible n b s) : 0 < coefficient n s := by
  obtain ⟨t, a, B, ht, hab, hbB, hB, hcard, rfl⟩ := split_grid hn₂ hs
  let m := (t+a)/2
  have hm : m ∈ Ioo t a := by
    change t < (t+a)/2 ∧ (t+a)/2 < a
    constructor <;> linarith [ht.2]
  have hTail (x : ℝ) (hx : x ∈ insert a B) : a ≤ x ∧ x ≤ b := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨(hB x hx).1.le, (hB x hx).2⟩
  have hNot : m ∉ insert a B := fun hx => hm.2.not_ge (hTail m hx).1
  have hs' : admissible n b (insert m (insert a B)) := by
    refine ⟨by rw [Finset.card_insert_of_notMem hNot, hcard], by simp [hbB], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨ht.1.trans hm.1, (hm.2.trans hab).le⟩
    · exact ⟨(ht.1.trans ht.2).trans_le (hTail x hx).1, (hTail x hx).2⟩
  have hslope := fixed_tail_slope (insert a B) (by rw [hcard]; exact hn.add_one)
    ht.1 hm.1 ((hm.2.trans hab).trans hb.2).le
    (fun x hx => ⟨hm.2.trans_le (hTail x hx).1, (hTail x hx).2.trans hb.2.le⟩)
  rw [hcard] at hslope
  have hnon := coeff_nonnegative hn hb hDeriv hs'
  change 0 ≤ (Lagrange.interpolate (insert m (insert a B)) id kernel).coeff n at hnon
  change 0 < (Lagrange.interpolate (insert t (insert a B)) id kernel).coeff n
  linarith [hm.1]

private theorem negative_grid {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hNeg : iteratedDeriv n kernel b < 0) : ∃ s, admissible n b s ∧ coefficient n s < 0 := by
  have hcont := (continuous_derivative n).continuousAt (isOpen_Ioo.mem_nhds hb)
  have hNeighbour := hcont.preimage_mem_nhds (Iio_mem_nhds hNeg)
  obtain ⟨ε, hε, hLocal⟩ := Metric.mem_nhds_iff.mp hNeighbour
  let a := max (b-ε/2) (b/2)
  have ha : 0 < a := lt_of_lt_of_le (by linarith [hb.1]) (le_max_right ..)
  have hab : a < b := max_lt (by linarith) (by linarith [hb.1])
  have haε : b-ε/2 ≤ a := le_max_left ..
  let x (i : ℕ) := a+(b-a)*((i : ℝ)/n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : StrictMono x := by
    intro i j hij
    have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    unfold x
    exact add_lt_add_right
      (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hcast hnR)
        (sub_pos.mpr hab)) _
  let s := (Finset.range (n+1)).image x
  have hcard : s.card = n+1 := by
    change ((Finset.range (n+1)).image x).card = n+1
    rw [Finset.card_image_of_injective _ hx.injective, Finset.card_range]
  have hxb : x n = b := by unfold x; rw [div_self hnR.ne', mul_one]; ring
  have hsb : b ∈ s :=
    hxb ▸ Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
  have hDom (r : ℝ) (hr : r ∈ s) : r ∈ Icc a b := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hRatio₁ : 0 ≤ (i : ℝ)/n := div_nonneg (by positivity) hnR.le
    have hRatio₂ : (i : ℝ)/n ≤ 1 := (div_le_one hnR).mpr (by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    change a ≤ a+(b-a)*((i : ℝ)/n) ∧ a+(b-a)*((i : ℝ)/n) ≤ b
    have hBa : 0 ≤ b-a := sub_nonneg.mpr hab.le
    have hprod₁ := mul_nonneg hBa hRatio₁
    have hprod₂ := mul_le_mul_of_nonneg_left hRatio₂ hBa
    constructor <;> linarith
  obtain ⟨r, hr, hEq⟩ := interpolate_coeff_mean s n hcard a b kernel hDom
    (fun _ hc => contDiffAt_kernel ⟨ha.trans_le hc.1, hc.2.trans_lt hb.2⟩)
  have hBall : r ∈ Metric.ball b ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
    linarith [hr.1]
  have hDeriv : iteratedDeriv n kernel r < 0 := hLocal hBall
  have hprod : (n.factorial : ℝ) * coefficient n s < 0 := by
    rw [show (n.factorial : ℝ) * coefficient n s = iteratedDeriv n kernel r from hEq]
    exact hDeriv
  exact ⟨s, ⟨hcard, hsb, fun r hr => ⟨ha.trans_le (hDom r hr).1, (hDom r hr).2⟩⟩,
    neg_of_mul_neg_right hprod (by positivity)⟩

/-- A prescribed interior last depth supports a singular grid exactly when
the corresponding even derivative is strictly negative. -/
theorem singular_grid_ending_at_iff {n : ℕ} (hn : Even n) (hnPos : 0 < n)
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    let D (s : Finset ℝ) := (Lagrange.interpolate s id kernel).coeff n
    let legal (s : Finset ℝ) := s.card = n+1 ∧ b ∈ s ∧ ∀ x ∈ s, x ∈ Ioc (0 : ℝ) b
    ((∃ s, legal s ∧ D s = 0) ↔ iteratedDeriv n kernel b < 0) ∧
      (0 ≤ iteratedDeriv n kernel b → ∀ s, legal s → 0 < D s) := by
  change ((∃ s, admissible n b s ∧ coefficient n s = 0) ↔ iteratedDeriv n kernel b < 0) ∧
    (0 ≤ iteratedDeriv n kernel b → ∀ s, admissible n b s → 0 < coefficient n s)
  have hn₂ : 2 ≤ n := by obtain ⟨h, hh⟩ := hn; omega
  refine ⟨⟨?_, ?_⟩, fun hd _ hs => coeff_positive hn hn₂ hb hd hs⟩
  · rintro ⟨s, hs, hzero⟩
    exact lt_of_not_ge fun hnon => (coeff_positive hn hn₂ hb hnon hs).ne' hzero
  · intro hNeg
    obtain ⟨s, hs, hnegative⟩ := negative_grid hnPos hb hNeg
    obtain ⟨t, a, B, ht, hab, hbB, hB, hCard, rfl⟩ := split_grid hn₂ hs
    have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans ht.2, hab.trans hb.2⟩
    have hTail (x : ℝ) (hx : x ∈ B) : a < x ∧ x ≤ 1 :=
      ⟨(hB x hx).1, (hB x hx).2.trans hb.2.le⟩
    have hClass := confluent_fixed_tail B ha hTail (by rw [hCard]; exact hn.add_one)
    dsimp only at hClass
    rw [hCard] at hClass
    have hUnique := hClass.2.1.mpr (lt_of_not_ge fun hnon =>
      hnegative.not_ge (hClass.2.2 hnon t ht).le)
    obtain ⟨u, ⟨hu, hzero⟩, _⟩ := hUnique
    have hNot : u ∉ insert a B := by
      intro hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact (lt_irrefl _ hu.2)
      · exact (hu.2.trans (hB u hm).1).false
    refine ⟨insert u (insert a B), ⟨?_, by simp [hbB], ?_⟩, hzero⟩
    · rw [Finset.card_insert_of_notMem hNot, hCard]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hu.1, (hu.2.trans hab).le⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨ha.1, hab.le⟩
      · exact ⟨ha.1.trans (hB x hx).1, (hB x hx).2⟩

end D5.S3.Analytic.ShiftedXiPoisson.NymanOddLastDepth
