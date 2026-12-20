/- GID: D5/S3/Geometry/ProbabilityTransport/AlternatingResidualBands
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/AlternatingResidualBands
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Alternating sign bands reduce the absolute residual bound to finitely many values. -/

import D5.S3.Geometry.ProbabilityTransport.SignedSurvivalUniform
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.Compact

/-! # Uniform residual bounds with alternating signs

The hinge kernel is affine or zero at the endpoints of each threshold band.
The sign of the density in the open band determines its curvature, and the
adjacent extrema bound the two sides of the residual at their shared endpoint.
-/

namespace CostTransport.AlternatingResidualBands

open Set

private theorem interval_extrema (n : ℕ) (k : ℕ → ℝ) (hmono : Monotone k) (F : ℝ → ℝ) (hcont : ContinuousOn F (Ici (k 0)))
    (pos : ℕ → Prop) (hflip : ∀ i < n, pos (i+1) ↔ ¬ pos i)
    (hshape : ∀ i < n,
      (pos i → ConvexOn ℝ (Icc (k i) (k (i+1))) F) ∧
      (¬ pos i → ConcaveOn ℝ (Icc (k i) (k (i+1))) F))
    (htail : ∀ t ≥ k n,
      (pos n → 0 ≤ F t ∧ F t ≤ F (k n)) ∧
      (¬ pos n → F (k n) ≤ F t ∧ F t ≤ 0)) :
    ∃ q : Fin n → ℝ, (∀ i : Fin n,
      q i ∈ Icc (k i) (k (i+1)) ∧
        (pos i → IsMinOn F (Icc (k i) (k (i+1))) (q i)) ∧
        (¬ pos i → IsMaxOn F (Icc (k i) (k (i+1))) (q i))) ∧
      ∀ ε ≥ 0, (∀ t ≥ k 0, |F t| ≤ ε) ↔
        |F (k 0)| ≤ ε ∧ ∀ i : Fin n,
          (pos i → -F (q i) ≤ ε) ∧ (¬ pos i → F (q i) ≤ ε) := by
  classical
  have hex (i : Fin n) : ∃ z ∈ Icc (k i) (k (i+1)),
      (pos i → IsMinOn F (Icc (k i) (k (i+1))) z) ∧
      (¬ pos i → IsMaxOn F (Icc (k i) (k (i+1))) z) := by
    have hne : (Icc (k i) (k (i+1))).Nonempty :=
      nonempty_Icc.mpr (hmono (Nat.le_succ i))
    by_cases hp : pos i
    · obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hcont.mono fun _ hw => (hmono (Nat.zero_le i)).trans hw.1)
      exact ⟨z, hz, fun _ => hmin, fun hn => (hn hp).elim⟩
    · obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hcont.mono fun _ hw => (hmono (Nat.zero_le i)).trans hw.1)
      exact ⟨z, hz, fun hh => (hp hh).elim, fun _ => hmax⟩
  choose q hmem hq using hex
  refine ⟨q, fun i => ⟨hmem i, hq i⟩, fun ε he => ⟨?_, ?_⟩⟩
  · intro hall
    refine ⟨hall _ le_rfl, fun i => ?_⟩
    have hi := hall (q i) ((hmono (Nat.zero_le i)).trans (hmem i).1)
    exact ⟨fun _ => (neg_le_abs _).trans hi, fun _ => (le_abs_self _).trans hi⟩
  · rintro ⟨hzero, hqε⟩ t ht
    have low (i : Fin n) (hp : pos i) (x : ℝ) (hx : x ∈ Icc (k i) (k (i+1))) :
        -ε ≤ F x := (neg_le.mp ((hqε i).1 hp)).trans ((hq i).1 hp hx)
    have high (i : Fin n) (hp : ¬ pos i) (x : ℝ) (hx : x ∈ Icc (k i) (k (i+1))) :
        F x ≤ ε := ((hq i).2 hp hx).trans ((hqε i).2 hp)
    have hcut (j : ℕ) (hj : j ≤ n) : |F (k j)| ≤ ε := by
      cases j with
      | zero => exact hzero
      | succ i =>
        let j : Fin n := ⟨i, hj⟩
        have hright : k (i+1) ∈ Icc (k j) (k (j+1)) :=
          ⟨hmono (Nat.le_succ i), le_rfl⟩
        have hOpp : (pos (i+1) → -ε ≤ F (k (i+1))) ∧
            (¬ pos (i+1) → F (k (i+1)) ≤ ε) := by
          by_cases h : i+1 < n
          · let l : Fin n := ⟨i+1, h⟩
            have hl : k (i+1) ∈ Icc (k l) (k (l+1)) :=
              ⟨le_rfl, hmono (Nat.le_succ (i+1))⟩
            exact ⟨fun hp => low l hp _ hl, fun hn => high l hn _ hl⟩
          · have hn : i+1 = n := eq_of_le_of_not_lt hj h
            subst n
            have hside := htail (k (i+1)) le_rfl
            exact ⟨fun hp => (neg_nonpos.mpr he).trans (hside.1 hp).1,
              fun hm => (hside.2 hm).2.trans he⟩
        apply abs_le.mpr
        by_cases hp : pos i
        · exact ⟨low j hp _ hright, hOpp.2 (fun hh => ((hflip i hj).1 hh) hp)⟩
        · exact ⟨hOpp.1 ((hflip i hj).2 hp), high j hp _ hright⟩
    by_cases htn : k n ≤ t
    · have hbound := htail t htn
      have hh := abs_le.mp (hcut n le_rfl)
      apply abs_le.mpr
      by_cases hp : pos n
      · exact ⟨(neg_nonpos.mpr he).trans (hbound.1 hp).1, (hbound.1 hp).2.trans hh.2⟩
      · exact ⟨hh.1.trans (hbound.2 hp).1, (hbound.2 hp).2.trans he⟩
    · have hex' : ∃ j, t < k j := ⟨n, lt_of_not_ge htn⟩
      have hfind : Nat.find hex' ≤ n := Nat.find_min' hex' (lt_of_not_ge htn)
      generalize hf : Nat.find hex' = j at hfind
      have hj : t < k j := hf ▸ Nat.find_spec hex'
      cases j with
      | zero => exact (not_lt_of_ge ht hj).elim
      | succ i =>
        have hil : k i ≤ t := le_of_not_gt fun hi =>
          (Nat.find_min (H := hex') (hf.symm ▸ Nat.lt_succ_self i)) hi
        let ix : Fin n := ⟨i, hfind⟩
        have hi : t ∈ Icc (k ix) (k (ix+1)) := ⟨hil, hj.le⟩
        have hleft : k ix ∈ Icc (k ix) (k (ix+1)) :=
          ⟨le_rfl, hmono (Nat.le_succ ix)⟩
        have hright : k (ix+1) ∈ Icc (k ix) (k (ix+1)) :=
          ⟨hmono (Nat.le_succ ix), le_rfl⟩
        have hbL := abs_le.mp (hcut i (Nat.le_of_succ_le hfind))
        have hbR := abs_le.mp (hcut (i+1) hfind)
        apply abs_le.mpr
        by_cases hp : pos i
        · exact ⟨low ix hp t hi,
            ((hshape i hfind).1 hp |>.le_max_of_mem_Icc hleft hright hi).trans
              (max_le hbL.2 hbR.2)⟩
        · exact ⟨(le_min hbL.1 hbR.1).trans
              ((hshape i hfind).2 hp |>.min_le_of_mem_Icc hleft hright hi),
            high ix hp t hi⟩

open MeasureTheory Filter
open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.SignedSurvivalUniform (weighted_kernel_integrable)

private noncomputable def kernel (t w : ℝ) : ℝ := max (1 - t / w) 0

private theorem correction_continuousOn (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) :
    ContinuousOn (correction Q g) (Ici c) := by
  refine continuousOn_of_dominated (bound := fun w => ‖g w‖) ?_ ?_ hg.norm ?_
  · intro x hx
    exact (weighted_kernel_integrable Q g hg (hQ.mono fun _ hw => hc.trans_le hw)
      (hc.le.trans hx)).aestronglyMeasurable
  · intro x hx
    filter_upwards [hQ] with w hw
    have hwpos := hc.trans_le hw
    have hK : kernel x w ≤ 1 := max_le (sub_le_self _ (div_nonneg (hc.le.trans hx) hwpos.le)) zero_le_one
    change ‖g w * kernel x w‖ ≤ ‖g w‖
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ kernel x w from le_max_right _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) hK
  · exact Filter.Eventually.of_forall fun w =>
      (continuous_const.mul (((continuous_const.sub (continuous_id.div_const w)).max
        continuous_const))).continuousOn

private theorem band_convex (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c a b : ℝ} (hc : 0 < c) (hca : c ≤ a) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hlo : ∀ᵐ w ∂Q, w ∈ Ioo a b → 0 ≤ g w) :
    ConvexOn ℝ (Icc a b) (correction Q g) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  let t := u * x + v * y
  have htab : t ∈ Icc a b := (convex_Icc a b) hx hy hu hv huv
  have hi (z : ℝ) (hz : a ≤ z) : Integrable (fun w => g w * kernel z w) Q :=
    weighted_kernel_integrable Q g hg (hQ.mono fun _ hw => hc.trans_le hw)
      ((hc.le.trans hca).trans hz)
  change (∫ w, g w * kernel t w ∂Q) ≤
    u * (∫ w, g w * kernel x w ∂Q) + v * (∫ w, g w * kernel y w ∂Q)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi x hx.1).const_mul _) ((hi y hy.1).const_mul _)]
  refine integral_mono_ae (hi t htab.1)
    (((hi x hx.1).const_mul _).add ((hi y hy.1).const_mul _)) ?_
  filter_upwards [hQ, hlo] with w hw hsign
  have hwpos := hc.trans_le hw
  have haff : 1 - t / w = u * (1 - x / w) + v * (1 - y / w) := by
    dsimp [t]
    rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith
  by_cases hwa : w ≤ a
  · have hz {z : ℝ} (hz : a ≤ z) : kernel z w = 0 :=
      max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hwpos).mpr (by simpa using hwa.trans hz)))
    change g w * kernel t w ≤ u * (g w * kernel x w) + v * (g w * kernel y w)
    simp [hz htab.1, hz hx.1, hz hy.1]
  by_cases hwb : b ≤ w
  · have hlin {z : ℝ} (hz : z ≤ w) : kernel z w = 1 - z / w :=
      max_eq_left (sub_nonneg.mpr ((div_le_one hwpos).mpr hz))
    change g w * kernel t w ≤ u * (g w * kernel x w) + v * (g w * kernel y w)
    rw [hlin (htab.2.trans hwb), hlin (hx.2.trans hwb), hlin (hy.2.trans hwb), haff]
    ring_nf
    exact le_rfl
  have hbound : kernel t w ≤ u * kernel x w + v * kernel y w := by
    apply max_le
    · rw [haff]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)
    · exact add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _))
  calc
    _ ≤ g w * (u * kernel x w + v * kernel y w) :=
      mul_le_mul_of_nonneg_left hbound (hsign ⟨lt_of_not_ge hwa, lt_of_not_ge hwb⟩)
    _ = _ := by ring

private theorem tail_nonneg (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c b : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hhi : ∀ᵐ w ∂Q, b < w → 0 ≤ g w) :
    ∀ t ≥ b, 0 ≤ correction Q g t ∧ correction Q g t ≤ correction Q g b := by
  intro t ht
  have hi (z : ℝ) (hz : b ≤ z) : Integrable (fun w => g w * kernel z w) Q :=
    weighted_kernel_integrable Q g hg (hQ.mono fun _ hw => hc.trans_le hw)
      ((hc.le.trans hcb).trans hz)
  have shape : ∀ᵐ w ∂Q, 0 ≤ g w * kernel t w ∧ g w * kernel t w ≤ g w * kernel b w := by
    filter_upwards [hQ, hhi] with w hw hsign
    have hwpos := hc.trans_le hw
    by_cases hwb : b < w
    · exact ⟨mul_nonneg (hsign hwb) (le_max_right _ _),
        mul_le_mul_of_nonneg_left
          (max_le_max_right _ (sub_le_sub_left (div_le_div_of_nonneg_right ht hwpos.le) _))
          (hsign hwb)⟩
    · have hz {z : ℝ} (hz : b ≤ z) : kernel z w = 0 :=
        max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hwpos).mpr
          (by simpa using (le_of_not_gt hwb).trans hz)))
      simp [hz ht, hz (le_refl b)]
  exact ⟨integral_nonneg_of_ae (shape.mono fun _ h => h.1),
    integral_mono_ae (hi t ht) (hi b le_rfl) (shape.mono fun _ h => h.2)⟩

private theorem correction_neg (Q : Measure ℝ) (g : ℝ → ℝ) :
    correction Q (fun w => -g w) = -(correction Q g) := by
  funext t
  simp [correction, neg_mul, integral_neg]

/-- Alternating signs on open bands reduce the uniform absolute residual bound to
one boundary value and one signed extremum per bounded band. -/
theorem alternating_bands_uniform_iff (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    (n : ℕ) (k : ℕ → ℝ) (hmono : Monotone k) (hc : 0 < k 0)
    (hQ : ∀ᵐ w ∂Q, k 0 ≤ w) (pos : ℕ → Prop)
    (hflip : ∀ i < n, pos (i+1) ↔ ¬ pos i)
    (hband : ∀ i < n, ∀ᵐ w ∂Q, w ∈ Ioo (k i) (k (i+1)) →
      (pos i → 0 ≤ g w) ∧ (¬ pos i → g w ≤ 0))
    (hfinal : ∀ᵐ w ∂Q, k n < w →
      (pos n → 0 ≤ g w) ∧ (¬ pos n → g w ≤ 0)) :
    ∃ q : Fin n → ℝ, (∀ i : Fin n,
      q i ∈ Icc (k i) (k (i+1)) ∧
        (pos i → IsMinOn (correction Q g) (Icc (k i) (k (i+1))) (q i)) ∧
        (¬ pos i → IsMaxOn (correction Q g) (Icc (k i) (k (i+1))) (q i))) ∧
      ∀ ε ≥ 0, (∀ t ≥ k 0, |correction Q g t| ≤ ε) ↔
        |correction Q g (k 0)| ≤ ε ∧ ∀ i : Fin n,
          (pos i → -correction Q g (q i) ≤ ε) ∧ (¬ pos i → correction Q g (q i) ≤ ε) := by
  apply interval_extrema n k hmono _ (correction_continuousOn Q g hg hc hQ) pos hflip
  · intro i hi
    constructor
    · intro hp
      exact band_convex Q g hg hc (hmono (Nat.zero_le i)) hQ
        ((hband i hi).mono fun _ hw hwi => (hw hwi).1 hp)
    · intro hn
      have h := band_convex Q (fun w => -g w) hg.neg hc (hmono (Nat.zero_le i)) hQ
        ((hband i hi).mono fun _ hw hwi => neg_nonneg.mpr ((hw hwi).2 hn))
      rw [correction_neg] at h
      exact neg_convexOn_iff.mp h
  · intro t ht
    constructor
    · intro hp
      exact tail_nonneg Q g hg hc (hmono (Nat.zero_le n)) hQ
        (hfinal.mono fun _ hw hwi => (hw hwi).1 hp) t ht
    · intro hn
      have h := tail_nonneg Q (fun w => -g w) hg.neg hc (hmono (Nat.zero_le n)) hQ
        (hfinal.mono fun _ hw hwi => neg_nonneg.mpr ((hw hwi).2 hn)) t ht
      simpa only [correction_neg, Pi.neg_apply, neg_nonneg, neg_le_neg_iff, and_comm] using h

end CostTransport.AlternatingResidualBands
