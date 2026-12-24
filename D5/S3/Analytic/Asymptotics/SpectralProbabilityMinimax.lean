/- GID: D5/S3/Analytic/Asymptotics/SpectralProbabilityMinimax
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralProbabilityMinimax
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite survival-probability losses admit a sharp half-angle-window minimax certificate. -/

import D5.S3.Analytic.Asymptotics.SpectralWindowMinimax
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite survival-probability minimax certificate

The squared modulus of a normalized finite spectral amplitude gives a cosine
defect of the distribution of pairwise frequency differences. On a half-angle
window, the probability loss has a sharper cap than an arbitrary cosine defect.
All constant fractions up to this cap are realized by two band-edge frequencies.
-/

open scoped BigOperators

namespace SpectralProbabilityMinimax

private theorem pair_defect {ι : Type*} [Fintype ι] (w v : ι → ℝ)
    (hw1 : ∑ i, w i = 1) (x : ℝ) :
    1 - ((∑ i, w i * Real.cos (x * v i)) ^ 2 +
        (∑ i, w i * Real.sin (x * v i)) ^ 2) =
      ∑ i, ∑ j, w i * w j * (1 - Real.cos (x * (v i - v j))) := by
  calc
    _ = (∑ i, w i) * (∑ i, w i) -
        (∑ i, w i * Real.cos (x * v i)) * (∑ j, w j * Real.cos (x * v j)) -
        (∑ i, w i * Real.sin (x * v i)) * (∑ j, w j * Real.sin (x * v j)) := by
      rw [hw1]
      ring
    _ = ∑ i, ∑ j, (w i * w j -
        (w i * Real.cos (x * v i)) * (w j * Real.cos (x * v j)) -
        (w i * Real.sin (x * v i)) * (w j * Real.sin (x * v j))) := by
      simp_rw [Fintype.sum_mul_sum, Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_sub, mul_sub x, Real.cos_sub]
      ring

private theorem two_edge_realizes (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) :
    ∃ wEdge vEdge : Fin 2 → ℝ, (∀ i, 0 ≤ wEdge i) ∧ (∑ i, wEdge i = 1) ∧
      (∀ i, |vEdge i| ≤ 1) ∧
      (∀ x : ℝ,
        1 - ((∑ i, wEdge i * Real.cos (x * vEdge i)) ^ 2 +
          (∑ i, wEdge i * Real.sin (x * vEdge i)) ^ 2) =
            k * (1 - Real.cos (2*x))) := by
  let q := (1 - Real.sqrt (1 - 2 * k)) / 2
  have hs0 : 0 ≤ Real.sqrt (1 - 2 * k) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - 2 * k) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - 2*k ≤ 1 by linarith)
  have hsq : (Real.sqrt (1 - 2 * k))^2 = 1 - 2*k :=
    Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hqprod : 2*q*(1-q) = k := by dsimp [q]; nlinarith
  let wEdge := fun i : Fin 2 => if i = 0 then q else 1-q
  let vEdge := fun i : Fin 2 => if i = 0 then (-1 : ℝ) else 1
  have hw1 : ∑ i, wEdge i = 1 := by
    rw [Fin.sum_univ_two]
    simp [wEdge]
  refine ⟨wEdge, vEdge, ?_, hw1, ?_, ?_⟩
  · intro i
    dsimp only [wEdge]
    split_ifs <;> linarith
  · intro i
    dsimp only [vEdge]
    split_ifs <;> norm_num
  · intro x
    rw [pair_defect wEdge vEdge hw1]
    simp [Fin.sum_univ_two, wEdge, vEdge]
    rw [show x * (-1 - 1) = -(2*x) by ring, Real.cos_neg,
      show x * (1 + 1) = 2*x by ring]
    calc
      q * (1-q) * (1 - Real.cos (2*x)) +
          (1-q) * q * (1 - Real.cos (2*x)) =
        (2*q*(1-q)) * (1 - Real.cos (2*x)) := by ring
      _ = _ := by rw [hqprod]

/-- The survival-probability loss has an autocorrelation representation, a
sharp band-edge cap, an ordered ratio, and an exact alternating-error
certificate realized by a two-frequency distribution. -/
theorem spectral_probability_minimax {ι : Type*} [Fintype ι]
    (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hv : ∀ i, |v i| ≤ 1) :
    let D := fun x : ℝ => 1 - Real.cos (2*x)
    let L := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
      (∑ i, w i * Real.sin (x*v i))^2)
    (∀ x, L x = ∑ i, ∑ j, w i * w j * (1 - Real.cos (x*(v i - v j)))) ∧
    (∀ x, 0 ≤ x → x ≤ Real.pi/2 → 0 ≤ L x ∧ L x ≤ D x/2) ∧
    (∀ s t, 0 < s → s ≤ t → t ≤ Real.pi/2 → L s * D t ≤ L t * D s) ∧
    (∀ k : ℝ, 0 ≤ k → k ≤ 1/2 →
      ∃ wEdge vEdge : Fin 2 → ℝ, (∀ i, 0 ≤ wEdge i) ∧ (∑ i, wEdge i = 1) ∧
        (∀ i, |vEdge i| ≤ 1) ∧
        (∀ x : ℝ, 1 - ((∑ i, wEdge i * Real.cos (x*vEdge i))^2 +
          (∑ i, wEdge i * Real.sin (x*vEdge i))^2) = k * D x)) ∧
    (∀ (A : ℝ → ℝ) (s t k e : ℝ),
      0 < s → s ≤ t → t ≤ Real.pi/2 → 0 ≤ k → k ≤ 1/2 → 0 ≤ e →
      A s - k * D s = e → A t - k * D t = -e →
      e ≤ max |L s - A s| |L t - A t| ∧
        max |k * D s - A s| |k * D t - A t| = e) := by
  let D := fun x : ℝ => 1 - Real.cos (2*x)
  let L := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
    (∑ i, w i * Real.sin (x*v i))^2)
  let W := fun p : ι × ι => w p.1 * w p.2
  let U := fun p : ι × ι => (v p.1 - v p.2)/2
  have hW (p : ι × ι) : 0 ≤ W p := mul_nonneg (hw p.1) (hw p.2)
  have hW1 : ∑ p, W p = 1 := by
    dsimp only [W]
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hw1, one_mul]
  have hU (p : ι × ι) : |U p| ≤ 1 := by
    have h1 := abs_le.mp (hv p.1)
    have h2 := abs_le.mp (hv p.2)
    apply abs_le.mpr
    constructor <;> dsimp only [U] <;> linarith
  have hid (x : ℝ) : L x = ∑ i, ∑ j, w i * w j * (1 - Real.cos (x*(v i - v j))) :=
    pair_defect w v hw1 x
  have hrep (x : ℝ) : (∑ p, W p * (1 - Real.cos ((2*x)*U p))) = L x := by
    rw [hid, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [W,U]
    rw [show (2*x)*((v i-v j)/2)=x*(v i-v j) by ring]
  obtain ⟨_, hbase_order, _, hbase_cert⟩ :=
    SpectralWindowMinimax.spectral_window_minimax W U hW hW1 hU
  have hcap (x : ℝ) (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
      0 ≤ L x ∧ L x ≤ D x / 2 := by
    constructor
    · rw [hid]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hw i) (hw j)) (sub_nonneg.mpr (Real.cos_le_one _))
    · have hcos0 : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi⟩
      have hcosSum : Real.cos x ≤ ∑ i, w i * Real.cos (x*v i) := by
        calc
          Real.cos x = ∑ i, w i * Real.cos x := by rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i _
            have hphase : |x*v i| ≤ x := by
              rw [abs_mul, abs_of_nonneg hx0]
              exact mul_le_of_le_one_right hx0 (hv i)
            have hcos : Real.cos x ≤ Real.cos (x*v i) := by
              rw [← Real.cos_abs (x*v i)]
              exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
                (by linarith [Real.pi_pos]) hphase
            exact mul_le_mul_of_nonneg_left hcos (hw i)
      have hcosSq := pow_le_pow_left₀ hcos0 hcosSum 2
      dsimp only [L,D]
      rw [Real.cos_two_mul]
      nlinarith [sq_nonneg (∑ i, w i * Real.sin (x*v i))]
  have horder (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ Real.pi/2) :
      L s * D t ≤ L t * D s := by
    have h := hbase_order (2*s) (2*t) (by linarith) (by linarith) (by linarith)
    dsimp only at h
    rw [hrep, hrep] at h
    exact h
  refine ⟨hid,hcap,horder,two_edge_realizes,?_⟩
  intro A s t k e hs hst ht hk0 hk1 he hleft hright
  have hleft' : A ((2*s)/2) - k*(1-Real.cos (2*s)) = e := by
    rw [show (2*s)/2=s by ring]
    exact hleft
  have hright' : A ((2*t)/2) - k*(1-Real.cos (2*t)) = -e := by
    rw [show (2*t)/2=t by ring]
    exact hright
  have h := hbase_cert (fun r => A (r/2)) (2*s) (2*t) k e
    (by linarith) (by linarith) (by linarith) hk0 (by linarith) he hleft' hright'
  dsimp only at h
  rw [hrep, hrep] at h
  rw [show 2*s/2=s by ring,show 2*t/2=t by ring] at h
  exact h

end SpectralProbabilityMinimax
