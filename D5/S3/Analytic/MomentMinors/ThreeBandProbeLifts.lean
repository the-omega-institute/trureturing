/- GID: D5/S3/Analytic/MomentMinors/ThreeBandProbeLifts
   generality: G
   mirror-B: D5/B/S3/Analytic/MomentMinors/ThreeBandProbeLifts
   mirror-E: none(waiver:three-band-probe-lifts)
   anchors: []
   utility: none
   digest: Arbitrary real probes attain a sharp three-band phase contrast through lifted circular gaps. -/
module

public import D5.S3.Analytic.MomentMinors.ThreeBandPhase
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global optimization of a three-band determinant contrast -/

open scoped BigOperators

namespace D5.S3.Analytic.MomentMinors.ThreeBandProbeLifts

open ThreeBandPhase

@[expose] public section

noncomputable section

private def liftedProbes {N : ℕ} (L : ℝ) (v : Fin (N + 1) → ℝ)
    (q : Fin (N + 1) → ℤ) (i : Fin (N + 1)) : ℝ :=
  v i + L * (q i : ℝ)

private def adjustedBand {N : ℕ} (q B : Fin (N + 1) → ℤ)
    (σ : Equiv.Perm (Fin (N + 1))) (i : Fin (N + 1)) : ℤ :=
  B i - q i + q (σ i)

private theorem adjustedBand_sum {N : ℕ} (q B : Fin (N + 1) → ℤ)
    (σ : Equiv.Perm (Fin (N + 1))) : ∑ i, adjustedBand q B σ i = ∑ i, B i := by
  simp only [adjustedBand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ q]
  ring

private theorem adjustedBand_residual {N : ℕ} (L : ℝ) (v : Fin (N + 1) → ℝ)
    (q B : Fin (N + 1) → ℤ) (σ : Equiv.Perm (Fin (N + 1))) (i : Fin (N + 1)) :
    liftedProbes L v q i - liftedProbes L v q (σ i) - L * (B i : ℝ) =
      v i - v (σ i) - L * (adjustedBand q B σ i : ℝ) := by
  simp [liftedProbes, adjustedBand]
  ring

private theorem adjustedBand_unit {N : ℕ} {w L : ℝ} (hw : 0 < w) (hL : 2 * w ≤ L)
    {v : Fin (N + 1) → ℝ} (hv : Monotone v) (hspan : v (Fin.last N) - v 0 < L)
    (σ : Equiv.Perm (Fin (N + 1))) (b : Fin (N + 1) → ℤ)
    (hres : ∀ i, v i - v (σ i) - L * (b i : ℝ) ∈ Set.Ioo (-w) 0) :
    ∀ i, 0 ≤ b i ∧ b i ≤ 1 := by
  have hLp : 0 < L := by linarith
  intro i
  have hmin := hv (Fin.zero_le i)
  have hmax := hv (Fin.le_last (σ i))
  have hmin' := hv (Fin.zero_le (σ i))
  have hmax' := hv (Fin.le_last i)
  have e := hres i
  constructor
  · by_contra! hi
    have h : (b i : ℝ) ≤ -1 := by exact_mod_cast (show b i ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_left h hLp.le
    linarith [e.2]
  · by_contra! hi
    have h : 2 ≤ (b i : ℝ) := by exact_mod_cast (show 2 ≤ b i by omega)
    have hm := mul_le_mul_of_nonneg_left h hLp.le
    linarith [e.1]

private theorem positive_winding_of_lifts {N : ℕ} {w L : ℝ}
    (hN : 0 < N) (hw : 0 < w) (hL : 2 * w ≤ L) (hwidth : (N : ℝ) * w ≤ L)
    {v : Fin (N + 1) → ℝ} (hv : Monotone v) (hspan : v (Fin.last N) - v 0 < L)
    (q B : Fin (N + 1) → ℤ) (σ : Equiv.Perm (Fin (N + 1))) (htot : ∑ i, B i = 1)
    (hres : ∀ i, |liftedProbes L v q i - liftedProbes L v q (σ i) - L * (B i : ℝ)| < w) :
    σ = finRotate (N + 1) ∧ ∀ i, circularGap L v i ∈ Set.Ioo 0 w ∧
      adjustedBand q B σ i = if i = Fin.last N then 1 else 0 := by
  let b := adjustedBand q B σ
  let e := fun i => v i - v (σ i) - L * (b i : ℝ)
  have hs : ∑ i, b i = 1 := (adjustedBand_sum q B σ).trans htot
  have he : ∀ i, |e i| < w := by
    intro i
    simpa only [e, b, adjustedBand_residual] using hres i
  have hesum : ∑ i, e i = -L := by
    dsimp [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ v, sub_self,
      ← Finset.mul_sum, ← Int.cast_sum, hs]
    simp
  have hneg := negative_residuals hN hwidth e he hesum
  have hbs : ∀ i, 0 ≤ b i ∧ b i ≤ 1 :=
    adjustedBand_unit hw hL hv hspan σ b fun i => ⟨(abs_lt.mp (he i)).1, hneg i⟩
  obtain ⟨hrot, hgap⟩ := positive_winding_forces_rotation hN hwidth hv hspan σ b
    (fun i => ⟨by have := (hbs i).1; omega, (hbs i).2⟩) hs he
  refine ⟨hrot, fun i => ?_⟩
  have hci := hbs i
  have helow := (abs_lt.mp (he i)).1
  have hev := hneg i
  by_cases hi : i = Fin.last N
  · subst i
    have hwrap : σ (Fin.last N) = 0 := by rw [hrot]; simp
    have hnonneg := hv (Fin.zero_le (Fin.last N))
    have hbn : b (Fin.last N) = 1 := by
      by_contra! hb
      have hzero : b (Fin.last N) = 0 := by omega
      simp [e, hwrap, hzero] at hev
      linarith
    refine ⟨⟨?_, hgap _⟩, by simpa [b] using hbn⟩
    simp [e, hwrap, hbn] at hev
    simp [circularGap]
    linarith
  · have hmono : v i ≤ v (σ i) := by
      apply hv
      rw [hrot]
      change i.val ≤ (finRotate (N + 1) i).val
      rw [coe_finRotate_of_ne_last hi]
      omega
    have hbn : b i = 0 := by
      by_contra! hb
      have hone : b i = 1 := by omega
      simp [e, hone] at helow
      linarith
    refine ⟨⟨?_, hgap _⟩, by simpa [hi, b] using hbn⟩
    simp [e, hbn] at hev
    rw [hrot] at hev
    simp only [circularGap, hi, ite_false, add_zero]
    linarith

private def outgoingBand {N : ℕ} (q : Fin (N + 1) → ℤ) (i : Fin (N + 1)) : ℤ :=
  q i - q (finRotate (N + 1) i) + if i = Fin.last N then 1 else 0

private def translatedCount {N : ℕ} (q : Fin (N + 1) → ℤ) : ℕ :=
  ∑ i, if outgoingBand q i = 0 then 0 else 1

private theorem outgoingBand_sum {N : ℕ} (q : Fin (N + 1) → ℤ) :
    ∑ i, outgoingBand q i = 1 := by
  unfold outgoingBand
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp]
  simp

private theorem lifted_lag {N : ℕ} (L : ℝ) (v : Fin (N + 1) → ℝ)
    (q : Fin (N + 1) → ℤ) (i : Fin (N + 1)) :
    liftedProbes L v q i - liftedProbes L v q (finRotate (N + 1) i) =
      -circularGap L v i + L * (outgoingBand q i : ℝ) := by
  by_cases hi : i = Fin.last N <;> simp only [liftedProbes, circularGap, outgoingBand, hi,
    ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_zero, Int.cast_one] <;> ring

private theorem supported_factor {H : ℝ → ℝ} {L r w e : ℝ} {b : ℤ}
    (hL : 2 * w ≤ L) (hz : ∀ s, w ≤ |s| → H s = 0) (hb : -1 ≤ b ∧ b ≤ 1)
    (he : |e| < w) (θ : ℝ) :
    kernel H L r θ (e + L * (b : ℝ)) =
      (r : ℂ) ^ (if b = 0 then (0 : ℕ) else 1) *
        Complex.exp ((b : ℂ) * (θ : ℂ) * Complex.I) * (H e : ℂ) := by
  obtain ⟨hel, heu⟩ := abs_lt.mp he
  have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl | rfl
  · have h₀ : H (e - L) = 0 := hz _ ((by linarith : w ≤ -(e - L)).trans (neg_le_abs _))
    have h₁ : H (e - L - L) = 0 := hz _ ((by linarith : w ≤ -(e - L - L)).trans (neg_le_abs _))
    have h₂ : e - L + L = e := by ring
    simp [kernel, ← sub_eq_add_neg, h₀, h₁, h₂]
  · have h₁ : H (e - L) = 0 := hz _ ((by linarith : w ≤ -(e - L)).trans (neg_le_abs _))
    have h₂ : H (e + L) = 0 := hz _ ((by linarith : w ≤ e + L).trans (le_abs_self _))
    simp [kernel, h₁, h₂]
  · have h₀ : H (e + L) = 0 := hz _ ((by linarith : w ≤ e + L).trans (le_abs_self _))
    have h₁ : H (e + L + L) = 0 := hz _ ((by linarith : w ≤ e + L + L).trans (le_abs_self _))
    have h₂ : e + L - L = e := by ring
    simp [kernel, h₀, h₁, h₂]

private theorem lifted_forward_product {N : ℕ} {H : ℝ → ℝ} {L r w : ℝ}
    (hL : 2 * w ≤ L) (hz : ∀ s, w ≤ |s| → H s = 0) (heven : Function.Even H)
    (v : Fin (N + 1) → ℝ) (q : Fin (N + 1) → ℤ)
    (hband : ∀ i, -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1)
    (hgap : ∀ i, circularGap L v i ∈ Set.Ioo 0 w) (θ : ℝ) :
    let u := liftedProbes L v q
    (∏ i, kernel H L r θ (u i - u (finRotate (N + 1) i))) =
      (r : ℂ)^translatedCount q * Complex.exp ((θ : ℂ) * Complex.I) *
        ∏ i, (H (circularGap L v i) : ℂ) := by
  dsimp only
  simp_rw [lifted_lag]
  have hterm (i) := supported_factor (r := r) (e := -circularGap L v i)
    hL hz (hband i) (by rw [abs_neg, abs_of_pos (hgap i).1]; exact (hgap i).2) θ
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Complex.exp_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Int.cast_sum, outgoingBand_sum]
  have hprofile (i : Fin (N + 1)) : H (-circularGap L v i) = H (circularGap L v i) := heven _
  simp only [Int.cast_one, one_mul, hprofile, translatedCount]

private theorem lifted_negative_product {N : ℕ} {H : ℝ → ℝ} {L r w : ℝ}
    (hL : 2 * w ≤ L) (hz : ∀ s, w ≤ |s| → H s = 0) (heven : Function.Even H)
    (v : Fin (N + 1) → ℝ) (q : Fin (N + 1) → ℤ)
    (hband : ∀ i, -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1)
    (hgap : ∀ i, circularGap L v i ∈ Set.Ioo 0 w) (θ : ℝ) :
    let u := liftedProbes L v q
    (∏ i, kernel H L r θ (u i - u ((finRotate (N + 1)).symm i))) =
      (r : ℂ)^translatedCount q * Complex.exp (-((θ : ℂ) * Complex.I)) *
        ∏ i, (H (circularGap L v i) : ℂ) := by
  dsimp only
  let u := liftedProbes L v q
  let rot := finRotate (N + 1)
  let f := fun i => kernel H L r θ (u i - u (rot.symm i))
  change (∏ i, f i) = _
  rw [← Equiv.prod_comp rot f]
  have hterm (i) : f (rot i) = kernel H L r (-θ) (u i - u (rot i)) := by
    dsimp [f]
    rw [Equiv.symm_apply_apply, ← neg_sub, inverse_orientation heven]
  simp_rw [hterm]
  simpa [rot, u, Complex.ofReal_neg, neg_mul] using
    lifted_forward_product hL hz heven v q hband hgap (-θ)

private theorem lifted_contrast_support {N : ℕ} {H : ℝ → ℝ} {L r w φ ψ : ℝ}
    (hN : 0 < N) (hw : 0 < w) (hL : 2 * w ≤ L) (hwidth : (N : ℝ) * w ≤ L)
    (hz : ∀ s, w ≤ |s| → H s = 0)
    {v : Fin (N + 1) → ℝ} (hv : Monotone v) (hspan : v (Fin.last N) - v 0 < L)
    (q : Fin (N + 1) → ℤ) (σ : Equiv.Perm (Fin (N + 1)))
    (hne : let u := liftedProbes L v q
      (∏ i, kernel H L r φ (u i - u (σ i))) ≠ ∏ i, kernel H L r ψ (u i - u (σ i))) :
    (σ = finRotate (N + 1) ∨ σ = (finRotate (N + 1)).symm) ∧
      ∀ i, circularGap L v i ∈ Set.Ioo 0 w ∧ -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1 := by
  let u := liftedProbes L v q
  let s := fun i => u i - u (σ i)
  let B := fun i => index w L (s i)
  have hk (i) : kernel H L r 0 (s i) ≠ 0 := by
    intro hi
    apply hne
    change (∏ j, kernel H L r φ (s j)) = ∏ j, kernel H L r ψ (s j)
    have hzprod : (∏ j, kernel H L r 0 (s j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [prod_phase_factor hL hz φ s, prod_phase_factor hL hz ψ s, hzprod]
    simp
  have hBne : (∑ i, B i) ≠ 0 := by
    intro hi
    apply hne
    change (∏ j, kernel H L r φ (s j)) = ∏ j, kernel H L r ψ (s j)
    rw [prod_phase_factor hL hz φ s, prod_phase_factor hL hz ψ s]
    simp [← show B = fun i => index w L (s i) from rfl, hi]
  have hB (i) : -1 ≤ B i ∧ B i ≤ 1 := by
    change -1 ≤ index w L (s i) ∧ index w L (s i) ≤ 1
    unfold index
    split
    · decide
    · split <;> decide
  have hres (i) : |u i - u (σ i) - L * (B i : ℝ)| < w := gap_bound hz (hk i)
  have hb := abs_lt.mp (windings_for_nonzero_product hw hL hwidth hz u σ hk)
  change -2 < (∑ i, B i) ∧ (∑ i, B i) < 2 at hb
  have hpass (p : Equiv.Perm (Fin (N + 1))) (c : Fin (N + 1) → ℤ)
      (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (hsum : ∑ i, c i = 1)
      (hlocal : ∀ i, |u i - u (p i) - L * (c i : ℝ)| < w) :
      p = finRotate (N + 1) ∧ ∀ i, circularGap L v i ∈ Set.Ioo 0 w ∧
        -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1 := by
    obtain ⟨hrot, hcases⟩ := positive_winding_of_lifts hN hw hL hwidth hv hspan q c p hsum hlocal
    refine ⟨hrot, fun i => ⟨(hcases i).1, ?_⟩⟩
    have hre := (hcases i).2
    rw [hrot] at hre
    unfold adjustedBand at hre
    have hq : outgoingBand q i = c i := by
      unfold outgoingBand
      omega
    rw [hq]
    exact hc i
  have hcases : (∑ i, B i) = 1 ∨ (∑ i, B i) = -1 := by omega
  rcases hcases with hp | hm
  · obtain ⟨hrot, hs⟩ := hpass σ B hB hp hres
    exact ⟨Or.inl hrot, hs⟩
  · let c := fun i => -B (σ.symm i)
    have hcb (i) : -1 ≤ c i ∧ c i ≤ 1 := by
      have := hB (σ.symm i)
      dsimp [c]
      omega
    have hcs : ∑ i, c i = 1 := by
      dsimp [c]
      rw [Finset.sum_neg_distrib, Equiv.sum_comp σ.symm B, hm]
      norm_num
    have hlocal (i) : |u i - u (σ.symm i) - L * (c i : ℝ)| < w := by
      have h := hres (σ.symm i)
      rw [Equiv.apply_symm_apply] at h
      have heq : u i - u (σ.symm i) - L * (c i : ℝ) =
          -(u (σ.symm i) - u i - L * (B (σ.symm i) : ℝ)) := by
        simp [c]
        ring
      rwa [heq, abs_neg]
    obtain ⟨hrot, hs⟩ := hpass σ.symm c hcb hcs hlocal
    exact ⟨Or.inr (by simpa using congrArg Equiv.symm hrot), hs⟩

private theorem det_sub_lifts {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ}
    (hN : 2 ≤ N) (hw : 0 < w) (hwidth : (N : ℝ) * w ≤ L)
    (hz : ∀ s, w ≤ |s| → H s = 0) (heven : Function.Even H)
    (v : Fin (N + 1) → ℝ) (hv : Monotone v) (hspan : v (Fin.last N) - v 0 < L)
    (q : Fin (N + 1) → ℤ) :
    let u := liftedProbes L v q
    (Matrix.of fun i j => kernel H L r φ (u j - u i)).det -
      (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det =
      if ∀ i, circularGap L v i ∈ Set.Ioo 0 w ∧ -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1
      then 2 * (-1 : ℂ)^N * (r : ℂ)^translatedCount q * ((Real.cos φ : ℂ) - (Real.cos ψ : ℂ)) *
        ∏ i, (H (circularGap L v i) : ℂ)
      else 0 := by
  dsimp only
  classical
  let u := liftedProbes L v q
  let σ := finRotate (N + 1)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 2 * w ≤ L := by nlinarith
  let term := fun (θ : ℝ) (p : Equiv.Perm (Fin (N + 1))) =>
    Equiv.Perm.sign p • ∏ i, kernel H L r θ (u i - u (p i))
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  change (∑ p : Equiv.Perm (Fin (N + 1)), (term φ p - term ψ p)) = _
  have support (p : Equiv.Perm (Fin (N + 1))) (hne : term φ p - term ψ p ≠ 0) :
      (p = σ ∨ p = σ.symm) ∧ ∀ i,
        circularGap L v i ∈ Set.Ioo 0 w ∧ -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1 := by
    apply lifted_contrast_support (φ := φ) (ψ := ψ) (r := r) (by omega) hw hL hwidth hz hv hspan q p
    dsimp only
    intro heq
    apply hne
    dsimp [term]
    rw [heq, sub_self]
  split
  · rename_i hgood
    let cycles : Finset (Equiv.Perm (Fin (N + 1))) := {σ, σ.symm}
    have outside : ∀ p ∈ Finset.univ, p ∉ cycles → term φ p - term ψ p = 0 := by
      intro p _ hp
      by_contra! hne
      exact hp (by simpa [cycles] using (support p hne).1)
    rw [← Finset.sum_subset (Finset.subset_univ cycles) outside]
    change (∑ p ∈ ({σ, σ.symm} : Finset _), (term φ p - term ψ p)) = _
    rw [Finset.sum_pair (rotation_ne_inverse hN)]
    have hgap (i) := (hgood i).1
    have hband (i) := (hgood i).2
    have hrot (θ : ℝ) : term θ σ =
        (-1 : ℂ)^N * ((r : ℂ)^translatedCount q * Complex.exp ((θ : ℂ) * Complex.I) *
          ∏ i, (H (circularGap L v i) : ℂ)) := by
      dsimp [term, σ, u]
      rw [lifted_forward_product hL hz heven v q hband hgap, sign_finRotate]
      simp [Units.smul_def, zsmul_eq_mul]
    have hinv (θ : ℝ) : term θ σ.symm =
        (-1 : ℂ)^N * ((r : ℂ)^translatedCount q * Complex.exp (-(θ : ℂ) * Complex.I) *
          ∏ i, (H (circularGap L v i) : ℂ)) := by
      dsimp [term, σ, u]
      rw [lifted_negative_product hL hz heven v q hband hgap]
      change Equiv.Perm.sign ((finRotate (N + 1))⁻¹) • _ = _
      rw [Equiv.Perm.sign_inv, sign_finRotate]
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hrot, hrot, hinv, hinv]
    calc
      _ = (-1 : ℂ)^N * (r : ℂ)^translatedCount q * (∏ i, (H (circularGap L v i) : ℂ)) *
          ((Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I)) -
           (Complex.exp ((ψ : ℂ) * Complex.I) + Complex.exp (-(ψ : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [exp_phase_add, exp_phase_add]; ring
  · rename_i hbad
    exact Finset.sum_eq_zero fun p _ => by
      by_contra! hne
      exact hbad (support p hne).2

private theorem translatedCount_bounds {N : ℕ} (q : Fin (N + 1) → ℤ)
    (hband : ∀ i, -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1) :
    Odd (translatedCount q) ∧ translatedCount q ≤ N + 1 := by
  constructor
  · let negative : Fin (N + 1) → ℕ := fun i => if outgoingBand q i = -1 then 1 else 0
    have hterm (i : Fin (N + 1)) :
        Nat.cast (R := ℤ) (if outgoingBand q i = 0 then 0 else 1) =
          outgoingBand q i + 2 * (negative i : ℤ) := by
      have h := hband i
      have hcases : outgoingBand q i = -1 ∨ outgoingBand q i = 0 ∨ outgoingBand q i = 1 := by omega
      rcases hcases with hneg | hzero | hpos
      · norm_num [negative, hneg]
      · norm_num [negative, hzero]
      · norm_num [negative, hpos]
    have hcast : (translatedCount q : ℤ) = 1 + 2 * ∑ i, (negative i : ℤ) := by
      unfold translatedCount
      rw [Nat.cast_sum]
      calc
        _ = ∑ i, (outgoingBand q i + 2 * (negative i : ℤ)) :=
          Finset.sum_congr rfl fun i _ => hterm i
        _ = _ := by rw [Finset.sum_add_distrib, outgoingBand_sum, ← Finset.mul_sum]
    rw [Nat.odd_iff]
    have hc : (translatedCount q : ℤ) % 2 = 1 := by omega
    exact_mod_cast hc
  · unfold translatedCount
    calc
      _ ≤ ∑ _i : Fin (N + 1), 1 := Finset.sum_le_sum fun i _ => by split <;> omega
      _ = N + 1 := by simp

private theorem phase_norm_of_product {N : ℕ} {r φ ψ : ℝ} (hr : 0 ≤ r)
    (g : Fin (N + 1) → ℝ) (hg : ∀ i, 0 ≤ g i) (b : ℕ) :
    ‖2 * (-1 : ℂ)^N * (r : ℂ)^b * ((Real.cos φ : ℂ) - (Real.cos ψ : ℂ)) *
      ∏ i, (g i : ℂ)‖ =
      (2 * r^b * |Real.cos φ - Real.cos ψ|) * ∏ i, g i := by
  rw [← Complex.ofReal_prod, ← Complex.ofReal_sub]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => hg i)]

private theorem amplitude_le {m b : ℕ} {r : ℝ} (hr : 0 < r)
    (hodd : Odd b) (hb : b ≤ m) :
    r ^ b ≤ max r (r ^ (2 * ((m - 1) / 2) + 1)) := by
  have hmod := Nat.odd_iff.mp hodd
  have hpositive : 1 ≤ b := by omega
  have hmax : b ≤ 2 * ((m - 1) / 2) + 1 := by omega
  by_cases hr' : r ≤ 1
  · exact (pow_le_pow_of_le_one hr.le hr' hpositive).trans (by simp)
  · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hr')) hmax).trans (le_max_right r _)

private theorem det_sub_global_norm_le {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ}
    (hN : 2 ≤ N) (hwidth : (N : ℝ) * w ≤ L) (hupper : L < (N + 1 : ℝ) * w) (hr : 0 < r)
    (hz : ∀ s, w ≤ |s| → H s = 0) (heven : Function.Even H)
    (hp : ∀ s ∈ Set.Ioo 0 w, 0 < H s)
    (hc : ConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H))
    (u : Fin (N + 1) → ℝ) :
    let d := L / (N + 1 : ℝ)
    ‖(Matrix.of fun i j => kernel H L r φ (u j - u i)).det -
      (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det‖ ≤
      (2 * (max r (r ^ (2 * (N / 2) + 1))) * |Real.cos φ - Real.cos ψ|) * H d ^ (N + 1) := by
  dsimp only
  have hw : 0 < w := by linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < L := by nlinarith
  let v₀ := fun i => toIcoMod hL 0 (u i)
  let σ := Tuple.sort v₀
  let v := v₀ ∘ σ
  let q := fun i => toIcoDiv hL 0 (u (σ i))
  have hv : Monotone v := Tuple.monotone_sort v₀
  have hspan : v (Fin.last N) - v 0 < L := by
    have hi := (toIcoMod_mem_Ico' hL (u (σ (Fin.last N)))).2
    have hj := (toIcoMod_mem_Ico' hL (u (σ 0))).1
    change v (Fin.last N) < L at hi
    change 0 ≤ v 0 at hj
    linarith
  have hu (i) : liftedProbes L v q i = u (σ i) := by
    simpa [liftedProbes, v, v₀, q, zsmul_eq_mul, mul_comm] using
      toIcoMod_add_toIcoDiv_zsmul hL 0 (u (σ i))
  have hdet (θ : ℝ) : (Matrix.of fun i j => kernel H L r θ (u j - u i)).det =
      (Matrix.of fun i j => kernel H L r θ
        (liftedProbes L v q j - liftedProbes L v q i)).det := by
    simp_rw [hu]
    symm
    exact Matrix.det_submatrix_equiv_self σ
      (Matrix.of fun i j => kernel H L r θ (u j - u i))
  rw [hdet φ, hdet ψ, det_sub_lifts hN hw hwidth hz heven v hv hspan q]
  let d := L / (N + 1 : ℝ)
  have hm : (0 : ℝ) < N + 1 := by positivity
  have hd : d ∈ Set.Ioo 0 w := ⟨div_pos hL hm, (div_lt_iff₀ hm).mpr (by simpa [mul_comm] using hupper)⟩
  have hdpos : 0 < H d := hp d hd
  split
  · rename_i hgood
    let g := circularGap L v
    have hg (i) : g i ∈ Set.Ioo 0 w := (hgood i).1
    rw [phase_norm_of_product hr.le (fun i => H (g i)) (fun i => (hp _ (hg i)).le)]
    have hprod := (gap_product_comparison hL hupper hz hp hc g
      (fun i => (hg i).1) (circularGap_sum L v)).1
    obtain ⟨hodd, hcount⟩ := translatedCount_bounds q (fun i => (hgood i).2)
    have hpow := amplitude_le hr hodd hcount
    rw [Nat.add_sub_cancel] at hpow
    have hscale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2))
      (abs_nonneg (Real.cos φ - Real.cos ψ))
    exact mul_le_mul hscale hprod (Finset.prod_nonneg fun i _ => (hp _ (hg i)).le) (by positivity)
  · rw [norm_zero]
    positivity

private def equalProbes {N : ℕ} (L : ℝ) (i : Fin (N + 1)) : ℝ :=
  (i.val : ℝ) * (L / (N + 1 : ℝ))

private def alternatingLift {N : ℕ} (i : Fin (N + 1)) : ℤ :=
  -((i.val % 2 : ℕ) : ℤ)

private theorem equalProbes_mono {N : ℕ} {L : ℝ} (hL : 0 < L) :
    Monotone (equalProbes (N := N) L) := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem equalProbes_span {N : ℕ} {L : ℝ} (hL : 0 < L) :
    equalProbes L (Fin.last N) - equalProbes (N := N) L 0 < L := by
  let d := L / (N + 1 : ℝ)
  have hd : 0 < d := by positivity
  have hLd : ((N : ℝ) + 1) * d = L := by dsimp [d]; field_simp
  simp [equalProbes, ← show d = L / (N + 1 : ℝ) from rfl]
  nlinarith

private theorem equalProbes_gap {N : ℕ} (L : ℝ) (i : Fin (N + 1)) :
    circularGap L (equalProbes L) i = L / (N + 1 : ℝ) := by
  let d := L / (N + 1 : ℝ)
  have hLd : ((N : ℝ) + 1) * d = L := by dsimp [d]; field_simp
  by_cases hi : i = Fin.last N
  · subst i
    simp [circularGap, equalProbes, ← show d = L / (N + 1 : ℝ) from rfl]
    linarith
  · simp only [circularGap, hi, ite_false, add_zero, equalProbes, coe_finRotate_of_ne_last hi,
      Nat.cast_add, Nat.cast_one]
    ring

private theorem zeroLift_bands {N : ℕ} (i : Fin (N + 1)) :
    -1 ≤ outgoingBand (fun _ : Fin (N + 1) => 0) i ∧
      outgoingBand (fun _ : Fin (N + 1) => 0) i ≤ 1 := by
  simp only [outgoingBand, sub_self, zero_add]
  split <;> omega

private theorem zeroLift_count (N : ℕ) : translatedCount (fun _ : Fin (N + 1) => 0) = 1 := by
  simp [translatedCount, outgoingBand]

private theorem alternatingLift_bands {N : ℕ} (i : Fin (N + 1)) :
    -1 ≤ outgoingBand alternatingLift i ∧ outgoingBand alternatingLift i ≤ 1 := by
  by_cases hi : i = Fin.last N
  · subst i
    simp only [outgoingBand, finRotate_last, alternatingLift, Fin.val_last, Fin.val_zero,
      Nat.zero_mod, Int.cast_ofNat_Int, neg_zero, sub_zero, ite_true]
    omega
  · simp only [outgoingBand, alternatingLift, coe_finRotate_of_ne_last hi, hi, ite_false, add_zero]
    omega

private theorem alternatingLift_count (N : ℕ) :
    translatedCount (alternatingLift (N := N)) = 2 * (N / 2) + 1 := by
  let f := fun i : Fin (N + 1) => if outgoingBand alternatingLift i = 0 then (0 : ℕ) else 1
  let rest := (Finset.univ : Finset (Fin (N + 1))).erase (Fin.last N)
  have hsplit : (∑ i ∈ rest, f i) + f (Fin.last N) = ∑ i, f i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hrest : (∑ i ∈ rest, f i) = N := by
    have hterm (i : Fin (N + 1)) (hi : i ∈ rest) : f i = 1 := by
      have hn := Finset.ne_of_mem_erase hi
      have hb : outgoingBand alternatingLift i ≠ 0 := by
        simp only [outgoingBand, alternatingLift, coe_finRotate_of_ne_last hn, hn, ite_false, add_zero]
        omega
      simp [f, hb]
    calc
      _ = ∑ _i ∈ rest, (1 : ℕ) := Finset.sum_congr rfl hterm
      _ = N := by simp [rest, Finset.card_erase_of_mem]
  have hlast : f (Fin.last N) = 1 - N % 2 := by
    simp only [f, outgoingBand, finRotate_last, alternatingLift, Fin.val_last, Fin.val_zero,
      Nat.zero_mod, Int.cast_ofNat_Int, neg_zero, sub_zero, ite_true]
    split <;> omega
  change (∑ i, f i) = _
  omega

private theorem equal_lifts_contrast_norm {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ}
    (hN : 2 ≤ N) (hwidth : (N : ℝ) * w ≤ L) (hupper : L < (N + 1 : ℝ) * w)
    (hr : 0 < r) (hz : ∀ s, w ≤ |s| → H s = 0) (heven : Function.Even H)
    (hp : ∀ s ∈ Set.Ioo 0 w, 0 < H s)
    (q : Fin (N + 1) → ℤ) (hband : ∀ i, -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1) :
    let d := L / (N + 1 : ℝ)
    let u := liftedProbes L (equalProbes L) q
    ‖(Matrix.of fun i j => kernel H L r φ (u j - u i)).det -
      (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det‖ =
      (2 * r ^ translatedCount q * |Real.cos φ - Real.cos ψ|) * H d ^ (N + 1) := by
  dsimp only
  have hw : 0 < w := by linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < L := by nlinarith
  let d := L / (N + 1 : ℝ)
  have hm : (0 : ℝ) < N + 1 := by positivity
  have hd : d ∈ Set.Ioo 0 w :=
    ⟨div_pos hL hm, (div_lt_iff₀ hm).mpr (by simpa [mul_comm] using hupper)⟩
  have hg (i : Fin (N + 1)) : circularGap L (equalProbes L) i ∈ Set.Ioo 0 w := by
    rw [equalProbes_gap]
    exact hd
  have hgood (i : Fin (N + 1)) :
      circularGap L (equalProbes L) i ∈ Set.Ioo 0 w ∧ -1 ≤ outgoingBand q i ∧ outgoingBand q i ≤ 1 :=
    ⟨hg i, hband i⟩
  rw [det_sub_lifts hN hw hwidth hz heven _ (equalProbes_mono hL) (equalProbes_span hL) q,
    ite_eq_left hgood]
  simp_rw [equalProbes_gap]
  rw [phase_norm_of_product hr.le (fun _ : Fin (N + 1) => H d) (fun _ => (hp d hd).le)]
  simp [d]

/-- The critical-order contrast is bounded over all real probes, and both amplitude regimes
have explicit maximizing configurations. -/
theorem det_sub_global_sharp {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ}
    (hN : 2 ≤ N) (hwidth : (N : ℝ) * w ≤ L) (hupper : L < (N + 1 : ℝ) * w) (hr : 0 < r)
    (hz : ∀ s, w ≤ |s| → H s = 0) (heven : Function.Even H)
    (hp : ∀ s ∈ Set.Ioo 0 w, 0 < H s)
    (hc : ConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H)) :
    let d := L / (N + 1 : ℝ)
    let contrast := fun u : Fin (N + 1) → ℝ =>
      ‖(Matrix.of fun i j => kernel H L r φ (u j - u i)).det -
        (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det‖
    let bound := (2 * max r (r ^ (2 * (N / 2) + 1)) * |Real.cos φ - Real.cos ψ|) *
      H d ^ (N + 1)
    (∀ u, contrast u ≤ bound) ∧
      (r ≤ 1 → contrast (fun i => (i.val : ℝ) * d) = bound) ∧
      (1 ≤ r → contrast (fun i => (i.val : ℝ) * d - L * ((i.val % 2 : ℕ) : ℝ)) = bound) := by
  dsimp only
  refine ⟨fun u => det_sub_global_norm_le hN hwidth hupper hr hz heven hp hc u, ?_, ?_⟩
  · intro hr'
    have hb : r ^ (2 * (N / 2) + 1) ≤ r :=
      (pow_le_pow_of_le_one hr.le hr' (by omega : 1 ≤ 2 * (N / 2) + 1)).trans_eq (pow_one r)
    rw [max_eq_left hb]
    have h := equal_lifts_contrast_norm (φ := φ) (ψ := ψ) hN hwidth hupper hr hz heven hp
      (fun _ => 0) zeroLift_bands
    simpa [liftedProbes, equalProbes, zeroLift_count] using h
  · intro hr'
    have hb : r ≤ r ^ (2 * (N / 2) + 1) :=
      (pow_one r).symm.trans_le (pow_le_pow_right₀ hr' (by omega : 1 ≤ 2 * (N / 2) + 1))
    rw [max_eq_right hb]
    have h := equal_lifts_contrast_norm (φ := φ) (ψ := ψ) hN hwidth hupper hr hz heven hp
      alternatingLift alternatingLift_bands
    simpa only [liftedProbes, equalProbes, alternatingLift, alternatingLift_count,
      Int.cast_neg, Int.cast_natCast, mul_neg, sub_eq_add_neg] using h

end

end

end D5.S3.Analytic.MomentMinors.ThreeBandProbeLifts
