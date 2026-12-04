/- GID: D5/S3/Analytic/MomentMinors/ThreeBandPhase
   generality: G
   mirror-B: D5/B/S3/Analytic/MomentMinors/ThreeBandPhase
   mirror-E: none(waiver:three-band-determinant-phase)
   anchors: []
   utility: none
   digest: Lag support determines the first determinant order that reads a three-band phase. -/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! # Phase contrast in three-band spectral determinants -/

open scoped BigOperators

namespace D5.S3.Analytic.MomentMinors.ThreeBandPhase

@[expose] public section

noncomputable section

/-- A central profile and two translates carrying opposite phases. -/
def kernel (H : ℝ → ℝ) (L r φ s : ℝ) : ℂ :=
  (H s : ℂ) + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (H (s - L) : ℂ) +
    (r : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) * (H (s + L) : ℂ)

private def index (w L s : ℝ) : ℤ :=
  if |s| < w then 0 else if |s - L| < w then 1 else -1

private theorem phase_factor {H : ℝ → ℝ} {w L r : ℝ}
    (hL : 2 * w ≤ L) (hz : ∀ s, w ≤ |s| → H s = 0) (φ s : ℝ) :
    kernel H L r φ s =
      kernel H L r 0 s * Complex.exp ((index w L s : ℂ) * (φ : ℂ) * Complex.I) := by
  by_cases h₀ : |s| < w
  · obtain ⟨hl, hu⟩ := abs_lt.mp h₀
    have h₁ : w ≤ |s - L| := (by linarith : w ≤ -(s - L)).trans (neg_le_abs _)
    have h₂ : w ≤ |s + L| := (by linarith : w ≤ s + L).trans (le_abs_self _)
    simp [kernel, index, h₀, hz _ h₁, hz _ h₂]
  · by_cases h₁ : |s - L| < w
    · obtain ⟨hl, hu⟩ := abs_lt.mp h₁
      have h₂ : w ≤ |s + L| := (by linarith : w ≤ s + L).trans (le_abs_self _)
      simp [kernel, index, h₀, h₁, hz _ (le_of_not_gt h₀), hz _ h₂]
      ring
    · simp [kernel, index, h₀, h₁, hz _ (le_of_not_gt h₀), hz _ (le_of_not_gt h₁)]
      ring

private theorem gap_bound {H : ℝ → ℝ} {w L r s : ℝ}
    (hz : ∀ x, w ≤ |x| → H x = 0) (hk : kernel H L r 0 s ≠ 0) :
    |s - L * (index w L s : ℝ)| < w := by
  by_cases h₀ : |s| < w
  · simp [index, h₀]
  by_cases h₁ : |s - L| < w
  · simp [index, h₀, h₁]
  have h₂ : |s + L| < w := by
    by_contra! h₂
    exact hk (by simp [kernel, hz _ (le_of_not_gt h₀), hz _ (le_of_not_gt h₁), hz _ h₂])
  simpa [index, h₀, h₁, sub_neg_eq_add] using h₂

private theorem sum_index_zero {n : ℕ} {w L : ℝ} (hw : 0 < w) (hL : 2 * w ≤ L)
    (hn : (n : ℝ) * w ≤ L) (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hb : ∀ i, |(u i - u (σ i)) - L * (index w L (u i - u (σ i)) : ℝ)| < w) :
    (∑ i, index w L (u i - u (σ i))) = 0 := by
  let B := fun i : Fin n => index w L (u i - u (σ i))
  by_cases he : Finset.Nonempty (Finset.univ : Finset (Fin n))
  · have hsum : (∑ i : Fin n, (u i - u (σ i))) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ u, sub_self]
    have hres : (∑ i : Fin n, ((u i - u (σ i)) - L * (B i : ℝ))) =
        -(L * ((∑ i, B i : ℤ) : ℝ)) := by
      rw [Finset.sum_sub_distrib, hsum, ← Finset.mul_sum, Int.cast_sum, zero_sub]
    have hstrict :
        (∑ i : Fin n, |(u i - u (σ i)) - L * (B i : ℝ)|) <
          ∑ _i : Fin n, w := Finset.sum_lt_sum_of_nonempty he fun i _ => hb i
    have htot := (Finset.abs_sum_le_sum_abs _ _).trans_lt hstrict
    rw [hres, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < L),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    have hlt : |((∑ i, B i : ℤ) : ℝ)| < 1 := by nlinarith
    have hz : |∑ i, B i| < 1 := by exact_mod_cast hlt
    have := abs_lt.mp hz
    change (∑ i, B i) = 0
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact Finset.sum_empty

private theorem prod_phase_factor {H : ℝ → ℝ} {w L r : ℝ} {n : ℕ}
    (hL : 2 * w ≤ L) (hz : ∀ x, w ≤ |x| → H x = 0) (θ : ℝ) (s : Fin n → ℝ) :
    (∏ i, kernel H L r θ (s i)) =
      (∏ i, kernel H L r 0 (s i)) *
        Complex.exp (((∑ i, index w L (s i) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
  simp_rw [phase_factor hL hz θ]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Int.cast_sum]

/-- Nonzero determinant products cannot detect the phase below the lag-band separation. -/
theorem det_eq_of_order_mul_width_le {H : ℝ → ℝ} {w L r φ ψ : ℝ} {n : ℕ}
    (hn : (n : ℝ) * w ≤ L)
    (hz : ∀ x, w ≤ |x| → H x = 0) (u : Fin n → ℝ) :
    (Matrix.of fun i j => kernel H L r φ (u j - u i)).det =
      (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det := by
  by_cases hw : 0 < w
  swap
  · have hzero : ∀ x, H x = 0 := fun x => hz x ((le_of_not_gt hw).trans (abs_nonneg x))
    simp [kernel, hzero]
  by_cases hsmall : n ≤ 1
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp
    · have h0 : w ≤ L := by simpa using hn
      have hp : w ≤ |L| := h0.trans (le_abs_self _)
      have hm : w ≤ |-L| := by simpa only [abs_neg] using hp
      simp [kernel, Matrix.det_unique, hz _ hp, hz _ hm]
  have hL : 2 * w ≤ L := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (Equiv.Perm.sign σ • ·) ?_
  change (∏ i, kernel H L r φ (u i - u (σ i))) =
    ∏ i, kernel H L r ψ (u i - u (σ i))
  let s := fun i : Fin n => u i - u (σ i)
  rw [prod_phase_factor hL hz φ s, prod_phase_factor hL hz ψ s]
  by_cases hne : ∀ i, kernel H L r 0 (s i) ≠ 0
  · have hsum : (∑ i, index w L (s i)) = 0 :=
      sum_index_zero hw hL hn u σ fun i => gap_bound hz (hne i)
    simp [hsum]
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hzero : (∏ j, kernel H L r 0 (s j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hzero]

private def sampleIndex (N : ℕ) (z : ℤ) : ℤ :=
  if z = N then 1 else if z = -(N : ℤ) then -1 else 0

private theorem sampled_kernel {H : ℝ → ℝ} {w r d : ℝ} {N : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    (hw : w ≤ 2 * d) (hz : ∀ x, w ≤ |x| → H x = 0)
    (φ : ℝ) (z : ℤ) (hlo : -(N : ℤ) ≤ z) (hhi : z ≤ N) :
    kernel H ((N + 1 : ℝ) * d) r φ ((z : ℝ) * d) =
      if z = N then (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (H (-d) : ℂ)
      else if z = -(N : ℤ) then (r : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) * (H d : ℂ)
      else (H ((z : ℝ) * d) : ℂ) := by
  let L := (N + 1 : ℝ) * d
  have hplus (h : z ≠ N) : H ((z : ℝ) * d - L) = 0 := by
    apply hz
    have hb : (z : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast (show z ≤ (N : ℤ) - 1 by omega)
    have ht : 2 * d ≤ -((z : ℝ) * d - L) := by dsimp [L]; nlinarith
    exact (hw.trans ht).trans (neg_le_abs _)
  have hminus (h : z ≠ -(N : ℤ)) : H ((z : ℝ) * d + L) = 0 := by
    apply hz
    have hb : (-(N : ℝ)) + 1 ≤ (z : ℝ) := by
      exact_mod_cast (show -(N : ℤ) + 1 ≤ z by omega)
    have ht : 2 * d ≤ (z : ℝ) * d + L := by dsimp [L]; nlinarith
    exact (hw.trans ht).trans (le_abs_self _)
  have hzero (h : 2 ≤ |z|) : H ((z : ℝ) * d) = 0 := by
    apply hz
    rw [abs_mul, abs_of_pos hd]
    have h' : (2 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h
    exact hw.trans (mul_le_mul_of_nonneg_right h' hd.le)
  change kernel H L r φ ((z : ℝ) * d) = _
  by_cases hp : z = N
  · have hm : z ≠ -(N : ℤ) := by omega
    have hcent := hzero (by rw [hp, abs_of_nonneg (by positivity)]; omega)
    have hlag : (z : ℝ) * d - L = -d := by rw [hp]; push_cast; dsimp [L]; ring
    rw [kernel, hcent, hminus hm, hlag]
    simp [hp]
  · by_cases hm : z = -(N : ℤ)
    · have hcent := hzero (by rw [hm, abs_neg, abs_of_nonneg (by positivity)]; omega)
      have hlag : (z : ℝ) * d + L = d := by rw [hm]; push_cast; dsimp [L]; ring
      rw [kernel, hcent, hplus hp, hlag]
      simp [hm, show N ≠ 0 by omega]
    · simp [kernel, hp, hm, hplus hp, hminus hm]

private theorem sample_factor {H : ℝ → ℝ} {w r d : ℝ} {N : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    (hw : w ≤ 2 * d) (hz : ∀ x, w ≤ |x| → H x = 0)
    (φ : ℝ) (z : ℤ) (hlo : -(N : ℤ) ≤ z) (hhi : z ≤ N) :
    kernel H ((N + 1 : ℝ) * d) r φ ((z : ℝ) * d) =
      kernel H ((N + 1 : ℝ) * d) r 0 ((z : ℝ) * d) *
        Complex.exp ((sampleIndex N z : ℂ) * (φ : ℂ) * Complex.I) := by
  rw [sampled_kernel hN hd hw hz φ z hlo hhi, sampled_kernel hN hd hw hz 0 z hlo hhi]
  by_cases hp : z = N
  · simp [sampleIndex, hp]
    ring
  · by_cases hm : z = -(N : ℤ)
    · simp [sampleIndex, hm, show N ≠ 0 by omega]
      ring
    · simp [sampleIndex, hp, hm]

private theorem sample_step {H : ℝ → ℝ} {w r d : ℝ} {N : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    (hw : w ≤ 2 * d) (hz : ∀ x, w ≤ |x| → H x = 0)
    (z : ℤ) (hlo : -(N : ℤ) ≤ z) (hhi : z ≤ N)
    (h : kernel H ((N + 1 : ℝ) * d) r 0 ((z : ℝ) * d) ≠ 0) :
    (sampleIndex N z = 0 ∧ -1 ≤ z ∧ z ≤ 1) ∨
      (sampleIndex N z = 1 ∧ z = N) ∨
      (sampleIndex N z = -1 ∧ z = -(N : ℤ)) := by
  by_cases hp : z = N
  · simp [sampleIndex, hp]
  by_cases hm : z = -(N : ℤ)
  · simp [sampleIndex, hm, show N ≠ 0 by omega]
  have hlt : |(z : ℝ) * d| < w := by
    by_contra! hw'
    apply h
    rw [sampled_kernel hN hd hw hz 0 z hlo hhi]
    simp [hp, hm, hz _ hw']
  have hlt' : |(z : ℝ)| < 2 := by
    rw [abs_mul, abs_of_pos hd] at hlt
    nlinarith
  have hi : |z| < 2 := by exact_mod_cast hlt'
  have := abs_lt.mp hi
  exact Or.inl ⟨by simp [sampleIndex, hp, hm], by omega, by omega⟩

private def displacement {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (i : Fin (N + 1)) : ℤ :=
  (i.val : ℤ) - (σ i).val

private theorem displacement_sum {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    ∑ i, displacement σ i = 0 := by
  unfold displacement
  rw [Finset.sum_sub_distrib, show (∑ i, ((σ i).val : ℤ)) = ∑ i : Fin (N + 1), (i.val : ℤ) from
    Equiv.sum_comp σ (fun j => (j.val : ℤ)), sub_self]

private theorem rotation_of_single_wrap {N : ℕ}
    (σ : Equiv.Perm (Fin (N + 1))) (hwrap : displacement σ (Fin.last N) = N)
    (hother : ∀ i, i ≠ Fin.last N → -1 ≤ displacement σ i) :
    σ = finRotate (N + 1) := by
  have htotal := displacement_sum σ
  let rest := (Finset.univ : Finset (Fin (N + 1))).erase (Fin.last N)
  have hsplit : (∑ i ∈ rest, displacement σ i) + displacement σ (Fin.last N) =
      ∑ i, displacement σ i := Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hc : rest.card = N := by simp [rest, Finset.card_erase_of_mem]
  have hnonneg : ∀ i ∈ rest, 0 ≤ displacement σ i + 1 := by
    intro i hi
    have := hother i (Finset.ne_of_mem_erase hi)
    omega
  have hz : ∑ i ∈ rest, (displacement σ i + 1) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hc]
    omega
  have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz
  ext i
  have hrot := coe_finRotate i
  by_cases hi : i = Fin.last N
  · subst hi
    simp [displacement, Fin.val_last] at hwrap
    rw [hrot]
    simp
    omega
  · have h := hpoint i (by simp [rest, hi])
    simp only [hrot, hi, ite_false]
    unfold displacement at h
    omega

private theorem displacement_bounds {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (i : Fin (N + 1)) :
    -(N : ℤ) ≤ displacement σ i ∧ displacement σ i ≤ N := by
  unfold displacement
  have hi := i.isLt
  have hj := (σ i).isLt
  omega

private theorem wrap_of_displacement {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {i : Fin (N + 1)}
    (h : displacement σ i = N) : i = Fin.last N ∧ σ i = 0 := by
  have hi := i.isLt
  have hj := (σ i).isLt
  unfold displacement at h
  constructor <;> apply Fin.ext <;> simp only [Fin.val_last, Fin.val_zero] <;> omega

private theorem neg_wrap_of_displacement {N : ℕ}
    {σ : Equiv.Perm (Fin (N + 1))} {i : Fin (N + 1)}
    (h : displacement σ i = -(N : ℤ)) : i = 0 ∧ σ i = Fin.last N := by
  have hi := i.isLt
  have hj := (σ i).isLt
  unfold displacement at h
  constructor <;> apply Fin.ext <;> simp only [Fin.val_last, Fin.val_zero] <;> omega

private theorem critical_cancel {H : ℝ → ℝ} {w r d : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hd : 0 < d) (hdw : w ≤ 2 * d) (hz : ∀ x, w ≤ |x| → H x = 0)
    (σ : Equiv.Perm (Fin (N + 1))) (hσ : σ ≠ finRotate (N + 1))
    (hσ' : σ ≠ (finRotate (N + 1)).symm) (φ ψ : ℝ) :
    (∏ i, kernel H ((N + 1 : ℝ) * d) r φ ((displacement σ i : ℝ) * d)) =
      ∏ i, kernel H ((N + 1 : ℝ) * d) r ψ ((displacement σ i : ℝ) * d) := by
  let s := fun i : Fin (N + 1) => (displacement σ i : ℝ) * d
  have hprod (θ : ℝ) :
      (∏ i, kernel H ((N + 1 : ℝ) * d) r θ (s i)) =
        (∏ i, kernel H ((N + 1 : ℝ) * d) r 0 (s i)) *
          Complex.exp (((∑ i, sampleIndex N (displacement σ i) : ℤ) : ℂ) *
            (θ : ℂ) * Complex.I) := by
    have hterm i := sample_factor hN hd hdw hz (r := r) θ _ (displacement_bounds σ i).1
      (displacement_bounds σ i).2
    change (∏ i, kernel H ((N + 1 : ℝ) * d) r θ ((displacement σ i : ℝ) * d)) = _
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Int.cast_sum]
  rw [hprod φ, hprod ψ]
  by_cases ha : ∀ i, kernel H ((N + 1 : ℝ) * d) r 0 (s i) ≠ 0
  · have hstep (i : Fin (N + 1)) := sample_step hN hd hdw hz _
      (displacement_bounds σ i).1 (displacement_bounds σ i).2 (ha i)
    let p := fun i : Fin (N + 1) =>
      if i = Fin.last N ∧ σ (Fin.last N) = 0 then (1 : ℤ) else 0
    let q := fun i : Fin (N + 1) =>
      if i = 0 ∧ σ 0 = Fin.last N then (1 : ℤ) else 0
    have hind (i : Fin (N + 1)) : sampleIndex N (displacement σ i) = p i - q i := by
      rcases hstep i with ⟨hi, hlo, hhi⟩ | ⟨hi, hw⟩ | ⟨hi, hw⟩
      · have hp : ¬(i = Fin.last N ∧ σ (Fin.last N) = 0) := by
          rintro ⟨rfl, h⟩
          simp [displacement, h] at hhi
          omega
        have hq : ¬(i = 0 ∧ σ 0 = Fin.last N) := by
          rintro ⟨rfl, h⟩
          simp [displacement, h] at hlo
          omega
        simpa [p, q, hp, hq] using hi
      · obtain ⟨rfl, he⟩ := wrap_of_displacement hw
        have hn0 : Fin.last N ≠ (0 : Fin (N + 1)) := by
          intro h
          have h' := congrArg Fin.val h
          simp at h'
          omega
        simpa [p, q, he, hn0] using hi
      · obtain ⟨rfl, he⟩ := neg_wrap_of_displacement hw
        have hn0 : (0 : Fin (N + 1)) ≠ Fin.last N := by
          intro h
          have h' := congrArg Fin.val h
          simp at h'
          omega
        simpa [p, q, he, hn0] using hi
    have hpq : (σ (Fin.last N) = 0 ↔ σ 0 = Fin.last N) := by
      constructor
      · intro hp
        by_contra hq
        apply hσ
        apply rotation_of_single_wrap
        · simp [displacement, hp]
        · intro i hi
          rcases hstep i with ⟨_, hlo, _⟩ | ⟨_, hw⟩ | ⟨_, hw⟩
          · exact hlo
          · exact (hi (wrap_of_displacement hw).1).elim
          · obtain ⟨rfl, he⟩ := neg_wrap_of_displacement hw
            exact (hq he).elim
      · intro hq
        by_contra hp
        apply hσ'
        have hx : σ.symm = finRotate (N + 1) := by
          have hs : σ.symm (Fin.last N) = 0 := by simp [← hq]
          apply rotation_of_single_wrap
          · simp [displacement, hs]
          · intro i hi
            have hneg : displacement σ.symm i = -displacement σ (σ.symm i) := by
              simp [displacement]
            rw [hneg]
            rcases hstep (σ.symm i) with ⟨_, _, hhi⟩ | ⟨_, hw⟩ | ⟨_, hw⟩
            · omega
            · obtain ⟨hi', he⟩ := wrap_of_displacement hw
              rw [hi'] at he
              exact (hp he).elim
            · omega
        have yh := congrArg Equiv.symm hx
        simpa using yh
    have hz' : ∑ i, sampleIndex N (displacement σ i) = 0 := by
      simp_rw [hind, Finset.sum_sub_distrib]
      by_cases hp : σ (Fin.last N) = 0
      · have hq := hpq.mp hp
        simp [p, q, hp, hq, Finset.sum_ite_eq']
      · have hq := mt hpq.mpr hp
        simp [p, q, hp, hq]
    simp [hz']
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    have hzero : (∏ j, kernel H ((N + 1 : ℝ) * d) r 0 (s j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hzero]

private theorem rotation_displacement {N : ℕ} (i : Fin (N + 1)) :
    displacement (finRotate (N + 1)) i = if i = Fin.last N then (N : ℤ) else -1 := by
  by_cases hi : i = Fin.last N
  · subst hi
    simp [displacement]
  · simp only [hi, ite_false, displacement, coe_finRotate_of_ne_last hi]
    omega

private theorem rotation_products {H : ℝ → ℝ} {w r d : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hd : 0 < d) (hw : w ≤ 2 * d) (hz : ∀ x, w ≤ |x| → H x = 0)
    (φ : ℝ) :
    (∏ i, kernel H ((N + 1 : ℝ) * d) r φ ((displacement (finRotate (N + 1)) i : ℝ) * d)) =
      (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (H (-d) : ℂ) ^ (N + 1) ∧
    (∏ i, kernel H ((N + 1 : ℝ) * d) r φ ((displacement (finRotate (N + 1)).symm i : ℝ) * d)) =
      (r : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) * (H d : ℂ) ^ (N + 1) := by
  let L := (N + 1 : ℝ) * d
  let σ := finRotate (N + 1)
  have hlast : displacement σ (Fin.last N) = N := by simp [σ, rotation_displacement]
  have hother (i : Fin (N + 1)) (hi : i ≠ Fin.last N) : displacement σ i = -1 := by
    simp [σ, rotation_displacement, hi]
  let positiveCycle := fun i : Fin (N + 1) => kernel H L r φ ((displacement σ i : ℝ) * d)
  let negativeCycle := fun i : Fin (N + 1) =>
    kernel H L r φ ((displacement σ.symm (σ i) : ℝ) * d)
  have hneg (i : Fin (N + 1)) : displacement σ.symm (σ i) = -displacement σ i := by
    simp [displacement]
  have hp (i : Fin (N + 1)) :
      positiveCycle i = if i = Fin.last N then
        (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (H (-d) : ℂ) else (H (-d) : ℂ) := by
    unfold positiveCycle L
    rw [sampled_kernel hN hd hw hz φ _ (displacement_bounds σ i).1
      (displacement_bounds σ i).2]
    by_cases hi : i = Fin.last N
    · simp [hi, hlast]
    · rw [hother i hi]
      simp [hi, show (-1 : ℤ) ≠ (N : ℤ) by omega, show (-1 : ℤ) ≠ -(N : ℤ) by omega]
  have hm (i : Fin (N + 1)) :
      negativeCycle i = if i = Fin.last N then
        (r : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) * (H d : ℂ) else (H d : ℂ) := by
    unfold negativeCycle L
    rw [sampled_kernel hN hd hw hz φ _ (displacement_bounds σ.symm (σ i)).1
      (displacement_bounds σ.symm (σ i)).2, hneg]
    by_cases hi : i = Fin.last N
    · simp [hi, hlast, show -(N : ℤ) ≠ (N : ℤ) by omega]
    · rw [hother i hi]
      simp [hi, show (1 : ℤ) ≠ (N : ℤ) by omega, show (1 : ℤ) ≠ -(N : ℤ) by omega]
  have hprod (f : Fin (N + 1) → ℂ) (a b : ℂ)
      (hf : ∀ i, f i = if i = Fin.last N then a * b else b) :
      (∏ i, f i) = a * b ^ (N + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (Fin.last N)), hf]
    rw [Finset.prod_eq_pow_card (b := b) (fun i hi => by simp [hf, Finset.ne_of_mem_erase hi])]
    simp [Finset.card_erase_of_mem, pow_succ]
    ring
  constructor
  · exact hprod positiveCycle _ _ hp
  · let f := fun i : Fin (N + 1) => kernel H L r φ ((displacement σ.symm i : ℝ) * d)
    change (∏ i, f i) = _
    rw [← Equiv.prod_comp σ f]
    exact hprod negativeCycle _ _ hm

private theorem rotation_ne_inverse {N : ℕ} (hN : 2 ≤ N) :
    finRotate (N + 1) ≠ (finRotate (N + 1)).symm := by
  intro he
  have hn : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  have hrot : finRotate (N + 1) 0 = Fin.last N := by
    rw [he]
    apply (finRotate (N + 1)).injective
    simp
  have hv := congrArg Fin.val hrot
  rw [coe_finRotate_of_ne_last hn] at hv
  simp only [Fin.val_zero, Fin.val_last, zero_add] at hv
  omega

/-- At equally spaced probes, the two orientations of the full cycle give the phase contrast. -/
theorem det_sub_equispaced {H : ℝ → ℝ} {w r d φ ψ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hd : 0 < d) (hw : w ≤ 2 * d) (hz : ∀ x, w ≤ |x| → H x = 0) :
    let L := (N + 1 : ℝ) * d
    (Matrix.of fun i j : Fin (N + 1) => kernel H L r φ (((j.val : ℝ) - i.val) * d)).det -
      (Matrix.of fun i j : Fin (N + 1) => kernel H L r ψ (((j.val : ℝ) - i.val) * d)).det =
      (-1 : ℂ)^N * (r : ℂ) *
        ((H (-d) : ℂ)^(N + 1) *
          (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((ψ : ℂ) * Complex.I)) +
        (H d : ℂ)^(N + 1) *
          (Complex.exp (-(φ : ℂ) * Complex.I) - Complex.exp (-(ψ : ℂ) * Complex.I))) := by
  dsimp only
  let L := (N + 1 : ℝ) * d
  let σ := finRotate (N + 1)
  let term := fun (θ : ℝ) (p : Equiv.Perm (Fin (N + 1))) =>
    Equiv.Perm.sign p • (∏ i, kernel H L r θ ((displacement p i : ℝ) * d))
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  change ∑ p : Equiv.Perm (Fin (N + 1)),
     (Equiv.Perm.sign p • (∏ i, kernel H L r φ (((i.val : ℝ) - (p i).val) * d)) -
       Equiv.Perm.sign p • (∏ i, kernel H L r ψ (((i.val : ℝ) - (p i).val) * d))) = _
  have hcast (p : Equiv.Perm (Fin (N + 1))) (i : Fin (N + 1)) :
      ((i.val : ℝ) - (p i).val) = (displacement p i : ℝ) := by simp [displacement]
  simp_rw [hcast]
  change (∑ p, (term φ p - term ψ p)) = _
  have hsubset : ({σ, σ.symm} : Finset (Equiv.Perm (Fin (N + 1)))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcomplement (p : Equiv.Perm (Fin (N + 1))) (_ : p ∈ Finset.univ)
      (hp : p ∉ ({σ, σ.symm} : Finset (Equiv.Perm (Fin (N + 1))))) :
      term φ p - term ψ p = 0 := by
    have hp₁ : p ≠ σ := fun h => hp (by simp [h])
    have hp₂ : p ≠ σ.symm := fun h => hp (by simp [h])
    unfold term
    rw [critical_cancel hN hd hw hz p hp₁ hp₂ φ ψ, sub_self]
  rw [← Finset.sum_subset hsubset hcomplement, Finset.sum_pair (rotation_ne_inverse hN)]
  have hrot (θ : ℝ) : term θ σ =
      (-1 : ℂ)^N * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (H (-d) : ℂ)^(N + 1)) := by
    dsimp [term, σ]
    rw [(rotation_products hN hd hw hz θ).1]
    rw [sign_finRotate]
    simp [Units.smul_def, zsmul_eq_mul]
  have hinv (θ : ℝ) : term θ σ.symm =
      (-1 : ℂ)^N * ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) * (H d : ℂ)^(N + 1)) := by
    dsimp [term, σ]
    rw [(rotation_products hN hd hw hz θ).2]
    change Equiv.Perm.sign ((finRotate (N + 1))⁻¹) • _ = _
    rw [Equiv.Perm.sign_inv, sign_finRotate]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hrot, hrot, hinv, hinv]
  ring

end

end

end D5.S3.Analytic.MomentMinors.ThreeBandPhase
