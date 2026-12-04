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
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.BigOperators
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

def index (w L s : ℝ) : ℤ :=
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

theorem gap_bound {H : ℝ → ℝ} {w L r s : ℝ}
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

theorem prod_phase_factor {H : ℝ → ℝ} {w L r : ℝ} {n : ℕ}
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

theorem rotation_ne_inverse {N : ℕ} (hN : 2 ≤ N) :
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


/-- Successive gaps, including the closing gap across the period. -/
def circularGap {N : ℕ} (L : ℝ) (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  u (finRotate (N + 1) i) - u i + if i = Fin.last N then L else 0

private theorem circularGap_pos {N : ℕ} {L : ℝ} {u : Fin (N + 1) → ℝ}
    (hu : StrictMono u) (hspan : u (Fin.last N) - u 0 < L) (i : Fin (N + 1)) :
    0 < circularGap L u i := by
  by_cases hi : i = Fin.last N
  · subst i
    simp [circularGap]
    linarith
  · have hnext : i < finRotate (N + 1) i := by
      change i.val < (finRotate (N + 1) i).val
      rw [coe_finRotate_of_ne_last hi]
      omega
    simp only [circularGap, hi, ite_false, add_zero]
    exact sub_pos.mpr (hu hnext)

theorem circularGap_sum {N : ℕ} (L : ℝ) (u : Fin (N + 1) → ℝ) :
    ∑ i, circularGap L u i = L := by
  unfold circularGap
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp]
  simp

private theorem negative_residuals {N : ℕ} {L w : ℝ}
    (hN : 0 < N) (hwidth : (N : ℝ) * w ≤ L)
    (e : Fin (N + 1) → ℝ) (he : ∀ i, |e i| < w) (hs : ∑ i, e i = -L) :
    ∀ i, e i < 0 := by
  intro i
  by_contra! hi
  let rest := (Finset.univ : Finset (Fin (N + 1))).erase i
  have hc : rest.card = N := by simp [rest, Finset.card_erase_of_mem]
  have hre : rest.Nonempty := Finset.card_pos.mp (by rwa [hc])
  have hlt : (∑ j ∈ rest, (-e j)) < ∑ _j ∈ rest, w :=
    Finset.sum_lt_sum_of_nonempty hre fun j _ => by have h := (abs_lt.mp (he j)).1; linarith
  have hsplit : (∑ j ∈ rest, e j) + e i = ∑ j, e j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  rw [Finset.sum_neg_distrib, Finset.sum_const, hc, nsmul_eq_mul] at hlt
  linarith

private theorem rotation_of_unique_positive_band {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    (i : Fin (N + 1)) (hother : ∀ j, j ≠ i → displacement σ j ≤ -1) :
    i = Fin.last N ∧ σ = finRotate (N + 1) := by
  let rest := (Finset.univ : Finset (Fin (N + 1))).erase i
  have hc : rest.card = N := by simp [rest, Finset.card_erase_of_mem]
  have hsplit : (∑ j ∈ rest, displacement σ j) + displacement σ i =
      ∑ j, displacement σ j := Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hnonneg : ∀ j ∈ rest, 0 ≤ -displacement σ j - 1 := by
    intro j hj
    have := hother j (Finset.ne_of_mem_erase hj)
    omega
  have hsum_eq : (∑ j ∈ rest, (-displacement σ j - 1)) = displacement σ i - N := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, hc, mul_one]
    have := displacement_sum σ
    omega
  have hsum_nonneg := Finset.sum_nonneg hnonneg
  rw [hsum_eq] at hsum_nonneg
  have hwrap : displacement σ i = N := le_antisymm (displacement_bounds σ i).2 (by omega)
  have hi := (wrap_of_displacement hwrap).1
  have hzero : (∑ j ∈ rest, (-displacement σ j - 1)) = 0 := by rw [hsum_eq, hwrap, sub_self]
  have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  refine ⟨hi, rotation_of_single_wrap σ (hi ▸ hwrap) ?_⟩
  intro j hj
  have hj' : j ≠ i := by simpa [hi] using hj
  have := hpoint j (by simp [rest, hj'])
  omega

theorem positive_winding_forces_rotation {N : ℕ} {L w : ℝ}
    (hN : 0 < N) (hwidth : (N : ℝ) * w ≤ L) {u : Fin (N + 1) → ℝ}
    (hu : Monotone u) (hspan : u (Fin.last N) - u 0 < L)
    (σ : Equiv.Perm (Fin (N + 1))) (B : Fin (N + 1) → ℤ)
    (htotal : ∑ i, B i = 1) (hres : ∀ i, |u i - u (σ i) - L * (B i : ℝ)| < w) :
    σ = finRotate (N + 1) ∧ ∀ i, circularGap L u i ∈ Set.Ioo 0 w ∧
      B i = if i = Fin.last N then 1 else 0 := by
  let e := fun i => u i - u (σ i) - L * (B i : ℝ)
  have hs : ∑ i, e i = -L := by
    dsimp [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ u,
      sub_self, ← Finset.mul_sum, ← Int.cast_sum, htotal]
    simp
  have hneg := negative_residuals hN hwidth e hres hs
  have hw : 0 < w := (abs_nonneg _).trans_lt (hres 0)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : w ≤ L := by nlinarith
  have hB (i) : 0 ≤ B i ∧ B i ≤ 1 := by
    have hLo := (abs_lt.mp (hres i)).1
    have hHi := hneg i
    have hpos : 0 ≤ L := (hw.le.trans hL)
    have hmin := hu (Fin.zero_le i)
    have hmax := hu (Fin.le_last (σ i))
    have hmin' := hu (Fin.zero_le (σ i))
    have hmax' := hu (Fin.le_last i)
    constructor
    · by_contra! hb
      have hc : (B i : ℝ) ≤ -1 := by exact_mod_cast (show B i ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_left hc hpos]
    · by_contra! hb
      have hc : (2 : ℝ) ≤ B i := by exact_mod_cast (show 2 ≤ B i by omega)
      linarith [mul_le_mul_of_nonneg_left hc hpos]
  have hsome : ∃ i, B i = 1 := by
    by_contra! hnone
    have hz (i) : B i = 0 := by
      have := (hB i).1
      have := (hB i).2
      have := hnone i
      omega
    simp [hz] at htotal
  obtain ⟨i, hi⟩ := hsome
  let rest := (Finset.univ : Finset (Fin (N + 1))).erase i
  have hrestsum : (∑ j ∈ rest, B j) = 0 := by
    have hs' : (∑ j ∈ rest, B j) + B i = ∑ j, B j :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    omega
  have hother (j) (hj : j ≠ i) : B j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hB k).1)).mp hrestsum j (by simp [rest, hj])
  have hstep (j) (hj : j ≠ i) : displacement σ j ≤ -1 := by
    have hlt : u j < u (σ j) := by
      have neg := hneg j
      simp [e, hother j hj] at neg
      linarith
    have hval : j.val < (σ j).val := by
      by_contra! hle
      exact (not_le_of_gt hlt) (hu hle)
    unfold displacement
    omega
  obtain ⟨hilast, hrot⟩ := rotation_of_unique_positive_band σ i hstep
  refine ⟨hrot, fun j => ?_⟩
  have hBj : B j = if j = Fin.last N then 1 else 0 := by
    by_cases hj : j = Fin.last N
    · subst j
      simpa only [ite_true] using hilast ▸ hi
    · simpa only [hj, ite_false] using hother j (by simpa [hilast] using hj)
  have hgap : -(circularGap L u j) = e j := by
    simp only [e, circularGap, hrot, hBj]
    split <;> push_cast <;> ring
  have hlow := (abs_lt.mp (hres j)).1
  have hhigh := hneg j
  change -w < e j at hlow
  rw [← hgap] at hlow hhigh
  exact ⟨⟨by linarith, by linarith⟩, hBj⟩

theorem windings_for_nonzero_product {N : ℕ} {H : ℝ → ℝ} {w L r : ℝ}
    (hw : 0 < w) (hL : 2 * w ≤ L) (hwidth : (N : ℝ) * w ≤ L)
    (hz : ∀ s, w ≤ |s| → H s = 0) (u : Fin (N + 1) → ℝ)
    (σ : Equiv.Perm (Fin (N + 1))) (hk : ∀ i, kernel H L r 0 (u i - u (σ i)) ≠ 0) :
    |∑ i, index w L (u i - u (σ i))| < 2 := by
  let B := fun i : Fin (N + 1) => index w L (u i - u (σ i))
  let e := fun i : Fin (N + 1) => u i - u (σ i) - L * (B i : ℝ)
  have hsum : ∑ i, e i = -(L * ((∑ i, B i : ℤ) : ℝ)) := by
    dsimp [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ u,
      sub_self, ← Finset.mul_sum, Int.cast_sum, zero_sub]
  have hstrict : (∑ i, |e i|) < ∑ _i : Fin (N + 1), w :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
      fun i _ => gap_bound hz (hk i)
  have hsum_lt := (Finset.abs_sum_le_sum_abs _ _).trans_lt hstrict
  have hLp : 0 < L := by linarith
  rw [hsum, abs_neg, abs_mul, abs_of_pos hLp,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  have hlt : |((∑ i, B i : ℤ) : ℝ)| < 2 := by
    by_contra! hbig
    have hprod := mul_le_mul_of_nonneg_left hbig hLp.le
    simp only [Nat.cast_add, Nat.cast_one] at hsum_lt
    nlinarith
  exact_mod_cast hlt

private theorem mirrored_positive_winding {N : ℕ} {w L : ℝ}
    (hN : 0 < N) (hwidth : (N : ℝ) * w ≤ L) {u : Fin (N + 1) → ℝ}
    (hu : StrictMono u) (hspan : u (Fin.last N) - u 0 < L)
    (σ : Equiv.Perm (Fin (N + 1))) (B : Fin (N + 1) → ℤ)
    (htotal : ∑ i, B i = -1)
    (hres : ∀ i, |u i - u (σ i) - L * (B i : ℝ)| < w) :
    σ = (finRotate (N + 1)).symm ∧ ∀ i, circularGap L u i < w := by
  let B' := fun i => -B (σ.symm i)
  have htotal' : ∑ i, B' i = 1 := by
    dsimp [B']
    rw [Finset.sum_neg_distrib, Equiv.sum_comp σ.symm B, htotal]
    simp
  have hres' (i) : |u i - u (σ.symm i) - L * (B' i : ℝ)| < w := by
    have h := hres (σ.symm i)
    rw [Equiv.apply_symm_apply] at h
    have heq : u i - u (σ.symm i) - L * (B' i : ℝ) =
        -(u (σ.symm i) - u i - L * (B (σ.symm i) : ℝ)) := by
      simp [B']
      ring
    rw [heq, abs_neg]
    exact h
  obtain ⟨hrot, hg⟩ := positive_winding_forces_rotation hN hwidth hu.monotone hspan σ.symm B' htotal' hres'
  exact ⟨by simpa using congrArg Equiv.symm hrot, fun i => (hg i).1.2⟩

theorem inverse_orientation {H : ℝ → ℝ} (heven : Function.Even H) (L r θ s : ℝ) :
    kernel H L r θ (-s) = kernel H L r (-θ) s := by
  have h₁ : H (-s - L) = H (s + L) := by
    rw [show -s - L = -(s + L) by ring, heven]
  have h₂ : H (-s + L) = H (s - L) := by
    rw [show -s + L = -(s - L) by ring, heven]
  simp only [kernel, h₁, h₂, heven s, Complex.ofReal_neg, neg_mul, neg_neg]
  ring

private theorem product_with_positive_winding {N : ℕ} {H : ℝ → ℝ} {w L r : ℝ}
    (hL : 2 * w ≤ L) (hz : ∀ s, w ≤ |s| → H s = 0)
    (heven : Function.Even H) {u : Fin (N + 1) → ℝ}
    (hu : StrictMono u) (hspan : u (Fin.last N) - u 0 < L)
    (hg : ∀ i, circularGap L u i < w) (θ : ℝ) :
    (∏ i, kernel H L r θ (u i - u (finRotate (N + 1) i))) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ∏ i, (H (circularGap L u i) : ℂ) := by
  let a := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hterm (i : Fin (N + 1)) :
      kernel H L r θ (u i - u (finRotate (N + 1) i)) =
        (if i = Fin.last N then a else 1) * (H (circularGap L u i) : ℂ) := by
    let g := circularGap L u i
    have hp : 0 < g := circularGap_pos hu hspan i
    have ht : g < w := hg i
    by_cases hi : i = Fin.last N
    · have hlag : u i - u (finRotate (N + 1) i) = L - g := by
        simp [g, circularGap, hi]
      have hn : H (L - g) = 0 := hz _ (by
        have h : w ≤ L - g := by linarith
        exact h.trans (le_abs_self _))
      have ho : H (L - g + L) = 0 := hz _ (by
        have h : w ≤ L - g + L := by linarith
        exact h.trans (le_abs_self _))
      rw [hlag, kernel, hn, ho, show L - g - L = -g by ring, heven]
      simp [a, hi, g]
    · have hlag : u i - u (finRotate (N + 1) i) = -g := by
        simp [g, circularGap, hi]
      have hn : H (-g - L) = 0 := hz _ (by
        have h : w ≤ -(-g - L) := by linarith
        exact h.trans (neg_le_abs _))
      have ho : H (-g + L) = 0 := hz _ (by
        have h : w ≤ -g + L := by linarith
        exact h.trans (le_abs_self _))
      rw [hlag, kernel, hn, ho, heven]
      simp [hi, g]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  simp [a]

private theorem product_with_negative_winding {N : ℕ} {H : ℝ → ℝ} {w L r : ℝ}
    (hL : 2 * w ≤ L) (hz : ∀ s, w ≤ |s| → H s = 0)
    (heven : Function.Even H) {u : Fin (N + 1) → ℝ}
    (hu : StrictMono u) (hspan : u (Fin.last N) - u 0 < L)
    (hg : ∀ i, circularGap L u i < w) (θ : ℝ) :
    (∏ i, kernel H L r θ (u i - u ((finRotate (N + 1)).symm i))) =
      (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * ∏ i, (H (circularGap L u i) : ℂ) := by
  let rot := finRotate (N + 1)
  let f := fun i => kernel H L r θ (u i - u (rot.symm i))
  change (∏ i, f i) = _
  rw [← Equiv.prod_comp rot f]
  have hterm (i) : f (rot i) = kernel H L r (-θ) (u i - u (rot i)) := by
    dsimp [f]
    rw [Equiv.symm_apply_apply, ← neg_sub, inverse_orientation heven]
  simp_rw [hterm]
  simpa [rot, Complex.ofReal_neg, neg_mul] using
    product_with_positive_winding hL hz heven hu hspan hg (-θ)

private theorem support_of_product_contrast {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ}
    (hN : 0 < N) (hw : 0 < w) (hL : 2 * w ≤ L) (hwidth : (N : ℝ) * w ≤ L)
    (hz : ∀ s, w ≤ |s| → H s = 0) {u : Fin (N + 1) → ℝ}
    (hu : StrictMono u) (hspan : u (Fin.last N) - u 0 < L)
    (σ : Equiv.Perm (Fin (N + 1)))
    (hne : (∏ i, kernel H L r φ (u i - u (σ i))) ≠
      ∏ i, kernel H L r ψ (u i - u (σ i))) :
    (σ = finRotate (N + 1) ∨ σ = (finRotate (N + 1)).symm) ∧
      ∀ i, circularGap L u i < w := by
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
    change (∏ j, kernel H L r 0 (s j)) * _ = (∏ j, kernel H L r 0 (s j)) * _
    simp [← show B = fun i => index w L (s i) from rfl, hi]
  have hres (i) : |u i - u (σ i) - L * (B i : ℝ)| < w := gap_bound hz (hk i)
  have hbound := abs_lt.mp (windings_for_nonzero_product hw hL hwidth hz u σ hk)
  change -2 < (∑ i, B i) ∧ (∑ i, B i) < 2 at hbound
  have hcases : (∑ i, B i) = 1 ∨ (∑ i, B i) = -1 := by omega
  rcases hcases with hp | hm
  · obtain ⟨hrot, hg⟩ := positive_winding_forces_rotation hN hwidth hu.monotone hspan σ B hp hres
    exact ⟨Or.inl hrot, fun i => (hg i).1.2⟩
  · obtain ⟨hrot, hg⟩ := mirrored_positive_winding hN hwidth hu hspan σ B hm hres
    exact ⟨Or.inr hrot, hg⟩

theorem exp_phase_add (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

/-- The first possible phase contrast at ordered probes is the product of the circular gap weights. -/
theorem det_sub_ordered {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ}
    (hN : 2 ≤ N) (hwidth : (N : ℝ) * w ≤ L)
    (hz : ∀ s, w ≤ |s| → H s = 0) (heven : Function.Even H)
    (u : Fin (N + 1) → ℝ) (hu : StrictMono u) (hspan : u (Fin.last N) - u 0 < L) :
    (Matrix.of fun i j => kernel H L r φ (u j - u i)).det -
      (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det =
      2 * (-1 : ℂ)^N * (r : ℂ) * ((Real.cos φ : ℂ) - (Real.cos ψ : ℂ)) *
        ∏ i, (H (circularGap L u i) : ℂ) := by
  by_cases hw : 0 < w
  swap
  · have hzero : ∀ x, H x = 0 := fun x => hz x ((le_of_not_gt hw).trans (abs_nonneg x))
    simp [kernel, hzero]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 2 * w ≤ L := by nlinarith
  classical
  let σ := finRotate (N + 1)
  let term := fun (θ : ℝ) (p : Equiv.Perm (Fin (N + 1))) =>
    Equiv.Perm.sign p • (∏ i, kernel H L r θ (u i - u (p i)))
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  change (∑ p, (term φ p - term ψ p)) = _
  have support (p : Equiv.Perm (Fin (N + 1))) (hne : term φ p - term ψ p ≠ 0) :
      (p = σ ∨ p = σ.symm) ∧ ∀ i, circularGap L u i < w := by
    have hp : (∏ i, kernel H L r φ (u i - u (p i))) ≠
        ∏ i, kernel H L r ψ (u i - u (p i)) := by
      intro heq
      apply hne
      dsimp [term]
      rw [heq, sub_self]
    exact support_of_product_contrast (by omega) hw hL hwidth hz hu hspan p hp
  by_cases hgood : ∀ i, circularGap L u i < w
  · have hsubset : ({σ, σ.symm} : Finset (Equiv.Perm (Fin (N + 1)))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hcomplement (p : Equiv.Perm (Fin (N + 1))) (_ : p ∈ Finset.univ)
        (hp : p ∉ ({σ, σ.symm} : Finset (Equiv.Perm (Fin (N + 1))))) :
        term φ p - term ψ p = 0 := by
      by_contra! hne
      exact hp (by simpa using (support p hne).1)
    rw [← Finset.sum_subset hsubset hcomplement, Finset.sum_pair (rotation_ne_inverse hN)]
    have hrot (θ : ℝ) : term θ σ =
        (-1 : ℂ)^N * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          ∏ i, (H (circularGap L u i) : ℂ)) := by
      dsimp [term, σ]
      rw [product_with_positive_winding hL hz heven hu hspan hgood, sign_finRotate]
      simp [Units.smul_def, zsmul_eq_mul]
    have hinv (θ : ℝ) : term θ σ.symm =
        (-1 : ℂ)^N * ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) *
          ∏ i, (H (circularGap L u i) : ℂ)) := by
      dsimp [term, σ]
      rw [product_with_negative_winding hL hz heven hu hspan hgood]
      change Equiv.Perm.sign ((finRotate (N + 1))⁻¹) • _ = _
      rw [Equiv.Perm.sign_inv, sign_finRotate]
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hrot, hrot, hinv, hinv]
    calc
      _ = (-1 : ℂ)^N * (r : ℂ) * (∏ i, (H (circularGap L u i) : ℂ)) *
          ((Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I)) -
           (Complex.exp ((ψ : ℂ) * Complex.I) + Complex.exp (-(ψ : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [exp_phase_add, exp_phase_add]; ring
  · push Not at hgood
    obtain ⟨i, hi⟩ := hgood
    have hzero : (∏ j, (H (circularGap L u j) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hz _ (hi.trans (le_abs_self _)), Complex.ofReal_zero]
    rw [hzero, mul_zero]
    exact Finset.sum_eq_zero fun p _ => by
      by_contra! hne
      exact (not_lt_of_ge hi) ((support p hne).2 i)


theorem gap_product_comparison {N : ℕ} {H : ℝ → ℝ} {w L : ℝ}
    (hL : 0 < L) (hsmall : L < (N + 1 : ℝ) * w)
    (hz : ∀ s, w ≤ |s| → H s = 0)
    (hp : ∀ s ∈ Set.Ioo 0 w, 0 < H s)
    (hc : ConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H))
    (g : Fin (N + 1) → ℝ) (hgpos : ∀ i, 0 < g i) (hsum : ∑ i, g i = L) :
    let d := L / (N + 1 : ℝ)
    (∏ i, H (g i)) ≤ H d ^ (N + 1) ∧
      (StrictConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H) →
        ((∏ i, H (g i)) = H d ^ (N + 1) ↔ ∀ i, g i = d)) := by
  dsimp only
  let m : ℝ := (N + 1 : ℝ)
  let d := L / m
  have hm : 0 < m := by positivity
  have hd : d ∈ Set.Ioo 0 w :=
    ⟨div_pos hL hm, (div_lt_iff₀ hm).mpr (by simpa [m, mul_comm] using hsmall)⟩
  have hpow : 0 < H d ^ (N + 1) := pow_pos (hp d hd) _
  change (∏ i, H (g i)) ≤ H d ^ (N + 1) ∧
    (StrictConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H) →
      ((∏ i, H (g i)) = H d ^ (N + 1) ↔ ∀ i, g i = d))
  by_cases hgood : ∀ i, g i < w
  · have hmem : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), g i ∈ Set.Ioo 0 w :=
      fun i _ => ⟨hgpos i, hgood i⟩
    let a : ℝ := m⁻¹
    have ha : 0 < a := inv_pos.mpr hm
    have ha1 : ∑ _i : Fin (N + 1), a = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, a, m, ne_of_gt hm]
    have havg : ∑ i, a • g i = d := by
      simp only [smul_eq_mul, ← Finset.mul_sum, hsum, a, d]
      ring
    have hJ := hc.le_map_sum (t := Finset.univ) (w := fun _i : Fin (N + 1) => a)
      (fun _ _ => ha.le) ha1 hmem
    rw [havg] at hJ
    have hlogs : (∑ i, Real.log (H (g i))) ≤ m * Real.log (H d) := by
      simp only [smul_eq_mul, Function.comp_apply, ← Finset.mul_sum] at hJ
      exact (div_le_iff₀ hm).mp (by simpa [a, div_eq_mul_inv, mul_comm] using hJ)
        |>.trans_eq (mul_comm _ _)
    have hpos (i : Fin (N + 1)) : 0 < H (g i) := hp _ (hmem i (Finset.mem_univ _))
    have hprod : 0 < ∏ i, H (g i) := Finset.prod_pos fun i _ => hpos i
    have hlogprod : Real.log (∏ i, H (g i)) = ∑ i, Real.log (H (g i)) :=
      Real.log_prod fun i _ => (hpos i).ne'
    have hlogpow : Real.log (H d ^ (N + 1)) = m * Real.log (H d) := by
      rw [Real.log_pow]
      simp [m]
    refine ⟨(Real.log_le_log_iff hprod hpow).mp (by rwa [hlogprod, hlogpow]), ?_⟩
    intro hstrict
    constructor
    · intro heq
      have hlogeq := congrArg Real.log heq
      rw [hlogprod, hlogpow] at hlogeq
      have hj : (Real.log ∘ H) (∑ i, a • g i) =
          ∑ i, a • (Real.log ∘ H) (g i) := by
        rw [havg]
        simp only [smul_eq_mul, Function.comp_apply, ← Finset.mul_sum, hlogeq, a]
        field_simp
      have hs := (hstrict.map_sum_eq_iff_of_pos (t := Finset.univ)
        (w := fun _i : Fin (N + 1) => a) (fun _ _ => ha) ha1 hmem).mp hj
      intro i
      have hall : ∀ j, g j = g i := fun j => hs (Finset.mem_univ j) (Finset.mem_univ i)
      have hconst : (∑ j, g j) = ∑ _j : Fin (N + 1), g i :=
        Finset.sum_congr rfl fun j _ => hall j
      rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      exact (eq_div_iff hm.ne').mpr (by simpa [m, mul_comm] using hsum)
    · intro heq
      have hconst : (∏ j, H (g j)) = ∏ _j : Fin (N + 1), H d :=
        Finset.prod_congr rfl fun j _ => congrArg H (heq j)
      rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · push Not at hgood
    obtain ⟨i, hi⟩ := hgood
    have hzero : (∏ j, H (g j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hz _ (hi.trans (le_abs_self _)))
    refine ⟨hzero ▸ hpow.le, fun _ => ?_⟩
    constructor
    · intro heq
      exact False.elim (hpow.ne' (heq.symm.trans hzero))
    · intro heq
      exact False.elim ((not_lt_of_ge hi) (heq i ▸ hd.2))

/-- The log-concave lag profile gives maximal phase contrast at equal circular gaps. -/
theorem det_sub_ordered_norm_le {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ}
    (hN : 2 ≤ N)
    (hlower : (N : ℝ) * w ≤ L) (hupper : L < (N + 1 : ℝ) * w) (hr : 0 < r)
    (hz : ∀ s, w ≤ |s| → H s = 0) (heven : Function.Even H)
    (hp : ∀ s ∈ Set.Ioo 0 w, 0 < H s)
    (hc : ConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H))
    (u : Fin (N + 1) → ℝ) (hu : StrictMono u) (hspan : u (Fin.last N) - u 0 < L) :
    let d := L / (N + 1 : ℝ)
    let contrast := ‖(Matrix.of fun i j => kernel H L r φ (u j - u i)).det -
      (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det‖
    let bound := (2 * r * |Real.cos φ - Real.cos ψ|) * H d ^ (N + 1)
    contrast ≤ bound ∧
      (StrictConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H) → Real.cos φ ≠ Real.cos ψ →
        (contrast = bound ↔ ∀ i, circularGap L u i = d)) := by
  dsimp only
  let g := circularGap L u
  let a := 2 * r * |Real.cos φ - Real.cos ψ|
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hgpos := circularGap_pos hu hspan
  have hHnonneg (i : Fin (N + 1)) : 0 ≤ H (g i) := by
    by_cases hi : g i < w
    · exact (hp _ ⟨hgpos i, hi⟩).le
    · rw [hz _ ((le_of_not_gt hi).trans (le_abs_self _))]
  have hpnonneg : 0 ≤ ∏ i, H (g i) := Finset.prod_nonneg fun i _ => hHnonneg i
  have hw : 0 < w := by linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hI := det_sub_ordered (r := r) (φ := φ) (ψ := ψ) hN hlower hz heven u hu hspan
  rw [hI]
  have hcast : ((∏ i, H (g i) : ℝ) : ℂ) = ∏ i, (H (g i) : ℂ) :=
    Complex.ofReal_prod Finset.univ (fun i => H (g i))
  rw [← hcast, ← Complex.ofReal_sub]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, abs_of_nonneg hpnonneg]
  have hLpos : 0 < L := by nlinarith
  have hcmp := gap_product_comparison hLpos hupper hz hp hc g hgpos (circularGap_sum L u)
  refine ⟨mul_le_mul_of_nonneg_left hcmp.1 ha, fun hstrict hcos => ?_⟩
  have hapos : 0 < a :=
    mul_pos (mul_pos two_pos hr) (abs_pos.mpr (sub_ne_zero.mpr hcos))
  change (a * ∏ i, H (g i)) = a * H (L / (N + 1 : ℝ)) ^ (N + 1) ↔ _
  rw [mul_right_inj' hapos.ne']
  exact hcmp.2 hstrict

end

end

end D5.S3.Analytic.MomentMinors.ThreeBandPhase
