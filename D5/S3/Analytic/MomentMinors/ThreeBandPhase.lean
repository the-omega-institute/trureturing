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

/-- An even central profile and two translates carrying conjugate phases. -/
def kernel (H : ℝ → ℝ) (L r φ s : ℝ) : ℂ :=
  (H s : ℂ) + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (H (s - L) : ℂ) + (r : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) * (H (s + L) : ℂ)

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
      (∏ i, kernel H L r 0 (s i)) * Complex.exp (((∑ i, index w L (s i) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
  simp_rw [phase_factor hL hz θ]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Int.cast_sum]

/-- Nonzero determinant products cannot detect the phase below the lag-band separation. -/
theorem det_eq_of_order_mul_width_le {H : ℝ → ℝ} {w L r φ ψ : ℝ} {n : ℕ}
    (hw : 0 < w) (hn : (n : ℝ) * w ≤ L)
    (hz : ∀ x, w ≤ |x| → H x = 0) (u : Fin n → ℝ) :
    (Matrix.of fun i j => kernel H L r φ (u j - u i)).det =
      (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det := by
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

private theorem gap_step {N : ℕ} {w L d : ℝ} {z : ℤ}
    (hd : 0 < d) (hdw : w ≤ 2 * d) (hLd : L = (N + 1 : ℕ) * d)
    (hlo : -(N : ℤ) ≤ z) (hhi : z ≤ (N : ℤ))
    (ht : |(z : ℝ) * d - L * (index w L ((z : ℝ) * d) : ℝ)| < w) :
    (index w L ((z : ℝ) * d) = 0 ∧ -1 ≤ z ∧ z ≤ 1) ∨
      (index w L ((z : ℝ) * d) = 1 ∧ z = N) ∨
      (index w L ((z : ℝ) * d) = -1 ∧ z = -(N : ℤ)) := by
  have hsmall {a : ℤ} (h : |(a : ℝ) * d| < w) : -1 ≤ a ∧ a ≤ 1 := by
    have hlt : |(a : ℝ)| < 2 := by
      rw [abs_mul, abs_of_pos hd] at h
      nlinarith only [h, hd, hdw]
    have ha : |a| < 2 := by exact_mod_cast hlt
    have := abs_lt.mp ha
    omega
  push_cast at hLd
  unfold index at ht ⊢
  split at ht
  · simp only [show |(z : ℝ) * d| < w from ‹_›, ite_true] at ⊢
    have : |(z : ℝ) * d| < w := by simpa using ht
    exact Or.inl ⟨trivial, hsmall this⟩
  · rename_i hn
    split at ht
    · rename_i hp
      simp only [hn, hp, ite_false, ite_true]
      have h : |((z - (N + 1 : ℤ) : ℤ) : ℝ) * d| < w := by
        push_cast
        rw [sub_mul, ← hLd]
        simpa using ht
      have := hsmall h
      exact Or.inr (Or.inl ⟨trivial, by omega⟩)
    · rename_i hp
      simp only [hn, hp, ite_false]
      have h : |((z + (N + 1 : ℤ) : ℤ) : ℝ) * d| < w := by
        push_cast
        rw [add_mul, ← hLd]
        simpa [sub_neg_eq_add] using ht
      have := hsmall h
      exact Or.inr (Or.inr ⟨trivial, by omega⟩)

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

private theorem critical_cancel {H : ℝ → ℝ} {w L r d : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hL : 2 * w ≤ L) (hd : 0 < d) (hdw : w ≤ 2 * d)
    (hLd : L = (N + 1 : ℕ) * d) (hz : ∀ x, w ≤ |x| → H x = 0)
    (σ : Equiv.Perm (Fin (N + 1))) (hσ : σ ≠ finRotate (N + 1))
    (hσ' : σ ≠ (finRotate (N + 1)).symm) (φ ψ : ℝ) :
    (∏ i, kernel H L r φ ((displacement σ i : ℝ) * d)) =
      ∏ i, kernel H L r ψ ((displacement σ i : ℝ) * d) := by
  let s := fun i : Fin (N + 1) => (displacement σ i : ℝ) * d
  rw [prod_phase_factor hL hz φ s, prod_phase_factor hL hz ψ s]
  by_cases ha : ∀ i, kernel H L r 0 (s i) ≠ 0
  · have hstep (i : Fin (N + 1)) := gap_step hd hdw hLd
      (displacement_bounds σ i).1 (displacement_bounds σ i).2 (gap_bound hz (ha i))
    let p := fun i : Fin (N + 1) =>
      if i = Fin.last N ∧ σ (Fin.last N) = 0 then (1 : ℤ) else 0
    let q := fun i : Fin (N + 1) =>
      if i = 0 ∧ σ 0 = Fin.last N then (1 : ℤ) else 0
    have hind (i : Fin (N + 1)) : index w L (s i) = p i - q i := by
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
    have hz' : ∑ i, index w L (s i) = 0 := by
      simp_rw [hind, Finset.sum_sub_distrib]
      by_cases hp : σ (Fin.last N) = 0
      · have hq := hpq.mp hp
        simp [p, q, hp, hq, Finset.sum_ite_eq']
      · have hq := mt hpq.mpr hp
        simp [p, q, hp, hq]
    simp [hz']
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    have hzero : (∏ j, kernel H L r 0 (s j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hzero]

private theorem kernel_neg {H : ℝ → ℝ} (he : Function.Even H) (L r φ s : ℝ) :
    kernel H L r φ (-s) = kernel H L r (-φ) s := by
  have hp : -s - L = -(s + L) := by ring
  have hm : -s + L = -(s - L) := by ring
  rw [kernel, kernel, hp, hm, he s, he (s + L), he (s - L)]
  push_cast
  ring

private theorem kernel_central {H : ℝ → ℝ} {w L r : ℝ}
    (hL : 2 * w ≤ L) (hz : ∀ x, w ≤ |x| → H x = 0) (φ : ℝ) {s : ℝ} (hs : |s| < w) :
    kernel H L r φ s = (H s : ℂ) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hs
  have hp : w ≤ |s - L| := (by linarith : w ≤ -(s - L)).trans (neg_le_abs _)
  have hm : w ≤ |s + L| := (by linarith : w ≤ s + L).trans (le_abs_self _)
  simp [kernel, hz, hp, hm]

private theorem kernel_wrap {H : ℝ → ℝ} {w L r d : ℝ} (he : Function.Even H)
    (hL : 2 * w ≤ L) (hz : ∀ x, w ≤ |x| → H x = 0) (hd0 : 0 < d) (hd : d < w) (φ : ℝ) :
    kernel H L r φ (L - d) = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (H d : ℂ) := by
  have hp : w ≤ |L - d| := (by linarith : w ≤ L - d).trans (le_abs_self _)
  have hm : w ≤ |L - d + L| := (by linarith : w ≤ L - d + L).trans (le_abs_self _)
  simp [kernel, hz, hp, hm, show L - d - L = -d by ring, he d]

private theorem rotation_product {H : ℝ → ℝ} {w L r d : ℝ} {N : ℕ}
    (he : Function.Even H) (hL : 2 * w ≤ L) (hz : ∀ x, w ≤ |x| → H x = 0)
    (hd : 0 < d) (hdw : d < w) (hLd : L = (N + 1 : ℕ) * d) (φ : ℝ) :
    (∏ i, kernel H L r φ ((displacement (finRotate (N + 1)) i : ℝ) * d)) =
      (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (H d : ℂ) ^ (N + 1) := by
  let f := fun i : Fin (N + 1) => kernel H L r φ ((displacement (finRotate (N + 1)) i : ℝ) * d)
  have hlast : f (Fin.last N) = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (H d : ℂ) := by
    have hz' : displacement (finRotate (N + 1)) (Fin.last N) = N := by
      simp [displacement]
    have hNd : (N : ℝ) * d = L - d := by push_cast at hLd; linarith
    change kernel H L r φ ((displacement (finRotate (N + 1)) (Fin.last N) : ℝ) * d) = _
    rw [hz', Int.cast_natCast, hNd, kernel_wrap he hL hz hd hdw]
  have hother (i : Fin (N + 1)) (hi : i ≠ Fin.last N) : f i = (H d : ℂ) := by
    have h1 : displacement (finRotate (N + 1)) i = -1 := by
      unfold displacement
      rw [coe_finRotate_of_ne_last hi]
      omega
    change kernel H L r φ ((displacement (finRotate (N + 1)) i : ℝ) * d) = _
    rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul, kernel_central hL hz φ, he]
    rwa [abs_neg, abs_of_pos hd]
  change (∏ i, f i) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (Fin.last N)), hlast]
  rw [Finset.prod_eq_pow_card (fun i hi => hother i (Finset.ne_of_mem_erase hi))]
  simp [Finset.card_erase_of_mem, pow_succ]
  ring

private theorem inverse_rotation_product {H : ℝ → ℝ} {w L r d : ℝ} {N : ℕ}
    (he : Function.Even H) (hL : 2 * w ≤ L) (hz : ∀ x, w ≤ |x| → H x = 0)
    (hd : 0 < d) (hdw : d < w) (hLd : L = (N + 1 : ℕ) * d) (φ : ℝ) :
    (∏ i, kernel H L r φ ((displacement (finRotate (N + 1)).symm i : ℝ) * d)) =
      (r : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) * (H d : ℂ) ^ (N + 1) := by
  let σ := finRotate (N + 1)
  let f := fun i : Fin (N + 1) => kernel H L r φ ((displacement σ.symm i : ℝ) * d)
  change (∏ i, f i) = _
  rw [← Equiv.prod_comp σ f]
  have ht (i : Fin (N + 1)) : f (σ i) = kernel H L r (-φ) ((displacement σ i : ℝ) * d) := by
    have hd' : displacement σ.symm (σ i) = -displacement σ i := by
      simp [displacement]
    change kernel H L r φ ((displacement σ.symm (σ i) : ℝ) * d) = _
    rw [hd', Int.cast_neg, neg_mul, kernel_neg he]
  simp_rw [ht]
  simpa using rotation_product (r := r) he hL hz hd hdw hLd (-φ)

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

private theorem exp_phase_add (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I) =
      2 * (Real.cos φ : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

/-- For equally spaced probes with spacing at least half the band half-width and below the band
half-width, the two cycle orientations carry the entire phase contrast. -/
theorem det_sub_equispaced {H : ℝ → ℝ} {w L r φ ψ : ℝ} {N : ℕ}
    (he : Function.Even H) (hw : 0 < w) (hL : 2 * w ≤ L)
    (hlo : (N + 1 : ℝ) * w ≤ 2 * L) (hhi : L < (N + 1 : ℝ) * w)
    (hz : ∀ x, w ≤ |x| → H x = 0) :
    let d := L / (N + 1 : ℝ)
    (Matrix.of fun i j : Fin (N + 1) => kernel H L r φ (((j.val : ℝ) - i.val) * d)).det -
      (Matrix.of fun i j : Fin (N + 1) => kernel H L r ψ (((j.val : ℝ) - i.val) * d)).det =
      2 * (-1 : ℂ)^N * (r : ℂ) * (H d : ℂ)^(N + 1) * ((Real.cos φ : ℂ) - (Real.cos ψ : ℂ)) := by
  dsimp only
  have hN : 2 ≤ N := by
    by_contra! hsmall
    have hsmall' : (N : ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
    nlinarith
  let d := L / (N + 1 : ℝ)
  have hn : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hd : 0 < d := div_pos (by linarith) hn
  have hLd : L = (N + 1 : ℕ) * d := by
    push_cast
    change L = (N + 1 : ℝ) * (L / (N + 1 : ℝ))
    field_simp
  have hdw : d < w := (div_lt_iff₀ hn).2 (by simpa [mul_comm] using hhi)
  have hw2d : w ≤ 2 * d := by
    change w ≤ 2 * (L / (N + 1 : ℝ))
    rw [← mul_div_assoc, le_div_iff₀ hn]
    simpa [mul_comm] using hlo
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
    rw [critical_cancel hN hL hd hw2d hLd hz p hp₁ hp₂ φ ψ, sub_self]
  rw [← Finset.sum_subset hsubset hcomplement, Finset.sum_pair (rotation_ne_inverse hN)]
  have hrot (θ : ℝ) : term θ σ =
      (-1 : ℂ)^N * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (H d : ℂ)^(N + 1)) := by
    dsimp [term, σ]
    rw [rotation_product he hL hz hd hdw hLd]
    rw [sign_finRotate]
    simp [Units.smul_def, zsmul_eq_mul]
  have hinv (θ : ℝ) : term θ σ.symm =
      (-1 : ℂ)^N * ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) * (H d : ℂ)^(N + 1)) := by
    dsimp [term, σ]
    rw [inverse_rotation_product he hL hz hd hdw hLd]
    change Equiv.Perm.sign ((finRotate (N + 1))⁻¹) • _ = _
    rw [Equiv.Perm.sign_inv, sign_finRotate]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hrot, hrot, hinv, hinv]
  calc
    _ = (-1 : ℂ)^N * (r : ℂ) * (H d : ℂ)^(N + 1) * ((Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I)) -
         (Complex.exp ((ψ : ℂ) * Complex.I) + Complex.exp (-(ψ : ℂ) * Complex.I))) := by ring
    _ = _ := by rw [exp_phase_add, exp_phase_add]; ring

end

end

end D5.S3.Analytic.MomentMinors.ThreeBandPhase
