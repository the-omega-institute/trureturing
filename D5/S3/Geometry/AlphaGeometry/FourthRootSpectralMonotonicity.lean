/- GID: D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity
   generality: G
   mirror-B: D5/B/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict fourth-root spectral comparison under pair mixing and positive chains. -/

import D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
import D5.S3.Geometry.AlphaGeometry.MajorizationTransfer
import Mathlib.Logic.Relation

/-! The fourth-root spectral ratio increases up to pair equalization and
under interior mixing of unequal positive entries. -/

namespace D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity

open FourthRootSpectralTransfer
open MajorizationTransfer.FiniteVector (IsTTransform)

noncomputable section

private theorem transfer_pos {m : ℕ} (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < transferPolynomial z x y := by
  cases m with
  | zero => exact qubitPolynomial_pos z hx hy
  | succ m =>
    apply lt_of_lt_of_le _ (transferPolynomial_lower_bound (Nat.succ_pos m) z hx.le hy.le hz)
    have hsum : 0 ≤ ∑ i, z i ^ 8 * (x * y - z i ^ 2) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hz i) _) (sq_nonneg _)
    positivity

private theorem pair_deriv_pos {m : ℕ} (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i)
    {a b t : ℝ} (hb : 0 < b + t) (hlt : b + t < a - t) :
    0 < deriv (fun u => pairRatio z (a - u) (b + u)) t := by
  have ha := hb.trans hlt
  rw [(pairRatio_hasDerivAt z ha hb).deriv]
  have hx : 0 < fourthRoot (a - t) := Real.rpow_pos_of_pos ha _
  have hy : 0 < fourthRoot (b + t) := Real.rpow_pos_of_pos hb _
  have hxy : fourthRoot (b + t) < fourthRoot (a - t) :=
    Real.rpow_lt_rpow hb.le hlt (by norm_num)
  apply div_pos (mul_pos (sub_pos.mpr hxy) (transfer_pos z hz hx hy))
  have hsum : 0 ≤ ∑ i, z i ^ 6 := Finset.sum_nonneg fun i _ => pow_nonneg (hz i) _
  unfold moment
  positivity

/-- Along equalizing transfers the pair ratio strictly increases through the midpoint. -/
theorem pairRatio_strictMonoOn {m : ℕ} (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i)
    {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    StrictMonoOn (fun t => pairRatio z (a - t) (b + t)) (Set.Icc 0 ((a - b) / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro t ht
    have ha : 0 < a - t := by linarith [ht.2]
    have hbt : 0 < b + t := by linarith [ht.1]
    exact (pairRatio_hasDerivAt z ha hbt).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact pair_deriv_pos z hz (by linarith [ht.1]) (by linarith [ht.2])

private theorem pairRatio_swap {m : ℕ} (z : Fin m → ℝ) (a b : ℝ) :
    pairRatio z a b = pairRatio z b a := by
  have hm : moment z (fourthRoot a) (fourthRoot b) =
      moment z (fourthRoot b) (fourthRoot a) := by
    funext j
    simp only [moment, add_comm (fourthRoot a ^ j) (fourthRoot b ^ j)]
  unfold pairRatio
  rw [hm]

/-- Every interior mix of unequal positive masses strictly increases the pair ratio. -/
theorem pairRatio_strict_mix {m : ℕ} (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i)
    {a b w : ℝ} (hb : 0 < b) (hab : b < a) (hw : 0 < w) (hw₁ : w < 1) :
    pairRatio z a b < pairRatio z ((1 - w) * a + w * b) ((1 - w) * b + w * a) := by
  have hmono := pairRatio_strictMonoOn z hz hb hab
  have equalizing (v : ℝ) (hv : 0 < v) (hv₂ : v ≤ 1 / 2) :
      pairRatio z a b < pairRatio z ((1 - v) * a + v * b) ((1 - v) * b + v * a) := by
    have hstep : 0 < v * (a - b) := mul_pos hv (sub_pos.mpr hab)
    have hbound : v * (a - b) ≤ (a - b) / 2 := by
      linarith [mul_le_mul_of_nonneg_right hv₂ (sub_nonneg.mpr hab.le)]
    have h := hmono (show 0 ∈ Set.Icc 0 ((a - b) / 2) from ⟨le_rfl, by linarith⟩)
      (show v * (a - b) ∈ Set.Icc 0 ((a - b) / 2) from ⟨hstep.le, hbound⟩) hstep
    simpa only [sub_zero, add_zero, show a - v * (a - b) = (1 - v) * a + v * b by ring,
      show b + v * (a - b) = (1 - v) * b + v * a by ring] using h
  by_cases h : w ≤ 1 / 2
  · exact equalizing w hw h
  · have h' := equalizing (1 - w) (sub_pos.mpr hw₁) (by linarith)
    rw [pairRatio_swap z ((1 - w) * a + w * b) ((1 - w) * b + w * a)]
    convert h' using 1
    congr 1 <;> ring

/-- The normalized ratio of the fourth-root power sums of the entire vector. -/
def spectralRatio {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  let s := fun j : ℕ => ∑ i, fourthRoot (p i) ^ j
  numerator n s / (16 * s 6 ^ 2)

private theorem spectralRatio_perm {n : ℕ} (p : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    spectralRatio (p ∘ π) = spectralRatio p := by
  have h (j : ℕ) : (∑ i, fourthRoot ((p ∘ π) i) ^ j) = ∑ i, fourthRoot (p i) ^ j :=
    Equiv.sum_comp π (fun i => fourthRoot (p i) ^ j)
  simp only [spectralRatio, h]

private theorem spectralRatio_eq_pairRatio {m : ℕ} (p : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) (j : Fin (m + 1)) :
    spectralRatio p = pairRatio (fun k => fourthRoot (p (i.succAbove (j.succAbove k))))
      (p i) (p (i.succAbove j)) := by
  have h (d : ℕ) : (∑ k, fourthRoot (p k) ^ d) =
      moment (fun k => fourthRoot (p (i.succAbove (j.succAbove k))))
        (fourthRoot (p i)) (fourthRoot (p (i.succAbove j))) d := by
    rw [Fin.sum_univ_succAbove (fun k => fourthRoot (p k) ^ d) i,
      Fin.sum_univ_succAbove (fun k => fourthRoot (p (i.succAbove k)) ^ d) j]
    simp only [moment, add_assoc]
  simp only [spectralRatio, pairRatio, h, Nat.cast_add, Nat.cast_ofNat]

private theorem spectralRatio_strict_mix_ordered {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ k, 0 < p k) (i j : Fin n) (hij : p j < p i) {w : ℝ}
    (hw : 0 < w) (hw₁ : w < 1) :
    spectralRatio p < spectralRatio ((1 - w) • p + w • (p ∘ Equiv.swap i j)) := by
  have hne : j ≠ i := fun h => (h ▸ hij).false
  have hn : 2 ≤ n := by
    have hiv := i.isLt
    have hjv := j.isLt
    have hv : j.val ≠ i.val := fun h => hne (Fin.ext h)
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne
  let j := i.succAbove j'
  let q : Fin (m + 2) → ℝ := (1 - w) • p + w • (p ∘ Equiv.swap i j)
  have hfixed (k : Fin m) : q (i.succAbove (j'.succAbove k)) =
      p (i.succAbove (j'.succAbove k)) := by
    have hki := i.succAbove_ne (j'.succAbove k)
    have hkj : i.succAbove (j'.succAbove k) ≠ j :=
      i.succAbove_right_injective.ne (j'.succAbove_ne k)
    simp [q, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
    ring
  rw [spectralRatio_eq_pairRatio p i j', spectralRatio_eq_pairRatio q i j']
  simp only [hfixed]
  simpa [q, j, Function.comp_apply] using
    pairRatio_strict_mix (fun k => fourthRoot (p (i.succAbove (j'.succAbove k))))
      (fun k => (Real.rpow_pos_of_pos (hp _) _).le) (hp j) hij hw hw₁

/-- Mixing any two different positive entries with an interior weight increases the ratio. -/
theorem spectralRatio_strict_mix {n : ℕ} (p : Fin n → ℝ) (hp : ∀ k, 0 < p k)
    (i j : Fin n) (hij : p i ≠ p j) {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) :
    spectralRatio p < spectralRatio ((1 - w) • p + w • (p ∘ Equiv.swap i j)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [Equiv.swap_comm]
    exact spectralRatio_strict_mix_ordered p hp j i h hw hw₁
  · exact spectralRatio_strict_mix_ordered p hp i j h hw hw₁

private theorem step_comparison {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    (h : IsTTransform p q) :
    spectralRatio p < spectralRatio q ∨ ∃ π : Equiv.Perm (Fin n), q = p ∘ π := by
  rcases h with ⟨i, j, w, hw₀, hw₁, rfl⟩
  by_cases h₀ : w = 0
  · exact Or.inr ⟨Equiv.refl _, by simp [h₀]⟩
  by_cases h₁ : w = 1
  · exact Or.inr ⟨Equiv.swap i j, by simp [h₁]⟩
  by_cases he : p i = p j
  · right
    have hs : p ∘ Equiv.swap i j = p := by
      funext k
      by_cases hi : k = i
      · simp [Function.comp_apply, hi, he]
      by_cases hj : k = j
      · simp [Function.comp_apply, hj, he]
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
    refine ⟨Equiv.refl _, ?_⟩
    rw [hs]
    ext k
    simp
    ring
  · exact Or.inl (spectralRatio_strict_mix p hp i j he
      (lt_of_le_of_ne hw₀ (Ne.symm h₀)) (lt_of_le_of_ne hw₁ h₁))

private theorem step_positive {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    (h : IsTTransform p q) : ∀ k, 0 < q k := by
  rcases h with ⟨i, j, w, hw₀, hw₁, rfl⟩
  intro k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  by_cases hw : w = 0
  · simpa [hw] using hp k
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw₁) (hp k).le)
      (mul_pos (lt_of_le_of_ne hw₀ (Ne.symm hw)) (hp (Equiv.swap i j k)))

/-- Starting from a positive vector, a T-transform chain increases the ratio, with equality
exactly for permutations. -/
theorem spectralRatio_chain {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ k, 0 < p k) (h : Relation.ReflTransGen IsTTransform p q) :
    spectralRatio p ≤ spectralRatio q ∧
      (spectralRatio p = spectralRatio q ↔ ∃ π : Equiv.Perm (Fin n), q = p ∘ π) := by
  have chain : (∀ k, 0 < q k) ∧
      (spectralRatio p < spectralRatio q ∨ ∃ π : Equiv.Perm (Fin n), q = p ∘ π) := by
    induction h with
    | refl => exact ⟨hp, Or.inr ⟨Equiv.refl _, rfl⟩⟩
    | tail _ ht ih =>
      refine ⟨step_positive ih.1 ht, ?_⟩
      rcases ih.2 with hlt | ⟨π, hπ⟩ <;> rcases step_comparison ih.1 ht with hq | ⟨σ, hσ⟩
      · exact Or.inl (hlt.trans hq)
      · exact Or.inl (by simpa only [hσ, spectralRatio_perm] using hlt)
      · exact Or.inl (by simpa only [hπ, spectralRatio_perm] using hq)
      · exact Or.inr ⟨σ.trans π, by rw [hσ, hπ]; rfl⟩
  have hperm : (∃ π : Equiv.Perm (Fin n), q = p ∘ π) → spectralRatio p = spectralRatio q := by
    rintro ⟨π, rfl⟩
    exact (spectralRatio_perm p π).symm
  rcases chain.2 with hlt | he
  · exact ⟨hlt.le, ⟨fun heq => (hlt.ne heq).elim, hperm⟩⟩
  · exact ⟨(hperm he).le, ⟨fun _ => he, hperm⟩⟩

end
end D5.S3.Geometry.AlphaGeometry.FourthRootSpectralMonotonicity
