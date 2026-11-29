/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenAnchors
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The dimension-seven band objective gives 28 anchors with controlled errors. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.BandSelection
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenAnchorRank
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenMoments

/-! # Weighted anchor selection at dimension seven -/

namespace KLLChordalGap

open Finset
open scoped BigOperators
open _root_.D5.S3.Quantum.Semigroups.WuQuarticGraph (simplex positiveSupport)

private noncomputable def band7 (t : ℝ) : ℝ :=
  if |t - 1 / 3| ≤ (11 / 250 : ℝ) then 1 - (250 / 11 : ℝ) ^ 2 * (t - 1 / 3) ^ 2 else 0

private theorem band7_one : band7 1 = 0 := by norm_num [band7, abs_of_nonneg]

private theorem abs_dot_comm {d : ℕ} (u v : Fin d → ℝ) : |dot u v| = |dot v u| := by
  congr 1
  simp only [dot, mul_comm]

/-- Near-maximizing spherical data select a clique of 28 positively weighted anchors,
with a bound on the weighted squared correlation errors and on the anchor row energies. -/
theorem exists_seven_anchors {I : Type*} [Fintype I] [DecidableEq I] (u : I → Fin 7 → ℝ) (ν : I → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : (∑ i, ν i)^2 ≤ 7)
    (h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1)
    (hnear : kllBound 7 - 1 / (4800 : ℝ)^2 ≤
      ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) :
    let τ := fun i => ν i / (∑ j, ν j)
    ∃ (U : Finset I) (p : I → ℝ), U.card = 28 ∧ p ∈ simplex I ∧
      U = positiveSupport p ∧
      (∀ i ∈ U, 3 / 100 ≤ p i) ∧
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j →
        abs (|dot (u i) (u j)| - 1 / 3) ≤ (11 / 250 : ℝ)) ∧
      ((250 / 11 : ℝ)^2 * (∑ i ∈ U, ∑ j ∈ U.erase i,
          p i * p j * (|dot (u i) (u j)| - 1 / 3)^2) +
        2450 * (∑ i ∈ U, p i * (∑ j, τ j * kllQ 7 |dot (u i) (u j)|))) ≤
        1 / 39000 := by
  classical
  dsimp only
  let σ : ℝ := ∑ i, ν i
  let τ : I → ℝ := fun i => ν i / σ
  let t : I → I → ℝ := fun i j => |dot (u i) (u j)|
  let E : I → ℝ := fun i => ∑ j, τ j * kllQ 7 (t i j)
  let F : I → I → ℝ := fun i j => band7 (t i j)
  have h7 := seven_band_energy u ν hν hu h0 h2 hnear
  dsimp only at h7
  have hσ2 : 699 / 100 ≤ σ^2 := h7.1
  have hσ : 0 < σ := by
    have hn : 0 ≤ σ := sum_nonneg fun i _ => hν i
    by_contra! h
    have : σ = 0 := le_antisymm h hn
    rw [this] at hσ2
    norm_num at hσ2
  have hτ : τ ∈ simplex I := by
    refine ⟨fun i => div_nonneg (hν i) hσ.le, ?_⟩
    simp [τ, ← sum_div, σ, hσ.ne']
  have ht (i j : I) : 0 ≤ t i j ∧ t i j ≤ 1 :=
    ⟨abs_nonneg _, dot_abs_le_one _ _ (hu i) (hu j)⟩
  have hF (i j : I) : F i j = F j i := by simp [F, t, abs_dot_comm]
  have hdiag (i : I) : F i i = 0 := by simp [F, t, hu, band7_one]
  have hpen (i : I) : 0 ≤ E i := sum_nonneg fun j _ =>
    mul_nonneg (hτ.1 j) (kllQ_nonneg 7 (ht i j).1 (ht i j).2)
  have hlocal :=
    sum_le_sum (s := (univ : Finset I)) fun i _ =>
      sum_le_sum (s := (univ : Finset I)) fun j _ => mul_le_mul_of_nonneg_left
        (seven_band_pointwise (t i j) (ht i j).1 (ht i j).2)
        (mul_nonneg (hτ.1 i) (hτ.1 j))
  have hmass : (∑ i, ∑ j, τ i * τ j) = 1 := by
    simp only [← mul_sum, hτ.2, mul_one]
  have hτenergy :
      (∑ i, ∑ j, τ i * τ j * (loc7 (t i j) + 4050 * kllQ 7 (t i j))) ≤
      1 / 28 + 1 / 39000 := by
    simp_rw [τ, div_mul_div_comm, div_mul_eq_mul_div, ← sum_div]
    rw [← pow_two, div_le_iff₀ (sq_pos_of_pos hσ)]
    change (∑ i, ∑ j, ν i * ν j * (loc7 (t i j) + 4050 * kllQ 7 (t i j))) ≤ _
    have hbound := h7.2
    change _ ≤ σ^2 / 28 + (4050 : ℝ) / 4800^2 at hbound
    exact hbound.trans (by linarith only [hσ2])
  have hinit : bandObjective F (fun i => 2450 * E i) τ ≤ 1 / 28 + 1 / 39000 := by
    unfold bandObjective
    change 1 - (∑ i, ∑ j, τ i * τ j * F i j) + ∑ i, τ i * (2450 * E i) ≤ _
    have hlocal' : 1 - (∑ i, ∑ j, τ i * τ j * F i j) ≤
        (∑ i, ∑ j, τ i * τ j * loc7 (t i j)) +
          1600 * (∑ i, ∑ j, τ i * τ j * kllQ 7 (t i j)) := by
      change (∑ i, ∑ j, τ i * τ j * (1 - F i j)) ≤ _ at hlocal
      simp only [mul_sub, sum_sub_distrib, mul_one, hmass, mul_add, sum_add_distrib] at hlocal
      refine hlocal.trans_eq ?_
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    have hpen' : (∑ i, τ i * (2450 * E i)) =
        2450 * (∑ i, ∑ j, τ i * τ j * kllQ 7 (t i j)) := by
      unfold E
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have henergy' : (∑ i, ∑ j, τ i * τ j * (loc7 (t i j) + 4050 * kllQ 7 (t i j))) =
        (∑ i, ∑ j, τ i * τ j * loc7 (t i j)) +
          4050 * (∑ i, ∑ j, τ i * τ j * kllQ 7 (t i j)) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [hpen']
    rw [henergy'] at hτenergy
    linarith only [hlocal', hτenergy]
  obtain ⟨p, hp, hminimum, hsupport⟩ := band_objective_clique_support F
    (fun i => 2450 * E i) τ hF hdiag hτ
  let U := positiveSupport p
  have hband (i : I) (hi : i ∈ U) (j : I) (hj : j ∈ U) (hij : i ≠ j) :
      abs (t i j - 1 / 3) ≤ (11 / 250 : ℝ) := by
    by_contra! h
    exact hsupport i hi j hj hij (by
      change band7 (t i j) = 0
      rw [band7, ite_eq_right (not_le.mpr h)])
  have hcard : U.card ≤ 28 := by
    have h := seven_anchor_card_le (fun i : U => u i) (fun i => hu i)
      (fun i j hij => hband i i.property j j.property (fun he => hij (Subtype.ext he)))
    simpa using h
  have hzero (i : I) (hi : i ∉ U) : p i = 0 := by
    have hh : ¬ 0 < p i := by simpa [U, positiveSupport] using hi
    exact le_antisymm (le_of_not_gt hh) (hp.1 i)
  have hsum (f : I → ℝ) : ∑ i ∈ U, p i * f i = ∑ i, p i * f i :=
    sum_subset (subset_univ _) (fun i _ hi => by rw [hzero i hi, zero_mul])
  have hp₁ : ∑ i ∈ U, p i = 1 := by simpa [hp.2] using hsum (fun _ => 1)
  have hqsplit (i : I) (hi : i ∈ U) :
      (∑ j ∈ U, p j * (1 - F i j)) =
        p i + (250 / 11 : ℝ)^2 * ∑ j ∈ U.erase i, p j * (t i j - 1 / 3)^2 := by
    rw [← sum_erase_add U (fun j => p j * (1 - F i j)) hi]
    simp only [hdiag, sub_zero, mul_one]
    rw [add_comm, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have h := hband i hi j (mem_of_mem_erase hj) (Ne.symm (ne_of_mem_erase hj))
    change p j * (1 - band7 (t i j)) = _
    rw [band7, ite_eq_left h]
    ring
  let A : ℝ := (250 / 11 : ℝ)^2 * ∑ i ∈ U, ∑ j ∈ U.erase i,
    p i * p j * (t i j - 1 / 3)^2
  let B : ℝ := 2450 * ∑ i ∈ U, p i * E i
  have hobj : bandObjective F (fun i => 2450 * E i) p =
      (∑ i ∈ U, p i^2) + A + B := by
    unfold bandObjective
    have hpenSum := (hsum E).symm
    have hFsum : (∑ i, ∑ j, p i * p j * F i j) =
        ∑ i ∈ U, p i * ∑ j ∈ U, p j * F i j := by
      simp_rw [mul_assoc, ← mul_sum, ← hsum]
    rw [hFsum]
    have hpairs : (∑ i ∈ U, p i * ∑ j ∈ U, p j * (1 - F i j)) =
        1 - ∑ i ∈ U, p i * ∑ j ∈ U, p j * F i j := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hp₁]
    rw [← hpairs]
    have hterm (i : I) (hi : i ∈ U) :
        p i * ∑ j ∈ U, p j * (1 - F i j) = p i^2 +
        (250 / 11 : ℝ)^2 * ∑ j ∈ U.erase i, p i * p j * (t i j - 1/3)^2 := by
      rw [hqsplit i hi, mul_add]
      congr 1
      · ring
      · simp only [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
    have he : (∑ i, p i * (2450 * E i)) = B := by
      dsimp only [B]
      rw [← hpenSum, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [he]
  have hA : 0 ≤ A := by
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity [hp.1 i, hp.1 j]
  have hB : 0 ≤ B := by
    apply mul_nonneg (by norm_num)
    exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hpen i)
  have hupper := hminimum.trans hinit
  rw [hobj] at hupper
  have hcs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) p
  simp only [one_mul, hp₁, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ i ∈ U, p i^2) ≤ 1 / 28 + 1 / 39000 := by linarith
  have hcard' : U.card = 28 := by
    by_contra h
    have h27 : (U.card : ℝ) ≤ 27 := by exact_mod_cast (show U.card ≤ 27 by omega)
    have hs : 0 ≤ ∑ i ∈ U, p i^2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h27 hs]
  have hlow : 1 / 28 ≤ ∑ i ∈ U, p i^2 := by rw [hcard'] at hcs; norm_num at hcs; linarith
  have hvar : (∑ i ∈ U, (p i - 1/28)^2) ≤ (1 : ℝ) / 39000 := by
    simp_rw [show ∀ x : ℝ, (x - 1/28)^2 = x^2 - (1/14)*x + 1/784 by intro; ring]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hp₁, sum_const, hcard',
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  have hpmin (i : I) (hi : i ∈ U) : 3 / 100 ≤ p i := by
    have hsingle := (single_le_sum (fun j _ => sq_nonneg (p j - 1/28)) hi).trans hvar
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 3/100 - p i by linarith)
      (show 0 ≤ 1/28 - p i by linarith)]
  refine ⟨U, p, hcard', hp, rfl, hpmin, hband, ?_⟩
  change A + B ≤ 1 / 39000
  linarith only [hupper, hlow]

end KLLChordalGap
