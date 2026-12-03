/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/DimTenBound
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The six-shore cover gives the diameter-one Jung radius bound in dimension ten. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.BalancedReduction
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.DimTenCover
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.TwoGroupClamping

/-! # The ambient Jung upper bound in dimension ten -/

namespace SimpleGraph.L1JungGap

open scoped BigOperators
open LpHullGap (signDot)

private theorem loss_cap {lam t E B : ℝ} (ht : 1 / 14 < t) (hlam : lam < 1 / 28)
    (hB : 0 ≤ B) (hE : E ≤ B * lam) : E / (2 * t) ≤ B / 4 := by
  apply (div_le_iff₀ (by linarith : 0 < 2 * t)).mpr
  have h := mul_le_mul_of_nonneg_left (show lam ≤ t / 2 by linarith) hB
  linarith

private theorem dimTen_covered (R : ℝ) (C : Contacts 10 11 R)
    (hshore : ∀ k, (C.shore k true).card = 5)
    (hcover : ∀ i, ∃ k, i ∈ C.shore k true) (hlarge : 25 / 28 < R) : False := by
  classical
  let u := 1 - R
  let ε (i : Fin 11) := u - C.weight i
  let lam := 5 * u - 1 / 2
  let t := u - lam
  have hu : u < 3 / 28 := by dsimp [u]; linarith
  have hε (i : Fin 11) : 0 ≤ ε i := sub_nonneg.mpr (C.weight_le_deficit i)
  have hsum (k : Fin 10) : ∑ i ∈ C.shore k true, ε i = lam := by
    simpa [ε, lam, u] using C.shore_deficit_sum k true (hshore k)
  have htotal : ∑ i, ε i = 11 * u - 1 := by
    simp only [ε, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, C.weight_sum]
  have hlamlt : lam < 1 / 28 := by dsimp [lam]; linarith
  have ht : 1 / 14 < t := by dsimp [t, lam]; linarith
  have hεlam (i : Fin 11) : ε i ≤ lam := by
    obtain ⟨k, hk⟩ := hcover i
    rw [← hsum k]
    exact Finset.single_le_sum (fun j _ => hε j) hk
  have hlam : 0 < lam := by
    by_contra! h
    have hz (i : Fin 11) : ε i = 0 := le_antisymm ((hεlam i).trans h) (hε i)
    have hzero : lam = 0 := by
      rw [← hsum 0]
      simp [hz]
    have hsumzero : 11 * u - 1 = 0 := by rw [← htotal]; simp [hz]
    dsimp [lam] at hzero
    linarith
  let x (i : Fin 11) := ε i / lam
  have hx (i : Fin 11) : 0 ≤ x i := div_nonneg (hε i) hlam.le
  have hm (k : Fin 10) : ∑ i ∈ C.shore k true, x i = 1 := by
    simp only [x, ← Finset.sum_div, hsum, div_self hlam.ne']
  have htx : 5 < ∑ i, x i := by
    simp only [x, ← Finset.sum_div, htotal]
    apply (lt_div_iff₀ hlam).mpr
    dsimp [lam]
    linarith
  have hsep (i j : Fin 11) (h : ∀ k, i ∈ C.shore k true ↔ j ∈ C.shore k true) : i = j := by
    apply C.signs_injective
    funext k
    have hk := h k
    simp only [Contacts.shore, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    cases hi : C.sign i k <;> cases hj : C.sign j k <;> simp_all
  obtain ⟨A, hA, hmiss⟩ := exists_small_shore_test_group (fun k => C.shore k true) x
    (by simp) hshore hcover hsep hx hm htx
  have hweight (i : Fin 11) : t ≤ C.weight i := by have := hεlam i; dsimp [t, ε] at *; linarith
  have hslack (j : Fin 11) : ∑ i ∈ Finset.univ.erase j,
      C.weight i * (1 - signDot (C.sign i) (fun k => C.site i k - C.site j k)) = ε j :=
    C.slack_identity j
  have hfilter (k : Fin 10) :
      (A.filter fun i => C.sign i k = false) = A \ C.shore k true := by
    ext i
    simp only [Contacts.shore, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    cases C.sign i k <;> simp
  have hc : 0 < t := by linarith
  let E := ∑ i ∈ A, ε i
  have hE (B : ℝ) (hB : ∑ i ∈ A, x i ≤ B) : E ≤ B * lam := by
    apply (div_le_iff₀ hlam).mp
    simpa only [E, x, Finset.sum_div] using hB
  have hclamp (m : ℕ) (hm : A.card = m) (ρ : ℝ) (hρ : 0 ≤ ρ)
      (hr : ρ * ((m : ℝ) - 1) ≤ ((m : ℝ) - 1) * 5 + (6 - m)) :
      (m : ℝ) * (11 - m) ≥ ρ * ((m : ℝ) * (m - 1) / 2 - E / (2 * t)) -
        ((m : ℝ) - 1) * (E / (2 * t)) := by
    have hc := two_group_clamping (h := 5) C.site C.sign C.weight ε A
      (by simp) hshore C.sign_agrees C.diameter (t := t) hc hweight hslack hρ (by
        intro k
        dsimp only
        rw [hfilter, hm]
        intro hp _
        have h1 : (A \ C.shore k true).card = 1 := by
          have hn : 0 < (A \ C.shore k true).card := by exact_mod_cast hp
          have := hmiss k
          omega
        simpa only [h1, Nat.cast_ofNat, Nat.cast_one, mul_one, one_mul, show (5 : ℝ) + 1 - 1 = 5 by norm_num,
          show ∀ a : ℝ, 5 - a + 1 = 6 - a from fun a => by ring] using hr)
    simpa only [hm, E, Nat.cast_ofNat, show (2 : ℝ) * 5 + 1 = 11 by norm_num] using hc
  rcases hA with ⟨hm, hm'⟩ | ⟨hm, hm'⟩
  · have hh := hclamp 5 hm (21 / 4) (by norm_num) (by norm_num)
    have he := loss_cap ht hlamlt (B := 2) (by norm_num) (hE 2 hm')
    norm_num at hh he
    linarith
  · have hh := hclamp 4 hm (17 / 3) (by norm_num) (by norm_num)
    have he := loss_cap ht hlamlt (B := 1) (by norm_num) (hE 1 hm')
    norm_num at hh he
    linarith

/-- In dimension ten a diameter-one finite cloud admits an ambient ball of radius `25/28`. -/
theorem finiteJungBound_ten : FiniteJungBound 10 (25 / 28) := by
  intro s hs hdiam
  obtain ⟨c, n, hn, hcard, ⟨C⟩⟩ := exists_contacts s hs hdiam
  refine ⟨c, (finiteRadius_le_iff s hs c _).mp ?_⟩
  by_contra! hlarge
  let R := finiteRadius s hs c
  have hSh : ∀ k b, 5 ≤ (C.shore k b).card := by
    intro k b
    refine C.shore_card_ge (h := 5) ?_ hn k b
    change (5 - 1 : ℝ) * (1 - R) < 1 / 2
    linarith
  have nmin : 10 ≤ n := by
    have h := C.shore_card_add 0
    have h1 := hSh 0 true
    have h2 := hSh 0 false
    omega
  have hn' : n = 10 ∨ n = 11 := by omega
  rcases hn' with hn10 | hn11
  · have hbal (k : Fin 10) : (C.shore k true).card = 5 := by
      have h := C.shore_card_add k
      have h1 := hSh k true
      have h2 := hSh k false
      omega
    have hb := C.radius_le_balanced (h := 5) (by decide) (by decide) (by norm_num) hn10 hbal
    exact (hb.trans_lt (by norm_num)).not_gt hlarge
  · obtain ⟨C', hsmall⟩ := C.exists_small_positive_shores (h := 5) hn11 hSh
    by_cases hcv : ∀ i, ∃ k, i ∈ C'.shore k true
    · subst n
      exact dimTen_covered R C' hsmall hcv hlarge
    · push Not at hcv
      obtain ⟨i, hi⟩ := hcv
      have hb := C'.radius_le_balanced_after_erase (h := 5)
        (by decide) (by decide) (by norm_num) hn11 hsmall i hi
      exact (hb.trans_lt (by norm_num)).not_gt hlarge

end SimpleGraph.L1JungGap
