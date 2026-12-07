/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNegativity
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNegativity
   mirror-E: none(waiver:kernel-checked-coupling)
   anchors: []
   utility: none
   digest: Sharp Bell-weight negativity bound for equal Pauli marginals. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts

/-! Omega original.
A sharp bound on the Bell weights attainable from equal Pauli marginals.
-/

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity

open Convexity PauliCouplingCuts

private abbrev Law := StdSimplex ℝ (Fin 4)
private abbrev JointTable := Matrix (Fin 4) (Fin 4) ℝ

private theorem identity_lower (P Q : Law) (M : JointTable)
    (h : IsCoupling P.weights Q.weights M) (i : Fin 4) :
    2 * P.weights i - 1 ≤ Q.weights 0 := by
  obtain ⟨hn, hr, hc, hxor⟩ := h
  have hzero (j : Fin 4) : j ^^^ 0 = j := by fin_cases j <;> rfl
  have hdiag : (∑ a : Fin 4, M a a) = Q.weights 0 := by
    simpa only [hzero] using hxor 0
  have hDiagonalEntry : M i i ≤ Q.weights 0 := by
    rw [← hdiag]
    exact Finset.single_le_sum (fun a _ => hn a a) (Finset.mem_univ i)
  let other := (Finset.univ : Finset (Fin 4)).erase i
  have split (f : Fin 4 → ℝ) : (∑ a ∈ other, f a) + f i = ∑ a, f a :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hrow : (∑ b ∈ other, M i b) + M i i = P.weights i :=
    (split (M i)).trans (hr i)
  have hcol : (∑ a ∈ other, M a i) + M i i = P.weights i :=
    (split (fun a => M a i)).trans (hc i)
  have hTotal : (∑ a : Fin 4, ∑ b : Fin 4, M a b) = 1 := by
    simpa only [hr] using P.total_of_fintype
  have hOutside : 0 ≤ ∑ a ∈ other, ∑ b ∈ other, M a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hn a b
  have hDecomp :
      (∑ a ∈ other, ∑ b ∈ other, M a b) + (∑ a ∈ other, M a i) +
        ((∑ b ∈ other, M i b) + M i i) = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [split]
    exact hTotal
  linarith

private theorem exists_identity_dominant (P : Law) (i : Fin 4)
    (hmax : ∀ j, P.weights j ≤ P.weights i) :
    ∃ (Q : Law) (M : JointTable), IsCoupling P.weights Q.weights M ∧
      Q.weights 0 = max (1/2) (2 * P.weights i - 1) ∧
      ∀ k, Q.weights k ≤ Q.weights 0 := by
  let p : Fin 4 → ℝ := P.weights
  have hp (k : Fin 4) : 0 ≤ p k := P.nonneg k
  have hpSum : p 0 + p 1 + p 2 + p 3 = 1 := by
    simpa only [Fin.sum_univ_four] using P.total_of_fintype
  have hmlo : 1/4 ≤ p i := by
    change ∀ j, p j ≤ p i at hmax
    linarith [hmax 0, hmax 1, hmax 2, hmax 3]
  have hmhi : p i ≤ 1 := by
    have h : p i ≤ ∑ j : Fin 4, p j :=
      Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    rw [Fin.sum_univ_four, hpSum] at h
    exact h
  let s : ℝ := min (1/4) (1 - p i)
  have hslo : 0 ≤ s := le_min (by norm_num) (by linarith)
  have hshi : s ≤ 1/4 := min_le_left _ _
  have hsrest : s ≤ 1 - p i := min_le_right _ _
  have hsm : s ≤ p i := le_trans hshi hmlo
  let scale : ℝ := if p i = 1 then 0 else s / (1 - p i)
  have hscale : 0 ≤ scale ∧ scale ≤ 1 ∧ scale * (1 - p i) = s := by
    by_cases hi : p i = 1
    · have hs : s = 0 := by simp [s, hi]
      simp [scale, hi, hs]
    · have hrest : 0 < 1 - p i := by
        have := lt_of_le_of_ne hmhi hi
        linarith
      simp only [scale, ite_eq_right hi]
      exact ⟨div_nonneg hslo hrest.le, (div_le_one hrest).2 hsrest,
        div_mul_cancel₀ _ hrest.ne'⟩
  let r (k : Fin 4) : ℝ := scale * p k
  have hr0 (k : Fin 4) : 0 ≤ r k := mul_nonneg hscale.1 (hp k)
  have hrp (k : Fin 4) : r k ≤ p k := by
    simpa [r] using mul_le_mul_of_nonneg_right hscale.2.1 (hp k)
  have hrSum : r 0 + r 1 + r 2 + r 3 - r i = s := by
    dsimp only [r]
    linear_combination scale * hpSum + hscale.2.2
  let q (k : Fin 4) : ℝ := if k = 0 then 1 - 2*s else 2 * r (i ^^^ k)
  have hq0 : q 0 = 1 - 2*s := by simp [q]
  have hqNonneg (k : Fin 4) : 0 ≤ q k := by
    by_cases hk : k = 0
    · simpa [q, hk] using (show 0 ≤ 1 - 2*s by linarith)
    · simp only [q, ite_eq_right hk]
      exact mul_nonneg (by norm_num) (hr0 _)
  have hqSum : q 0 + q 1 + q 2 + q 3 = 1 := by
    rw [hq0]
    change 1 - 2*s + 2 * r (i ^^^ 1) + 2 * r (i ^^^ 2) + 2 * r (i ^^^ 3) = 1
    fin_cases i <;> dsimp [Fin.xor] at * <;> linarith
  obtain ⟨Q, hQ⟩ : q ∈ Set.range (fun t : Law => (t.weights : Fin 4 → ℝ)) := by
    rw [StdSimplex.range_toFun_comp_weights]
    refine ⟨?_, ?_⟩
    · simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hqNonneg
    · simpa only [Set.mem_ofPred_eq, Fin.sum_univ_four] using hqSum
  have hQk (k : Fin 4) : Q.weights k = q k := congrFun hQ k
  have hCuts (k : Fin 4) (hk : k ≠ 0) :
      1 - q 0 - q k ≤ 2 * min (p 0 + p k) (1 - p 0 - p k) := by
    rw [hq0]
    simp only [q, ite_eq_right hk]
    suffices
        1 - (1 - 2*s) - 2 * r (i ^^^ k) ≤ 2 * (p 0 + p k) ∧
        1 - (1 - 2*s) - 2 * r (i ^^^ k) ≤ 2 * (1 - p 0 - p k) by
      rcases le_total (p 0 + p k) (1 - p 0 - p k) with h | h
      · simpa only [min_eq_left h] using this.1
      · simpa only [min_eq_right h] using this.2
    -- The crossing mass fits both sides of the cut. On the side containing i,
    -- it is at most twice s. On the other side, use the scaled leaf weights.
    have hz0 := hr0 0
    have hz1 := hr0 1
    have hz2 := hr0 2
    have hz3 := hr0 3
    have hbound0 := hrp 0
    have hbound1 := hrp 1
    have hbound2 := hrp 2
    have hbound3 := hrp 3
    fin_cases i <;> fin_cases k <;> norm_num at hk <;>
      dsimp [Fin.xor] at * <;> constructor <;> linarith [hp 0, hp 1, hp 2, hp 3]

  obtain ⟨M, hM⟩ := (exists_coupling_iff P Q).2 (by
    intro k hk
    simpa only [hQk] using hCuts k hk)
  refine ⟨Q, M, hM, ?_, ?_⟩
  · rw [hQk, hq0]
    dsimp only [s]
    by_cases hi : p i ≤ 3/4
    · rw [min_eq_left (by linarith), max_eq_left (by change 2 * p i - 1 ≤ 1 / 2; linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_right (by change 1 / 2 ≤ 2 * p i - 1; linarith)]
      ring
  · intro k
    rw [hQk, hQk, hq0]
    have h1 := hqNonneg 1
    have h2 := hqNonneg 2
    have h3 := hqNonneg 3
    rw [hq0] at hqSum
    fin_cases k
    · change q 0 ≤ _
      rw [hq0]
    · change q 1 ≤ _
      linarith
    · change q 2 ≤ _
      linarith
    · change q 3 ≤ _
      linarith

/-- The universal lower bound and a dominant identity weight attaining the negativity bound. -/
private theorem sharp_coupling_certificate (P : Law) (i : Fin 4)
    (hmax : ∀ j, P.weights j ≤ P.weights i) :
    (∀ (Q : Law) (M : JointTable), IsCoupling P.weights Q.weights M →
      2 * P.weights i - 1 ≤ Q.weights 0) ∧
    ∃ (Q : Law) (M : JointTable), IsCoupling P.weights Q.weights M ∧
      Q.weights 0 = max (1/2) (2 * P.weights i - 1) ∧
      ∀ k, Q.weights k ≤ Q.weights 0 :=
  ⟨fun Q M h => identity_lower P Q M h i, exists_identity_dominant P i hmax⟩

/-- The minimum of the Bell-diagonal negativity expressed in terms of the Bell weights. -/
theorem minimum_bell_weight_negativity (P : Law) (i : Fin 4)
    (hmax : ∀ j, P.weights j ≤ P.weights i) :
    let negativity (Q : Law) :=
      max 0 (Finset.univ.sup' Finset.univ_nonempty (fun k => Q.weights k) - 1/2)
    let optimum := max 0 (2 * P.weights i - 3/2)
    (∀ (Q : Law) (M : JointTable), IsCoupling P.weights Q.weights M →
      optimum ≤ negativity Q) ∧
    ∃ (Q : Law) (M : JointTable), IsCoupling P.weights Q.weights M ∧
      negativity Q = optimum := by
  dsimp only
  obtain ⟨lower, Q, M, hM, hzero, hdominant⟩ := sharp_coupling_certificate P i hmax
  refine ⟨?_, Q, M, hM, ?_⟩
  · intro Q' M' hM'
    have hsup : Q'.weights 0 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k => Q'.weights k) :=
      Finset.le_sup' _ (Finset.mem_univ 0)
    have hbound := lower Q' M' hM'
    exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k => Q.weights k) =
        Q.weights 0 := le_antisymm
          (Finset.sup'_le _ _ (fun k _ => hdominant k)) (Finset.le_sup' _ (Finset.mem_univ 0))
    rw [hsup, hzero]
    have hshift :
        max (1/2) (2 * P.weights i - 1) - 1/2 = max 0 (2 * P.weights i - 3/2) := by
      by_cases hi : 2 * P.weights i - 1 ≤ 1/2
      · rw [max_eq_left hi, max_eq_left (by linarith)]
        ring
      · rw [max_eq_right (by linarith : (1:ℝ)/2 ≤ 2 * P.weights i - 1),
          max_eq_right (by linarith : (0:ℝ) ≤ 2 * P.weights i - 3 / 2)]
        ring
    rw [hshift, max_eq_right (le_max_left _ _)]

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity
