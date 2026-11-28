/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedWordTransfer
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quantitative word-core dual-flow transfer. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedDualFlow
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedWordCopyGraph
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedWordMoments
import Mathlib.Tactic.FieldSimp

/-! # Quantitative transfer from pinned flows to word-core copies -/

open scoped BigOperators

namespace SimpleGraph.PinnedWordCopy

open ChordalResidualExtension (Skew residual)
open PinnedFlow

variable {A B X W : Type*} [Fintype A] [Nonempty A] [Fintype B]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

private theorem sum_lines (F : A → Word A (n + 1) → ℝ) :
    (∑ l : Line A n, ∑ a : A, F a (lineWord l a)) =
      ∑ k : Fin (n + 1), ∑ w : Word A (n + 1), F (w k) w := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => A) k
  calc
    _ = ∑ aw : A × Word A n, F ((e aw) k) (e aw) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
      simp [e, lineWord, Fin.insertNthEquiv]
    _ = _ := e.sum_comp (fun w => F (w k) w)

private theorem core_potential_bound {G : SimpleGraph W} (g : W → W → X)
    (core : Word A (n + 1) ↪ W)
    (hcore : ∀ w v, w ≠ v → G.Adj (core w) (core v))
    (hg : ∀ w v, ‖g (core w) (core v)‖ ≤ 1)
    (u : W → X) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ i j, G.Adj i j → ‖residual g u i j‖ ≤ R) (w o : Word A (n + 1)) :
    ‖u (core w) - u (core o)‖ ≤ 1 + R := by
  classical
  by_cases h : w = o
  · subst o
    rw [sub_self, norm_zero]
    linarith
  have he : u (core w) - u (core o) =
      residual g u (core w) (core o) - g (core w) (core o) := by
    unfold ChordalResidualExtension.residual
    abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [hu _ _ (hcore _ _ h), hg w o])

/-- Averaging the pinned-flow inequality across the coordinate lines yields
a lower bound on every admissible residual cap on the copied graph. -/
theorem residual_cap_ge_pinned_flow
    {T : SimpleGraph (A ⊕ B)} {G : SimpleGraph W}
    (g₀ : (A ⊕ B) → (A ⊕ B) → X) (g : W → W → X)
    (core : Word A (n + 1) ↪ W) (copy : Line A n → (A ⊕ B) → W)
    (hcopy₀ : ∀ l a, copy l (Sum.inl a) = core (lineWord l a))
    (hcore : ∀ w v, w ≠ v → G.Adj (core w) (core v))
    (hcoregain : ∀ w v, ‖g (core w) (core v)‖ ≤ 1)
    (φ : (A ⊕ B) → (A ⊕ B) → Dual X) (hφ : Skew φ)
    (hS : ∀ a b, φ (Sum.inl a) (Sum.inl b) = 0)
    (hzero : ∀ b, divergence φ (Sum.inr b) = 0)
    (hcopy : ∀ l i j, φ i j ≠ 0 →
       T.Adj i j ∧ G.Adj (copy l i) (copy l j) ∧ g (copy l i) (copy l j) = g₀ i j)
    (hM : 0 < mass φ)
    (u : W → X) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ i j, G.Adj i j → ‖residual g u i j‖ ≤ R) :
    (pairing φ g₀ - mass φ * Real.sqrt (((Fintype.card A : ℝ) - 1) / (n + 1))) /
      (mass φ + mass φ * Real.sqrt (((Fintype.card A : ℝ) - 1) / (n + 1))) ≤ R := by
  classical
  let p (a : A) := divergence φ (Sum.inl a)
  let o : Word A (n + 1) := Classical.arbitrary _
  let s : ℝ := Fintype.card A
  let L : ℝ := n + 1
  let N := pairing φ g₀
  let M := mass φ
  let e := Real.sqrt ((s - 1) / L)
  have hs : 0 < s := by
    dsimp only [s]
    exact_mod_cast Fintype.card_pos (α := A)
  have hsL : 0 < L := by dsimp [L]; positivity
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hNR : ∀ l, N + ∑ a, p a (u (copy l (Sum.inl a))) ≤ M * R := by
    intro l
    let r := residual g₀ (u ∘ copy l)
    let r' i j := if φ i j = 0 then (0 : X) else r i j
    have hz : ∀ i j, ¬ T.Adj i j → φ i j = 0 := by
      intro i j h
      by_contra hij
      exact h (hcopy l i j hij).1
    have hcap : ∀ i j, T.Adj i j → ‖r' i j‖ ≤ R := by
      intro i j _
      by_cases hij : φ i j = 0
      · simp [r', hij, hR]
      · obtain ⟨_, hadj, heq⟩ := hcopy l i j hij
        simpa [r', hij, r, ChordalResidualExtension.residual, heq] using hu _ _ hadj
    have h := pairing_le_mass_mul hz hcap
    have hp' : pairing φ r' = pairing φ r := by
      unfold pairing
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : φ i j = 0 <;> simp [r', hij]
    rw [hp', pairing_residual φ hφ, Fintype.sum_sum_type] at h
    simpa [N, M, p, hzero] using h
  have hsum_p : ∑ a, p a = 0 := by
    have h := sum_divergence φ hφ
    rw [Fintype.sum_sum_type] at h
    simpa [p, hzero] using h
  have hmass_p : ∑ a, ‖p a‖ ≤ M := by
    simpa [p, M] using
      pinned_divergence_sum_mass (φ := φ) hφ hS
  have hline (l : Line A n) : N + ∑ a, p a (u (core (lineWord l a)) - u (core o)) ≤ M * R
      := by
    have hcancel : ∑ a, p a (u (core o)) = 0 := by
      rw [← ContinuousLinearMap.sum_apply, hsum_p]
      rfl
    simpa only [map_sub, Finset.sum_sub_distrib, hcancel, sub_zero, hcopy₀] using hNR l
  let C : ℝ := Fintype.card (Line A n)
  let D : ℝ := Fintype.card (Word A (n + 1))
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Fintype.card_pos
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Fintype.card_pos
  have hcounts : C * s = D * L := by
    simp only [C, D, s, L, Fintype.card_prod, Fintype.card_fin, Word, Fintype.card_fun,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_succ, pow_succ]
    ring
  let eval (w : Word A (n + 1)) := (∑ k, p (w k)) (u (core w) - u (core o))
  have havg : C * N + ∑ w, eval w ≤ C * (M * R) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun l _ => hline l
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [sum_lines (fun a w => p a (u (core w) - u (core o))), Finset.sum_comm] at hsum
    simpa only [eval, ContinuousLinearMap.sum_apply, C] using hsum
  have hpair : -(D * ((L / s) * e * M) * (1 + R)) ≤ ∑ w, eval w := by
    have hpt (w : Word A (n + 1)) :
        -(‖∑ k, p (w k)‖ * (1 + R)) ≤ eval w := by
      let m : Dual X := ∑ k, p (w k)
      let v := u (core w) - u (core o)
      have h := (m.le_opNorm v).trans (mul_le_mul_of_nonneg_left
        (core_potential_bound g core hcore hcoregain u hR hu w o) (norm_nonneg m))
      exact (neg_le_neg h).trans (neg_abs_le _)
    have hs' := Finset.sum_le_sum (s := Finset.univ) fun w _ => hpt w
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul] at hs'
    have hmean := WordCore.norm_sum_letters_mean_le p hsum_p (show 0 < n + 1 by omega)
    simp only [WordCore.mean, Nat.cast_succ] at hmean
    change (∑ w : Word A (n + 1), ‖∑ k, p (w k)‖) / D ≤
      (L / s) * e * ∑ a, ‖p a‖ at hmean
    have hnorm := (div_le_iff₀ hD).mp (hmean.trans
      (mul_le_mul_of_nonneg_left hmass_p
        (mul_nonneg (div_nonneg hsL.le hs.le) he)))
    refine (neg_le_neg ?_).trans hs'
    have hf := mul_le_mul_of_nonneg_right hnorm (by linarith : 0 ≤ 1 + R)
    convert hf using 1 <;> ring
  have ht : D * ((L / s) * e * M) * (1 + R) = C * (M * e * (1 + R)) := by
    calc
      _ = (D * L) / s * (M * e * (1 + R)) := by ring
      _ = _ := by rw [← hcounts, mul_div_cancel_right₀ _ hs.ne']
  rw [ht] at hpair
  have hneg : C * (N - M * e * (1 + R)) ≤ C * (M * R) := by
    linarith only [havg, hpair]
  have hf := le_of_mul_le_mul_left hneg hC
  have hden : 0 < M + M * e := add_pos_of_pos_of_nonneg hM (mul_nonneg hM.le he)
  apply (div_le_iff₀ hden).mpr
  change N - M * e ≤ _
  linarith only [hf]

/-- Any threshold strictly below the pinned ratio is attained by some finite
word length. -/
theorem exists_wordLength_strict {s : ℕ} (hs : 1 ≤ s) {N M R : ℝ}
    (hM : 0 < M) (hR : 0 ≤ R) (h : R < N / M) :
    ∃ n : ℕ,
      R < (N - M * Real.sqrt (((s : ℝ) - 1) / (n + 1))) /
        (M + M * Real.sqrt (((s : ℝ) - 1) / (n + 1))) := by
  let η := (N - R * M) / (M * (1 + R))
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hgap : 0 < N - R * M := sub_pos.mpr ((lt_div_iff₀ hM).mp h)
  have hden : 0 < M * (1 + R) := mul_pos hM (by linarith)
  have hη : 0 < η := div_pos hgap hden
  let n := ⌊((s : ℝ) - 1) / η ^ 2⌋₊
  have hn' : (((s : ℝ) - 1) / η ^ 2) < (n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hn₀ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : ((s : ℝ) - 1) / ((n : ℝ) + 1) < η ^ 2 := by
    apply (div_lt_iff₀ hn₀).2
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).1 hn'
  let e := Real.sqrt (((s : ℝ) - 1) / ((n : ℝ) + 1))
  have he₀ : 0 ≤ e := Real.sqrt_nonneg _
  have he : e < η := by
    apply lt_of_pow_lt_pow_left₀ 2 hη.le
    change (Real.sqrt _) ^ 2 < _
    rw [Real.sq_sqrt (div_nonneg (by linarith) hn₀.le)]
    exact hsq
  have hmul := (lt_div_iff₀ hden).mp he
  refine ⟨n, (lt_div_iff₀ (add_pos_of_pos_of_nonneg hM (mul_nonneg hM.le he₀))).mpr ?_⟩
  change R * (M + M * e) < N - M * e
  linarith only [hmul]

end SimpleGraph.PinnedWordCopy
