/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Shooting/Extrema
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Extrema. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Shooting

noncomputable section

open Set

namespace Pineda42339

theorem rotate_rotate (g h : ℝ) (z : State) :
    rotate g (rotate h z) = rotate (h + g) z := by
  apply Prod.ext
  · simp only [rotate, Real.cos_add, Real.sin_add]
    ring
  · simp only [rotate, Real.cos_add, Real.sin_add]
    ring

private lemma rotate_step_fst (g h a : ℝ) (z : State) :
    (rotate g (step h a z)).1 =
      (rotate (h + g) z).1 - a * (rotate h z).1 * Real.sin g := by
  rw [← rotate_rotate]
  simp only [step, shear, rotate]
  ring

/-- Sum of all derivative-jump contributions to the final value, with the minus
sign in the propagation formula factored out. -/
def duhamel (last k : ℝ) : List Attachment → State → ℝ
  | [], _ => 0
  | (h, lengths) :: rest, z =>
      coefficient lengths k * (rotate (k * h) z).1 *
        Real.sin (k * totalLength last rest) +
      duhamel last k rest (step (k * h) (coefficient lengths k) z)

theorem transfer_fst_duhamel (last k : ℝ) (attachments : List Attachment) (z : State) :
    (transfer last k attachments z).1 =
      (rotate (k * totalLength last attachments) z).1 - duhamel last k attachments z := by
  induction attachments generalizing z with
  | nil => simp [transfer, totalLength, duhamel]
  | cons entry rest ih =>
      rcases entry with ⟨h, lengths⟩
      rw [transfer, duhamel, totalLength, ih, rotate_step_fst, mul_add]
      ring

def NonnegativeGaps (last : ℝ) (attachments : List Attachment) : Prop :=
  0 ≤ last ∧ ∀ entry ∈ attachments, 0 ≤ entry.1

lemma totalLength_nonneg (last : ℝ) (attachments : List Attachment)
    (h : NonnegativeGaps last attachments) : 0 ≤ totalLength last attachments := by
  induction attachments with
  | nil => exact h.1
  | cons entry rest ih =>
      rcases entry with ⟨g, lengths⟩
      exact add_nonneg (h.2 (g, lengths) (by simp))
        (ih ⟨h.1, fun e he => h.2 e (List.mem_cons_of_mem _ he)⟩)

lemma duhamel_nonneg_of_phase_lt_half_pi (last k : ℝ) (attachments : List Attachment)
    {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hk : 0 ≤ k)
    (hg : NonnegativeGaps last attachments)
    (ha : ∀ entry ∈ attachments, 0 ≤ coefficient entry.2 k)
    (hphase : phase last k attachments θ < Real.pi / 2) :
    0 ≤ duhamel last k attachments (polar r θ) := by
  induction attachments generalizing r θ with
  | nil => exact le_rfl
  | cons entry rest ih =>
      rcases entry with ⟨h, lengths⟩
      let x := θ + k * h
      let a := coefficient lengths k
      let next := x + increment a x
      have ha0 : 0 ≤ a := ha (h, lengths) (by simp)
      have hx0 : 0 ≤ x := add_nonneg hθ (mul_nonneg hk (hg.2 (h, lengths) (by simp)))
      have hnext : x ≤ next := le_add_of_nonneg_right (increment_nonneg ha0)
      have hrestGaps : NonnegativeGaps last rest :=
        ⟨hg.1, fun e he => hg.2 e (List.mem_cons_of_mem _ he)⟩
      have hrestA : ∀ entry ∈ rest, 0 ≤ coefficient entry.2 k :=
        fun e he => ha e (List.mem_cons_of_mem _ he)
      have hl := phase_lower_bound last k next rest hrestA
      have hdistance : 0 ≤ k * totalLength last rest :=
        mul_nonneg hk (totalLength_nonneg _ _ hrestGaps)
      change phase last k rest next < Real.pi / 2 at hphase
      have hx : x < Real.pi / 2 := by linarith
      have hsin : 0 ≤ Real.sin (k * totalLength last rest) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi hdistance
        linarith [Real.pi_pos]
      have hcos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩
      have htail := ih (r := r * shearRadius a x) (θ := next)
        (mul_pos hr (shearRadius_pos a x)) (hx0.trans hnext) hrestGaps hrestA hphase
      rw [duhamel, step, rotate_polar, shear_polar]
      exact add_nonneg (mul_nonneg (mul_nonneg ha0 (mul_pos hr hcos).le) hsin) htail

theorem positive_transfer_spine_bound (last k M : ℝ) (attachments : List Attachment)
    (hM : 0 < M) (hk : 0 ≤ k) (hg : NonnegativeGaps last attachments)
    (ha : ∀ entry ∈ attachments, 0 ≤ coefficient entry.2 k)
    (hπ : terminalPhase last attachments k ≤ Real.pi)
    (hu : 0 < (transfer last k attachments (M, 0)).1) :
    (transfer last k attachments (M, 0)).1 ≤ M * Real.cos (k * totalLength last attachments) ∧
    k * totalLength last attachments < Real.pi / 2 := by
  obtain ⟨r, hr, heq⟩ := transfer_has_phase last k attachments (r := M) (θ := 0) hM
  have hin : polar M 0 = (M, 0) := by simp [polar]
  have hcos : 0 < Real.cos (terminalPhase last attachments k) := by
    rw [← hin, heq] at hu
    exact pos_of_mul_pos_right hu hr.le
  have hb : terminalPhase last attachments k < Real.pi / 2 := by
    by_contra! h
    exact (not_lt_of_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h
      (hπ.trans (le_add_of_nonneg_right Real.pi_div_two_pos.le)))) hcos
  have hd := duhamel_nonneg_of_phase_lt_half_pi last k attachments
    hM (le_refl 0) hk hg ha hb
  rw [hin] at hd
  have ht := phase_lower_bound last k 0 attachments ha
  constructor
  · rw [transfer_fst_duhamel]
    simp only [rotate, mul_zero, sub_zero]
    rw [mul_comm (Real.cos _) M]
    exact sub_le_self _ hd
  · simpa [zero_add] using ht.trans_lt hb

/-- Compare an arbitrary point of a positive pendant with the left spine endpoint.
Equality is allowed at every tip whose length equals its attachment coordinate. -/
theorem pendant_bound_and_equality {k M x l s U : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hU : 0 < U)
    (hl : 0 < l) (hlx : l ≤ x) (hs : s ∈ Icc 0 l)
    (hx : k * x < Real.pi / 2) (hcomp : U ≤ M * Real.cos (k * x)) :
    U * Real.cos (k * (l - s)) / Real.cos (k * l) ≤ M ∧
    (U * Real.cos (k * (l - s)) / Real.cos (k * l) = M →
      s = l ∧ l = x ∧ U = M * Real.cos (k * x)) := by
  have hkl := mul_pos hk hl
  have hkx := (mul_le_mul_of_nonneg_left hlx hk.le)
  have hcl : 0 < Real.cos (k * l) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hkx.trans_lt hx⟩
  have hL : k * l ∈ Icc 0 Real.pi := ⟨hkl.le, by linarith [hkx, hx, Real.pi_pos]⟩
  have hX : k * x ∈ Icc 0 Real.pi := ⟨hkl.le.trans hkx, by linarith [hx, Real.pi_pos]⟩
  have hB : k * (l - s) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hk.le (sub_nonneg.mpr hs.2),
      (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hk.le).trans hL.2⟩
  have hcos : Real.cos (k * x) ≤ Real.cos (k * l) :=
    Real.strictAntiOn_cos.antitoneOn hL hX hkx
  have hB1 : U * Real.cos (k * (l - s)) ≤ U := by
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) hU.le
  have hB2 : M * Real.cos (k * x) ≤ M * Real.cos (k * l) :=
    mul_le_mul_of_nonneg_left hcos hM.le
  refine ⟨(div_le_iff₀ hcl).2 (hB1.trans (hcomp.trans hB2)), ?_⟩
  intro heq
  have ht := (div_eq_iff hcl.ne').1 heq
  have hs' : s = l := by
    by_contra! h
    have hz : 0 < k * (l - s) := mul_pos hk (sub_pos.2 (lt_of_le_of_ne hs.2 h))
    have hlt : Real.cos (k * (l - s)) < 1 := by
      simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) hB hz
    have := mul_lt_mul_of_pos_left hlt hU
    nlinarith
  have hl' : l = x := by
    by_contra! h
    have hlt := Real.strictAntiOn_cos hL hX (mul_lt_mul_of_pos_left (lt_of_le_of_ne hlx h) hk)
    have := mul_lt_mul_of_pos_left hlt hM
    linarith
  exact ⟨hs', hl', by have := le_antisymm hcomp (by linarith); exact this⟩

/-- The path-length calculation also covers tied extrema by allowing arbitrary
attachment coordinates that meet the terminal comparison equality conditions. -/
theorem extremal_path_length {D x y left right : ℝ}
    (hle : x ≤ y) (hl : left = x) (hr : right = D - y) :
    left + |y - x| + right = D := by
  rw [abs_of_nonneg (sub_nonneg.mpr hle), hl, hr]
  ring

end Pineda42339
