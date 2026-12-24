/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Strict
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Strict. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Mode

noncomputable section

open Set

namespace Pineda42339

private theorem profileValue_factor_pos {D k U : ℝ} {data : Option (ℝ × ℝ)}
    (hD : 0 < D) (hk : k ∈ Ioo 0 (Real.pi / D))
    (hdata : ∀ l s, data = some (l, s) → l ∈ Ioc 0 (D / 2) ∧ s ∈ Icc 0 l) :
    ∃ c > 0, SpinalMode.profileValue k U data = U * c := by
  cases data with
  | none => exact ⟨1, by norm_num, by simp [SpinalMode.profileValue]⟩
  | some a =>
      obtain ⟨l, s⟩ := a
      obtain ⟨hl, hs⟩ := hdata l s rfl
      have hkl := mul_le_mul_of_nonneg_left hl.2 hk.1.le
      have hkD := (lt_div_iff₀ hD).1 hk.2
      have hb := mul_le_mul_of_nonneg_left (sub_le_self l hs.1) hk.1.le
      have ha := mul_nonneg hk.1.le (sub_nonneg.mpr hs.2)
      have hc : 0 < Real.cos (k * (l - s)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      exact ⟨_, div_pos hc (Layout.cos_pos_of_fits hD hk hl), by
        simp [SpinalMode.profileValue, mul_div_assoc]⟩

private theorem profileValue_neg (k U : ℝ) (data : Option (ℝ × ℝ)) :
    SpinalMode.profileValue k (-U) data = -SpinalMode.profileValue k U data := by
  cases data with
  | none => rfl
  | some a => rcases a with ⟨l, s⟩; simp [SpinalMode.profileValue, neg_div]

private theorem profileValue_le_of_cut {k M x U : ℝ} {data : Option (ℝ × ℝ)}
    (hk : 0 < k) (hM : 0 < M) (hc : ∃ c > 0, SpinalMode.profileValue k U data = U * c)
    (hb : 0 < U → U ≤ M * Real.cos (k * x) ∧ k * x < Real.pi / 2 ∧ (0 < x → U < M))
    (hx : 0 ≤ x)
    (hf : ∀ l s, data = some (l, s) → 0 < l ∧ l ≤ x ∧ s ∈ Icc 0 l) :
    SpinalMode.profileValue k U data ≤ M ∧
    (SpinalMode.profileValue k U data = M →
      match data with | none => x = 0 | some (l, s) => s = l ∧ l = x) := by
  by_cases hU : 0 < U
  · obtain ⟨hcomp, hxk, hstrict⟩ := hb hU
    cases data with
    | none =>
        change U ≤ M ∧ (U = M → x = 0)
        refine ⟨hcomp.trans ?_, fun he => le_antisymm ?_ hx⟩
        · simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (k * x)) hM.le
        · exact le_of_not_gt (fun hp => (hstrict hp).ne he)
    | some a =>
        obtain ⟨l, s⟩ := a
        obtain ⟨hl, hlx, hs⟩ := hf l s rfl
        have h := pendant_bound_and_equality hk hM hU hl hlx hs hxk hcomp
        exact ⟨h.1, fun he => ⟨(h.2 he).1, (h.2 he).2.1⟩⟩
  · obtain ⟨c, hc, he⟩ := hc
    have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hU) hc.le
    rw [he]
    exact ⟨hn.trans hM.le, fun he => (hM.not_ge (he ▸ hn)).elim⟩

theorem totalLength_pos (last : ℝ) (xs : List Attachment) (hlast : 0 < last)
    (hg : ∀ e ∈ xs, 0 < e.1) : 0 < totalLength last xs := by
  induction xs with
  | nil => exact hlast
  | cons e rest ih =>
      exact add_pos (hg e (by simp)) (ih (fun e he => hg e (by simp [he])))

namespace SpinalMode

variable {k last : ℝ} {xs : List Attachment}

@[simp] theorem valueAt_spine (m : SpinalMode k last xs) (p : SpineCut last xs) :
    m.valueAt (.spine p) = (m.cutState p).1 := by
  cases m <;> rfl

def Frequencies (last : ℝ) (xs : List Attachment) : Set ℝ :=
  {k | 0 < k ∧ ∃ m : SpinalMode k last xs, m.initial.2 = 0 ∧ m.satisfies ∧ ¬m.allZero}

theorem subthreshold_least_root (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1)
    (hD : 0 < totalLength last xs) (hf : Fits (totalLength last xs) xs)
    (hmin : IsLeast (Frequencies last xs) k) (hk : k < Real.pi / totalLength last xs) :
    IsLeast (neumannRoots last xs) k := by
  refine ⟨(subthreshold_kirchhoff_iff_neumann_root hlast hg hD hf ⟨hmin.1.1, hk⟩).1 hmin.1.2,
    fun j hj => hmin.2 ⟨hj.1, (subthreshold_kirchhoff_iff_neumann_root hlast hg hD hf
      ⟨hj.1, hj.2.1⟩).2 hj⟩⟩

theorem least_frequency_of_least_root (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1)
    (hD : 0 < totalLength last xs) (hf : Fits (totalLength last xs) xs)
    (hmin : IsLeast (neumannRoots last xs) k) : IsLeast (Frequencies last xs) k := by
  refine ⟨⟨hmin.1.1, (subthreshold_kirchhoff_iff_neumann_root hlast hg hD hf
    ⟨hmin.1.1, hmin.1.2.1⟩).2 hmin.1⟩, ?_⟩
  intro j hj
  by_cases hjk : j < Real.pi / totalLength last xs
  · exact hmin.2 ((subthreshold_kirchhoff_iff_neumann_root hlast hg hD hf ⟨hj.1, hjk⟩).1 hj.2)
  · exact hmin.1.2.1.le.trans (le_of_not_gt hjk)

/-- All strict-branch bounds hold pointwise, with the equality conditions
applying to each extremizing representative. -/
theorem strict_extrema (m : SpinalMode k last xs) (hlast : 0 < last)
    (hg : ∀ e ∈ xs, 0 < e.1) (hfit : FitsAlong (totalLength last xs) 0 xs)
    (hroot : IsLeast (neumannRoots last xs) k)
    (hm : m.satisfies) (hN : m.initial.2 = 0) (hM : 0 < m.initial.1) :
    let D := totalLength last xs
    let a := m.valueAt (.spine (firstCut hlast.le fun e he => (hg e he).le))
    let b := m.valueAt (.spine (lastCut hlast.le xs))
    b < 0 ∧ 0 < a ∧
      (∀ p, b ≤ m.valueAt p ∧ m.valueAt p ≤ a ∧
        (m.valueAt p = a → p.IsTipToward p.position) ∧
        (m.valueAt p = b → p.IsTipToward (D - p.position))) ∧
      ∀ p q, (∀ r, m.valueAt r ≤ m.valueAt p) → (∀ r, m.valueAt q ≤ m.valueAt r) →
        p.position < q.position ∧ ModePoint.pathDistance p q = D := by
  let L : Layout := (last, xs)
  let D := L.length
  let M := m.initial.1
  let W := (L.run k (M, 0)).1
  have hD : 0 < D := totalLength_pos last xs hlast hg
  have hf := hfit.fits
  have hk : k ∈ Ioo 0 (Real.pi / D) := ⟨hroot.1.1, hroot.1.2.1⟩
  have hl : ∀ e ∈ xs, ∀ l ∈ e.2, 0 < l := fun e he l hl => (hf e he l hl).1
  have hc : ∀ e ∈ xs, ∀ l ∈ e.2, Real.cos (k * l) ≠ 0 :=
    fun e he l hl => (Layout.cos_pos_of_fits hD hk (hf e he l hl)).ne'
  have hz : m.initial = (M, 0) := Prod.ext rfl hN
  have hcut (p : SpineCut last xs) : m.cutState p = p.left.run k (M, 0) := by
    rw [m.cutState_eq_run p hm hlast hg hl hc, hz]
  have hleft : m.valueAt (.spine (firstCut hlast.le fun e he => (hg e he).le)) = M :=
    by rw [valueAt_spine, firstCut_state]
  have hright : m.valueAt (.spine (lastCut hlast.le xs)) = W := by
    rw [valueAt_spine, hcut, lastCut_left]
  have hW : W < 0 := L.run_first_negative hD hf hroot hM
  have hG : NonnegativeGaps last xs := ⟨hlast.le, fun e he => (hg e he).le⟩
  have hfactor (p : ModePoint last xs) (U : ℝ) :
      ∃ c > 0, profileValue k U p.pendantData = U * c := by
    apply profileValue_factor_pos hD hk
    intro l s hs
    obtain ⟨hl, hL, hR, hpos⟩ := hfit.pendant_bounds p hs
    exact ⟨⟨hl, by change l ≤ totalLength last xs / 2; linarith⟩, hpos⟩
  have hvalue (p : ModePoint last xs) :
      m.valueAt p = profileValue k (p.cut.left.run k (M, 0)).1 p.pendantData := by
    rw [m.valueAt_eq_profile p hm hl hc, hcut]
  have hbound (p : ModePoint last xs) :
      W ≤ m.valueAt p ∧ m.valueAt p ≤ M ∧
      (m.valueAt p = M → p.IsTipToward p.position) ∧
      (m.valueAt p = W → p.IsTipToward (D - p.position)) := by
    obtain ⟨hGL, hGR⟩ := p.cut.split_gaps hG
    have hj : p.cut.left.join p.cut.right = L := p.cut.join_eq
    have hjr : p.cut.right.rev.join p.cut.left.rev = L.rev := by
      rw [← Layout.rev_join, hj]
    have hB := Layout.positive_cut_bound p.cut.left p.cut.right hGL hGR
      (by rw [hj]; exact hD) (by rw [hj]; exact hf) (by rw [hj]; exact hroot) hM
    have hB' := Layout.positive_cut_bound p.cut.right.rev p.cut.left.rev
      (Layout.rev_gaps hGR) (Layout.rev_gaps hGL)
      (by rw [hjr, Layout.rev_length]; exact hD)
      (by rw [hjr, Layout.rev_length]; exact reverseLayout_fits D last xs hf)
      (by rw [hjr]; exact (neumannRoots_reverseLayout last xs).symm ▸ hroot)
      (neg_pos.mpr hW)
    have hrev := Layout.reflected_cut_value p.cut.left p.cut.right k M
      (by rw [hj]; exact L.run_first_second_zero hroot)
    rw [hj] at hrev
    change (p.cut.right.rev.run k (-W, 0)).1 = _ at hrev
    rw [hrev, Layout.rev_length, p.cut.right_length] at hB'
    change (0 < _ → _ ≤ (-W) * Real.cos (k * (D - p.position)) ∧
      k * (D - p.position) < Real.pi / 2 ∧ (0 < D - p.position → _ < -W)) at hB'
    have hR : 0 ≤ D - p.position := by
      change 0 ≤ totalLength last xs - p.cut.coordinate
      rw [← p.cut.right_length]
      exact totalLength_nonneg _ _ hGR
    obtain ⟨hup, heup⟩ := profileValue_le_of_cut hk.1 hM (hfactor p _) hB
      (p.cut.coordinate_nonneg hG) (fun l s hs => by
        obtain ⟨hl, hx, _, ht⟩ := hfit.pendant_bounds p hs
        exact ⟨hl, by simpa only [zero_add, ModePoint.position, SpineCut.coordinate, D, L, Layout.length] using hx, ht⟩)
    obtain ⟨hdown, hedown⟩ := profileValue_le_of_cut hk.1 (neg_pos.mpr hW) (hfactor p _)
      hB' hR (fun l s hs => by
        obtain ⟨hl, _, hx, ht⟩ := hfit.pendant_bounds p hs
        exact ⟨hl, by simpa only [zero_add, ModePoint.position, SpineCut.coordinate, D, L, Layout.length] using hx, ht⟩)
    rw [profileValue_neg, ← hvalue] at hdown hedown
    rw [← hvalue] at hup heup
    exact ⟨by linarith, hup, heup, fun h => hedown (by rw [h])⟩
  change _ < 0 ∧ 0 < _ ∧ _
  rw [hleft, hright]
  refine ⟨hW, hM, hbound, ?_⟩
  intro p q hp hq
  have hpM := le_antisymm (hbound p).2.1 (hleft ▸ hp _)
  have hqW := le_antisymm (hright ▸ hq _) (hbound q).1
  obtain ⟨cp, hcp, hep⟩ := hfactor p (p.cut.left.run k (M, 0)).1
  obtain ⟨cq, hcq, heq⟩ := hfactor q (q.cut.left.run k (M, 0)).1
  have hps : 0 < (p.cut.left.run k (M, 0)).1 := by
    have h := (hvalue p).trans hep
    rw [hpM] at h
    exact pos_of_mul_pos_left (h ▸ hM) hcp.le
  have hqs : (q.cut.left.run k (M, 0)).1 < 0 := by
    have h := (hvalue q).trans heq
    rw [hqW] at h
    exact neg_of_mul_neg_left (h ▸ hW) hcq.le
  have hpol : polar M 0 = (M, 0) := by simp [polar]
  have hpq := p.cut.positive_before_negative q.cut hk.1 hM le_rfl hlast hg
    (Layout.coefficient_nonneg_of_fits hD hk hf) (first_root_phase_pi hD hf hroot).le
    (hpol.symm ▸ hps) (hpol.symm ▸ hqs)
  refine ⟨hpq, ?_⟩
  rw [ModePoint.pathDistance, ite_eq_right (fun h => hpq.ne h.1)]
  exact extremal_path_length hpq.le
    (p.depth_eq_of_isTipToward ((hbound p).2.2.1 hpM))
    (q.depth_eq_of_isTipToward ((hbound q).2.2.2 hqW))

end SpinalMode
end Pineda42339
