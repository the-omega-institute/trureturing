/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleTolerance
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleTolerance
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Uniform Pauli calibration has a sharp attained cyclic readout error tolerance. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber

/-! Omega original. -/

open Finset Convexity
open scoped BigOperators
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance

private def paritySign (s : Fin 4) : Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] s

private def normal (s : Fin 4) (k : Fin 3) : ℝ := paritySign s k

private def dot (x y : Fin 3 → ℝ) : ℝ := ∑ k, x k * y k

private def slack (s : Fin 4) (g : Fin 3 → ℝ) : ℝ := 1 + dot (normal s) g

private def compatible (g : Fin 3 → ℝ) : Prop := ∀ s, 0 ≤ slack s g

/-- Least slack of the four compatibility inequalities. -/
noncomputable def smallestSlack (g : Fin 3 → ℝ) : ℝ :=
  ((univ : Finset (Fin 4)).image (fun s => slack s g)).min' (Nonempty.image univ_nonempty _)

private theorem smallestSlack_le (g : Fin 3 → ℝ) (s : Fin 4) :
    smallestSlack g ≤ slack s g := min'_le _ _ (mem_image_of_mem _ (mem_univ s))

private theorem smallestSlack_attained (g : Fin 3 → ℝ) :
    ∃ s, slack s g = smallestSlack g := by
  have hm : smallestSlack g ∈ (univ : Finset (Fin 4)).image (fun s => slack s g) := min'_mem _ _
  exact (mem_image.mp hm).imp fun _ h => h.2

private theorem normal_abs (s : Fin 4) (k : Fin 3) : |normal s k| = 1 := by
  fin_cases s <;> fin_cases k <;> norm_num [normal, paritySign]

private theorem normal_dot (s t : Fin 4) : dot (normal s) (normal t) = if s = t then 3 else -1 := by
  fin_cases s <;> fin_cases t <;> norm_num [dot, normal, paritySign, Fin.sum_univ_three]

private theorem slack_pair (g : Fin 3 → ℝ) (s t : Fin 4) (hst : s ≠ t)
    (hg : ∀ k, |g k| ≤ 1) : 0 ≤ slack s g + slack t g := by
  have h0 := abs_le.mp (hg 0)
  have h1 := abs_le.mp (hg 1)
  have h2 := abs_le.mp (hg 2)
  fin_cases s <;> fin_cases t <;> norm_num at hst <;>
    norm_num [slack, dot, normal, paritySign, Fin.sum_univ_three] <;>
    linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

private theorem slack_shift (g : Fin 3 → ℝ) (e : ℝ) (s t : Fin 4) :
    slack s (fun k => g k + e * normal t k) = slack s g + e * dot (normal s) (normal t) := by
  simp only [slack, dot, Fin.sum_univ_three]
  ring

private theorem bound_on_change (g h : Fin 3 → ℝ) (s : Fin 4)
    (e : ℝ) (he : ∀ k, |h k - g k| ≤ e) :
    slack s h ≤ slack s g + 3 * e := by
  have hterm (k : Fin 3) : normal s k * (h k - g k) ≤ e := by
    calc
      _ ≤ |normal s k * (h k - g k)| := le_abs_self _
      _ = |h k - g k| := by rw [abs_mul, normal_abs, one_mul]
      _ ≤ e := he k
  simp only [slack, dot, Fin.sum_univ_three]
  linarith [hterm 0, hterm 1, hterm 2]

/-- The closest tetrahedral record in coordinatewise absolute error. -/
private theorem tetrahedral_tolerance (g : Fin 3 → ℝ) (hg : ∀ k, |g k| ≤ 1) :
    IsLeast {e : ℝ | ∃ h, compatible h ∧ ∀ k, |h k - g k| ≤ e}
      (max 0 (-smallestSlack g) / 3) := by
  obtain ⟨s, hs⟩ := smallestSlack_attained g
  let e := max 0 (-smallestSlack g) / 3
  have e0 : 0 ≤ e := div_nonneg (le_max_left ..) (by norm_num)
  constructor
  · by_cases hg0 : 0 ≤ smallestSlack g
    · refine ⟨g, fun t => hg0.trans (smallestSlack_le g t), ?_⟩
      intro k
      simpa only [sub_self, abs_zero] using e0
    · have he : e = -slack s g / 3 := by
        dsimp [e]
        rw [max_eq_right (by linarith), hs]
      let h (k : Fin 3) := g k + e * normal s k
      refine ⟨h, ?_, ?_⟩
      · intro t
        change 0 ≤ slack t (fun k => g k + e * normal s k)
        rw [slack_shift, normal_dot]
        by_cases ht : t = s
        · subst t
          simp only [ite_true, he]
          linarith
        · simp only [ht, ite_false, he]
          linarith [slack_pair g t s ht hg, lt_of_not_ge hg0]
      · intro k
        change |g k + e * normal s k - g k| ≤ e
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg e0, normal_abs, mul_one]
  · rintro f ⟨h, hh, hf⟩
    have hf0 : 0 ≤ f := (abs_nonneg _).trans (hf 0)
    have hd := bound_on_change g h s f hf
    have hlow := hh s
    change e ≤ f
    dsimp [e]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    exact max_le (by linarith) (by linarith [hs])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem each_cell_has_pattern : ∀ (rev : Bool) (s j : Fin 4), ∃ t : Fin 4, ∀ k : Fin 3,
    productSign (observedCycle rev k) (fixedCycleBlocks rev (s, j)) = paritySign t k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem each_pattern_has_cell : ∀ (rev : Bool) (s t : Fin 4), ∃ j : Fin 4, ∀ k : Fin 3,
    productSign (observedCycle rev k) (fixedCycleBlocks rev (s, j)) = paritySign t k := by
  decide

private theorem signed_cell_eq_slack (rev : Bool) (p : StdSimplex ℝ (Fin 4))
    (hp : ∀ i, p.weights i = 1 / 4) (g : Fin 3 → ℝ) (s j t : Fin 4)
    (ht : ∀ k : Fin 3, productSign (observedCycle rev k)
      (fixedCycleBlocks rev (s, j)) = paritySign t k) :
    let ij := fixedCycleBlocks rev (s, j)
    signedCycleTable rev p.weights p.weights p.weights g ij.1 ij.2 = slack t g / 16 := by
  dsimp only [signedCycleTable, slack, dot, normal]
  simp_rw [hp, ht, mul_comm (g _)]
  ring

private theorem block_floor_nonneg_iff (rev : Bool) (p : StdSimplex ℝ (Fin 4))
    (hp : ∀ i, p.weights i = 1 / 4) (g : Fin 3 → ℝ) (s : Fin 4) :
    let B : PauliCell → ℝ := fun ij => signedCycleTable rev p.weights p.weights p.weights g ij.1 ij.2
    0 ≤ blockFloor (fixedCycleBlocks rev) B s ↔ ∀ t, 0 ≤ slack t g := by
  let B : PauliCell → ℝ := fun ij => signedCycleTable rev p.weights p.weights p.weights g ij.1 ij.2
  change 0 ≤ blockFloor (fixedCycleBlocks rev) B s ↔ ∀ t, 0 ≤ slack t g
  constructor
  · intro h t
    obtain ⟨j, hj⟩ := each_pattern_has_cell rev s t
    have hle : blockFloor (fixedCycleBlocks rev) B s ≤ B (fixedCycleBlocks rev (s,j)) :=
      min'_le _ _ (mem_image_of_mem _ (mem_univ j))
    have hentry := signed_cell_eq_slack rev p hp g s j t hj
    change B (fixedCycleBlocks rev (s,j)) = _ at hentry
    linarith
  · intro h
    apply le_min'
    intro x hx
    obtain ⟨j, _, hj⟩ := mem_image.mp hx
    obtain ⟨t, ht⟩ := each_cell_has_pattern rev s j
    have hentry := signed_cell_eq_slack rev p hp g s j t ht
    change B (fixedCycleBlocks rev (s,j)) = _ at hentry
    rw [← hj, hentry]
    exact div_nonneg (h t) (by norm_num)

private theorem uniform_cycle_feasible_iff (rev : Bool) (p : StdSimplex ℝ (Fin 4))
    (hp : ∀ i, p.weights i = 1 / 4) (g : Fin 3 → ℝ) :
    (∃ table, realizesCyclicRecord rev p.weights p.weights p.weights g table) ↔
      ∀ t, 0 ≤ slack t g := by
  rw [(cyclic_record_compatibility rev p p p g).1]
  let B : PauliCell → ℝ := fun ij => signedCycleTable rev p.weights p.weights p.weights g ij.1 ij.2
  change 0 ≤ ∑ s, blockFloor (fixedCycleBlocks rev) B s ↔ _
  constructor
  · intro h t
    by_contra! hn
    have floorsNeg (s : Fin 4) : blockFloor (fixedCycleBlocks rev) B s < 0 := by
      obtain ⟨j, hj⟩ := each_pattern_has_cell rev s t
      have hle : blockFloor (fixedCycleBlocks rev) B s ≤ B (fixedCycleBlocks rev (s,j)) :=
        min'_le _ _ (mem_image_of_mem _ (mem_univ j))
      have hentry := signed_cell_eq_slack rev p hp g s j t hj
      change B (fixedCycleBlocks rev (s,j)) = _ at hentry
      linarith
    simp only [Fin.sum_univ_four] at h
    linarith [floorsNeg 0, floorsNeg 1, floorsNeg 2, floorsNeg 3]
  · intro h
    exact sum_nonneg fun s _ => (block_floor_nonneg_iff rev p hp g s).mpr h


/-- With exact uniform laws, the least common coordinatewise error needed to
realize a cyclic record is one third of the largest violated tetrahedral inequality.
At `(1, 1, -1)` this is `2/3`, reached by `(1/3, 1/3, -1/3)`. -/
theorem uniform_cycle_tolerance (rev : Bool) (p : StdSimplex ℝ (Fin 4))
    (hp : ∀ i, p.weights i = 1 / 4)
    (g : Fin 3 → ℝ) (hg : ∀ k, |g k| ≤ 1) :
    let tolerance := max 0 (-smallestSlack g) / 3
    IsLeast {e : ℝ | ∃ h table,
      realizesCyclicRecord rev p.weights p.weights p.weights h table ∧
        ∀ k, |h k - g k| ≤ e} tolerance ∧
    (g = ![1, 1, -1] → tolerance = 2 / 3 ∧
      ∃ table, realizesCyclicRecord rev p.weights p.weights p.weights ![1 / 3, 1 / 3, -1 / 3] table) := by
  have record (e : ℝ) :
      (∃ h table, realizesCyclicRecord rev p.weights p.weights p.weights h table ∧
        ∀ k, |h k - g k| ≤ e) ↔
      ∃ h, compatible h ∧ ∀ k, |h k - g k| ≤ e := by
    constructor
    · rintro ⟨h, t, ht, hgap⟩
      exact ⟨h, (uniform_cycle_feasible_iff rev p hp h).mp ⟨t, ht⟩, hgap⟩
    · rintro ⟨h, hc, hgap⟩
      obtain ⟨t, ht⟩ := (uniform_cycle_feasible_iff rev p hp h).mpr hc
      exact ⟨h, t, ht, hgap⟩
  have equality : {e : ℝ | ∃ h table,
      realizesCyclicRecord rev p.weights p.weights p.weights h table ∧
        ∀ k, |h k - g k| ≤ e} =
      {e : ℝ | ∃ h, compatible h ∧ ∀ k, |h k - g k| ≤ e} :=
    Set.ext record
  constructor
  · rw [equality]
    exact tetrahedral_tolerance g hg
  · intro hextreme
    subst g
    have hmin : smallestSlack ![1, 1, -1] = -2 := by
      apply le_antisymm
      · have h := smallestSlack_le (![1, 1, -1] : Fin 3 → ℝ) 3
        norm_num [slack, dot, normal, paritySign, Fin.sum_univ_three] at h
        exact h
      · obtain ⟨s, hs⟩ := smallestSlack_attained (![1, 1, -1] : Fin 3 → ℝ)
        rw [← hs]
        fin_cases s <;> norm_num [slack, dot, normal, paritySign, Fin.sum_univ_three]
    refine ⟨by rw [hmin]; norm_num, (uniform_cycle_feasible_iff rev p hp _).mpr ?_⟩
    intro s
    fin_cases s <;> norm_num [slack, dot, normal, paritySign, Fin.sum_univ_three]

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance
