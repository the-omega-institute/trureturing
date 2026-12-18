/- GID: D5/S3/Topology/Measures/AdjointCantorvalDistance/Itinerary
   generality: G
   mirror - B: D5 / B / S3 / Topology / Measures / AdjointCantorvalDistance / Itinerary
   mirror - E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: Exact nonrejection criterion for the discrete distance candidates. -/

module

public import D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
import all D5.S3.Topology.Measures.AdjointCantorvalDistance
import Mathlib.Tactic

/-! The paper's missing even-gap sums and its accelerated itinerary test. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary

open D5.S3.Topology.Measures.AdjointCantorvalDistance
open D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection

/-- The paper's M_q, the complement of the even-gap sumset in [0,1]. -/
public def evenMissingSums (q : ℝ) : Set ℝ :=
  Icc 0 1 \ {s | ∃ u ∈ evenGaps q, ∃ v ∈ evenGaps q, u + v = s}

private theorem missing_scale {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hm : m ∈ Icc 0 1) : m ∈ evenMissingSums q ↔ q * m ∈ missingSums q := by
  have hqhalf : q < 1 / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hm.2 hq.le
  have hI : q * m ∈ Icc 0 1 := ⟨mul_nonneg hq.le hm.1, by linarith⟩
  have hsum : (∃ u ∈ evenGaps q, ∃ v ∈ evenGaps q, u + v = m) ↔
      q * m ∈ oddGapSums q := by
    rw [sums_small_third hq hq' (by linarith)]
    constructor
    · rintro ⟨u, hu, v, hv, he⟩
      rcases even_mem.mp hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
        rcases even_mem.mp hv with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Or.inl ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by nlinarith⟩
      · exact Or.inr ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by nlinarith⟩
      · exact Or.inr ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by nlinarith⟩
      · have ha0 := mul_pos hq (odd_bounds hq hqhalf ha).1
        have hb0 := mul_pos hq (odd_bounds hq hqhalf hb).1
        linarith [hm.2]
    · rintro (⟨t, ⟨a, ha, b, hb, rfl⟩, he⟩ | ⟨t, ⟨a, ha, b, hb, rfl⟩, he⟩)
      · refine ⟨q * a, even_mem.mpr (Or.inl ⟨a, ha, rfl⟩),
          q * b, even_mem.mpr (Or.inl ⟨b, hb, rfl⟩), ?_⟩
        apply mul_left_cancel₀ hq.ne'
        nlinarith
      · refine ⟨q * a, even_mem.mpr (Or.inl ⟨a, ha, rfl⟩),
          1 - q + q * b, even_mem.mpr (Or.inr ⟨b, hb, rfl⟩), ?_⟩
        apply mul_left_cancel₀ hq.ne'
        nlinarith
  exact ⟨fun h => ⟨hI, fun hs => h.2 (hsum.mpr hs)⟩,
    fun h => ⟨hm, fun hs => h.2 (hsum.mp hs)⟩⟩

private theorem missing_image {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    missingSums q = (fun m => q * m) '' evenMissingSums q := by
  ext t
  constructor
  · intro ht
    refine ⟨t / q, (missing_scale hq hq' ⟨div_nonneg ht.1.1 hq.le,
      (div_le_iff₀ hq).mpr (by simpa using (missing_subset_third hq hq' ht).2)⟩).mpr ?_, ?_⟩
    · convert ht using 1
      field_simp
    · field_simp
  · rintro ⟨m, hm, rfl⟩
    exact (missing_scale hq hq' hm.1).mp hm

private def evenStep (q : ℝ) (M : Set ℝ) : Set ℝ :=
  (fun x => q ^ 2 * x) '' M ∪ (fun x => 2 * q - q ^ 2 * x) '' M ∪
    Icc (2 * q) (1 - q) ∪ (fun x => 1 - q + q ^ 2 * x) '' M

private theorem even_step {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    evenMissingSums q = evenStep q (evenMissingSums q) := by
  have hK := (compact_missing_sums q hq hq').2.2.1
  rw [missing_image hq hq'] at hK
  have he : (fun x : ℝ => q * x) '' evenStep q (evenMissingSums q) =
      compactStep q ((fun x : ℝ => q * x) '' evenMissingSums q) := by
    simp only [evenStep, compactStep, image_union, image_image]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          funext x
          ring
        · congr 1
          funext x
          ring
      · ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hy.1 hq.le],
            by nlinarith [mul_le_mul_of_nonneg_left hy.2 hq.le]⟩
        · intro hx
          exact ⟨x / q, ⟨(le_div_iff₀ hq).mpr (by nlinarith [hx.1]),
            (div_le_iff₀ hq).mpr (by nlinarith [hx.2])⟩, by field_simp⟩
    · congr 1
      funext x
      ring
  rw [← he] at hK
  exact (Set.image_injective.mpr (fun _ _ h => mul_left_cancel₀ hq.ne' h)) hK

private theorem even_zero {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    0 ∈ evenMissingSums q := by
  apply (missing_scale hq hq' (by norm_num)).mpr
  simpa using missing_zero_third hq hq'

private theorem even_closed {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    IsClosed (evenMissingSums q) := by
  have he : evenMissingSums q = Icc 0 1 ∩ (fun x : ℝ => q * x) ⁻¹' missingSums q := by
    ext x
    exact ⟨fun hx => ⟨hx.1, (missing_scale hq hq' hx.1).mp hx⟩,
      fun hx => (missing_scale hq hq' hx.1).mpr hx.2⟩
  rw [he]
  exact isClosed_Icc.inter
    ((missing_compact hq).isClosed.preimage (continuous_const.mul continuous_id))

private theorem even_small_iff {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hm : m ∈ Icc 0 1) : q ^ 2 * m ∈ evenMissingSums q ↔ m ∈ evenMissingSums q := by
  have hsep := three_sq_le hq hq'
  have hr : 0 < q ^ 2 := pow_pos hq _
  have h1 := mul_le_mul_of_nonneg_left hm.2 hr.le
  constructor
  · intro h
    rw [even_step hq hq', evenStep] at h
    rcases h with ((⟨t, ht, he⟩ | ⟨t, ht, he⟩) | ht) | ⟨t, ht, he⟩
    · rwa [mul_left_cancel₀ hr.ne' he] at ht
    · have hp := mul_le_mul_of_nonneg_left ht.1.2 hr.le
      exfalso; linarith
    · exfalso; linarith [ht.1]
    · have hp := mul_nonneg hr.le ht.1.1
      exfalso; linarith
  · intro h
    rw [even_step hq hq', evenStep]
    exact Or.inl (Or.inl (Or.inl ⟨m, h, rfl⟩))

private theorem normalize_exists {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hm : m ∈ Ioc 0 1) : ∃ j : ℕ, (q ^ 2) ^ (j + 1) < m ∧ m ≤ (q ^ 2) ^ j := by
  have hr : q ^ 2 < 1 := by nlinarith [three_sq_le hq hq']
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hm.1 hr
  let h : ∃ n : ℕ, (q ^ 2) ^ n < m := ⟨n, hn⟩
  have hs := Nat.find_spec h
  cases hj : Nat.find h with
  | zero => rw [hj, pow_zero] at hs; linarith [hm.2]
  | succ j =>
    exact ⟨j, by simpa [hj] using hs, le_of_not_gt (Nat.find_min h (by omega))⟩

private theorem scale_pow_iff {q μ : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hμ : μ ∈ Icc 0 1) (j : ℕ) :
    (q ^ 2) ^ j * μ ∈ evenMissingSums q ↔ μ ∈ evenMissingSums q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, even_small_iff hq hq', ih]
    exact ⟨mul_nonneg (pow_nonneg (sq_nonneg q) _) hμ.1,
      (mul_le_of_le_one_right (pow_nonneg (sq_nonneg q) _) hμ.2).trans
        (pow_le_one₀ (sq_nonneg q) (by nlinarith [three_sq_le hq hq']))⟩

/-- A total real-valued version of Φ_q, using absorbing 0 for acceptance
    and 2 for rejection. The other outputs are the paper's two forward
    continuation branches. -/
public noncomputable def itineraryStep (q m : ℝ) : ℝ := by
  classical
  exact if m = 0 then 0 else
    if h : ∃ j : ℕ, (q ^ 2) ^ (j + 1) < m ∧ m ≤ (q ^ 2) ^ j then
      let μ := m / (q ^ 2) ^ (Classical.choose h)
      if μ ∈ Icc (2 * q) (1 - q) then 0 else
        if μ ∈ Ico (2 * q - q ^ 2) (2 * q) then (2 * q - μ) / q ^ 2 else
          if μ ∈ Ioc (1 - q) (1 - q + q ^ 2) then (μ - 1 + q) / q ^ 2 else 2
    else 2

private theorem normalization_unique {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    {i j : ℕ} (hi : (q ^ 2) ^ (i + 1) < m ∧ m ≤ (q ^ 2) ^ i)
    (hj : (q ^ 2) ^ (j + 1) < m ∧ m ≤ (q ^ 2) ^ j) : i = j := by
  have hr : q ^ 2 ≤ 1 := by nlinarith [three_sq_le hq hq']
  rcases lt_trichotomy i j with h | h | h
  · have hp := pow_le_pow_of_le_one (sq_nonneg q) hr (show i + 1 ≤ j by omega)
    linarith [hi.1, hj.2]
  · exact h
  · have hp := pow_le_pow_of_le_one (sq_nonneg q) hr (show j + 1 ≤ i by omega)
    linarith [hi.2, hj.1]

private theorem step_at_scale {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (j : ℕ) (hj : (q ^ 2) ^ (j + 1) < m ∧ m ≤ (q ^ 2) ^ j) :
    itineraryStep q m =
      let μ := m / (q ^ 2) ^ j
      if μ ∈ Icc (2 * q) (1 - q) then 0 else
        if μ ∈ Ico (2 * q - q ^ 2) (2 * q) then (2 * q - μ) / q ^ 2 else
          if μ ∈ Ioc (1 - q) (1 - q + q ^ 2) then (μ - 1 + q) / q ^ 2 else 2 := by
  classical
  let hex : ∃ i : ℕ, (q ^ 2) ^ (i + 1) < m ∧ m ≤ (q ^ 2) ^ i := ⟨j, hj⟩
  have h0 : m ≠ 0 := ne_of_gt (lt_trans (pow_pos (pow_pos hq 2) _ ) hj.1)
  have he := normalization_unique hq hq' (Classical.choose_spec hex) hj
  simp only [itineraryStep, ite_eq_right h0, dite_eq_left hex, he]

private theorem branch_iff {q μ : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hμ : μ ∈ Ioc (q ^ 2) 1) :
    μ ∈ evenMissingSums q ↔
      μ ∈ Icc (2 * q) (1 - q) ∨
      (μ ∈ Ico (2 * q - q ^ 2) (2 * q) ∧ (2 * q - μ) / q ^ 2 ∈ evenMissingSums q) ∨
      (μ ∈ Ioc (1 - q) (1 - q + q ^ 2) ∧ (μ - 1 + q) / q ^ 2 ∈ evenMissingSums q) := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  constructor
  · intro h
    rw [even_step hq hq', evenStep] at h
    rcases h with ((⟨t, ht, he⟩ | ⟨t, ht, he⟩) | ht) | ⟨t, ht, he⟩
    · have hp := mul_le_mul_of_nonneg_left ht.1.2 hr.le
      exfalso; linarith [hμ.1]
    · have hp := mul_nonneg hr.le ht.1.1
      have hp' := mul_le_mul_of_nonneg_left ht.1.2 hr.le
      by_cases heq : μ = 2 * q
      · exact Or.inl ⟨by linarith, by linarith⟩
      · refine Or.inr (Or.inl ⟨⟨by linarith, lt_of_le_of_ne (by linarith) heq⟩, ?_⟩)
        have hte : (2 * q - μ) / q ^ 2 = t := (div_eq_iff hr.ne').mpr (by linarith)
        rwa [hte]
    · exact Or.inl ht
    · have hp := mul_nonneg hr.le ht.1.1
      have hp' := mul_le_mul_of_nonneg_left ht.1.2 hr.le
      by_cases heq : μ = 1 - q
      · exact Or.inl ⟨by linarith, heq.le⟩
      · refine Or.inr (Or.inr ⟨⟨lt_of_le_of_ne (by linarith) (Ne.symm heq), by linarith⟩, ?_⟩)
        have hte : (μ - 1 + q) / q ^ 2 = t := (div_eq_iff hr.ne').mpr (by linarith)
        rwa [hte]
  · intro h
    rw [even_step hq hq', evenStep]
    rcases h with h | ⟨_, ht⟩ | ⟨_, ht⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr ⟨_, ht, by field_simp; ring⟩))
    · exact Or.inr ⟨_, ht, by field_simp; ring⟩

private theorem step_properties {q m : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hm : m ∈ Icc 0 1) :
    (m ∈ evenMissingSums q ↔ itineraryStep q m ∈ evenMissingSums q) ∧
    (itineraryStep q m ∈ Icc 0 1 → ∀ y ∈ evenMissingSums q,
      ∃ z ∈ evenMissingSums q, dist m z ≤ q ^ 2 * dist (itineraryStep q m) y) := by
  classical
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hr1 : q ^ 2 ≤ 1 := by nlinarith [three_sq_le hq hq']
  by_cases h0 : m = 0
  · subst m
    have he : itineraryStep q 0 = 0 := by simp [itineraryStep]
    rw [he]
    exact ⟨Iff.rfl, fun _ y hy => ⟨0, even_zero hq hq', by
      rw [dist_self]; positivity⟩⟩
  have hpos : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm h0)
  have hex := normalize_exists hq hq' ⟨hpos, hm.2⟩
  let j := Classical.choose hex
  have hj : (q ^ 2) ^ (j + 1) < m ∧ m ≤ (q ^ 2) ^ j := Classical.choose_spec hex
  let μ := m / (q ^ 2) ^ j
  have hp : 0 < (q ^ 2) ^ j := pow_pos hr _
  have hp1 : (q ^ 2) ^ j ≤ 1 := pow_le_one₀ hr.le hr1
  have hμ : μ ∈ Ioc (q ^ 2) 1 := ⟨(lt_div_iff₀ hp).mpr (by simpa [pow_succ'] using hj.1),
    (div_le_iff₀ hp).mpr (by simpa using hj.2)⟩
  have he : (q ^ 2) ^ j * μ = m := by dsimp [μ]; field_simp
  have hμI : μ ∈ Icc 0 1 := ⟨hr.le.trans hμ.1.le, hμ.2⟩
  have hmem : m ∈ evenMissingSums q ↔ μ ∈ evenMissingSums q :=
    he ▸ scale_pow_iff hq hq' hμI j
  have hstep : itineraryStep q m =
      if μ ∈ Icc (2 * q) (1 - q) then 0 else
        if μ ∈ Ico (2 * q - q ^ 2) (2 * q) then (2 * q - μ) / q ^ 2 else
          if μ ∈ Ioc (1 - q) (1 - q + q ^ 2) then (μ - 1 + q) / q ^ 2 else 2 := by
    exact step_at_scale hq hq' j hj
  rw [hmem, branch_iff hq hq' hμ, hstep]
  by_cases ha : μ ∈ Icc (2 * q) (1 - q)
  · simp only [ha, ite_true, true_or, true_iff]
    refine ⟨even_zero hq hq', fun _ y hy => ⟨m, hmem.mpr
      ((branch_iff hq hq' hμ).mpr (Or.inl ha)), by rw [dist_self]; positivity⟩⟩
  by_cases hb : μ ∈ Ico (2 * q - q ^ 2) (2 * q)
  · have hc : μ ∉ Ioc (1 - q) (1 - q + q ^ 2) := fun hc => by linarith [hb.2, hc.1]
    simp only [ha, hb, hc, ite_false, ite_true, false_or, true_and, false_and, or_false]
    intro _ y hy
    have hz : 2 * q - q ^ 2 * y ∈ evenMissingSums q := by
      rw [even_step hq hq', evenStep]
      exact Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩))
    refine ⟨(q ^ 2) ^ j * (2 * q - q ^ 2 * y), (scale_pow_iff hq hq' hz.1 j).mpr hz, ?_⟩
    have he' : m - (q ^ 2) ^ j * (2 * q - q ^ 2 * y) =
        -((q ^ 2) ^ j * (q ^ 2 * ((2 * q - μ) / q ^ 2 - y))) := by
      rw [← he]; field_simp; ring
    rw [Real.dist_eq, he', abs_neg, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hr,
      Real.dist_eq]
    exact mul_le_of_le_one_left (by positivity) hp1
  by_cases hc : μ ∈ Ioc (1 - q) (1 - q + q ^ 2)
  · simp only [ha, hb, hc, ite_false, ite_true, false_or, false_and, true_and]
    intro _ y hy
    have hz : 1 - q + q ^ 2 * y ∈ evenMissingSums q := by
      rw [even_step hq hq', evenStep]
      exact Or.inr ⟨y, hy, rfl⟩
    refine ⟨(q ^ 2) ^ j * (1 - q + q ^ 2 * y), (scale_pow_iff hq hq' hz.1 j).mpr hz, ?_⟩
    have he' : m - (q ^ 2) ^ j * (1 - q + q ^ 2 * y) =
        (q ^ 2) ^ j * (q ^ 2 * ((μ - 1 + q) / q ^ 2 - y)) := by
      rw [← he]; field_simp; ring
    rw [Real.dist_eq, he', abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hr, Real.dist_eq]
    exact mul_le_of_le_one_left (by positivity) hp1
  · simp only [ha, hb, hc, ite_false, false_or, false_and, false_iff]
    exact ⟨fun h => by linarith [h.1.2], fun h => by linarith [h.2]⟩

/-- The mathematical orbit criterion includes all infinite nonrejecting
    itineraries. Staying in the unit interval is equivalent to never reaching
    the absorbing rejection state. -/
public theorem itinerary_iff (q m : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    m ∈ evenMissingSums q ↔ ∀ k : ℕ, (itineraryStep q)^[k] m ∈ Icc 0 1 := by
  constructor
  · intro hm k
    have h : ∀ n : ℕ, (itineraryStep q)^[n] m ∈ evenMissingSums q := by
      intro n
      induction n with
      | zero => exact hm
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (step_properties hq hq' ih.1).1.mp ih
    exact (h k).1
  · intro h
    have near (n : ℕ) (t : ℝ) (ht : ∀ k : ℕ, (itineraryStep q)^[k] t ∈ Icc 0 1) :
        ∃ y ∈ evenMissingSums q, dist t y ≤ (q ^ 2) ^ n := by
      induction n generalizing t with
      | zero =>
        have ht0 := ht 0
        change t ∈ Icc 0 1 at ht0
        exact ⟨0, even_zero hq hq', by rw [Real.dist_eq, sub_zero,
          abs_of_nonneg ht0.1, pow_zero]; exact ht0.2⟩
      | succ n ih =>
        have ht0 := ht 0
        change t ∈ Icc 0 1 at ht0
        have ht1 := ht 1
        change itineraryStep q t ∈ Icc 0 1 at ht1
        obtain ⟨y, hy, hdist⟩ := ih (itineraryStep q t) (fun k => by
          rw [← Function.iterate_succ_apply]; exact ht (k + 1))
        obtain ⟨z, hz, hzdist⟩ := (step_properties hq hq' ht0).2 ht1 y hy
        exact ⟨z, hz, hzdist.trans (by
          rw [pow_succ' (q ^ 2)]; exact mul_le_mul_of_nonneg_left hdist (sq_nonneg q))⟩
    rw [← (even_closed hq hq').closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
      (show q ^ 2 < 1 by nlinarith [three_sq_le hq hq'])
    obtain ⟨y, hy, hd⟩ := near n m h
    exact ⟨y, hy, lt_of_le_of_lt (by simpa [dist_comm] using hd) hn⟩

/-- Every discrete candidate q − q^n is governed by the same map, applied
    to the exact normalized displacement (4q − 2q ^ n − 1) / q². -/
public theorem candidate_itinerary_iff (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (n : ℕ) (hn : 2 ≤ n) :
    q - q ^ n ∈ distanceCenter (adjoint q) ↔
      (4 * q - 2 * q ^ n - 1) / q ^ 2 ≤ 0 ∨
      ∀ k : ℕ, (itineraryStep q)^[k] ((4 * q - 2 * q ^ n - 1) / q ^ 2) ∈ Icc 0 1 := by
  have hr : 0 < q ^ 2 := pow_pos hq _
  have hpow : q ^ n ≤ q ^ 2 := pow_le_pow_of_le_one hq.le (show q ≤ 1 by linarith) hn
  have hb : q - q ^ 2 ≤ q - q ^ n := by linarith
  have hd : 0 ≤ q - q ^ n := by linarith [three_sq_le hq hq']
  have hD : q - q ^ n ≤ (1 - q) / 2 := by linarith [pow_nonneg hq.le n]
  have hside : sidePredicate q (q - q ^ n) := by
    apply (lower_band_iff_third hq hq' hb (sub_le_self _ (pow_nonneg hq.le _))).mpr
    exact Or.inr ⟨n - 2, by congr 2; omega⟩
  let m := (4 * q - 2 * q ^ n - 1) / q ^ 2
  change _ ↔ m ≤ 0 ∨ ∀ k : ℕ, (itineraryStep q)^[k] m ∈ Icc 0 1
  rw [center_iff_tests hq hq' hd, and_iff_right hside, ← itinerary_iff q m hq hq']
  have he : q * m = 2 * ((q - q ^ n) - (1 / 2 - q)) / q := by dsimp [m]; field_simp; ring
  by_cases hh : q - q ^ n ≤ 1 / 2 - q
  · have hm : m ≤ 0 := (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
    exact ⟨fun _ => Or.inl hm, fun _ => central_small hq hq' hd hh⟩
  · have hm : 0 < m := div_pos (by linarith) hr
    rw [central_upper_iff hq hq' (le_of_not_ge hh) hD, ← he]
    constructor
    · intro h
      have hK : q * m ∈ missingSums q := ⟨⟨mul_nonneg hq.le hm.le, by
        rw [he]; exact (div_le_iff₀ hq).mpr (by linarith)⟩, h⟩
      have hm1 : m ≤ 1 := (mul_le_mul_iff_right₀ hq).mp (by
        rw [mul_one]; exact (missing_subset_third hq hq' hK).2)
      exact Or.inr ((missing_scale hq hq' ⟨hm.le, hm1⟩).mpr hK)
    · rintro (hm0 | h)
      · linarith
      · exact ((missing_scale hq hq' h.1).mp h).2

end D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary
