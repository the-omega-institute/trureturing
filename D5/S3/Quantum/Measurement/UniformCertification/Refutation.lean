/- GID: D5/S3/Quantum/Measurement/UniformCertification/Refutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Measurement/UniformCertification/Protocol.claim; result=D5/S3/Quantum/Measurement/UniformCertification/Refutation.result; claim=D5/S3/Quantum/Measurement/UniformCertification/Protocol.claim
   digest: The general purity-promise implication in Mao-Wang-Gu-Li Conjecture 2 fails. -/

import D5.S3.Quantum.Measurement.UniformCertification.Protocol

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix ComplexOrder
noncomputable section

private def testLaw (k : ℕ) (ρ : Matrix (Bits (6+k)) (Bits (6+k)) ℂ) :
    SummaryIndex → Bits (6+k) → ℝ :=
  fun i b => born (summarySetting i) ρ b

private def testEvent (k : ℕ) (i : SummaryIndex) (b : Bits (6+k)) : Bool :=
  decide (b ∈ summaryEvent k i)

private lemma test_mean (k : ℕ) (v : Bits (6+k) → ℂ) (i : SummaryIndex) :
    eventMean (testLaw k (pureMatrix v)) (testEvent k) i = paddedSummary k v i := by
  classical
  simp only [eventMean, testLaw, testEvent, decide_eq_true_eq, mul_ite, mul_one, mul_zero,
    paddedSummary, eventProb]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext b; simp) fun _ _ => rfl

private def sampleIndex (m : ℕ) : SummaryIndex × Fin m ≃ Fin (Fintype.card (SummaryIndex × Fin m)) :=
  Fintype.equivFin _

private def empiricalPolicy (k m : ℕ) (d : ℝ) :
    Policy (6+k) (Fintype.card (SummaryIndex × Fin m)) where
  setting j _ := ⟨summarySetting ((sampleIndex m).symm j).1,
    summarySetting_unitary ((sampleIndex m).symm j).1⟩
  accept x := decide (∀ i, |frequency (testEvent k) m (x ∘ sampleIndex m) i -
    paddedSummary k (pad k target) i| < d/2)

private lemma acceptance_formula (k m : ℕ) (d : ℝ)
    (ρ : Matrix (Bits (6+k)) (Bits (6+k)) ℂ) :
    acceptance (empiricalPolicy k m d) ρ =
      ∑ x : SummaryIndex × Fin m → Bits (6+k),
        if ∀ i, |frequency (testEvent k) m x i - paddedSummary k (pad k target) i| < d/2
          then sampleWeight (testLaw k ρ) m x else 0 := by
  classical
  let e : (SummaryIndex × Fin m → Bits (6+k)) ≃
      (Fin (Fintype.card (SummaryIndex × Fin m)) → Bits (6+k)) :=
    Equiv.arrowCongr (sampleIndex m) (Equiv.refl _)
  unfold acceptance
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  have he : e x ∘ sampleIndex m = x := by
    funext j
    simp [e, Equiv.arrowCongr]
  have ht : transcript (empiricalPolicy k m d) ρ (e x) = sampleWeight (testLaw k ρ) m x := by
    unfold transcript sampleWeight
    rw [← Equiv.prod_comp (sampleIndex m)]
    apply Finset.prod_congr rfl
    intro j _
    simp [empiricalPolicy, testLaw, e, Equiv.arrowCongr]
  rw [ht]
  simp [empiricalPolicy, he]

private lemma observed_gap (k : ℕ) (d : ℝ) (hd : 0 < d)
    (v : Bits (6+k) → ℂ)
    (h : d ≤ ‖paddedSummary k v - paddedSummary k (pad k target)‖) :
    ∃ i : SummaryIndex, d ≤ |paddedSummary k v i - paddedSummary k (pad k target) i| := by
  by_contra hn
  push Not at hn
  have hlt : ‖paddedSummary k v - paddedSummary k (pad k target)‖ < d :=
    (pi_norm_lt_iff hd).mpr (fun i => hn i)
  exact (not_lt_of_ge h) hlt

private lemma threshold_separation (d : ℝ) (hd : 0 < d) :
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1/(64*((6+k : ℕ) : ℝ)^2) ∧
      8 * ((6+k : ℕ) : ℝ) * Real.sqrt ε = 1/10 ∧ 2 * Real.sqrt (2*ε) < d/4 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/d)
  let N : ℝ := (6+k : ℕ)
  let ε : ℝ := 1/(6400*N^2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hs : Real.sqrt ε = 1/(80*N) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    dsimp [ε]
    field_simp
    ring
  have hroot : Real.sqrt (2*ε) ≤ 2 * Real.sqrt ε := by
    have h := Real.sq_sqrt (show 0 ≤ 2*ε by positivity)
    have h' := Real.sq_sqrt hε.le
    nlinarith [Real.sqrt_nonneg (2*ε), Real.sqrt_nonneg ε]
  refine ⟨k, ε, hε, ?_, ?_, ?_⟩
  · change ε < 1/(64*N^2)
    dsimp [ε]
    gcongr
    norm_num
  · change 8*N*Real.sqrt ε = _
    rw [hs]
    field_simp
    ring
  · have hNd : 1 < N*d := by
      have h' := (div_lt_iff₀ hd).mp hk
      dsimp [N]
      push_cast
      nlinarith
    have hbound : 4 * (1/(80*N)) < d/4 := by
      rw [mul_one_div]
      apply (div_lt_iff₀ (show 0 < 80*N by positivity)).2
      nlinarith
    rw [hs] at hroot
    nlinarith

private lemma promised_certification (k : ℕ) (d ε : ℝ) (hd : 0 < d)
    (_hε : 0 < ε) (hclose : 2*Real.sqrt (2*ε) < d/4)
    (hthreshold : 8*((6+k : ℕ) : ℝ)*Real.sqrt ε = 1/10)
    (hgap : ∀ v : Bits (6+k) → ℂ, mass v = 1 →
      fidelity (pad k target) (pureMatrix v) ≤ 9/10 →
      d ≤ ‖paddedSummary k v - paddedSummary k (pad k target)‖) :
    Certifies (pad k target) ε Pure := by
  classical
  let e := d/4
  have he : 0 < e := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (3*(Fintype.card SummaryIndex : ℝ)/e^2)
  have hm' : 0 < m := by
    have hh : 0 ≤ 3*(Fintype.card SummaryIndex : ℝ)/e^2 := by positivity
    exact_mod_cast hh.trans_lt hm
  have herror : (Fintype.card SummaryIndex : ℝ)/(m*e^2) ≤ 1/3 := by
    apply (div_le_iff₀ (by positivity : 0 < (m : ℝ)*e^2)).2
    nlinarith [(div_lt_iff₀ (by positivity : 0 < e^2)).mp hm]
  let P := empiricalPolicy k m d
  have hw : mass (pad k target) = 1 := (padded_ambiguity k).1
  have estimates (v : Bits (6+k) → ℂ) (hv : mass v = 1) :
      (∑ x ∈ Finset.univ.filter (fun x : SummaryIndex × Fin m → Bits (6+k) =>
        ∃ i, e ≤ |frequency (testEvent k) m x i - paddedSummary k v i|),
        sampleWeight (testLaw k (pureMatrix v)) m x) ≤ 1/3 := by
    have hρ := pure_density (ρ := pureMatrix v) ⟨v, hv, rfl⟩
    have h := concentration (testLaw k (pureMatrix v))
      (fun i => born_sum _ (summarySetting_unitary i) hρ)
      (fun i b => born_nonneg _ hρ b) (testEvent k) m hm' e he
    simp_rw [test_mean] at h
    exact h.trans herror
  have total (v : Bits (6+k) → ℂ) (hv : mass v = 1) :
      ∑ x, sampleWeight (testLaw k (pureMatrix v)) m x = 1 := by
    exact weight_sum _ (fun i => born_sum _ (summarySetting_unitary i)
      (pure_density ⟨v, hv, rfl⟩)) m
  have nonneg (v : Bits (6+k) → ℂ) (hv : mass v = 1) (x : SummaryIndex × Fin m → Bits (6+k)) :
      0 ≤ sampleWeight (testLaw k (pureMatrix v)) m x :=
    Finset.prod_nonneg fun _ _ => born_nonneg _ (pure_density ⟨v, hv, rfl⟩) _
  refine ⟨_, deterministic P, ?_, ?_⟩
  · intro ρ _ hρ hf
    obtain ⟨v, hv, rfl⟩ := hρ
    rw [deterministic_acceptance, acceptance_formula]
    have hnear (i : SummaryIndex) :
        |paddedSummary k v i - paddedSummary k (pad k target) i| < e := by
      have h := event_fidelity_bound _ (summarySetting_unitary i) v (pad k target)
        (summaryEvent k i) hv hw
      change |paddedSummary k v i - paddedSummary k (pad k target) i| ≤ _ at h
      exact h.trans_lt ((mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith : 2*(1-fidelity (pad k target) (pureMatrix v)) ≤ 2*ε))
        (by norm_num)).trans_lt hclose)
    have hbad := estimates v hv
    rw [Finset.sum_filter] at hbad
    have hsum : (∑ x : SummaryIndex × Fin m → Bits (6+k),
        if ∀ i, |frequency (testEvent k) m x i - paddedSummary k (pad k target) i| < d/2
          then sampleWeight (testLaw k (pureMatrix v)) m x else 0) +
        (∑ x : SummaryIndex × Fin m → Bits (6+k),
          if ∃ i, e ≤ |frequency (testEvent k) m x i - paddedSummary k v i|
            then sampleWeight (testLaw k (pureMatrix v)) m x else 0) ≥ 1 := by
      rw [← Finset.sum_add_distrib, ← total v hv]
      apply Finset.sum_le_sum
      intro x _
      by_cases hb : ∃ i, e ≤ |frequency (testEvent k) m x i - paddedSummary k v i|
      · simp only [hb, ite_true]
        split <;> linarith [nonneg v hv x]
      · have hg (i : SummaryIndex) :
            |frequency (testEvent k) m x i - paddedSummary k (pad k target) i| < d/2 := by
          have hi := lt_of_not_ge (fun hh => hb ⟨i, hh⟩)
          have hh := abs_add_le (frequency (testEvent k) m x i - paddedSummary k v i)
            (paddedSummary k v i - paddedSummary k (pad k target) i)
          rw [show frequency (testEvent k) m x i - paddedSummary k v i +
            (paddedSummary k v i - paddedSummary k (pad k target) i) =
            frequency (testEvent k) m x i - paddedSummary k (pad k target) i by ring] at hh
          dsimp [e] at hi
          have h' := hnear i
          dsimp [e] at h'
          linarith
        simp [hb, hg]
    linarith
  · intro ρ _ hρ hf
    obtain ⟨v, hv, rfl⟩ := hρ
    rw [hthreshold] at hf
    obtain ⟨i, hi⟩ := observed_gap k d hd (v := v)
      (hgap v hv (by linarith))
    rw [deterministic_acceptance, acceptance_formula]
    have hbad := estimates v hv
    rw [Finset.sum_filter] at hbad
    apply le_trans _ hbad
    apply Finset.sum_le_sum
    intro x _
    split
    · rename_i hx
      have hb : ∃ j, e ≤ |frequency (testEvent k) m x j - paddedSummary k v j| := by
        refine ⟨i, ?_⟩
        have hh := abs_add_le (paddedSummary k v i - frequency (testEvent k) m x i)
          (frequency (testEvent k) m x i - paddedSummary k (pad k target) i)
        rw [show paddedSummary k v i - frequency (testEvent k) m x i +
          (frequency (testEvent k) m x i - paddedSummary k (pad k target) i) =
          paddedSummary k v i - paddedSummary k (pad k target) i by ring,
          abs_sub_comm (paddedSummary k v i) (frequency (testEvent k) m x i)] at hh
        have hx' := hx i
        dsimp [e]
        linarith
      simp [hb]
    · split <;> simp [nonneg v hv x]

/-- Mao, Wang, Gu, and Li, arXiv:2508.09259v2, supplementary Conjecture 2,
is false for general pure targets even at the linked thresholds of Theorem 1. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨d, hd, hgap⟩ := padded_gap
  obtain ⟨k, ε, hε, hεbound, hth, hnear⟩ := threshold_separation d hd
  obtain ⟨hv, hpos, htrace, heq, hf⟩ := padded_ambiguity k
  have hp := promised_certification k d ε hd hε hnear hth (hgap k)
  have hall := h (6+k) (by omega) (pad k target) hv ε hε hεbound hp
  apply no_unpromised (pad k target) hv (padState k competitor) ⟨hpos,htrace⟩ ε hε _ _ hall
  · rw [hf, hth]
    norm_num
  · intro U b
    exact heq U.val U.property b

end
end D5.S3.Quantum.Measurement.UniformCertification
