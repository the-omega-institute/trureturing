/- GID: D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredFiniteDeadline
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/ProjectionDiagnostics/MonitoredFiniteDeadline
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Finite monitored extinction is equivalent to a phased orthonormal cyclic orbit. -/

import D5.S3.QuantumChannels.ProjectionDiagnostics.CyclicMonitoredContraction

/-!
Admission basis: escape-witness. The extreme support indices in the finite
amplitude autocorrelation force a single possible return probe. The resulting
orthonormal orbit identifies its index with the dimension of the actual cyclic
space. This symbolic argument uses arbitrary finite-dimensional unitary steps.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredFiniteDeadline

open MonitoredReturnConservation CyclicMonitoredContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Certain return by deadline `N` occurs exactly when the actual cyclic orbit
closes up to a unit phase after an orthonormal segment of length at most `N`.
In that case survival drops from one to zero at the cyclic dimension. -/
theorem survival_zero_iff_phased_cycle [FiniteDimensional ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (v : E) (hv : ‖v‖ = 1) (N : ℕ) :
    let d := Module.finrank ℂ (cyclicSpace U v)
    0 < d ∧
      (survivalProbability U v N = 0 ↔
        d ≤ N ∧ Orthonormal ℂ (fun i : Fin d => (U.toLinearMap ^ (i : ℕ)) v) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (U.toLinearMap ^ d) v = z • v) ∧
      (survivalProbability U v N = 0 →
        ∀ n : ℕ, (n < d → survivalProbability U v n = 1) ∧
          (d ≤ n → survivalProbability U v n = 0)) := by
  classical
  let d := Module.finrank ℂ (cyclicSpace U v)
  let w := monitoredHistory U v
  let a := fun i : ℕ => returnAmplitude U v (i + 1)
  let e := fun i : ℕ => (U.toLinearMap ^ i) v
  have hd : 0 < d := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨v, initial_mem U v⟩, by
      intro hz
      have h := congrArg Subtype.val hz
      change v = 0 at h
      simp [h] at hv⟩
  have w0 : w 0 = v := rfl
  have e0 : e 0 = v := rfl
  have es (i : ℕ) : e (i + 1) = U (e i) := by simp [e, pow_succ']
  have enorm (i : ℕ) : ‖e i‖ = 1 := by
    induction i with
    | zero => exact hv
    | succ i ih => rw [es, U.norm_map, ih]
  have next (i : ℕ) : w (i + 1) = monitoredStep U v (w i) := by
    simp [w, monitoredHistory, pow_succ', mul_apply_eq_comp]
  have a_apply (i : ℕ) : a i = inner ℂ v (U (w i)) := by
    simp [a, returnAmplitude, w]
  have decomp (i : ℕ) : U (w i) = w (i + 1) + a i • v := by
    rw [next, a_apply]
    change U (w i) = U (w i) - (ℂ ∙ v).starProjection (U (w i)) + _
    simp [Submodule.starProjection_singleton, hv]
  have vv : inner ℂ v v = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
  have orth_succ (i : ℕ) : inner ℂ v (w (i + 1)) = 0 := by
    have h := congrArg (inner ℂ v) (decomp i)
    simpa only [inner_add_right, inner_smul_right, vv, mul_one, a_apply, add_eq_right] using h.symm
  have orth {i : ℕ} (hi : 0 < i) : inner ℂ v (w i) = 0 := by
    cases i with
    | zero => omega
    | succ i => exact orth_succ i
  have zero_tail {j : ℕ} (hj : w j = 0) : ∀ n ≥ j, w n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hj
    | succ n _ ih => rw [next, ih, map_zero]
  have survival_zero (i : ℕ) : survivalProbability U v i = 0 ↔ w i = 0 := by
    simp [survivalProbability, w]
  have := FiniteDimensional.complete ℂ E
  have hmass := monitored_return_conservation U v hv
  have orbit_before (j : ℕ) (hz : ∀ i < j, a i = 0) : ∀ i ≤ j, w i = e i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [es, ← ih (by omega), decomp, hz i (by omega), zero_smul, add_zero]
  have law (j : ℕ) (head : ∀ i < j, w i = e i) (stop : w j = 0) (n : ℕ) :
      (n < j → survivalProbability U v n = 1) ∧
        (j ≤ n → survivalProbability U v n = 0) := by
    constructor <;> intro hn
    · change ‖w n‖ ^ 2 = 1
      rw [head n hn, enorm, one_pow]
    · exact (survival_zero n).mpr (zero_tail stop n hn)
  have forward (hN : survivalProbability U v N = 0) :
      (d ≤ N ∧ Orthonormal ℂ (fun i : Fin d => e i) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ e d = z • v) ∧
        (∀ n : ℕ, (n < d → survivalProbability U v n = 1) ∧
          (d ≤ n → survivalProbability U v n = 0)) := by
    have wN : w N = 0 := (survival_zero N).mp hN
    have beyond {i : ℕ} (hi : N ≤ i) : a i = 0 := by
      rw [a_apply, zero_tail wN i hi, map_zero, inner_zero_right]
    have cross (i j : ℕ) :
        inner ℂ (w i) (w j) - inner ℂ (w (i + 1)) (w (j + 1)) = conj (a i) * a j := by
      have h := U.inner_map_map (w i) (w j)
      rw [decomp i, decomp j] at h
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        orth_succ, (inner_eq_zero_symm).mp (orth_succ _), vv, mul_one, mul_zero,
        add_zero, zero_add] at h
      rw [← h, add_sub_cancel_left]
      exact mul_comm _ _
    have autocorr (m : ℕ) (hm : 0 < m) :
        ∑ i ∈ Finset.range N, conj (a i) * a (i + m) = 0 := by
      calc
        _ = ∑ i ∈ Finset.range N,
            (inner ℂ (w i) (w (i + m)) - inner ℂ (w (i + 1)) (w (i + 1 + m))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [show i + 1 + m = i + m + 1 by omega, cross]
        _ = 0 := by rw [Finset.sum_range_sub', w0, Nat.zero_add, orth hm,
          wN, inner_zero_left, sub_zero]
    let s := (Finset.range N).filter (fun i => a i ≠ 0)
    have hs : s.Nonempty := by
      by_contra h
      have hz : ∀ i ∈ Finset.range N, returnProbability U v (i + 1) = 0 := by
        intro i hi
        have hai : a i = 0 := by
          by_contra hne
          exact h ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
        change ‖a i‖ ^ 2 = 0
        simp [hai]
      simpa [Finset.sum_eq_zero hz, hN] using hmass.2.2 N
    let l := s.min' hs
    let r := s.max' hs
    have hl := Finset.min'_mem s hs
    have hr := Finset.max'_mem s hs
    have hlr : l ≤ r := Finset.le_max' s l hl
    have bounds {i : ℕ} (hi : a i ≠ 0) : l ≤ i ∧ i ≤ r := by
      have his : i ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          by_contra! h
          exact hi (beyond h)), hi⟩
      exact ⟨Finset.min'_le s i his, Finset.le_max' s i his⟩
    obtain ⟨hlN, hla⟩ := Finset.mem_filter.mp hl
    have hrl : r = l := by
      by_contra hne
      let m := r - l
      have hm : 0 < m := by omega
      have hshift : l + m = r := by omega
      have hsingle := Finset.sum_eq_single (s := Finset.range N)
        (f := fun i => conj (a i) * a (i + m)) l
        (fun i _ hi => by
          by_cases hz : a i = 0
          · simp [hz]
          by_cases hz' : a (i + m) = 0
          · simp [hz']
          have := (bounds hz).1
          have := (bounds hz').2
          omega)
        (fun h => (h hlN).elim)
      rw [autocorr m hm, hshift] at hsingle
      exact (mul_ne_zero (by simpa using hla) (Finset.mem_filter.mp hr).2) hsingle.symm
    have uniq {i : ℕ} (hi : i ≠ l) : a i = 0 := by
      by_contra hz
      obtain ⟨hlo, hup⟩ := bounds hz
      omega
    have hall : ∀ i ∈ Finset.range N, i ≠ l → returnProbability U v (i + 1) = 0 := by
      intro i _ hi
      change ‖a i‖ ^ 2 = 0
      simp [uniq hi]
    have hp : returnProbability U v (l + 1) = 1 := by
      simpa [hN, Finset.sum_eq_single l hall (fun h => (h hlN).elim)] using hmass.2.2 N
    have head := orbit_before l (fun i hi => uniq hi.ne)
    have before : survivalProbability U v l = 1 := by
      change ‖w l‖ ^ 2 = 1
      rw [head l le_rfl, enorm, one_pow]
    have stop : w (l + 1) = 0 := (survival_zero _).mp (by
      have h := hmass.2.1 l
      rw [hp, before] at h
      linarith)
    have phase : e (l + 1) = a l • v := by
      rw [es, ← head l le_rfl, decomp, stop, zero_add]
    have phase_norm : ‖a l‖ = 1 := by
      simpa [norm_smul, hv, enorm] using (congrArg norm phase).symm
    have shift (i k : ℕ) : inner ℂ (e i) (e (i + k)) = inner ℂ v (e k) := by
      induction i with
      | zero => rw [Nat.zero_add, e0]
      | succ i ih =>
        rw [show i + 1 + k = i + k + 1 by omega, es, es, U.inner_map_map, ih]
    have pair {i j : ℕ} (hij : i < j) (hj : j ≤ l) : inner ℂ (e i) (e j) = 0 := by
      rw [show j = i + (j - i) by omega, shift, ← head (j - i) (by omega)]
      exact orth (by omega)
    have hon : Orthonormal ℂ (fun i : Fin (l + 1) => e i) := by
      refine ⟨fun i => enorm i, ?_⟩
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact pair h (Nat.le_of_lt_succ j.isLt)
      · exact (inner_eq_zero_symm).mp (pair h (Nat.le_of_lt_succ i.isLt))
    let F := Submodule.span ℂ (Set.range fun i : Fin (l + 1) => e i)
    have memF {i : ℕ} (hi : i < l + 1) : e i ∈ F := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have vF : v ∈ F := e0 ▸ memF (Nat.zero_lt_succ l)
    have invariant : F ≤ F.comap U.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change U (e i) ∈ F
      rw [← es]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi | hi
      · exact memF hi
      · change (i : ℕ) + 1 = l + 1 at hi
        rw [hi, phase]
        exact F.smul_mem _ vF
    have span_eq : F = cyclicSpace U v := by
      apply le_antisymm
      · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_le.mpr
        rintro _ ⟨n, rfl⟩
        change e n ∈ F
        induction n with
        | zero => exact vF
        | succ n ih => rw [es]; exact invariant ih
    have hdim : d = l + 1 := by
      change Module.finrank ℂ (cyclicSpace U v) = l + 1
      rw [← span_eq, finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
    change (d ≤ N ∧ Orthonormal ℂ (fun i : Fin d => e i) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ e d = z • v) ∧ _
    rw [hdim]
    exact ⟨⟨Finset.mem_range.mp hlN, hon, a l, phase_norm, phase⟩,
      law (l + 1) (fun i hi => head i (Nat.le_of_lt_succ hi)) stop⟩
  refine ⟨hd, ⟨fun h => (forward h).1, ?_⟩, fun h => (forward h).2⟩
  rintro ⟨hN, hon, z, _, hz⟩
  have head (i : ℕ) (hi : i < d) : w i = e i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := hon.inner_eq_zero (i := ⟨0, hd⟩) (j := ⟨i + 1, hi⟩) (by
        intro he
        have := congrArg Fin.val he
        simp at this)
      change inner ℂ (e 0) (e (i + 1)) = 0 at h
      rw [e0, es, ← ih (by omega), ← a_apply] at h
      rw [es, ← ih (by omega), decomp, h, zero_smul, add_zero]
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  change d = i + 1 at hi
  change e d = z • v at hz
  have step := decomp i
  rw [head i (by omega), ← es, ← hi, hz] at step
  have ha : a i = z := by
    rw [a_apply, head i (by omega), ← es, ← hi, hz, inner_smul_right, vv, mul_one]
  have stop : w d = 0 := by
    rw [ha, eq_comm, add_eq_right] at step
    exact step
  exact (survival_zero N).mpr (zero_tail stop N hN)

#print axioms survival_zero_iff_phased_cycle

end D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredFiniteDeadline
