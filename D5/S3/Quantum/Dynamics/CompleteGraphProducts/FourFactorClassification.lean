/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification
   mirror-E: none(waiver:all-orders-and-all-times-proof)
   anchors: []
   utility: none
   digest: Four complete factors give sedentary Cartesian and direct products exactly when every order is at least three. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFloorEvidence
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.MixedPairFloor

/-! Four-factor classification and the order-two obstruction.

Admission basis: `escape-witness`. The all-real nonvanishing theorem for sorted
shifted orders uses the certified mixed-pair and triple floors and the modular
coverage of the finite gcd-one domain. This gives a positive direct-product
return floor after applying periodic compactness. The classification addresses
exactly four factors of the question in Meagher, Monterde and Nguyen, §9.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

private theorem listSpectrum_continuous (l : List ℕ) : Continuous (listSpectrum l) := by
  induction l with
  | nil =>
    simp only [listSpectrum, phase]
    fun_prop
  | cons a as ih =>
    change Continuous (fun t => spectralStep a (listSpectrum as) t)
    unfold spectralStep
    fun_prop

private theorem listSpectrum_periodic (l : List ℕ) :
    Function.Periodic (listSpectrum l) (2 * Real.pi) := by
  induction l with
  | nil =>
    intro t
    simp only [listSpectrum, phase]
    have h : Complex.I * (↑(t + 2 * Real.pi) : ℂ) * 1 =
        Complex.I * (t : ℂ) * 1 + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  | cons a as ih =>
    intro t
    simp only [listSpectrum, spectralStep, mul_add, neg_add]
    rw [ih.nat_mul a ((a : ℝ) * t), ih.neg (-t)]

private theorem listSpectrum_at_zero (l : List ℕ) : listSpectrum l 0 = 1 := by
  induction l with
  | nil => simp [listSpectrum, phase]
  | cons a as ih =>
    simp only [listSpectrum, spectralStep, mul_zero, neg_zero, ih, mul_one]
    rw [add_comm]
    exact div_self (by exact_mod_cast Nat.succ_ne_zero a)

private theorem listSpectrum_conj (l : List ℕ) (t : ℝ) :
    listSpectrum l (-t) = conj (listSpectrum l t) := by
  induction l generalizing t with
  | nil =>
    simp only [listSpectrum, phase, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_one, Complex.ofReal_neg]
    congr 1
    ring
  | cons a as ih =>
    simp only [listSpectrum, spectralStep, mul_neg, neg_neg, map_div₀, map_add, map_mul,
      Complex.conj_natCast, map_one, ← ih]

private theorem listSpectrum_re_neg (l : List ℕ) (t : ℝ) :
    (listSpectrum l (-t)).re = (listSpectrum l t).re := by
  rw [listSpectrum_conj]
  rfl

private theorem spectralStep_re (a : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    (spectralStep a f t).re =
      ((f ((a : ℝ) * t)).re + (a : ℝ) * (f (-t)).re) / ((a : ℝ) + 1) := by
  unfold spectralStep
  have h : ((a : ℂ) + 1)⁻¹ = (((a : ℝ) + 1)⁻¹ : ℝ) := by push_cast; rfl
  rw [div_eq_mul_inv, h]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero, div_eq_mul_inv]

private theorem listSpectrum_integral_zero (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a)
    (n : ℕ) (hn : 0 < n) :
    (∫ t in (0 : ℝ)..2 * Real.pi, (listSpectrum l ((n : ℝ) * t)).re) = 0 := by
  induction l generalizing n with
  | nil =>
    have hcos (t : ℝ) : (listSpectrum [] ((n : ℝ) * t)).re = Real.cos ((n : ℝ) * t) := by
      simp only [listSpectrum, phase, mul_one]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    simp_rw [hcos]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [intervalIntegral.integral_comp_mul_left Real.cos hnR, integral_cos, mul_zero,
      Real.sin_zero, sub_zero]
    have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      convert Real.sin_nat_mul_pi (n * 2) using 2
      push_cast
      ring
    rw [hsin, smul_zero]
  | cons a as ih =>
    have ha : 0 < a := hl a (by simp)
    have hs : ∀ b ∈ as, 1 ≤ b := fun b hb => hl b (by simp [hb])
    have he (t : ℝ) :
        (listSpectrum (a :: as) ((n : ℝ) * t)).re =
          ((listSpectrum as ((a * n : ℕ) * t)).re +
            (a : ℝ) * (listSpectrum as ((n : ℝ) * t)).re) / ((a : ℝ) + 1) := by
      rw [listSpectrum, spectralStep_re, listSpectrum_re_neg]
      push_cast
      rw [mul_assoc]
    simp_rw [he]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by
        exact Complex.continuous_re.comp ((listSpectrum_continuous as).comp (by fun_prop))) _ _)
        (Continuous.intervalIntegrable (by
          exact continuous_const.mul (Complex.continuous_re.comp
            ((listSpectrum_continuous as).comp (by fun_prop)))) _ _),
      intervalIntegral.integral_const_mul, ih hs (a*n) (Nat.mul_pos ha hn), ih hs n hn]
    simp

/-- A list containing K₂ has a real cosine spectrum and a positive-time zero. -/
theorem listSpectrum_zero_of_two (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) (h1 : 1 ∈ l) :
    ∃ t : ℝ, 0 < t ∧ listSpectrum l t = 0 := by
  have hperm := listSpectrum_perm (List.perm_cons_erase h1)
  rw [hperm]
  let f : ℝ → ℝ := fun t => (listSpectrum (1 :: l.erase 1) t).re
  have hc : Continuous f := Complex.continuous_re.comp (listSpectrum_continuous _)
  have h0 : 0 < f 0 := by simp [f, listSpectrum_at_zero]
  have hi : (∫ t in (0 : ℝ)..2 * Real.pi, f t) = 0 := by
    have h := listSpectrum_integral_zero (1 :: l.erase 1)
      (fun a hm => hl a ((List.perm_cons_erase h1).mem_iff.mpr hm)) 1 (by decide)
    simpa [f] using h
  have hperiod : 0 < 2 * Real.pi := by positivity
  obtain ⟨s, hs, hfs⟩ : ∃ s ∈ Set.Ioc 0 (2 * Real.pi), f s < 0 := by
    by_contra! he
    have hp := intervalIntegral.integral_pos hperiod hc.continuousOn he
      ⟨0, ⟨le_rfl, hperiod.le⟩, h0⟩
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hs.1.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f s) (f 0) from ⟨hfs.le, h0.le⟩)
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro h
    rw [← h] at hft
    exact h0.ne' hft
  refine ⟨t, htpos, Complex.ext hft ?_⟩
  change (spectralStep 1 (listSpectrum (l.erase 1)) t).im = 0
  rw [spectralStep]
  simp only [Nat.cast_one, one_mul, listSpectrum_conj]
  rw [div_eq_mul_inv, show (1 + 1 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp [Complex.mul_im, Complex.add_im]

private theorem sorted_four (a b c d : ℕ) :
    ∃ a' b' c' d' : ℕ, a' ≤ b' ∧ b' ≤ c' ∧ c' ≤ d' ∧
      ([a', b', c', d'] : List ℕ).Perm [d, c, b, a] := by
  let l : List ℕ := [d, c, b, a]
  let s := l.mergeSort (fun a b => decide (a ≤ b))
  have hp : s.Perm l := List.mergeSort_perm _ _
  have hs : s.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have hl : s.length = 4 := hp.length_eq
  obtain ⟨a', b', c', d', h⟩ := List.length_eq_four.mp hl
  rw [h] at hp hs
  have h₁ := (List.pairwise_cons.mp hs).1 b' (by simp)
  have h₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c' (by simp)
  have h₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).1 d'
    (by simp)
  exact ⟨a', b', c', d', h₁, h₂, h₃, hp⟩

private theorem four_nonzero (a b c d : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (t : ℝ) :
    fourSpectrum a b c d t ≠ 0 := by
  obtain ⟨a', b', c', d', hab', hbc', hcd', hperm⟩ := sorted_four a b c d
  have ha' : 2 ≤ a' := by
    have hm : a' ∈ [d, c, b, a] := hperm.mem_iff.mp (by simp)
    simp at hm
    omega
  have h : ([d', c', b', a'] : List ℕ).Perm [d, c, b, a] := by
    exact (List.reverse_perm [a', b', c', d']).trans hperm
  rw [fourSpectrum_eq_listSpectrum, ← listSpectrum_perm h, ← fourSpectrum_eq_listSpectrum]
  exact four_nonzero_sorted mixedPairFloor tripleFloorEvidence
    FourCertificate.fourCertificateEvidence a' b' c' d' ha' hab' hbc' hcd' t

private theorem positive_floor_of_periodic_nonzero (f : ℝ → ℂ) {p : ℝ}
    (hp : 0 < p) (hc : Continuous f) (hperiod : Function.Periodic f p)
    (hn : ∀ t, f t ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ t, C ≤ ‖f t‖ := by
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0 : ℝ) p).Nonempty from ⟨0, le_rfl, hp.le⟩) hc.norm.continuousOn
  refine ⟨‖f s‖, norm_pos_iff.mpr (hn s), fun t => ?_⟩
  obtain ⟨y, hy, he⟩ := hperiod.exists_mem_Ico₀ hp t
  rw [he]
  exact hs ⟨hy.1, hy.2.le⟩

theorem four_direct_sedentary_iff (a b c d : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) :
    SedentaryAt (fourGraph a b c d) u ↔ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    by_contra! hn
    have h1 : 1 ∈ [d, c, b, a] := by simp; omega
    obtain ⟨t, ht, hz⟩ := listSpectrum_zero_of_two [d, c, b, a] (by
      intro m hm
      simp at hm
      omega) h1
    have h := hbound t ht
    rw [four_amplitude_eq_spectrum, fourSpectrum_eq_listSpectrum, hz, norm_zero] at h
    linarith
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have hn := four_nonzero a b c d h₁ h₂ h₃ h₄
    obtain ⟨C, hC, hfloor⟩ := positive_floor_of_periodic_nonzero (fourSpectrum a b c d)
      (show 0 < 2 * Real.pi by positivity)
      (by rw [fourSpectrum_eq_listSpectrum]; exact listSpectrum_continuous _)
      (by rw [fourSpectrum_eq_listSpectrum]; exact listSpectrum_periodic _) hn
    exact ⟨C, hC, fun t _ => by rw [four_amplitude_eq_spectrum]; exact hfloor t⟩

/-- The single- and triple-factor return floors give the Cartesian classification. -/
theorem four_box_sedentary_iff (a b c d : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1)) :
    SedentaryAt (fourBox a b c d) u ↔ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    by_contra! hn
    have ht : 0 < Real.pi / 2 := by positivity
    have hz : amplitude (fourBox a b c d) u (Real.pi / 2) = 0 := by
      rw [fourBox_amplitude, boxTriple, boxPair, box_triple_amplitude]
      rcases (show a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 by omega) with h | h | h | h
      · subst a; rw [complete_two_zero, zero_mul, zero_mul, zero_mul]
      · subst b; rw [complete_two_zero, mul_zero, zero_mul, zero_mul]
      · subst c; rw [complete_two_zero, mul_zero, zero_mul]
      · subst d; rw [complete_two_zero, mul_zero]
    have h := hbound _ ht
    rw [hz, norm_zero] at h
    linarith
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨C, hC, hCbound⟩ := (box_triple_sedentary_iff a b c ha hb hc u.1).2 ⟨h₁, h₂, h₃⟩
    obtain ⟨D, hD, hDbound⟩ := (complete_sedentary_iff d hd u.2).2 h₄
    refine ⟨C * D, mul_pos hC hD, fun t ht => ?_⟩
    rw [fourBox_amplitude, norm_mul]
    exact mul_le_mul (hCbound t ht) (hDbound t ht) hD.le (norm_nonneg _)

theorem four_family_sedentariness (a b c d : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ((∀ u, SedentaryAt (fourBox a b c d) u) ↔ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d) ∧
    ((∀ u, SedentaryAt (fourGraph a b c d) u) ↔ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d) := by
  exact ⟨⟨fun h => (four_box_sedentary_iff a b c d ha hb hc hd default).1 (h default),
    fun h u => (four_box_sedentary_iff a b c d ha hb hc hd u).2 h⟩,
    ⟨fun h => (four_direct_sedentary_iff a b c d ha hb hc hd default).1 (h default),
      fun h u => (four_direct_sedentary_iff a b c d ha hb hc hd u).2 h⟩⟩

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
