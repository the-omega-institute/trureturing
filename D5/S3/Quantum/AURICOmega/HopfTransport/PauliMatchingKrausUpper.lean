/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingKrausUpper
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingKrausUpper
   mirror-E: none(waiver:kernel-checked-kraus-matching-upper)
   anchors: []
   utility: none
   digest: Sharp singlet matching-gap bound for finite trace-preserving Kraus families. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound

/-! # Upper bound on the singlet matching gap

Omega original.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper

open Finset Matrix
open scoped BigOperators RealInnerProductSpace
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell (PairMatrix singletBell)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal (JointTable HasMarginals)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
  (bellEigenvalue shiftAmplitude normalizedPauliWeight bell_kraus_sector_decomposition)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound (sharp_matching_scalar)
open D5.S3.Quantum.FiniteDimensional (bornProbability)

section MatchingCuts

private theorem xor_involutive : ∀ t x : Fin 4, (x ^^^ t) ^^^ t = x := by decide

private theorem xor_left_inv : ∀ i d : Fin 4, i ^^^ (i ^^^ d) = d := by decide

private theorem zero_xor : ∀ t : Fin 4, (0 : Fin 4) ^^^ t = t := by decide

private def xorOrder (t : Fin 4) : Fin 4 ≃ Fin 4 :=
  Function.Involutive.toPerm (fun e => e ^^^ t) (xor_involutive t)

private def selectedPenalty (p r : Fin 4 → ℝ) (axis : Fin 4) (cut : Finset (Fin 4)) : ℝ :=
  ∑ i, if i ∈ cut then p i else r (i ^^^ axis)

private theorem pointwise_minimum_cut (p r : Fin 4 → ℝ) (axis : Fin 4) :
    ∃ cut, selectedPenalty p r axis cut = ∑ i, min (p i) (r (i ^^^ axis)) := by
  classical
  refine ⟨univ.filter (fun i => p i ≤ r (i ^^^ axis)), ?_⟩
  unfold selectedPenalty
  apply sum_congr rfl
  intro i _
  by_cases h : p i ≤ r (i ^^^ axis)
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

private def wordCost (cut : Finset (Fin 4)) (shiftDifference left : Fin 4) : ℕ :=
  (if left ∈ cut then 1 else 0) + (if left ^^^ shiftDifference ∈ cut then 0 else 1)

private theorem xor_eq_iff_eq_xor (i e x : Fin 4) :
    i ^^^ e = x ↔ i = x ^^^ e := by
  constructor
  · intro h
    rw [← h, xor_involutive]
  · intro h
    rw [h, xor_involutive]

private theorem xor_ne_self {e : Fin 4} (he : e ≠ 0) (i : Fin 4) :
    i ^^^ e ≠ i := by
  intro h
  apply he
  rw [← xor_left_inv i e, h, Fin.xor_self]

private theorem target_word_cost : ∀ (cut : Finset (Fin 4)) (i : Fin 4),
    wordCost cut 0 i = 1 := by
  intro cut i
  by_cases hi : i ∈ cut <;> simp [wordCost, hi]

private theorem singleton_or_complement_cost :
    ∀ (cut : Finset (Fin 4)), (cut.card = 1 ∨ cut.card = 3) →
    ∀ e : Fin 4, e ≠ 0 → ∃ free : Fin 4,
      ∀ i : Fin 4, wordCost cut e i =
        if i = free then 0 else if i = (free ^^^ e) then 2 else 1 := by
  intro cut hcard e he
  rcases hcard with hsingle | hcomplement
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hsingle
    refine ⟨a ^^^ e, fun i => ?_⟩
    simp only [wordCost, Finset.mem_singleton, xor_eq_iff_eq_xor, xor_involutive]
    by_cases hfree : i = a ^^^ e
    · subst i
      simp [xor_ne_self he a]
    · by_cases hi : i = a
      · subst i
        simp [Ne.symm (xor_ne_self he a)]
      · simp [hfree, hi]
  · have hsingle : cutᶜ.card = 1 := by
      rw [Finset.card_compl, hcomplement, Fintype.card_fin]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsingle
    have hmem (i : Fin 4) : i ∈ cut ↔ i ≠ a := by
      have h := Finset.ext_iff.mp ha i
      simpa only [Finset.mem_compl, Finset.mem_singleton, not_not] using not_congr h
    refine ⟨a, fun i => ?_⟩
    have htrans : i ^^^ e ∈ cut ↔ i ≠ a ^^^ e :=
      (hmem (i ^^^ e)).trans (not_congr (xor_eq_iff_eq_xor i e a))
    simp only [wordCost, hmem i, htrans]
    by_cases hfree : i = a
    · subst i
      simp [Ne.symm (xor_ne_self he a)]
    · by_cases hi : i = a ^^^ e
      · subst i
        simp [xor_ne_self he a]
      · simp [hfree, hi]

private theorem two_element_cut_cost :
    ∀ (cut : Finset (Fin 4)), cut.card = 2 →
    ∃ v : Fin 4, v ≠ 0 ∧
      (∀ i : Fin 4, wordCost cut v i = 1) ∧
      ∀ e : Fin 4, e ≠ 0 → e ≠ v → ∃ free : Fin 4,
        ∀ i : Fin 4, wordCost cut e i =
          if i = free ∨ i = (free ^^^ v) then 0 else 2 := by
  intro cut hcard
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  let cut : Finset (Fin 4) := {a,b}
  let v := a ^^^ b
  have hav : a ^^^ v = b := xor_left_inv a b
  have hbv : b ^^^ v = a := by rw [← hav, xor_involutive]
  have hv : v ≠ 0 := by
    intro h
    rw [h, Fin.xor_zero] at hav
    exact hab hav
  have hinvariant (i : Fin 4) : i ^^^ v ∈ cut ↔ i ∈ cut := by
    simp only [cut, Finset.mem_insert, Finset.mem_singleton, xor_eq_iff_eq_xor, hav, hbv, or_comm]
  refine ⟨v, hv, ?_, ?_⟩
  · intro i
    change wordCost cut v i = 1
    by_cases hi : i ∈ cut <;> simp [wordCost, hinvariant i, hi]
  · intro e he hev
    have hdisplace (i : Fin 4) (hi : i ∈ cut) : i ^^^ e ∉ cut := by
      simp only [cut, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with hi | hi
      · rw [hi]
        rintro (h | h)
        · exact xor_ne_self he a h
        · exact hev ((xor_left_inv a e).symm.trans (congrArg (fun x => a ^^^ x) h))
      · rw [hi]
        rintro (h | h)
        · have hab' : a ^^^ e = b := ((xor_eq_iff_eq_xor b e a).mp h).symm
          exact hev ((xor_left_inv a e).symm.trans (congrArg (fun x => a ^^^ x) hab'))
        · exact xor_ne_self he b h
    have htranslated : cut.map (xorOrder e).toEmbedding = cutᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_compl.mpr (hdisplace j hj)
      · rw [Finset.card_map, Finset.card_compl, Fintype.card_fin]
        simp only [cut, Finset.card_pair hab]
        omega
    have hflip (i : Fin 4) : i ∉ cut ↔ i ^^^ e ∈ cut := by
      rw [← Finset.mem_compl, ← htranslated, Finset.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        simpa only [show ∀ j : Fin 4, (xorOrder e).toEmbedding j = j ^^^ e from fun _ => rfl,
          xor_involutive] using hj
      · intro hi
        exact ⟨i ^^^ e, hi, xor_involutive e i⟩
    have hpair : (a ^^^ e) ^^^ v = b ^^^ e := by
      have hpow : (4 : ℕ) = 2 ^ 2 := rfl
      rw [Fin.xor_assoc hpow, Fin.xor_comm e v, ← Fin.xor_assoc hpow, hav]
    refine ⟨a ^^^ e, fun i => ?_⟩
    have hfree : i ∉ cut ↔ i = a ^^^ e ∨ i = (a ^^^ e) ^^^ v := by
      rw [hflip, hpair]
      simp only [cut, Finset.mem_insert, Finset.mem_singleton, xor_eq_iff_eq_xor]
    change wordCost cut e i = if i = a ^^^ e ∨ i = (a ^^^ e) ^^^ v then 0 else 2
    simp only [wordCost, ← hfree]
    by_cases hi : i ∈ cut
    · have hj : i ^^^ e ∉ cut := hdisplace i hi
      simp [hi, hj]
    · simp [hi, (hflip i).mp hi]

private theorem xor_cancel_middle : ∀ a b t : Fin 4,
    a ^^^ ((a ^^^ b) ^^^ t) = b ^^^ t := by decide

private theorem selected_penalty_eq_word_weight (p r : Fin 4 → ℝ) (w : JointTable)
    (table : HasMarginals p r w) (t : Fin 4) (cut : Finset (Fin 4)) :
    selectedPenalty p r t cut =
      ∑ i, ∑ j, (wordCost cut ((i ^^^ j) ^^^ t) i : ℝ) * w i j := by
  let row : Fin 4 → ℝ := fun i => if i ∈ cut then p i else 0
  let col : Fin 4 → ℝ := fun j => if j ^^^ t ∈ cut then 0 else r j
  have hsplit : selectedPenalty p r t cut = ∑ i, (row i + col (i ^^^ t)) := by
    unfold selectedPenalty
    apply Finset.sum_congr rfl
    intro i _
    have ht : (i ^^^ t) ^^^ t = i := (xorOrder t).symm_apply_apply i
    by_cases hi : i ∈ cut <;> simp [row, col, ht, hi]
  have hrow (i : Fin 4) : row i = ∑ j, if i ∈ cut then w i j else 0 := by
    by_cases hi : i ∈ cut <;> simp [row, hi, table.2.1 i]
  have hcol (j : Fin 4) : col j = ∑ i, if j ^^^ t ∈ cut then 0 else w i j := by
    by_cases hj : j ^^^ t ∈ cut <;> simp [col, hj, table.2.2 j]
  calc
    _ = (∑ i, row i) + ∑ j, col j := by
      rw [hsplit, Finset.sum_add_distrib]
      congr 1
      change (∑ i, col ((xorOrder t) i)) = ∑ j, col j
      exact Equiv.sum_comp (xorOrder t) col
    _ = ∑ i, ∑ j, ((if i ∈ cut then w i j else 0) +
          (if j ^^^ t ∈ cut then 0 else w i j)) := by
      simp_rw [hrow, hcol, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun (j i : Fin 4) => if j ^^^ t ∈ cut then 0 else w i j)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [wordCost, xor_cancel_middle, Nat.cast_add]
      by_cases hi : i ∈ cut <;> by_cases hj : j ^^^ t ∈ cut <;> simp [hi, hj]
      ring

/-- Each actual Pauli word belongs to its XOR displacement sector. -/
private theorem selected_penalty_by_shift (p r : Fin 4 → ℝ) (w : JointTable)
    (table : HasMarginals p r w) (t : Fin 4) (cut : Finset (Fin 4)) :
    selectedPenalty p r t cut =
      ∑ d, ∑ i, (wordCost cut (d ^^^ t) i : ℝ) * w i (i ^^^ d) := by
  rw [selected_penalty_eq_word_weight p r w table t cut]
  rw [Finset.sum_comm (f := fun (d i : Fin 4) => (wordCost cut (d ^^^ t) i : ℝ) * w i (i ^^^ d))]
  apply Finset.sum_congr rfl
  intro i _
  let f : Fin 4 → ℝ := fun j => (wordCost cut ((i ^^^ j) ^^^ t) i : ℝ) * w i j
  change (∑ j, f j) = _
  calc
    _ = ∑ d, f ((xorOrder i) d) := (Equiv.sum_comp (xorOrder i) f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      have hcomm : ∀ a b : Fin 4, a ^^^ b = b ^^^ a := by decide
      have hcancel : ∀ a b : Fin 4, a ^^^ (a ^^^ b) = b := by decide
      change (wordCost cut ((i ^^^ (d ^^^ i)) ^^^ t) i : ℝ) * w i (d ^^^ i) = _
      rw [hcomm d i, hcancel]

private theorem actual_bound_of_each_cut (q limit : ℝ) (p r : Fin 4 → ℝ) (t : Fin 4)
    (h : ∀ cut, q - selectedPenalty p r t cut ≤ limit) :
    q - ∑ i, min (p i) (r (i ^^^ t)) ≤ limit := by
  obtain ⟨cut, hcut⟩ := pointwise_minimum_cut p r t
  rw [← hcut]
  exact h cut

end MatchingCuts

section FourierCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem quarter_norm_sq (a : E) :
    ‖(1 / 4 : ℝ) • a‖ ^ 2 = ‖a‖ ^ 2 / 16 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  ring

private theorem square_sum_and_difference (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

omit [InnerProductSpace ℝ E] in
private theorem square_norm_difference_le (a b : E) :
    (‖a‖ - ‖b‖) ^ 2 ≤ ‖a - b‖ ^ 2 := by
  have h := abs_norm_sub_norm_le a b
  rw [← sq_abs (‖a‖ - ‖b‖)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The three nonconstant coefficients on four Bell labels listed by an eigenpair
partition, using the normalized Fourier transform. -/
private def pairCharacter (a b c d : E) : E := (1 / 4 : ℝ) • ((a + b) - (c + d))

private def sumDifferenceCharacter (a b c d : E) : E := (1 / 4 : ℝ) • ((a - b) + (c - d))

private def differenceDifferenceCharacter (a b c d : E) : E := (1 / 4 : ℝ) • ((a - b) - (c - d))

/-- Costs 0 on the constant coefficient, 2 on the pair character, and 1 on
each remaining character. Both cross-pair phases enter only via the inner product. -/
private theorem singleton_cost_identity (a b c d : E) :
    2 * ‖pairCharacter a b c d‖ ^ 2 + ‖sumDifferenceCharacter a b c d‖ ^ 2 +
        ‖differenceDifferenceCharacter a b c d‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 - ⟪a + b, c + d⟫) / 4 := by
  simp only [pairCharacter, sumDifferenceCharacter, differenceDifferenceCharacter, quarter_norm_sq]
  rw [norm_sub_sq_real (a + b) (c + d)]
  linarith [square_sum_and_difference a b, square_sum_and_difference c d,
    square_sum_and_difference (a - b) (c - d)]

private theorem singleton_cost_lower_bound (a b c d : E) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 - (‖a‖ + ‖b‖) * (‖c‖ + ‖d‖)) / 4 ≤
      2 * ‖pairCharacter a b c d‖ ^ 2 + ‖sumDifferenceCharacter a b c d‖ ^ 2 +
        ‖differenceDifferenceCharacter a b c d‖ ^ 2 := by
  rw [singleton_cost_identity]
  have h := (real_inner_le_norm (a + b) (c + d)).trans
    (mul_le_mul (norm_add_le a b) (norm_add_le c d) (norm_nonneg _) (by positivity))
  linarith

/-- Costs 0 on the constant and pair coefficients and 2 on the other two. -/
private theorem two_pair_cost_identity (a b c d : E) :
    2 * ‖sumDifferenceCharacter a b c d‖ ^ 2 + 2 * ‖differenceDifferenceCharacter a b c d‖ ^ 2 =
      (‖a - b‖ ^ 2 + ‖c - d‖ ^ 2) / 4 := by
  simp only [sumDifferenceCharacter, differenceDifferenceCharacter, quarter_norm_sq]
  linarith [square_sum_and_difference (a - b) (c - d)]

private theorem two_pair_cost_lower_bound (a b c d : E) :
    ((‖a‖ - ‖b‖) ^ 2 + (‖c‖ - ‖d‖) ^ 2) / 4 ≤
      2 * ‖sumDifferenceCharacter a b c d‖ ^ 2 +
      2 * ‖differenceDifferenceCharacter a b c d‖ ^ 2 := by
  rw [two_pair_cost_identity]
  linarith [square_norm_difference_le a b, square_norm_difference_le c d]

end FourierCost

section AmplitudeBounds

private theorem cross_term_bound (x y z : Fin 3 → ℝ) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : (∑ i, (x i) ^ 2) = 3 * a ^ 2)
    (hyz : (∑ i, (y i) ^ 2) + (∑ i, (z i) ^ 2) = 6 * c ^ 2) :
    (∑ i, x i * (y i + z i)) ≤ 6*c*a := by
  have hsum : (∑ i, (y i + z i)^2) ≤ 12*c^2 := by
    calc
      _ ≤ ∑ i, 2 * ((y i)^2 + (z i)^2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (y i - z i)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hyz]; ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin 3)) x (fun i => y i + z i)
  rw [hx] at hcs
  have hb := Real.sqrt_le_sqrt hsum
  have hbound : Real.sqrt (3*a^2) * Real.sqrt (12*c^2) = 6*c*a := by
    have he : (3*a^2) * (12*c^2) = (6*c*a)^2 := by ring
    rw [← Real.sqrt_mul (by positivity), he, Real.sqrt_sq (by positivity)]
  exact hcs.trans ((mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq hbound)

/-- Aggregating three singleton-cut sectors loses no sharpness at equal amplitude profiles. -/
private theorem singleton_aggregate_upper (a b c : ℝ) (A B C D : Fin 3 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : (∑ i, (A i) ^ 2) = 3 * a ^ 2)
    (hB : (∑ i, (B i) ^ 2) = 3 * b ^ 2)
    (hCD : (∑ i, (C i) ^ 2) + (∑ i, (D i) ^ 2) = 6 * c ^ 2)
    (target offTarget : ℝ)
    (hTarget : target = 1 - 3 * a ^ 2)
    (hOff : offTarget = 3 - 3 * b ^ 2 - 6 * c ^ 2) :
    target - (target + offTarget)/4 -
      (3*a^2 + 3*b^2 + 6*c^2 - ∑ i, (A i + B i) * (C i + D i))/4
      ≤ (3/4) * (-4*a^2 + 2*c*(a+b)) := by
  have hA' := cross_term_bound A C D a c ha hc hA hCD
  have hB' := cross_term_bound B C D b c hb hc hB hCD
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hTarget, hOff]
  linarith [show 6*c*a+6*c*b=6*c*(a+b) by ring]

/-- Replacing the sector amplitudes by a single pair of root-mean squares can
only lower the paired squared-distance penalty. -/
private theorem merged_pair_cost_le {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : (∑ i, (x i) ^ 2) = a ^ 2) (hy : (∑ i, (y i) ^ 2) = b ^ 2) :
    (a-b)^2 ≤ ∑ i, (x i - y i)^2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset ι) x y
  rw [hx, hy, Real.sqrt_sq ha, Real.sqrt_sq hb] at hcs
  have exp : (∑ i, (x i-y i)^2) =
      (∑ i, (x i)^2) + (∑ i, (y i)^2) - 2 * ∑ i, x i*y i := by
    calc
      _ = ∑ i, ((x i)^2+(y i)^2-2*(x i*y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [exp, hx, hy]
  nlinarith

private theorem distance_penalty_le_weight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 / 4 ≤ (a^2+b^2) / 4 := by
  nlinarith [mul_nonneg ha hb]

/-- The pair without the singlet can be removed from the upper bound because
it contributes only nonnegative penalties. -/
private theorem pair_aggregate_upper (a b x y otherWeight otherDistance : ℝ)
    (ha : a ^ 2 + x ^ 2 = 1) (hb : b ^ 2 + y ^ 2 = 1)
    (hOtherWeight : 0 ≤ otherWeight) (hOtherDistance : 0 ≤ otherDistance) :
    x^2 - (x^2+y^2+otherWeight)/4 - ((a-b)^2+otherDistance)/4
      ≤ 1/2-a^2+a*b/2 := by
  nlinarith

private def otherFirst : Fin 3 → Fin 4 := ![2, 3, 1]

private def otherSecond : Fin 3 → Fin 4 := ![3, 1, 2]

private theorem remaining_labels_sum (f : Fin 4 → ℝ) (e : Fin 3) :
    f e.succ + f (otherFirst e) + f (otherSecond e) = ∑ a : Fin 3, f a.succ := by
  fin_cases e <;> simp [otherFirst, otherSecond, Fin.sum_univ_three] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In the reordered displacement index, displacement 0 is the target. -/
private def singletonSectorCost (amp : Fin 4 → Fin 4 → E) (e : Fin 3) : ℝ :=
  let a := amp e.succ 0
  let b := amp e.succ e.succ
  let c := amp e.succ (otherFirst e)
  let d := amp e.succ (otherSecond e)
  2 * ‖pairCharacter a b c d‖ ^ 2 + ‖sumDifferenceCharacter a b c d‖ ^ 2 +
    ‖differenceDifferenceCharacter a b c d‖ ^ 2

private theorem singleton_cut_amplitude_upper (amp : Fin 4 → Fin 4 → E)
    (hbudget : ∀ a, ∑ e, ‖amp e a‖ ^ 2 = 1) :
    ‖amp 0 0‖ ^ 2 - (∑ a, ‖amp 0 a‖ ^ 2) / 4 - (∑ e, singletonSectorCost amp e)
      ≤ 3 * (1 + Real.sqrt 129) / 64 := by
  let A (e : Fin 3) := ‖amp e.succ 0‖
  let B (e : Fin 3) := ‖amp e.succ e.succ‖
  let C (e : Fin 3) := ‖amp e.succ (otherFirst e)‖
  let D (e : Fin 3) := ‖amp e.succ (otherSecond e)‖
  let a := Real.sqrt ((∑ e, (A e)^2) / 3)
  let b := Real.sqrt ((∑ e, (B e)^2) / 3)
  let c := Real.sqrt (((∑ e, (C e)^2) + (∑ e, (D e)^2)) / 6)
  have hA : (∑ e, (A e)^2) = 3 * a^2 := by
    dsimp only [a]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hB : (∑ e, (B e)^2) = 3 * b^2 := by
    dsimp only [b]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hCD : (∑ e, (C e)^2) + (∑ e, (D e)^2) = 6 * c^2 := by
    dsimp only [c]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hzero := hbudget 0
  rw [Fin.sum_univ_succ] at hzero
  change ‖amp 0 0‖^2 + (∑ e, (A e)^2) = 1 at hzero
  rw [hA] at hzero
  have hrest : (∑ k : Fin 3, ‖amp 0 k.succ‖ ^ 2) = 3 - 3 * b^2 - 6 * c^2 := by
    have hEach (k : Fin 3) : ‖amp 0 k.succ‖ ^ 2 + (∑ e : Fin 3, ‖amp e.succ k.succ‖ ^ 2) = 1 := by
      have h := hbudget k.succ
      rw [Fin.sum_univ_succ] at h
      exact h
    have h := sum_congr (s₁ := (univ : Finset (Fin 3))) rfl fun k _ => hEach k
    rw [sum_add_distrib, sum_comm (f := fun k e : Fin 3 => ‖amp e.succ k.succ‖ ^ 2)] at h
    have hs (e : Fin 3) :
        (∑ k : Fin 3, ‖amp e.succ k.succ‖ ^ 2) = (B e)^2 + (C e)^2 + (D e)^2 :=
      (remaining_labels_sum (fun k => ‖amp e.succ k‖ ^ 2) e).symm
    simp_rw [hs, sum_add_distrib] at h
    norm_num at h
    linarith
  have hbudget' : b^2 + 2 * c^2 ≤ 1 := by
    linarith [sum_nonneg (s := (univ : Finset (Fin 3))) (fun k _ => sq_nonneg ‖amp 0 k.succ‖)]
  have hcost :
      (3*a^2 + 3*b^2 + 6*c^2 - ∑ e, (A e + B e) * (C e + D e)) / 4 ≤
          ∑ e, singletonSectorCost amp e := by
    have h := sum_le_sum (s := (univ : Finset (Fin 3))) fun (e : Fin 3) _ =>
      singleton_cost_lower_bound (amp e.succ 0) (amp e.succ e.succ)
        (amp e.succ (otherFirst e)) (amp e.succ (otherSecond e))
    change (∑ e, ((A e)^2 + (B e)^2 + (C e)^2 + (D e)^2 -
      (A e + B e) * (C e + D e)) / 4) ≤ _ at h
    change _ ≤ ∑ e, singletonSectorCost amp e at h
    calc
      _ = ∑ e, ((A e)^2 + (B e)^2 + (C e)^2 + (D e)^2 -
          (A e + B e) * (C e + D e)) / 4 := by
        simp only [← sum_div, sum_sub_distrib, sum_add_distrib]
        linarith
      _ ≤ _ := h
  have hAgg := singleton_aggregate_upper a b c A B C D
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hA hB hCD (‖amp 0 0‖ ^ 2) (∑ k : Fin 3, ‖amp 0 k.succ‖ ^ 2)
    (by linarith) hrest
  rw [Fin.sum_univ_succ]
  have hScalar := (sharp_matching_scalar (a, b, c) hbudget').1
  dsimp only at hScalar
  linarith

/-- Non-target sector penalty for a two-element cut.
Label order puts the singlet pair first and the other pair second. -/
private def pairSectorCost (ordinary : Fin 3) (amp : Fin 4 → Fin 4 → E) (e : Fin 3) : ℝ :=
  let v := amp e.succ
  if e = ordinary then (∑ j, ‖v j‖ ^ 2) / 4
  else
    2 * ‖sumDifferenceCharacter (v 0) (v 1) (v 2) (v 3)‖ ^ 2 +
      2 * ‖differenceDifferenceCharacter (v 0) (v 1) (v 2) (v 3)‖ ^ 2

/-- Target sector 0 and Bell label 0 are the singlet reward; the two cheap
non-target sectors use the same pairing of Bell labels. -/
private theorem pair_cut_amplitude_upper (ordinary : Fin 3) (amp : Fin 4 → Fin 4 → E)
    (hbudget : ∀ j, ∑ e, ‖amp e j‖ ^ 2 = 1) :
    ‖amp 0 0‖ ^ 2 - (∑ j, ‖amp 0 j‖ ^ 2) / 4 - (∑ e, pairSectorCost ordinary amp e)
      ≤ 9 / 16 := by
  let A (e : Fin 3) := ‖amp e.succ 0‖
  let B (e : Fin 3) := ‖amp e.succ 1‖
  let C (e : Fin 3) := ‖amp e.succ 2‖
  let D (e : Fin 3) := ‖amp e.succ 3‖
  let a := Real.sqrt (∑ e, (A e)^2)
  let b := Real.sqrt (∑ e, (B e)^2)
  let x := ‖amp 0 0‖
  let y := ‖amp 0 1‖
  let otherWeight := ‖amp 0 2‖ ^ 2 + ‖amp 0 3‖ ^ 2
  let otherDistance := ∑ e, (C e - D e)^2
  have hA : (∑ e, (A e)^2) = a^2 := (Real.sq_sqrt (by positivity)).symm
  have hB : (∑ e, (B e)^2) = b^2 := (Real.sq_sqrt (by positivity)).symm
  have ha : a^2 + x^2 = 1 := by
    have h := hbudget 0
    rw [Fin.sum_univ_succ] at h
    change x^2 + (∑ e, (A e)^2) = 1 at h
    rw [hA] at h
    linarith
  have hb : b^2 + y^2 = 1 := by
    have h := hbudget 1
    rw [Fin.sum_univ_succ] at h
    change y^2 + (∑ e, (B e)^2) = 1 at h
    rw [hB] at h
    linarith
  have hbLe : b ≤ 1 := by
    have h : b^2 ≤ (1 : ℝ)^2 := by nlinarith only [hb, sq_nonneg y]
    exact le_of_sq_le_sq h (by norm_num)
  have hsector (e : Fin 3) :
      ((A e - B e)^2 + (C e - D e)^2) / 4 ≤ pairSectorCost ordinary amp e := by
    by_cases he : e = ordinary
    · subst e
      simp only [pairSectorCost, ite_true, Fin.sum_univ_four]
      have hAB := distance_penalty_le_weight (A ordinary) (B ordinary)
        (norm_nonneg _) (norm_nonneg _)
      have hCD := distance_penalty_le_weight (C ordinary) (D ordinary)
        (norm_nonneg _) (norm_nonneg _)
      change ((A ordinary - B ordinary)^2 + (C ordinary - D ordinary)^2) / 4 ≤
        ((A ordinary)^2 + (B ordinary)^2 + (C ordinary)^2 + (D ordinary)^2) / 4
      linarith
    · simpa only [pairSectorCost, he, ite_false] using
        two_pair_cost_lower_bound (amp e.succ 0) (amp e.succ 1) (amp e.succ 2) (amp e.succ 3)
  have hmerge := merged_pair_cost_le A B a b (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hA hB
  have hcost : ((a - b)^2 + otherDistance) / 4 ≤ ∑ e, pairSectorCost ordinary amp e := by
    calc
      _ ≤ ((∑ e, (A e - B e)^2) + otherDistance) / 4 := by linarith
      _ = ∑ e, ((A e - B e)^2 + (C e - D e)^2) / 4 := by
        simp only [← sum_div, sum_add_distrib, otherDistance]
      _ ≤ _ := sum_le_sum fun e _ => hsector e
  have hGain := pair_aggregate_upper a b x y otherWeight otherDistance ha hb
    (by unfold otherWeight; positivity) (by unfold otherDistance; positivity)
  have hBound : 1 / 2 - a ^ 2 + a * b / 2 ≤ 9 / 16 := by
    have hs : 0 ≤ (a - 1 / 4) ^ 2 + a * (1 - b) / 2 :=
      add_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hbLe))
        (by norm_num))
    linarith only [show (9 / 16 : ℝ) - (1 / 2 - a ^ 2 + a * b / 2) =
      (a - 1 / 4) ^ 2 + a * (1 - b) / 2 by ring, hs]
  calc
    _ ≤ x^2 - (x^2 + y^2 + otherWeight) / 4 -
        ((a - b)^2 + otherDistance) / 4 := by
      rw [Fin.sum_univ_four]
      change x^2 - (x^2 + y^2 + ‖amp 0 2‖^2 + ‖amp 0 3‖^2) / 4 - _ ≤ _
      unfold otherWeight
      linarith
    _ ≤ 1 / 2 - a^2 + a * b / 2 := hGain
    _ ≤ _ := hBound

end AmplitudeBounds

section KrausSectors

variable {κ : Type*} [Fintype κ]

private def order (axis : Fin 4) : Fin 4 → Fin 4 :=
  if axis = 2 then ![0, 2, 3, 1] else if axis = 3 then ![0, 3, 1, 2] else id

/-- Label 0 stays fixed and label 1 is the nonzero eigenpair partner. -/
private def bellPairOrder (axis : Fin 4) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (order axis) ((by decide : ∀ a, Function.Bijective (order a)) axis)

private theorem bellPairOrder_zero (axis : Fin 4) : bellPairOrder axis 0 = 0 := by
  fin_cases axis <;> decide

private theorem bellPairOrder_one (axis : Fin 4) (h : axis ≠ 0) : bellPairOrder axis 1 = axis := by
  fin_cases axis <;> first | decide | contradiction

private def walsh (k n : Fin 4) : ℤ :=
  ![![1, 1, 1, 1], ![-1, -1, 1, 1], ![-1, 1, -1, 1], ![-1, 1, 1, -1]] k n

private theorem eigenvalue_order (axis k a : Fin 4) (h : axis ≠ 0) :
    bellEigenvalue (bellPairOrder axis k) (bellPairOrder axis a) = (walsh k a : ℂ) := by
  fin_cases axis
  · exact (h rfl).elim
  all_goals
    fin_cases k <;> fin_cases a <;>
      norm_num [bellEigenvalue, bellPairOrder, order, walsh,
        D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.sign]

private theorem xor_eq_left : ∀ i x : Fin 4, (i ^^^ x = i) ↔ x = 0 := by decide

private theorem xor_eq_shift : ∀ i x e : Fin 4, (i ^^^ x = i ^^^ e) ↔ x = e := by decide

/-- The classical contribution of a fixed shift sector of a finite Kraus family. -/
private def sectorWordCost {κ : Type*} [Fintype κ] (K : κ → PairMatrix)
    (cut : Finset (Fin 4)) (d e : Fin 4) : ℝ :=
  ∑ x, (wordCost cut e x : ℝ) * ∑ k, normalizedPauliWeight (K k) x (x ^^^ d)

private def orderedAmplitude {κ : Type*} [Fintype κ] (K : κ → PairMatrix)
    (d i axis : Fin 4) (a : Fin 4) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun k => shiftAmplitude (K k) i (i ^^^ d) (bellPairOrder axis a)

private def meanAmplitude {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 4 → E) : E :=
  (1 / 4 : ℝ) • (v 0 + v 1 + v 2 + v 3)

private def coeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 4 → E) (k : Fin 4) : E :=
  ![meanAmplitude v, -pairCharacter (v 0) (v 1) (v 2) (v 3),
    -sumDifferenceCharacter (v 0) (v 1) (v 2) (v 3),
    -differenceDifferenceCharacter (v 0) (v 1) (v 2) (v 3)] k

local instance {ι : Type*} [Fintype ι] : InnerProductSpace ℝ (EuclideanSpace ℂ ι) :=
  InnerProductSpace.complexToReal

private theorem coeff_apply {κ : Type*} [Fintype κ] (K : κ → PairMatrix)
    (d i axis k : Fin 4) (s : κ) :
    coeff (orderedAmplitude K d i axis) k s =
      (∑ a, (walsh k a : ℂ) * shiftAmplitude (K s) i (i ^^^ d) (bellPairOrder axis a)) / 4 := by
  fin_cases k <;>
    simp [coeff, meanAmplitude, pairCharacter, sumDifferenceCharacter,
      differenceDifferenceCharacter,
      orderedAmplitude, walsh, Fin.sum_univ_four, Algebra.smul_def] <;> ring

/-- Cost is invariant under the relabeling of the four words by a Bell eigencharacter. -/
private theorem sectorWordCost_eq_coeff {κ : Type*} [Fintype κ] (K : κ → PairMatrix)
    (cut : Finset (Fin 4)) (d e i axis : Fin 4) (haxis : axis ≠ 0) :
    sectorWordCost K cut d e =
      ∑ n, (wordCost cut e (i ^^^ bellPairOrder axis n) : ℝ) *
        ‖coeff (orderedAmplitude K d i axis) n‖ ^ 2 := by
  let reindex := (bellPairOrder axis).trans
    (Function.Involutive.toPerm (fun x => i ^^^ x) (xor_left_inv i))
  unfold sectorWordCost
  rw [← reindex.sum_comp]
  apply sum_congr rfl
  intro n _
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  apply sum_congr rfl
  intro k _
  change normalizedPauliWeight (K k) (i ^^^ bellPairOrder axis n)
      ((i ^^^ bellPairOrder axis n) ^^^ d) = _
  obtain ⟨_, _, _, _, _, _, _, weight, _⟩ := bell_kraus_sector_decomposition 0 0 K
  have hw := weight k i (i ^^^ d) (i ^^^ bellPairOrder axis n)
    ((i ^^^ bellPairOrder axis n) ^^^ d) (by rw [xor_left_inv, xor_left_inv])
  rw [hw, Complex.sq_norm, coeff_apply, xor_left_inv i (bellPairOrder axis n)]
  congr 1
  rw [← (bellPairOrder axis).sum_comp
    (fun a => bellEigenvalue (bellPairOrder axis n) a * shiftAmplitude (K k) i (i ^^^ d) a)]
  simp_rw [eigenvalue_order axis n _ haxis]

private theorem singleton_sector_cost_exact {κ : Type*} [Fintype κ] (K : κ → PairMatrix)
    (cut : Finset (Fin 4)) (d e i : Fin 4) (he : e ≠ 0)
    (hfree : ∀ x, wordCost cut e x =
      if x = i then 0 else if x = i ^^^ e then 2 else 1) :
    let v := orderedAmplitude K d i e
    sectorWordCost K cut d e =
      2 * ‖pairCharacter (v 0) (v 1) (v 2) (v 3)‖ ^ 2 +
        ‖sumDifferenceCharacter (v 0) (v 1) (v 2) (v 3)‖ ^ 2 +
        ‖differenceDifferenceCharacter (v 0) (v 1) (v 2) (v 3)‖ ^ 2 := by
  dsimp only
  rw [sectorWordCost_eq_coeff K cut d e i e he]
  simp_rw [hfree, xor_eq_left, xor_eq_shift]
  fin_cases e
  · exact (he rfl).elim
  all_goals
    norm_num [Fin.sum_univ_four, coeff, bellPairOrder, order]

private theorem two_pair_sector_cost_exact {κ : Type*} [Fintype κ] (K : κ → PairMatrix)
    (cut : Finset (Fin 4)) (d e i axis : Fin 4) (haxis : axis ≠ 0)
    (hfree : ∀ x, wordCost cut e x = if x = i ∨ x = i ^^^ axis then 0 else 2) :
    let v := orderedAmplitude K d i axis
    sectorWordCost K cut d e =
      2 * ‖sumDifferenceCharacter (v 0) (v 1) (v 2) (v 3)‖ ^ 2 +
      2 * ‖differenceDifferenceCharacter (v 0) (v 1) (v 2) (v 3)‖ ^ 2 := by
  dsimp only
  rw [sectorWordCost_eq_coeff K cut d e i axis haxis]
  simp_rw [hfree, xor_eq_left, xor_eq_shift]
  fin_cases axis
  · exact (haxis rfl).elim
  all_goals
    norm_num [Fin.sum_univ_four, coeff, bellPairOrder, order]

private theorem add_sub_norm_sq (x y : EuclideanSpace ℂ κ) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

private theorem four_coeff_parseval (v : Fin 4 → EuclideanSpace ℂ κ) :
    (∑ n, ‖coeff v n‖ ^ 2) = (∑ n, ‖v n‖ ^ 2) / 4 := by
  have hquarter (a : EuclideanSpace ℂ κ) : ‖(1 / 4 : ℝ) • a‖ ^ 2 = ‖a‖ ^ 2 / 16 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    ring
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change ‖(1 / 4 : ℝ) • (v 0 + v 1 + v 2 + v 3)‖ ^ 2 +
      ‖-((1 / 4 : ℝ) • ((v 0 + v 1) - (v 2 + v 3)))‖ ^ 2 +
      ‖-((1 / 4 : ℝ) • ((v 0 - v 1) + (v 2 - v 3)))‖ ^ 2 +
      ‖-((1 / 4 : ℝ) • ((v 0 - v 1) - (v 2 - v 3)))‖ ^ 2 = _
  rw [show v 0 + v 1 + v 2 + v 3 = (v 0 + v 1) + (v 2 + v 3) by abel]
  simp only [norm_neg, hquarter]
  linarith [add_sub_norm_sq (v 0 + v 1) (v 2 + v 3),
    add_sub_norm_sq (v 0 - v 1) (v 2 - v 3),
    add_sub_norm_sq (v 0) (v 1), add_sub_norm_sq (v 2) (v 3)]

/-- If all four words cost one, the cost is the uniform mean squared amplitude,
regardless of choice of reference word and choice of eigenpair order. -/
private theorem ordinary_sector_cost_exact {κ : Type*} [Fintype κ] (K : κ → PairMatrix)
    (cut : Finset (Fin 4)) (d e i axis : Fin 4) (haxis : axis ≠ 0)
    (hall : ∀ x, wordCost cut e x = 1) :
    sectorWordCost K cut d e = (∑ a, ‖orderedAmplitude K d i axis a‖ ^ 2) / 4 := by
  rw [sectorWordCost_eq_coeff K cut d e i axis haxis]
  simp only [hall, Nat.cast_one, one_mul, four_coeff_parseval]

private theorem all_one_cost :
    ∀ cut : Finset (Fin 4), cut.card = 0 ∨ cut.card = 4 →
      ∀ e i : Fin 4, wordCost cut e i = 1 := by
  intro cut hcard e i
  rcases hcard with hempty | hfull
  · rw [Finset.card_eq_zero.mp hempty]
    simp [wordCost]
  · have hcut : cut = Finset.univ :=
      Finset.eq_univ_of_card cut (by simpa only [Fintype.card_fin] using hfull)
    rw [hcut]
    simp [wordCost]

private theorem bellPairOrder_singleton (e : Fin 3) :
    bellPairOrder e.succ 2 = otherFirst e ∧ bellPairOrder e.succ 3 = otherSecond e := by
  fin_cases e <;> decide

private def krausWeight (K : κ → PairMatrix) : JointTable := fun i j =>
  ∑ k, normalizedPauliWeight (K k) i j

private def singletXorScore (K : κ → PairMatrix) (t : Fin 4) : ℝ :=
  ∑ k, (bornProbability (K k * singletBell 0 * (K k)ᴴ) (singletBell t)).re

private def amplitude (K : κ → PairMatrix) (ref : Fin 4 → Fin 4)
    (t e a : Fin 4) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun k => shiftAmplitude (K k) (ref e) (ref e ^^^ (e ^^^ t)) a

private theorem amplitude_order (K : κ → PairMatrix) (ref : Fin 4 → Fin 4) (t e axis a : Fin 4) :
    amplitude K ref t e (bellPairOrder axis a) = orderedAmplitude K (e ^^^ t) (ref e) axis a := rfl

private theorem amplitude_budget (K : κ → PairMatrix) (hTP : ∑ k, (K k)ᴴ * K k = 1)
    (ref : Fin 4 → Fin 4) (t a : Fin 4) :
    ∑ e, ‖amplitude K ref t e a‖ ^ 2 = 1 := by
  let left : Fin 4 → Fin 4 := fun d => ref (d ^^^ t)
  let right : Fin 4 → Fin 4 := fun d => left d ^^^ d
  obtain ⟨_, _, _, _, _, _, _, _, budget⟩ := bell_kraus_sector_decomposition 0 0 K
  have h := (budget hTP).2 left right (fun d => xor_left_inv (left d) d) a
  rw [Finset.sum_comm] at h
  rw [← (xorOrder t).sum_comp (fun d =>
    ∑ k, Complex.normSq (shiftAmplitude (K k) (left d) (right d) a))] at h
  change (∑ e, ∑ k,
    Complex.normSq (shiftAmplitude (K k) (left (e ^^^ t)) (right (e ^^^ t)) a)) = 1 at h
  simp only [EuclideanSpace.norm_sq_eq, Complex.sq_norm, amplitude]
  simpa only [left, right, xor_involutive] using h

private theorem score_amplitude (K : κ → PairMatrix) (ref : Fin 4 → Fin 4) (t : Fin 4) :
    singletXorScore K t = ‖amplitude K ref t 0 0‖ ^ 2 := by
  obtain ⟨_, transition, _, _, _, _, _, _, _⟩ := bell_kraus_sector_decomposition 0 t K
  have h := congrArg Complex.re (transition (ref 0) (ref 0 ^^^ t) (by rw [xor_left_inv, zero_xor]))
  simpa only [Complex.re_sum, Complex.ofReal_re, singletXorScore, EuclideanSpace.norm_sq_eq,
    Complex.sq_norm, amplitude, zero_xor] using h

private theorem budget_cost_target (K : κ → PairMatrix) (ref : Fin 4 → Fin 4)
    (t : Fin 4) (cut : Finset (Fin 4)) :
    sectorWordCost K cut t 0 = (∑ a, ‖amplitude K ref t 0 a‖ ^ 2) / 4 := by
  rw [ordinary_sector_cost_exact K cut t 0 (ref 0) 1 (by decide) (target_word_cost cut)]
  have h (a : Fin 4) : orderedAmplitude K t (ref 0) 1 a =
      amplitude K ref t 0 (bellPairOrder 1 a) := by
    simpa only [zero_xor] using (amplitude_order K ref t 0 1 a).symm
  simp only [h]
  exact congrArg (fun x : ℝ => x / 4)
    ((bellPairOrder 1).sum_comp (fun a => ‖amplitude K ref t 0 a‖ ^ 2))

private theorem cut_as_sector (K : κ → PairMatrix) (p r : Fin 4 → ℝ)
    (h : HasMarginals p r (krausWeight K)) (t : Fin 4) (cut : Finset (Fin 4)) :
    selectedPenalty p r t cut = ∑ e, sectorWordCost K cut (e ^^^ t) e := by
  rw [selected_penalty_by_shift p r _ h]
  change (∑ d, sectorWordCost K cut d (d ^^^ t)) = _
  rw [← (xorOrder t).sum_comp (fun d => sectorWordCost K cut d (d ^^^ t))]
  exact Finset.sum_congr rfl fun e _ => by
    change sectorWordCost K cut (e ^^^ t) ((e ^^^ t) ^^^ t) = _
    rw [xor_involutive]

private theorem singleton_bound (K : κ → PairMatrix) (hTP : ∑ k, (K k)ᴴ * K k = 1)
    (t : Fin 4) (cut : Finset (Fin 4)) (hcut : cut.card = 1 ∨ cut.card = 3) :
    singletXorScore K t - (∑ e, sectorWordCost K cut (e ^^^ t) e) ≤
      3 * (1 + Real.sqrt 129) / 64 := by
  classical
  let ref : Fin 4 → Fin 4 := fun e =>
    if h : e ≠ 0 then (singleton_or_complement_cost cut hcut e h).choose else 0
  let amp := amplitude K ref t
  have hsector (e : Fin 3) :
      sectorWordCost K cut (e.succ ^^^ t) e.succ = singletonSectorCost amp e := by
    have hne : e.succ ≠ 0 := Fin.succ_ne_zero e
    have hfree := (singleton_or_complement_cost cut hcut e.succ hne).choose_spec
    change ∀ x, wordCost cut e.succ x =
      if x = (singleton_or_complement_cost cut hcut e.succ hne).choose then 0 else
      if x = (singleton_or_complement_cost cut hcut e.succ hne).choose ^^^ e.succ
      then 2 else 1 at hfree
    have href : ref e.succ = _ := dite_eq_left hne
    rw [singleton_sector_cost_exact K cut (e.succ ^^^ t) e.succ (ref e.succ) hne
      (by simpa only [href] using hfree)]
    have ho := bellPairOrder_singleton e
    simp only [← amplitude_order K ref t e.succ e.succ, bellPairOrder_zero,
      bellPairOrder_one _ hne, ho.1, ho.2,
      amp, singletonSectorCost]
  rw [score_amplitude K ref t, Fin.sum_univ_succ, zero_xor, budget_cost_target K ref t cut]
  simp_rw [hsector]
  simpa only [sub_add_eq_sub_sub, amp] using
    (singleton_cut_amplitude_upper amp (amplitude_budget K hTP ref t))

private theorem pair_bound (K : κ → PairMatrix) (hTP : ∑ k, (K k)ᴴ * K k = 1)
    (t : Fin 4) (cut : Finset (Fin 4)) (hcut : cut.card = 2) :
    singletXorScore K t - (∑ e, sectorWordCost K cut (e ^^^ t) e) ≤ 9 / 16 := by
  classical
  obtain ⟨axis, hn, hOrdinary, hfree⟩ := two_element_cut_cost cut hcut
  let ref : Fin 4 → Fin 4 := fun e =>
    if he : e ≠ 0 ∧ e ≠ axis then (hfree e he.1 he.2).choose else 0
  let amp := fun e a => amplitude K ref t e (bellPairOrder axis a)
  let ordinary : Fin 3 := axis.pred hn
  have hOrd : ∀ e : Fin 3, e = ordinary ↔ e.succ = axis := by
    intro e
    rw [← Fin.succ_pred axis hn, Fin.succ_inj]
  have hsector (e : Fin 3) :
      sectorWordCost K cut (e.succ ^^^ t) e.succ = pairSectorCost ordinary amp e := by
    by_cases he : e = ordinary
    · have he' := (hOrd e).1 he
      rw [ordinary_sector_cost_exact K cut (e.succ ^^^ t) e.succ (ref e.succ) axis hn
        (fun x => by rw [he', hOrdinary x])]
      simp only [pairSectorCost, he, ite_true, amp, amplitude_order]
    · have he' : e.succ ≠ axis := fun h => he ((hOrd e).2 h)
      have hchoice : e.succ ≠ 0 ∧ e.succ ≠ axis := ⟨Fin.succ_ne_zero e, he'⟩
      have href : ref e.succ = _ := dite_eq_left hchoice
      rw [two_pair_sector_cost_exact K cut (e.succ ^^^ t) e.succ (ref e.succ) axis hn
        (by simpa only [href] using (hfree e.succ hchoice.1 hchoice.2).choose_spec)]
      simp only [pairSectorCost, he, ite_false, amp, amplitude_order]
  have hscore : singletXorScore K t = ‖amp 0 0‖ ^ 2 := by
    simpa only [amp, bellPairOrder_zero] using score_amplitude K ref t
  have hcost : sectorWordCost K cut t 0 = (∑ a, ‖amp 0 a‖ ^ 2) / 4 := by
    rw [budget_cost_target K ref t cut]
    exact congrArg (fun x : ℝ => x / 4)
      ((bellPairOrder axis).sum_comp (fun a => ‖amplitude K ref t 0 a‖ ^ 2)).symm
  rw [hscore, Fin.sum_univ_succ, zero_xor, hcost]
  simp_rw [hsector]
  simpa only [sub_add_eq_sub_sub] using
    (pair_cut_amplitude_upper ordinary amp
      (fun a => amplitude_budget K hTP ref t (bellPairOrder axis a)))

private theorem trivial_bound (K : κ → PairMatrix) (hTP : ∑ k, (K k)ᴴ * K k = 1)
    (t : Fin 4) (cut : Finset (Fin 4)) (hcut : cut.card = 0 ∨ cut.card = 4) :
    singletXorScore K t - (∑ e, sectorWordCost K cut (e ^^^ t) e) ≤ 0 := by
  let ref : Fin 4 → Fin 4 := fun _ => 0
  let amp := amplitude K ref t
  have hbudget (a : Fin 4) := amplitude_budget K hTP ref t a
  have hsum : (∑ e, sectorWordCost K cut (e ^^^ t) e) = 1 := by
    simp_rw [fun e => ordinary_sector_cost_exact K cut (e ^^^ t) e (ref e) 1 (by decide)
      (all_one_cost cut hcut e)]
    simp only [← amplitude_order K ref t, ← sum_div]
    rw [sum_comm]
    simp_rw [hbudget]
    norm_num
  rw [hsum, score_amplitude K ref]
  have hb := hbudget 0
  rw [Fin.sum_univ_succ] at hb
  have hnonneg : 0 ≤ ∑ e : Fin 3, ‖amp e.succ 0‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  change ‖amp 0 0‖ ^ 2 + (∑ e : Fin 3, ‖amp e.succ 0‖ ^ 2) = 1 at hb
  change ‖amp 0 0‖ ^ 2 - 1 ≤ 0
  linarith

/-- Sharp matching-cut upper bound for any finite trace-preserving Kraus family
with its trace-squared Pauli table. -/
theorem kraus_matching_upper (p r : Fin 4 → ℝ) (t : Fin 4)
    (K : κ → PairMatrix) (hTP : ∑ k, (K k)ᴴ * K k = 1)
    (hmarg : HasMarginals p r (fun i j => ∑ k, normalizedPauliWeight (K k) i j)) :
    let excess := (∑ k, (bornProbability (K k * singletBell 0 * (K k)ᴴ) (singletBell t)).re) -
      ∑ i, min (p i) (r (i ^^^ t))
    excess ≤ 3 * (1 + Real.sqrt 129) / 64 := by
  change singletXorScore K t - ∑ i, min (p i) (r (i ^^^ t)) ≤ _
  apply actual_bound_of_each_cut
  intro cut
  rw [cut_as_sector K p r hmarg t cut]
  have hc : cut.card ≤ 4 := by simpa using card_le_card (subset_univ cut)
  by_cases hsingleton : cut.card = 1 ∨ cut.card = 3
  · exact singleton_bound K hTP t cut hsingleton
  by_cases hpair : cut.card = 2
  · have hs : (11 : ℝ) < Real.sqrt 129 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    exact (pair_bound K hTP t cut hpair).trans (by linarith only [hs])
  have htrivial : cut.card = 0 ∨ cut.card = 4 := by omega
  exact (trivial_bound K hTP t cut htrivial).trans (by positivity)

end KrausSectors

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper
