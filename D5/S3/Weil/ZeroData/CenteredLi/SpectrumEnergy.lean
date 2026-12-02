import D5.S3.Weil.ZeroData.CenteredLi.Orthogonality
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

open Complex Filter Set
open scoped BigOperators Topology ComplexConjugate
open D5.S3.Analytic.Oscillation.OrdinateCounting

def energyTerm (S : Spectrum) (j : S.index) : ℝ :=
  2 * (S.mult j : ℝ) ^ 2 / cayleyDenom (S.gamma j)

def bandEnergy (S : Spectrum) (T V : ℝ) : ℝ := by
  classical
  exact ∑ j ∈ S.cut V \ S.cut T, energyTerm S j

def tailEnergy (S : Spectrum) (T : ℝ) : ℝ :=
  ∑' j, if T < S.gamma j then energyTerm S j else 0

def signedFrequency (S : Spectrum) (j : S.index × Bool) : ℂ :=
  if j.2 then q (S.gamma j.1) else conj (q (S.gamma j.1))

def signedCoefficient (S : Spectrum) (j : S.index × Bool) : ℂ :=
  if j.2 then (S.mult j.1 : ℂ) * a (S.gamma j.1)
  else conj ((S.mult j.1 : ℂ) * a (S.gamma j.1))

lemma energyTerm_nonneg (S : Spectrum) (j : S.index) : 0 ≤ energyTerm S j := by
  exact div_nonneg (by positivity) (cayleyDenom_pos (S.gamma j)).le

lemma bandEnergy_nonneg (S : Spectrum) (T V : ℝ) : 0 ≤ bandEnergy S T V := by
  classical
  exact Finset.sum_nonneg (fun j _ => energyTerm_nonneg S j)

lemma tailEnergy_nonneg (S : Spectrum) (T : ℝ) : 0 ≤ tailEnergy S T := by
  apply tsum_nonneg
  intro j
  split_ifs
  · exact energyTerm_nonneg S j
  · exact le_rfl

lemma q_injective : Function.Injective q := by
  intro x y h
  have ha : a x = a y := by
    simpa only [q, sub_sub_cancel] using congrArg (fun z : ℂ => 1 - z) h
  have hp : (1 / 2 : ℂ) + Complex.I * x = (1 / 2 : ℂ) + Complex.I * y := by
    simpa only [a, inv_inv] using congrArg (fun z : ℂ => z⁻¹) ha
  have hi := congrArg Complex.im hp
  norm_num at hi
  exact hi

lemma q_im_pos {t : ℝ} (ht : 0 < t) : 0 < (q t).im := by
  rw [q_im]
  exact div_pos (by positivity) (by positivity)

lemma norm_signedFrequency (S : Spectrum) (j : S.index × Bool) :
    ‖signedFrequency S j‖ = 1 := by
  rcases j with ⟨j, b⟩
  cases b <;> simp only [signedFrequency, Bool.false_eq_true, ite_false,
    ite_true, norm_conj, norm_q]

lemma signedFrequency_injective (S : Spectrum) : Function.Injective (signedFrequency S) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c
  · have hq : q (S.gamma i) = q (S.gamma j) := by
      simpa only [signedFrequency, Bool.false_eq_true, ite_false, conj_conj] using
        congrArg (conj : ℂ → ℂ) h
    exact Prod.ext (S.gamma_injective (q_injective hq)) rfl
  · have hi := congrArg Complex.im h
    simp only [signedFrequency, Bool.false_eq_true, ite_false, ite_true,
      Complex.conj_im] at hi
    linarith [q_im_pos (S.gamma_pos i), q_im_pos (S.gamma_pos j)]
  · have hi := congrArg Complex.im h
    simp only [signedFrequency, Bool.false_eq_true, ite_false, ite_true,
      Complex.conj_im] at hi
    linarith [q_im_pos (S.gamma_pos i), q_im_pos (S.gamma_pos j)]
  · have hq : q (S.gamma i) = q (S.gamma j) := by
      simpa only [signedFrequency, ite_true] using h
    exact Prod.ext (S.gamma_injective (q_injective hq)) rfl

lemma signed_packet_pair (S : Spectrum) (j : S.index) (n : ℕ) :
    (∑ b : Bool, signedCoefficient S (j, b) * signedFrequency S (j, b) ^ n) =
      ((S.mult j : ℝ) * kernel n (S.gamma j) : ℂ) := by
  simp only [Fintype.sum_bool, signedCoefficient, signedFrequency,
    Bool.false_eq_true, ite_false, ite_true, ← map_pow, ← map_mul]
  apply Complex.ext <;>
    simp [kernel, mul_assoc, Complex.mul_re, Complex.mul_im] <;> ring

lemma signed_packet_sum (S : Spectrum) (s : Finset S.index) (n : ℕ) :
    (∑ j ∈ s.product (Finset.univ : Finset Bool),
      signedCoefficient S j * signedFrequency S j ^ n) =
        (∑ j ∈ s, (S.mult j : ℝ) * kernel n (S.gamma j) : ℂ) := by
  classical
  rw [Finset.sum_product]
  simp_rw [signed_packet_pair]
  simp only [Complex.ofReal_sum]

lemma signed_coefficient_pair_energy (S : Spectrum) (j : S.index) :
    (∑ b : Bool, ‖signedCoefficient S (j, b)‖ ^ 2) = energyTerm S j := by
  simp only [Fintype.sum_bool, signedCoefficient, Bool.false_eq_true,
    ite_false, ite_true, norm_conj, norm_mul, Complex.norm_natCast, mul_pow,
    norm_a_sq, energyTerm, div_eq_mul_inv]
  ring

lemma signed_coefficient_energy (S : Spectrum) (s : Finset S.index) :
    (∑ j ∈ s.product (Finset.univ : Finset Bool), ‖signedCoefficient S j‖ ^ 2) =
      ∑ j ∈ s, energyTerm S j := by
  classical
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl (fun j _ => signed_coefficient_pair_energy S j)

lemma spectrum_cut_mono (S : Spectrum) {T V : ℝ} (hTV : T ≤ V) : S.cut T ⊆ S.cut V := by
  classical
  intro j hj
  simpa only [Spectrum.cut, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using
    (show S.gamma j ≤ T from by simpa [Spectrum.cut] using hj).trans hTV

lemma packet_sub_eq_band (S : Spectrum) {T V : ℝ} (hTV : T ≤ V) (n : ℕ) :
    packet S V n - packet S T n =
      ∑ j ∈ S.cut V \ S.cut T, (S.mult j : ℝ) * kernel n (S.gamma j) := by
  classical
  exact (Finset.sum_sdiff_eq_sub (spectrum_cut_mono S hTV)).symm

theorem finite_packet_difference_meanSquare_tendsto (S : Spectrum) {T V : ℝ}
    (hTV : T ≤ V) :
    Tendsto (fun N : ℕ => meanSquare (fun n => packet S V n - packet S T n) N)
      atTop (𝓝 (bandEnergy S T V)) := by
  classical
  let s := S.cut V \ S.cut T
  have h := finite_packet_energy_tendsto (s.product (Finset.univ : Finset Bool))
    (signedFrequency S) (signedCoefficient S)
    (fun j _ => norm_signedFrequency S j) (signedFrequency_injective S).injOn
  simpa only [signed_packet_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    signed_coefficient_energy, meanSquare, packet_sub_eq_band S hTV, bandEnergy, s] using h

theorem finite_packet_difference_meanNorm_tendsto (S : Spectrum) {T V : ℝ}
    (hTV : T ≤ V) :
    Tendsto (fun N : ℕ => meanNorm (fun n => packet S V n - packet S T n) N)
      atTop (𝓝 (Real.sqrt (bandEnergy S T V))) := by
  have h := (finite_packet_difference_meanSquare_tendsto S hTV).sqrt
  apply h.congr'
  exact Eventually.of_forall (fun N => by
    rw [← meanNorm_sq, Real.sqrt_sq (meanNorm_nonneg _ _)])

lemma bandEnergy_eq_sum_tail (S : Spectrum) (T V : ℝ) :
    bandEnergy S T V =
      ∑ j ∈ S.cut V, if T < S.gamma j then energyTerm S j else 0 := by
  classical
  have hset : S.cut V \ S.cut T = (S.cut V).filter (fun j => T < S.gamma j) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_filter, Spectrum.cut,
      Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le]
  rw [bandEnergy, hset, Finset.sum_filter]

lemma spectrum_cut_tendsto (S : Spectrum) : Tendsto S.cut atTop atTop := by
  classical
  apply tendsto_atTop_finset_of_monotone
  · intro U V hUV
    exact spectrum_cut_mono S hUV
  · intro j
    exact ⟨S.gamma j, by simp [Spectrum.cut]⟩

theorem bandEnergy_tendsto_tailEnergy (S : Spectrum) (hE : Summable (energyTerm S)) (T : ℝ) :
    Tendsto (bandEnergy S T) atTop (𝓝 (tailEnergy S T)) := by
  classical
  have hs : Summable (fun j => if T < S.gamma j then energyTerm S j else 0) := by
    simpa only [Set.indicator, Set.mem_setOf_eq] using hE.indicator {j | T < S.gamma j}
  simpa only [tailEnergy, bandEnergy_eq_sum_tail] using
    hs.hasSum.comp (spectrum_cut_tendsto S)

lemma tailEnergy_eq_total_sub_head (S : Spectrum) (hE : Summable (energyTerm S)) (T : ℝ) :
    tailEnergy S T = (∑' j, energyTerm S j) - ∑ j ∈ S.cut T, energyTerm S j := by
  classical
  let h : S.index → ℝ := fun j => if S.gamma j ≤ T then energyTerm S j else 0
  let t : S.index → ℝ := fun j => if T < S.gamma j then energyTerm S j else 0
  have hh : Summable h := by
    simpa only [h, Set.indicator, Set.mem_setOf_eq] using hE.indicator {j | S.gamma j ≤ T}
  have ht : Summable t := by
    simpa only [t, Set.indicator, Set.mem_setOf_eq] using hE.indicator {j | T < S.gamma j}
  have hpoint : (fun j => h j + t j) = energyTerm S := by
    funext j
    by_cases hj : S.gamma j ≤ T
    · simp only [h, t, hj, if_pos, if_neg (not_lt.mpr hj), add_zero]
    · simp only [h, t, hj, if_neg, if_pos (lt_of_not_ge hj), zero_add]
  have hsum : (∑' j, energyTerm S j) = (∑' j, h j) + ∑' j, t j := by
    rw [← hh.tsum_add ht, hpoint]
  have hhead : (∑' j, h j) = ∑ j ∈ S.cut T, energyTerm S j := by
    rw [tsum_eq_sum (s := S.cut T) (fun j hj => by
      have hj' : ¬S.gamma j ≤ T := by simpa [Spectrum.cut] using hj
      simp only [h, hj', if_neg])]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : S.gamma j ≤ T := by simpa [Spectrum.cut] using hj
    simp only [h, hj', if_pos]
  rw [hhead] at hsum
  change (∑' j, t j) = _
  linarith

theorem tailEnergy_tendsto_zero (S : Spectrum) (hE : Summable (energyTerm S)) :
    Tendsto (tailEnergy S) atTop (𝓝 0) := by
  have hhead := hE.hasSum.comp (spectrum_cut_tendsto S)
  have h := (tendsto_const_nhds (x := ∑' j, energyTerm S j)).sub hhead
  simp only [sub_self] at h
  apply h.congr'
  exact Eventually.of_forall (fun T => (tailEnergy_eq_total_sub_head S hE T).symm)

end D5.S3.Weil.ZeroData.CenteredLi
