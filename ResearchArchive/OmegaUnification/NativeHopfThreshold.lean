import NativeHopfExact
namespace NativeHopfThreshold
open NativeWords NativeHopfCanonical NativeHopfTruncate NativeHopfWrapped NativeHopfNormal
open NativeHopfExact NativeHopfNoiseGain Real Filter
open scoped Topology
noncomputable section

def worst (S : Finset ℕ) (n J : ℕ) (ε : ℝ) :=
  min 128 (circular (approx S n J - remainder S n) + gain J * radius ε)

theorem sandwich (ε : ℝ) (he : 0 ≤ ε) :
    min 1 ε ≤ radius ε ∧ radius ε ≤ 128*ε := by
  have hn := arcsin_nonneg.mpr (le_min (by norm_num : (0:ℝ) ≤ 1) he)
  have e := sin_arcsin (show -1 ≤ min 1 ε by exact le_min (by norm_num) (by linarith))
    (min_le_left _ _)
  have lo := sin_le hn
  have hi := Real.mul_le_sin hn (arcsin_le_pi_div_two _)
  rw [e] at lo hi
  unfold radius
  constructor
  · rw [le_div_iff₀ pi_pos]
    nlinarith [pi_lt_four,show 0 ≤ min 1 ε by positivity]
  · field_simp at hi
    rw [div_le_iff₀ pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) ε) pi_pos.le]

theorem threshold (S : Finset ℕ) (rh : RiemannHypothesis) :
    ∀ᶠ n in atTop, ∀ ε : ℕ → ℝ, (∀ J, 0 ≤ ε J) →
    (Tendsto (fun J => worst S n J (ε J)) atTop (𝓝 0) ↔
      Tendsto (fun J : ℕ => (J:ℝ)^2 * ε J) atTop (𝓝 0)) := by
  obtain ⟨C,_,hc⟩ := truncation S rh
  filter_upwards [hc] with n hn
  intro ε he
  have hg (J : ℕ) (hj : 1 ≤ J) :
      1 ≤ gain J ∧ (J:ℝ)^2 ≤ 2*gain J ∧ gain J ≤ (J:ℝ)^2 := by
    have h : (1:ℝ) ≤ J := by exact_mod_cast hj
    unfold gain
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  constructor
  · intro h
    have ht := h.const_mul 2
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (sq_nonneg _) (he j)) ?_ ht
    filter_upwards [eventually_ge_atTop 1,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with j hj hw
    change worst S n j (ε j) < 1 at hw
    unfold worst at hw ⊢
    rw [nearest] at hw ⊢
    have small := (min_lt_iff.mp hw).resolve_left (by norm_num)
    rw [min_eq_right (by linarith)]
    obtain ⟨a,b,_⟩ := hg j hj
    have l := (sandwich _ (he j)).1
    have u := mul_le_mul_of_nonneg_left l (show 0 ≤ gain j by linarith)
    have m : ε j ≤ 1 := by
      by_contra! q
      rw [min_eq_left q.le] at u
      linarith [abs_nonneg (reduceArc (approx S n j - remainder S n))]
    rw [min_eq_right m] at u
    linarith [mul_le_mul_of_nonneg_right b (he j),
      abs_nonneg (reduceArc (approx S n j - remainder S n))]
  · intro h
    have p := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) < 1)
    have q := (summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(3/4:ℝ)‖ < 1)).tendsto_atTop_zero
    simp only [pow_one] at q
    have ht := ((p.add (q.const_mul (7/4:ℝ))).const_mul (C*windowRate n)).add (h.const_mul 128)
    simp only [mul_zero,add_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards with j
      unfold worst gain radius
      rw [nearest]
      have ha := arcsin_nonneg.mpr (le_min (by norm_num : (0:ℝ) ≤ 1) (he j))
      exact le_min (by norm_num) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with j hj
      apply (min_le_right _ _).trans
      apply add_le_add
      · apply ((cap _).trans (min_le_right _ _)).trans
        rw [abs_sub_comm]
        exact (hn j).trans (le_of_eq (by ring))
      · have a := (hg j hj).2.2
        have b := (sandwich _ (he j)).2
        have c : 0 ≤ gain j := by unfold gain; positivity
        linarith [mul_le_mul_of_nonneg_left b c,mul_le_mul_of_nonneg_right a (he j)]

#print axioms sandwich
#print axioms threshold
end
end NativeHopfThreshold
