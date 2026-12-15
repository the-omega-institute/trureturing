import NativeSlotLag
namespace NativeSlotCutoff
open Real Filter NativeSlotLag NativeSlotWeights
noncomputable section

theorem sixth (F : ℕ → ℕ → ℝ) (D A z : ℕ → ℝ) (Z w : ℝ) (hz : 0 < Z)
    (hd : ∀ᶠ n in atTop, 0 < D n) (ht : Tendsto z atTop (nhds Z))
    (hw : Tendsto (fun n => (Z-z n)/D n) atTop (nhds w))
    (hr : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → Tendsto
      (fun n => remLag (F n) Z (D n) (A n) j) atTop (nhds (j*log j/4))) :
    Tendsto (fun n => weight (z n) (F n) 6 / D n) atTop
      (nhds ((coeff 6/4-w)/(12*Z))) := by
  have r := rowLimit (fun n => remLag (F n) Z (D n) (A n)) hr 6
  apply ((r.sub hw).div (ht.const_mul 12) (by positivity)).congr'
  filter_upwards [hd,ht.eventually (lt_mem_nhds hz)] with n d t
  have u : 0 < z n := t
  simp only [Pi.div_apply,weight]
  rw [splitRow 6 (by decide) (by decide) (F n) Z (D n) (A n) d,evenSlope 6 (by decide)]
  field_simp
  ring

theorem positiveSix : 0 < coeff 6 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 5^10)
    (by norm_num : (5:ℝ)^10 < 2^26)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  have f : log 4 = 2*log 2 := by
    rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have s : log 6 = log 2 + log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num [coeff,NativeSlotCosine.ev,NativeSlotSpectralOrbit.cos2,f,s]
  linarith

theorem critical (F : ℕ → ℕ → ℝ) (D L A z T : ℕ → ℝ) (Z : ℝ) (hz : 0 < Z)
    (hd : ∀ᶠ n in atTop, 0 < D n ∧ 0 < L n)
    (hD : Tendsto D atTop (nhds 0)) (hT : Tendsto T atTop atTop)
    (hw : Tendsto (fun n => (Z-z n)*T n / log (T n)) atTop (nhds (1/(2*π))))
    (hx : Tendsto (fun n => T n*D n / log (T n)) atTop (nhds (2/(π*coeff 6))))
    (hl : Tendsto L atTop atTop)
    (ha : Tendsto (fun n => A n / L n) atTop (nhds (1/4)))
    (hr : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → Tendsto
      (fun n => remLag (F n) Z (D n) (A n) j) atTop (nhds (j*log j/4))) :
    ∀ᶠ n in atTop,
      (∀ k ∈ ([2,4,8,10] : List ℤ), log (3/2)/(96*Z)*D n ≤ weight (z n) (F n) k) ∧
      (∀ k ∈ ([1,3,5,7,9,11] : List ℤ), 1/(96*Z)*(D n*L n) ≤ weight (z n) (F n) k) := by
  have hc := positiveSix
  have h : Tendsto (fun n => (Z-z n)/D n) atTop (nhds (coeff 6/4)) := by
    have e : (1/(2*π))/(2/(π*coeff 6)) = coeff 6/4 := by field_simp; ring
    rw [← e]
    apply (hw.div hx (by positivity)).congr'
    filter_upwards [hd,hT.eventually (eventually_gt_atTop 1)] with n d t
    have p : 1 < T n := t
    have u := Real.log_pos p
    have v : 0 < T n := by linarith
    have := d.1
    simp only [Pi.div_apply]
    field_simp
  have ht : Tendsto z atTop (nhds Z) := by
    have t := (tendsto_const_nhds (x := Z)).sub (h.mul hD)
    rw [mul_zero,sub_zero] at t
    apply t.congr'
    filter_upwards [hd] with n d
    simp [div_mul_cancel₀ _ d.1.ne']
  have hs := sixth F D A z Z _ hz (hd.mono fun _ t => t.1) ht h hr
  rw [sub_self,zero_div] at hs
  exact lagFloors F D L A z Z hz hd ht hl ha hs hr

#print axioms positiveSix
#print axioms critical
#print axioms sixth
end
end NativeSlotCutoff
