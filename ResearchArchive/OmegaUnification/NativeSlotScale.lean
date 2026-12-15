import NativeSlotCutoff
namespace NativeSlotScale
open Real Filter NativeSlotLag NativeSlotWeights NativeSlotCutoff
noncomputable section

theorem scale (D T : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (nhds 0)) (hT : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => T n*D n / log (1/D n)) atTop (nhds a)) :
    Tendsto (fun n => log (T n)/log (1/D n)) atTop (nhds 1) ∧
    Tendsto (fun n => T n*D n / log (T n)) atTop (nhds a) := by
  have hl : Tendsto (fun n => log (1/D n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩))
  have u := (hx.log ha.ne').div_atTop hl
  have v := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have r : Tendsto (fun n => log (T n)/log (1/D n)) atTop (nhds 1) := by
    have t := (u.add v).add_const 1
    rw [zero_add,zero_add] at t
    apply t.congr'
    filter_upwards [hd,hT.eventually (eventually_gt_atTop 1),
      hl.eventually (eventually_gt_atTop 0)] with n d p l
    have b : 0 < T n := lt_trans zero_lt_one p
    have c : 0 < log (1/D n) := l
    simp only [Function.comp_apply,id_eq,Real.log_div (mul_pos b d).ne' c.ne',
      Real.log_mul b.ne' d.ne']
    field_simp
    rw [Real.log_div one_ne_zero d.ne',Real.log_one]
    ring
  refine ⟨r, ?_⟩
  have t := hx.div r one_ne_zero
  rw [div_one] at t
  apply t.congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n l
  have c : 0 < log (1/D n) := l
  simp only [Pi.div_apply]
  field_simp

theorem lag (G : ℝ → ℝ) (F : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (Z c : ℝ)
    (hd : ∀ᶠ n in atTop, 0 < D n) (hD : Tendsto D atTop (nhds 0))
    (hg : Tendsto (fun x => (G x-Z)/x + log (1/x)/4) (nhdsWithin 0 (Set.Ioi 0)) (nhds c))
    (j : ℕ) (hj : 1 ≤ j)
    (ht : Tendsto (fun n => (G (j*D n)-F n j)/D n) atTop (nhds 0)) :
    Tendsto (fun n => remLag (F n) Z (D n) (log (1/D n)/4-c) j)
      atTop (nhds (j*log j/4)) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast hj
  have u : Tendsto (fun n => (j:ℝ)*D n) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using hD.const_mul (j:ℝ), hd.mono fun _ h => mul_pos p h⟩
  have r := ((((hg.comp u).sub_const c).const_mul (j:ℝ)).sub ht).add_const (j*log j/4)
  rw [sub_self,mul_zero,sub_zero,zero_add] at r
  apply r.congr'
  filter_upwards [hd] with n d
  simp only [Function.comp_apply,remLag,one_div,Real.log_inv,Real.log_mul p.ne' d.ne']
  field_simp
  ring

theorem book (G : ℝ → ℝ) (F : ℕ → ℕ → ℝ) (D z T : ℕ → ℝ) (Z c : ℝ) (hz : 0 < Z)
    (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (nhds 0)) (hT : Tendsto T atTop atTop)
    (hw : Tendsto (fun n => (Z-z n)*T n / log (T n)) atTop (nhds (1/(2*π))))
    (hx : Tendsto (fun n => T n*D n / log (1/D n)) atTop (nhds (2/(π*coeff 6))))
    (hg : Tendsto (fun x => (G x-Z)/x + log (1/x)/4) (nhdsWithin 0 (Set.Ioi 0)) (nhds c))
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      Tendsto (fun n => (G (j*D n)-F n j)/D n) atTop (nhds 0)) :
    ∀ᶠ n in atTop,
      (∀ k ∈ ([2,4,8,10] : List ℤ), log (3/2)/(96*Z)*D n ≤ weight (z n) (F n) k) ∧
      (∀ k ∈ ([1,3,5,7,9,11] : List ℤ), 1/(96*Z)*(D n*log (1/D n)) ≤ weight (z n) (F n) k) := by
  have hl : Tendsto (fun n => log (1/D n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩))
  have hc := positiveSix
  have p := hl.eventually (eventually_gt_atTop 0)
  refine critical F D (fun n => log (1/D n)) (fun n => log (1/D n)/4-c) z T Z hz
    (hd.and p) hD hT hw (scale D T _ (by positivity) hd hD hT hx).2 hl ?_
    (fun j a b => lag G F D Z c hd hD hg j a (ht j a b))
  have t := (tendsto_const_nhds (x := (1:ℝ)/4)).sub
    ((tendsto_const_nhds (x := c)).div_atTop hl)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [p] with n h
  have q : 0 < log (1/D n) := h
  field_simp

#print axioms book
#print axioms lag
#print axioms scale
end
end NativeSlotScale
