import NativeSlotSign
import NativeSlotFullRate
import NativeSlotWaveBound
import NativeSlotTailSecond
namespace NativeSlotExact
open Real Filter NativeSlotTail NativeSlotWave NativeSlotZero NativeSlotWeights
open NativeSlotCutoff NativeSlotHeight NativeSlotLag NativeSlotSign NativeSlotCosine NativeSlotOrbit
open scoped Topology
noncomputable section

def L (d : ℝ) := log (1/d)
def A (d : ℝ) := L d/4-constantTerm

variable (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (eq : ∀ᶠ n in atTop, T n*D n = boundary*L (D n))

include hd hD in
theorem grows : Tendsto (fun n => L (D n)) atTop atTop := by
  simp only [L,one_div]
  exact tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩))

theorem pos : 0 < boundary := by
  have := positiveSix
  unfold boundary
  positivity

include hd hD hT eq
theorem lag (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun n => (remLag (samples T D n) Z (D n) (A (D n)) j - j*log j/4) *
      (T n*D n) / log (L (D n))) atTop (𝓝 0) := by
  have p : 0 < (j : ℝ) := by exact_mod_cast hj
  have l := grows D hd hD
  have m := tendsto_log_atTop.comp l
  have r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eq,l.eventually (eventually_gt_atTop 0)] with n e v
    rw [e,mul_div_cancel_right₀ _ (ne_of_gt v)]
  have t := (NativeSlotScale.scale D T boundary pos hd hD hT r).2.const_mul (j:ℝ)
  have u := NativeSlotWaveBound.scaled T (fun n => j*D n) _ (mul_pos p pos) hT
    (t.congr' (by filter_upwards with n; ring))
  have w : Tendsto (fun n => (G (j*D n)-samples T D n j)*T n/log (L (D n)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := 16/(j*boundary)+1)).div_atTop m)
    filter_upwards [u,hT.eventually (eventually_gt_atTop 0),m.eventually
      (eventually_gt_atTop 0)] with n b s y
    have z : 0 < log (L (D n)) := y
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos s,abs_of_pos z]
    exact div_le_div_of_nonneg_right b.le z.le
  have f := (NativeSlotFullRate.fixedLag j p).comp
    (show Tendsto D atTop (𝓝[>] 0) from tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩)
  have v := ((f.const_mul boundary).div_atTop m).sub w
  rw [sub_zero] at v
  apply v.congr'
  filter_upwards [eq,hd] with n e d
  simp only [Function.comp_apply,remLag,A,← sub_div]
  congr 1
  rw [show T n = boundary*L (D n)/D n from (eq_div_iff d.ne').mpr e]
  unfold L
  field_simp
  ring

theorem combined :
    Tendsto (fun n => (row 6 (remLag (samples T D n) Z (D n) (A (D n))) - coeff 6/4) *
      (T n*D n) / log (L (D n))) atTop (𝓝 0) := by
  have h := lag T D hd hD hT eq
  have t := ((((((h 1 le_rfl).mul_const (ev (cos2 6))).add
    ((h 2 (by decide)).mul_const (ev (cos2 (2*6))))).add
    ((h 3 (by decide)).mul_const (ev (cos2 (3*6))))).add
    ((h 4 (by decide)).mul_const (ev (cos2 (4*6))))).add
    ((h 5 (by decide)).mul_const (ev (cos2 (5*6)))))
  have u := t.add (((h 6 (by decide)).mul_const (ev (cos2 (6*6)))).div_const 2)
  simp only [zero_mul,zero_add,zero_div] at u
  apply u.congr'
  filter_upwards with n
  unfold row NativeSlotWeights.coeff
  norm_num
  ring

theorem precise : Tendsto (fun n => deficit T D n * T n / log (L (D n)))
    atTop (𝓝 (1/(2*π)/(12*Z))) := by
  have l := grows D hd hD
  have m := tendsto_log_atTop.comp l
  have w := NativeSlotTailSecond.exactPath boundary pos D T hT
    (hd.and (hD.eventually (gt_mem_nhds zero_lt_one))) eq
  have z := NativeSlotZero.positiveZ
  have v := ((((w.div_atTop m).add_const (1/(2*π))).sub
    (combined T D hd hD hT eq)).div ((converges.comp hT).const_mul 12) (by positivity))
  rw [zero_add,sub_zero] at v
  apply v.congr'
  filter_upwards [hd,eq,m.eventually (eventually_gt_atTop 0),(converges.comp hT).eventually (lt_mem_nhds z)] with n d e y' zz
  simp only [Function.comp_apply,Pi.div_apply,deficit,weight]
  rw [splitRow 6 (by decide) (by decide) (samples T D n) Z (D n) (A (D n)) d,evenSlope 6 (by decide)]
  have b : T n * D n * (coeff 6/4) = L (D n)/(2*π) := by
    rw [e]
    have := positiveSix
    unfold boundary
    field_simp
    ring
  have y : 0 < log (L (D n)) := y'
  have zz' : 0 < M (T n) := zz
  unfold L at *
  field_simp at b ⊢
  linarith

theorem negative : ∀ᶠ n in atTop, weight (M (T n)) (samples T D n) 6 < 0 := by
  have z := NativeSlotZero.positiveZ
  have h := (precise T D hd hD hT eq).eventually
    (lt_mem_nhds (by positivity : (0:ℝ) < 1/(2*π)/(12*Z)))
  filter_upwards [h,hT.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp (grows D hd hD)).eventually (eventually_gt_atTop 0)] with n r p q
  by_contra! b
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b) p.le) q.le)) r

open NativeSlotMask NativeSlotAllocation NativeSlotAsymptotic in
theorem masks (C : ℝ) (hc : 0 < C) (hs : 15 < C*√C) :
    ∀ᶠ n in atTop, ∀ N : Mask,
      let g := deficit T D n
      let p := rate C g
      0 ≤ allocation p g (30*g*(1-2*p)^2/√(p*(1-p))) (NativeSlotZero.zero T D n) N :=
  allocated T D hT hD C hc hs ((negative T D hd hD hT eq).mono fun _ h => neg_pos.mpr h)

#print axioms grows
#print axioms pos
#print axioms negative
#print axioms masks
#print axioms combined
#print axioms precise
#print axioms lag
end
end NativeSlotExact
