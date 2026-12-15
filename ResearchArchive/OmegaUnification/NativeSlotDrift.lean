import NativeSlotSign
import NativeSlotFullRate
import NativeSlotWaveBound
import NativeSlotTailSecond
namespace NativeSlotDrift
open Real Filter NativeSlotTail NativeSlotWave NativeSlotZero NativeSlotWeights
open NativeSlotCutoff NativeSlotHeight NativeSlotLag NativeSlotSign NativeSlotCosine NativeSlotOrbit
open scoped Topology
noncomputable section

def L (d : ℝ) := log (1/d)
def A (d : ℝ) := L d/4-constantTerm

variable (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (R : ℕ → ℝ) (m : Tendsto R atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary))

include hd hD in
theorem grows : Tendsto (fun n => L (D n)) atTop atTop := by
  simp only [L,one_div]
  exact tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩))

theorem pos : 0 < boundary := by
  have := positiveSix
  unfold boundary
  positivity

include hd hD hT m r
theorem lag (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun n => (remLag (samples T D n) Z (D n) (A (D n)) j - j*log j/4) *
      (T n*D n) / R n) atTop (𝓝 0) := by
  have p : 0 < (j : ℝ) := by exact_mod_cast hj
  have l := grows D hd hD
  have t := (NativeSlotScale.scale D T boundary pos hd hD hT r).2.const_mul (j:ℝ)
  have u := NativeSlotWaveBound.scaled T (fun n => j*D n) _ (mul_pos p pos) hT
    (t.congr' (by filter_upwards with n; ring))
  have w : Tendsto (fun n => (G (j*D n)-samples T D n j)*T n/R n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := 16/(j*boundary)+1)).div_atTop m)
    filter_upwards [u,hT.eventually (eventually_gt_atTop 0),m.eventually
      (eventually_gt_atTop 0)] with n b s y
    have z : 0 < R n := y
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos s,abs_of_pos z]
    exact div_le_div_of_nonneg_right b.le z.le
  have f := (NativeSlotFullRate.fixedLag j p).comp
    (show Tendsto D atTop (𝓝[>] 0) from tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩)
  have v := ((f.mul r).div_atTop m).sub w
  rw [sub_zero] at v
  apply v.congr'
  filter_upwards [l.eventually (eventually_gt_atTop 0),hd] with n e d
  simp only [Function.comp_apply,remLag,A,← sub_div]
  congr 1
  have ll : 0 < L (D n) := e
  unfold L at ll ⊢
  field_simp
  ring

theorem combined :
    Tendsto (fun n => (row 6 (remLag (samples T D n) Z (D n) (A (D n))) - coeff 6/4) *
      (T n*D n) / R n) atTop (𝓝 0) := by
  have h := lag T D hd hD hT R m r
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

def xi (t d : ℝ) := t*d/boundary - L d - log (L d)

theorem precise (k : ℝ) (hk : Tendsto (fun n => xi (T n) (D n)/R n) atTop (𝓝 k)) :
    Tendsto (fun n => weight (M (T n)) (samples T D n) 6 * T n / R n)
      atTop (𝓝 (k/(2*π)/(12*Z))) := by
  have w := NativeSlotTailSecond.second.comp hT
  have y := (((r.log pos.ne').add_const 1).sub_const (log (2*π))).div_atTop m
  have z := NativeSlotZero.positiveZ
  have v := ((((hk.sub y).div_const (2*π)).sub (w.div_atTop m)).add
    (combined T D hd hD hT R m r)).div ((converges.comp hT).const_mul 12) (by positivity)
  simp only [sub_zero,add_zero] at v
  apply v.congr'
  filter_upwards [hd,hT.eventually (eventually_gt_atTop 0),m.eventually (eventually_gt_atTop 0),
    (grows D hd hD).eventually (eventually_gt_atTop 0),
    (converges.comp hT).eventually (lt_mem_nhds z)] with n d t s l zz
  have zz' : 0 < M (T n) := zz
  simp only [Function.comp_apply,Pi.div_apply,weight,NativeSlotTailSecond.E,
    NativeSlotTailRefined.model,xi]
  rw [splitRow 6 (by decide) (by decide) (samples T D n) Z (D n) (A (D n)) d,
    evenSlope 6 (by decide), log_div (mul_pos t d).ne' l.ne',log_mul t.ne' d.ne']
  have b := positiveSix
  unfold boundary L at *
  simp only [one_div,log_inv]
  field_simp
  ring

theorem sameSign (k : ℝ) (p : k ≠ 0)
    (hk : Tendsto (fun n => xi (T n) (D n)/R n) atTop (𝓝 k)) :
    ∀ᶠ n in atTop, 0 < k * weight (M (T n)) (samples T D n) 6 := by
  have z := NativeSlotZero.positiveZ
  have u : 0 < k*(k/(2*π)/(12*Z)) := by
    rw [← mul_div_assoc,← mul_div_assoc,← sq]
    positivity
  have v := ((precise T D hd hD hT R m r k hk).const_mul k).eventually (lt_mem_nhds u)
  filter_upwards [v,hT.eventually (eventually_gt_atTop 0),m.eventually
    (eventually_gt_atTop 0)] with n h t s
  rw [← mul_div_assoc,← mul_assoc] at h
  by_contra! b
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg b t.le) s.le)) h

#print axioms sameSign
#print axioms grows
#print axioms pos
#print axioms lag
#print axioms combined
#print axioms precise
end
end NativeSlotDrift
