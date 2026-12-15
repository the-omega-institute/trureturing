import NativeSlotSign
import NativeSlotFullRate
import NativeSlotPhaseLimit
import NativeSlotTailSecond
namespace NativeSlotWindow
open Real Filter NativeSlotTail NativeSlotWave NativeSlotZero NativeSlotWeights
open NativeSlotCutoff NativeSlotHeight NativeSlotLag NativeSlotSign NativeSlotCosine NativeSlotSpectralOrbit
open scoped Topology
noncomputable section

def L (d : ℝ) := log (1/d)
def A (d : ℝ) := L d/4-constantTerm

variable (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)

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

include hd hD hT r
theorem lag (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun n => (remLag (samples T D n) Z (D n) (A (D n)) j - j*log j/4) *
      (T n*D n) - sin (j*D n*T n)/(2*π*(j*boundary))) atTop (𝓝 0) := by
  have p : 0 < (j : ℝ) := by exact_mod_cast hj
  have l := grows D hd hD
  have t := (NativeSlotScale.scale D T boundary pos hd hD hT r).2.const_mul (j:ℝ)
  have u := NativeSlotPhaseLimit.sine T (fun n => j*D n) _ (mul_pos p pos) hT
    (t.congr' (by filter_upwards with n; ring))
  have f := (NativeSlotFullRate.fixedLag j p).comp
    (show Tendsto D atTop (𝓝[>] 0) from tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩)
  have v := (f.mul r).sub u
  rw [zero_mul,sub_zero] at v
  apply v.congr'
  filter_upwards [l.eventually (eventually_gt_atTop 0),hd] with n e d
  simp only [Function.comp_apply,remLag,A,samples]
  have ll : 0 < L (D n) := e
  unfold L at ll ⊢
  field_simp
  ring

def S (x : ℝ) := 2*(-sin x + sin (2*x)/2 - sin (3*x)/3 + sin (4*x)/4 -
  sin (5*x)/5) + sin (6*x)/6

theorem combined :
    Tendsto (fun n => (row 6 (remLag (samples T D n) Z (D n) (A (D n))) - coeff 6/4) *
      (T n*D n) - S (D n*T n)/(2*π*boundary)) atTop (𝓝 0) := by
  have h := lag T D hd hD hT r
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
  have := pos
  norm_num [ev,cos2,S,mul_assoc]
  field_simp
  ring

def xi (t d : ℝ) := t*d/boundary - L d - log (L d)

def signal (t d : ℝ) := xi t d - log boundary - 1 + log (2*π) + S (d*t)/boundary

theorem precise :
    Tendsto (fun n => 24*π*M (T n)*T n*weight (M (T n)) (samples T D n) 6 -
      signal (T n) (D n)) atTop (𝓝 0) := by
  have w := NativeSlotTailSecond.second.comp hT
  have y := (r.log pos.ne').const_sub (log boundary)
  have z := NativeSlotZero.positiveZ
  have v := (((combined T D hd hD hT r).sub w).const_mul (2*π)).add y
  rw [sub_zero,mul_zero,sub_self,add_zero] at v
  apply v.congr'
  filter_upwards [hd,hT.eventually (eventually_gt_atTop 0),
    (grows D hd hD).eventually (eventually_gt_atTop 0),
    (converges.comp hT).eventually (lt_mem_nhds z)] with n d t l zz
  have zz' : 0 < M (T n) := zz
  simp only [Function.comp_apply,weight,NativeSlotTailSecond.E,
    NativeSlotTailRefined.model,signal,xi]
  rw [splitRow 6 (by decide) (by decide) (samples T D n) Z (D n) (A (D n)) d,
    evenSlope 6 (by decide), log_div (mul_pos t d).ne' l.ne',log_mul t.ne' d.ne']
  have b := positiveSix
  unfold boundary L at *
  simp only [one_div,log_inv,mul_comm (T n) (D n)]
  field_simp
  ring

omit hd hD hT r in
theorem sinBound (x : ℝ) : |S x| ≤ 6 := by
  unfold S
  rw [abs_le]
  constructor <;> linarith [sin_le_one x,neg_one_le_sin x,
    sin_le_one (2*x),neg_one_le_sin (2*x),sin_le_one (3*x),neg_one_le_sin (3*x),
    sin_le_one (4*x),neg_one_le_sin (4*x),sin_le_one (5*x),neg_one_le_sin (5*x),
    sin_le_one (6*x),neg_one_le_sin (6*x)]

theorem book (B : ℝ) (hb : ∀ᶠ n in atTop, |xi (T n) (D n)| ≤ B) :
    Tendsto (fun n => 24*π*Z*boundary*L (D n)/D n*weight (M (T n)) (samples T D n) 6 -
      signal (T n) (D n)) atTop (𝓝 0) := by
  have z := NativeSlotZero.positiveZ
  have p := pos
  let C := B + |log boundary| + 1 + |log (2*π)| + 6/boundary
  let q := fun n => Z*boundary/(M (T n)*(T n*D n/L (D n)))
  have a : Tendsto q atTop (𝓝 1) := by
    have u := (tendsto_const_nhds (x := Z*boundary)).div
      ((converges.comp hT).mul r) (by positivity)
    rw [div_self (by positivity : Z*boundary ≠ 0)] at u
    exact u
  have w : Tendsto (fun n => (q n-1)*signal (T n) (D n)) atTop (𝓝 0) := by
    have v := (a.sub_const 1).abs.mul_const C
    rw [sub_self,abs_zero,zero_mul] at v
    apply squeeze_zero_norm' _ v
    filter_upwards [hb] with n h
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold signal C
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_sub _ _).trans (add_le_add ?_ (by norm_num))
      exact (abs_sub _ _).trans (add_le_add h le_rfl)
    · rw [abs_div,abs_of_pos p]
      exact div_le_div_of_nonneg_right (sinBound _) p.le
  have v := (a.mul (precise T D hd hD hT r)).add w
  rw [mul_zero,zero_add] at v
  apply v.congr'
  filter_upwards [hd,hT.eventually (eventually_gt_atTop 0),
    (grows D hd hD).eventually (eventually_gt_atTop 0),
    (converges.comp hT).eventually (lt_mem_nhds z)] with n d t l zz
  have zz' : 0 < M (T n) := zz
  unfold q
  field_simp
  ring

#print axioms book
#print axioms sinBound
#print axioms grows
#print axioms pos
#print axioms lag
#print axioms combined
#print axioms precise
end
end NativeSlotWindow
