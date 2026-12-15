import NativeSlotStereo
import NativeSlotSharpRaw
namespace NativeSlotReturn
open Filter Real NativeSlotSharpRaw NativeSlotOffset NativeSlotRaw NativeSlotWindow NativeSlotSign
open NativeSlotStereo NativeSlotGauge
open scoped Topology
noncomputable section

def loss (z : ℂ) (s : ℝ) :=
  NativeSlotStereo.err (H (unit z.re z.im)) (cos (6*s)) (sin (6*s))

theorem distortion (z : ℂ) (s : ℝ) :
    (loss z s - ‖z-target s‖^2)^2 ≤ loss z s * (‖z-target s‖^2)^2 := by
  let p := out z.re z.im
  have a : loss z s = NativeSlotStereo.err p (cos (6*s)) (sin (6*s)) := by
    unfold loss
    rw [(realizes _ _).2]
  have b : p.2.1^2 ≤ loss z s := by
    rw [a]
    unfold NativeSlotStereo.err
    linarith [sq_nonneg (p.1-cos (6*s)),sq_nonneg (p.2.2+sin (6*s))]
  have c : loss z s - ‖z-target s‖^2 = -p.2.1 * ‖z-target s‖^2 := by
    rw [a]
    unfold p
    rw [exactError _ _ _ _ (cos_sq_add_sin_sq _),Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,target,out]
    have d := NativeSlotStereo.pos z.re z.im
    field_simp
    unfold den
    ring
  rw [c,mul_pow,neg_sq]
  exact mul_le_mul_of_nonneg_right b (sq_nonneg _)

theorem equivalent (z : ℕ → ℂ) (s : ℕ → ℝ) :
    Tendsto (fun n => loss (z n) (s n)) atTop (𝓝 0) ↔
    Tendsto (fun n => ‖z n-target (s n)‖^2) atTop (𝓝 0) := by
  constructor
  · intro h
    have j := h.const_mul (2:ℝ)
    rw [mul_zero] at j
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ j
    filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n l
    change loss (z n) (s n) < 1/4 at l
    by_contra! k
    have m : 0 ≤ loss (z n) (s n) := by unfold loss NativeSlotStereo.err; positivity
    have g := mul_le_mul_of_nonneg_right l.le (sq_nonneg (‖z n-target (s n)‖^2))
    nlinarith [distortion (z n) (s n),mul_pos (sub_pos.mpr k)
      (show 0 < 3*‖z n-target (s n)‖^2 - 2*loss (z n) (s n) by linarith)]
  · intro h
    apply transfer (fun n => (z n).re) (fun n => (z n).im)
      (fun n => cos (6*s n)) (fun n => sin (6*s n)) (fun _ => cos_sq_add_sin_sq _)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,target] at h
    simpa only [pow_two] using h

def Reads (f : V → ℂ) := ∀ T D : ℕ → ℝ, (∀ᶠ n in atTop, 0 < D n) →
  Tendsto D atTop (𝓝 0) → Tendsto T atTop atTop →
  Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary) →
  Tendsto (fun n => loss (f (obs T D n)) (D n*T n)) atTop (𝓝 0)

theorem reads (f : V → ℂ) : Reads f ↔ Works f := by
  unfold Reads Works
  simp only [equivalent]

theorem sharp : IsLeast {K : ℝ | ∃ f, Stable f K ∧ Reads f} (4/21) := by
  simp only [reads]
  exact NativeSlotSharpRaw.sharp

#print axioms distortion
#print axioms equivalent
#print axioms reads
#print axioms sharp
end
end NativeSlotReturn
