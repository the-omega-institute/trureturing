import NativeHopfFullArc

namespace NativeHopfChord
open NativeWords NativeHopfHex NativeHopfStability NativeHopfTime NativeHopfRaw
open NativeHopfOriented NativeHopfFullArc NativeHopfNormal NativeHopfRigidity Quaternion Real
noncomputable section

theorem squared (g : Fin 64) (x y : ℝ) :
    normSq (output g x - output g y) = 4*sin (π*(x-y)/256)^2 := by
  have e : rot x = rot y * rot (x-y) := by rw [← compose_raw, add_sub_cancel]
  unfold output
  rw [e, ← exact_loss, second, ← loss, transport (unit _), transport (unit _)]
  have t := transport (normalized y) 1 (rot (x-y)) 1 (H (star (spin (g.val%8))) axisI)
  simpa only [mul_one, H, star_one, one_mul] using t

def chord (g : Fin 64) (x y : ℝ) := √(normSq (output g x - output g y))

theorem comparison (g : Fin 64) (x y : ℝ) :
    circular (x-y)/64 ≤ chord g x y ∧ chord g x y ≤ π/128*circular (x-y) := by
  rw [chord, squared, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs,
    show √(4:ℝ) = 2 by norm_num]
  obtain ⟨a,b⟩ := bounds (x-y)
  constructor <;> linarith

theorem feasible (g : Fin 64) (x y ε : ℝ) (z : Quaternion ℝ) (he : 0 ≤ ε)
    (hx : normSq (output g x - z) ≤ ε^2) (hy : normSq (output g y - z) ≤ ε^2) :
    circular (full g (output g x) - full g (output g y)) ≤ 128*ε := by
  rw [recover_all, recover_all, reduceArc, reduceArc,
    show x - 256*(branch x:ℝ) - (y - 256*(branch y:ℝ)) =
      x-y + 256*((branch y - branch x : ℤ):ℝ) by push_cast; ring, circular_shift]
  have para (a b : Quaternion ℝ) :
      normSq (a-b) + normSq (a+b) = 2*normSq a + 2*normSq b := by
    simp [normSq_def']
    ring
  have p := para (output g x - z) (output g y - z)
  rw [sub_sub_sub_cancel_right] at p
  have hn : 0 ≤ normSq (output g x - z + (output g y - z)) := by
    rw [normSq_def']
    positivity
  have h : chord g x y ≤ 2*ε := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  linarith [(comparison g x y).1]

theorem sharp (g : Fin 64) (K : ℝ)
    (h : ∀ (x y ε : ℝ) (z : Quaternion ℝ), 0 ≤ ε →
      normSq (output g x - z) ≤ ε^2 → normSq (output g y - z) ≤ ε^2 →
      circular (full g (output g x) - full g (output g y)) ≤ K*ε) : 128 ≤ K := by
  have mid (a b : Quaternion ℝ) :
      normSq (a - (1/2:ℝ) • (a+b)) = normSq (a-b)/4 := by
    simp [normSq_def']
    ring
  have d (x y : ℝ) (e : |x-y| = 128) :
      normSq (output g x - output g y) = 4 := by
    rw [squared]
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 128) |>.mp e with t|t <;>
      rw [t] <;> ring_nf <;> norm_num [show π * (1/2:ℝ) = π/2 by ring,
        show π * (-1/2:ℝ) = -(π/2) by ring, sin_neg, sin_pi_div_two]
  have v := h 0 128 1 ((1/2:ℝ) • (output g 0 + output g 128)) (by norm_num)
    (by rw [mid,d 0 128 (by norm_num)]; norm_num)
    (by rw [add_comm (output g 0),mid,d 128 0 (by norm_num)]; norm_num)
  rw [recover_all,recover_all] at v
  norm_num [reduceArc,branch] at v
  rw [circular_small 128 (by norm_num), abs_of_pos (by norm_num : (0:ℝ) < 128)] at v
  exact v

#print axioms sharp
#print axioms squared
#print axioms comparison
#print axioms feasible
end
end NativeHopfChord
