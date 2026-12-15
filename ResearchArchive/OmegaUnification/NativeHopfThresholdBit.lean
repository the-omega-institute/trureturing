import NativeHopfBit
namespace NativeHopfThresholdBit
open NativeHopfOriented NativeHopfRaw NativeHopfHex NativeHopfRigidity
open NativeHopfFrame NativeHopfTime Real Quaternion
noncomputable section

def point (x : ℝ) : Quaternion ℝ := ⟨0,cos (π*x/128),0,-sin (π*x/128)⟩

theorem base (x : ℝ) : output 0 x = point x := by
  unfold point
  rw [show π*x/128 = 2*(π*x/256) by ring,cos_two_mul',sin_two_mul]
  ext <;> norm_num [output,H,rot,spin,NativeHopfHex.sgn,axisI] <;> ring

theorem turn (y : ℝ) :
    output 26 y = (⟨0,sin (π*y/128),0,-cos (π*y/128)⟩ : Quaternion ℝ) := by
  rw [show π*y/128 = 2*(π*y/256) by ring,cos_two_mul',sin_two_mul]
  ext <;> norm_num [output,H,rot,spin,NativeHopfHex.sgn,axisI] <;> ring

theorem opposite (y : ℝ) : output 26 y = output 2 (-y) := by
  have e : π * -y / 256 = -(π*y/256) := by ring
  simp only [output,rot,e,Real.sin_neg,Real.cos_neg]
  ext <;> norm_num [H,spin,NativeHopfHex.sgn,axisI] <;> ring

theorem collision (x : ℝ) : output 0 x = output 26 (64-x) := by
  rw [base,turn,show π*(64-x)/128 = π/2 - π*x/128 by ring,
    sin_pi_div_two_sub,cos_pi_div_two_sub]
  rfl

theorem fourTags {T : Type} [Fintype T] (tag : Fin 64 → T) (D : T → Quaternion ℝ → ℝ)
    (r : ℝ) (hr : 32 < r)
    (ok : ∀ (g : Fin 64) (x : ℝ), |x| ≤ r → D (tag g) (output g x) = x) :
    4 ≤ Fintype.card T := by
  let x := (32 + min r 64)/2
  have lo : 32 < x := by unfold x; rcases le_total r 64 with h|h <;>
    simp only [min_eq_left, min_eq_right, h] <;> linarith
  have hi : x < 64 := by unfold x; linarith [min_le_right r 64]
  have xr : x < r := by unfold x; linarith [min_le_left r 64]
  have h0 := ok 0 x (by rw [abs_le]; constructor <;> linarith)
  have h1 := ok 27 (-x) (by rw [abs_le]; constructor <;> linarith)
  have h2 := ok 26 (64-x) (by rw [abs_le]; constructor <;> linarith)
  have h3 := ok 2 (-(64-x)) (by rw [abs_le]; constructor <;> linarith)
  rw [← NativeHopfSign.mirror] at h1
  rw [← collision] at h2
  rw [← opposite,← collision] at h3
  let f : Fin 4 → T := ![tag 0,tag 27,tag 26,tag 2]
  have inj : Function.Injective f := by
    intro i j e
    have t := congrArg (fun k => D k (output 0 x)) e
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals norm_num [f,h0,h1,h2,h3] at t
    all_goals linarith
  simpa using Fintype.card_le_of_injective f inj

theorem threshold (r : ℝ) :
    (∃ (tag : Fin 64 → Bool) (D : Bool → Quaternion ℝ → ℝ),
      ∀ (g : Fin 64) (x : ℝ) (k : ℤ), |x| ≤ r →
        D (tag g) (output g (x+256*k)) = x) ↔ r ≤ 32 := by
  constructor
  · rintro ⟨tag,D,ok⟩
    by_contra! h
    have t := fourTags tag D r h (fun g x hx => by simpa using ok g x 0 hx)
    norm_num at t
  · intro h
    exact ⟨NativeHopfBit.bit,NativeHopfBit.read,fun g x k hx =>
      NativeHopfBit.exactBit g x k (hx.trans h)⟩

#print axioms threshold
#print axioms fourTags
#print axioms collision
#print axioms opposite
end
end NativeHopfThresholdBit
