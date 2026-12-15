import NativeHopfOriented
namespace NativeHopfFullArc
open NativeWords NativeHopfHex NativeHopfFrame NativeHopfTime NativeHopfRigidity
open NativeHopfRaw NativeHopfOriented NativeHopfNormal Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

def inner (g : Fin 64) (y : Q) :=
  let z := H (star (spin (g.val/8))) y
  (ref g).imJ*z.imJ + (ref g).imK*z.imK

theorem cosine (g : Fin 64) (x : ℝ) :
    inner g (output g x) = cos (π*x/128) := by
  have hn : dot axisI axisI = 1 := by norm_num [axisI,dot]
  have hr : normSq (star (spin (g.val%8))) = 1 := by rw [normSq_star,unit]
  have hu : dot (ref g) (ref g) = 1 := direction hr rfl hn
  have hd : dot axisI (ref g) = 0 := by
    unfold ref
    rw [formula]
    simp [response,axisI]
  have hi : (ref g).imI = 0 := by simpa [dot,axisI] using hd
  have hs : (ref g).imJ^2 + (ref g).imK^2 = 1 := by
    unfold dot at hu
    rw [hi] at hu
    linarith
  unfold inner output
  rw [recover (unit _)]
  change (ref g).imJ*(H (rot x) (ref g)).imJ + (ref g).imK*(H (rot x) (ref g)).imK = _
  rw [show π*x/128 = 2*(π*x/256) by ring,cos_two_mul']
  simp [H,rot]
  linear_combination (cos (π*x/256)^2-sin (π*x/256)^2)*hs

def angle (s c : ℝ) := if 0 < s then arccos c else -arccos c

theorem principal (t : ℝ) (lo : -π ≤ t) (hi : t < π) :
    angle (sin t) (cos t) = t := by
  unfold angle
  by_cases ht : 0 < t
  · rw [ite_eq_left (sin_pos_of_pos_of_lt_pi ht hi),arccos_cos ht.le hi.le]
  · have a : 0 ≤ -t := by linarith
    have b : -t ≤ π := by linarith
    have e := sin_nonneg_of_nonneg_of_le_pi a b
    rw [sin_neg] at e
    rw [ite_eq_right (by linarith : ¬0 < sin t),← cos_neg t,arccos_cos a b,neg_neg]

def full (g : Fin 64) (y : Q) := 128 * angle (area g y) (inner g y) / π

theorem recover_all (g : Fin 64) (x : ℝ) :
    full g (output g x) = reduceArc x := by
  have a := Int.floor_le (x/256+1/2)
  have b := Int.lt_floor_add_one (x/256+1/2)
  have lo : -128 ≤ reduceArc x := by unfold reduceArc branch; linarith
  have hi : reduceArc x < 128 := by unfold reduceArc branch; linarith
  have e : π*reduceArc x/128 = π*x/128 - (branch x:ℝ)*(2*π) := by
    unfold reduceArc
    ring
  rw [full,oriented,cosine,← sin_sub_int_mul_two_pi _ (branch x),
    ← cos_sub_int_mul_two_pi _ (branch x),← e,principal
      _ (by linarith [mul_le_mul_of_nonneg_left lo pi_pos.le])
      (by linarith [mul_lt_mul_of_pos_left hi pi_pos])]
  field_simp

theorem all_scales (S : Finset ℕ) (n : ℕ) (g : Fin 64) :
    full g (output g (threeScale (observed S blockBase) n)) =
      NativeHopfCanonical.signedArc S n := recover_all _ _

#print axioms all_scales
#print axioms recover_all
end
end NativeHopfFullArc
