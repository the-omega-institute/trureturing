import NativeSlotZero
import NativeSlotSequence
import NativeSlotFull
namespace NativeSlotSign
open Real Filter NativeSlotTail NativeSlotWave NativeSlotZero NativeSlotWeights
open NativeSlotCutoff NativeSlotHeight NativeSlotAllocation NativeSlotAsymptotic NativeSlotMask
open scoped Topology
noncomputable section

def boundary := 2/(π*coeff 6)
def lead (a : ℝ) := (1/(2*π)/a - coeff 6/4)/(12*Z)

variable (T D : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => T n*D n / log (1/D n)) atTop (𝓝 a))
include ha hd hD hT hx

theorem asymptotic : Tendsto (fun n => deficit T D n / D n) atTop (𝓝 (lead a)) := by
  have r := (NativeSlotScale.scale D T a ha hd hD hT hx).2
  have w : Tendsto (fun n => (Z-M (T n))/D n) atTop (𝓝 (1/(2*π)/a)) := by
    apply ((NativeSlotTail.tail.comp hT).div r ha.ne').congr'
    filter_upwards [hd,hT.eventually (eventually_gt_atTop 1)] with n p t
    have := log_pos t
    have q := zero_lt_one.trans t
    simp only [Pi.div_apply,Function.comp_apply]
    field_simp
  have e := NativeSlotCutoff.sixth (samples T D) D
    (fun n => log (1/D n)/4-constantTerm) (fun n => M (T n)) Z _ positiveZ hd
    (converges.comp hT) w (fun j p _ => NativeSlotScale.lag G (samples T D) D Z
      constantTerm hd hD NativeSlotFull.expansion j p (NativeSlotSequence.lagTail T D a ha hT r j p))
  simpa only [deficit,lead,← neg_div,neg_sub] using e.neg

theorem below (h : a < boundary) : ∀ᶠ n in atTop, 0 < deficit T D n := by
  have z := positiveZ
  have l := positiveSix
  have p : 0 < lead a := by
    refine div_pos (sub_pos.mpr ?_) (by positivity)
    unfold boundary at h
    field_simp at h ⊢
    linarith
  filter_upwards [hd,(asymptotic T D a ha hd hD hT hx).eventually (lt_mem_nhds p)] with n d t
  simpa using (lt_div_iff₀ d).mp t

theorem above (h : boundary < a) : ∀ᶠ n in atTop, deficit T D n < 0 := by
  have z := positiveZ
  have l := positiveSix
  have p : lead a < 0 := by
    refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (by positivity)
    unfold boundary at h
    field_simp at h ⊢
    linarith
  filter_upwards [hd,(asymptotic T D a ha hd hD hT hx).eventually (gt_mem_nhds p)] with n d t
  simpa using (div_lt_iff₀ d).mp t

theorem masks (h : a < boundary) (C : ℝ) (hc : 0 < C) (hs : 15 < C*√C) :
    ∀ᶠ n in atTop, ∀ N : Mask,
      let g := deficit T D n
      let p := rate C g
      0 ≤ allocation p g (30*g*(1-2*p)^2/√(p*(1-p))) (zero T D n) N :=
  allocated T D hT hD C hc hs (below T D a ha hd hD hT hx h)

#print axioms masks
#print axioms above
#print axioms below
#print axioms asymptotic
end
end NativeSlotSign
