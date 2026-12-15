import NativeSlotWeightedLift
import NativeSlotFiniteProbe
namespace NativeSlotSpectralEnergy
open Filter NativeSlotCollision NativeSlotRawCollision NativeSlotMatchedWeights
open NativeSlotWeightedLift NativeSlotFiniteProbe NativeSlotScalarCode
open scoped Topology
noncomputable section

def energy (w : Samples) (t : ℝ) (z : V) :=
  dotW w (rep w t z) (rep w t z)

theorem scale (w : Samples) (t : ℝ) (z : V) :
    energy w t z = t^2 * energy w 1 z := by
  have a : c w t z = t*c w 1 z := by
    have b (i) : k w i*(t*z i) = t*(k w i*(1*z i)) := by ring
    unfold c
    simp_rw [b]
    rw [← Finset.mul_sum]
    ring
  have l (i) : (rep w t z).left i = t*(rep w 1 z).left i := by
    simp only [rep,a]
    ring
  have r (i) : (rep w t z).right i = t*(rep w 1 z).right i := by
    simp only [rep,a]
    ring
  have d : (rep w t z).center = t*(rep w 1 z).center := a
  unfold energy dotW
  rw [mul_add,Finset.mul_sum,d]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  rw [l,r]
  ring

theorem spectral (rh : RiemannHypothesis) (w : Samples) (y h : ℝ)
    (p : 0 < y) (q : 0 < h) :
    Tendsto (fun t => energy w t (probe y h t) / t^2) (𝓝[>] 0)
      (𝓝 (energy w 1 (readings y h))) := by
  have a : Continuous (fun z : V => energy w 1 z) := by
    simp only [energy,dotW,rep,c]
    fun_prop
  apply (a.continuousAt.tendsto.comp (limit rh y h p q)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have b : 0 < t := ht
  rw [scale w t, mul_div_cancel_left₀ _ (pow_ne_zero 2 b.ne')]
  rfl

theorem sharp (rh : RiemannHypothesis) (w : Samples) (hc : 0 < w.center)
    (hl : ∀ i, 0 < w.left i) (hr : ∀ i, 0 < w.right i)
    (y h : ℝ) (p : 0 < y) (q : 0 < h) (a : ℝ) :
    a ≤ energy w 1 (readings y h) ↔
    ∀ X : ℝ → Samples, (∀ᶠ t in 𝓝[>] (0 : ℝ), observe t (X t) = probe y h t) →
      ∀ b < a, ∀ᶠ t in 𝓝[>] (0 : ℝ), b < dotW w (X t) (X t) / t^2 := by
  have lim := spectral rh w y h p q
  constructor
  · intro ha X hv b hb
    filter_upwards [self_mem_nhdsWithin,hv,lim.eventually (lt_mem_nhds (hb.trans_le ha))]
      with t ht he lt
    exact lt_of_lt_of_le lt (div_le_div_of_nonneg_right
      (minimum w hc hl hr t ht _ (X t) he).1 (sq_nonneg t))
  intro ha
  by_contra! hh
  obtain ⟨b,hb,ba⟩ := exists_between hh
  have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), observe t (rep w t (probe y h t)) = probe y h t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact reads w hl hr t ht _
  obtain ⟨t,lo,hi⟩ := ((ha (fun t => rep w t (probe y h t)) hv b ba).and
    (lim.eventually (gt_mem_nhds hb))).exists
  exact lt_asymm lo hi

#print axioms sharp
#print axioms scale
#print axioms spectral
end
end NativeSlotSpectralEnergy
