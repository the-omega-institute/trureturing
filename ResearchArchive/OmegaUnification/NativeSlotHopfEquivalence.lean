import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import NativeSlotPrimeHopf
import NativeSlotEnergyEquivalence
import NativeSlotWeightedSplit
namespace NativeSlotHopfEquivalence
open Real Filter NativeSlotHopfLoop NativeSlotHopfIntrinsic
open NativeSlotPrimeHopf (lift chord)
open NativeSlotMatchedWeights
open NativeSlotCollision NativeSlotRawCollision NativeSlotWeightedSplit
open NativeSlotFiniteProbe NativeSlotScalarCode NativeSlotEnergyEquivalence
open NativeSlotSpectralEnergy NativeSlotProjectedCorner
open scoped Topology
noncomputable section

def distAt (φ a b t : ℝ) :=
  gap (hopf (lift φ (t*a))) (hopf (lift φ (t*b))) / t

theorem tangent (φ A B : ℝ → ℝ) (a b : ℝ)
    (ha : Tendsto A (𝓝[>] 0) (𝓝 a)) (hb : Tendsto B (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t => distAt (φ t) (A t) (B t) t) (𝓝[>] 0) (𝓝 |a-b|) := by
  have d := ha.sub hb
  have z : Tendsto (fun t => t*(A t-B t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul d
  have l := ((continuous_sinc.continuousAt.tendsto.comp z).mul d).abs
  rw [sinc_zero,one_mul] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : 0 < t := ht
  simp only [distAt,chord,← mul_sub,Function.comp_apply]
  by_cases e : A t-B t = 0
  · simp [e]
  rw [sinc_of_ne_zero (mul_ne_zero p.ne' e),show sin (t*(A t-B t))/(t*(A t-B t))*(A t-B t) =
    sin (t*(A t-B t))/t by field_simp,abs_div,abs_of_pos p]

theorem arc (rh : RiemannHypothesis) (φ : Fin 18 → ℝ → ℝ) (y h u g : ℝ)
    (p : 0 < y) (q : 0 < h) (r : 0 < u) (s : 0 < g) :
    (∀ i, Tendsto (fun t => distAt (φ i t) (probe y h t i) (probe u g t i) t)
      (𝓝[>] 0) (𝓝 0)) ↔ ∀ i : Fin 18, atom (y+i.val*h) = atom (u+i.val*g) := by
  rw [← same]
  have l (i) := tangent (φ i) _ _ _ _ (tendsto_pi_nhds.mp (limit rh y h p q) i)
    (tendsto_pi_nhds.mp (limit rh u g r s) i)
  constructor
  · intro e
    funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (l i) (e i)))
  intro e i
  simpa only [e,sub_self,abs_zero] using l i

theorem bridge (rh : RiemannHypothesis) (φ : Fin 18 → ℝ → ℝ) (y h u g : ℝ)
    (p : 0 < y) (q : 0 < h) (r : 0 < u) (s : 0 < g)
    (w : Samples) (hc : 0 < w.center) (hl : ∀ i, 0 < w.left i) (hr : ∀ i, 0 < w.right i) :
    (∀ i, Tendsto (fun t => distAt (φ i t) (probe y h t i) (probe u g t i) t)
      (𝓝[>] 0) (𝓝 0)) ↔
    Tendsto (fun t => energy w t (probe y h t - probe u g t)/t^2) (𝓝[>] 0) (𝓝 0) := by
  rw [arc rh φ y h u g p q r s,compareScans w hc hl hr rh y h u g p q r s]

theorem projected (rh : RiemannHypothesis) (φ : Fin 18 → ℝ → ℝ) (y h u g : ℝ)
    (p : 0 < y) (q : 0 < h) (r : 0 < u) (s : 0 < g)
    (w : Samples) (hc : 0 < w.center) (hl : ∀ i, 0 < w.left i) (hr : ∀ i, 0 < w.right i)
    (X : ℝ → Samples) (hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), observe t (X t) = probe y h t - probe u g t) :
    (∀ i, Tendsto (fun t => distAt (φ i t) (probe y h t i) (probe u g t i) t)
      (𝓝[>] 0) (𝓝 0)) ↔
    Tendsto (fun t => let z := trim w (splitPair w (X t))
                      dotW w z z / t^2) (𝓝[>] 0) (𝓝 0) := by
  rw [bridge rh φ y h u g p q r s w hc hl hr]
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin,hx] with t ht he
  dsimp only
  rw [(both w hl hr (X t) t ht).2,he]
  rfl

#print axioms projected
#print axioms tangent
#print axioms arc
#print axioms bridge
end
end NativeSlotHopfEquivalence
