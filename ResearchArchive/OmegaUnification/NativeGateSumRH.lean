import NativeGateNoiseRH
namespace NativeGateSumRH
open NativeGateNoiseRH NativeGainRH NativeWords NativeGateClasses
open Real Filter Quaternion
noncomputable section

def total (s : Sample) (i : ℕ) := before s i + afterGate s i

theorem compare (s : Sample) (i : ℕ) :
    signal s i ≤ total s i ∧ total s i ≤ 2*signal s i := by
  have a : 0 ≤ before s i := by
    unfold before readout NativeHopfStability.loss
    rw [normSq_def']
    positivity
  have b : 0 ≤ afterGate s i := by
    unfold afterGate readout NativeHopfStability.loss
    rw [normSq_def']
    positivity
  unfold signal total
  constructor
  · exact max_le (by linarith) (by linarith)
  · linarith [le_max_left (before s i) (afterGate s i),le_max_right (before s i) (afterGate s i)]

theorem sumEnvelope (s : ℕ → Sample) :
    ∀ᶠ i in atTop, (1/8192)*squareError i^2 ≤ total (s i) i ∧
      total (s i) i ≤ (8*(π/256)^2)*squareError i^2 := by
  filter_upwards [envelope s] with i h
  obtain ⟨a,b⟩ := compare (s i) i
  exact ⟨h.1.trans a,by linarith [h.2]⟩

theorem criterion (s : ℕ → Sample) (x y d e : ℕ → ℝ) (B A c δ : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hd : 0 ≤ δ) (hu : δ < 1)
    (hc : ∀ᶠ i in atTop, d i + e i = c)
    (hx : ∀ᶠ i in atTop, |x i-d i-before (s i) i| ≤ δ*before (s i) i+B*windowRate i^2)
    (hy : ∀ᶠ i in atTop, |y i-e i-afterGate (s i) i| ≤ δ*afterGate (s i) i+A*windowRate i^2) :
    test (fun i => x i + y i) ↔ RiemannHypothesis := by
  apply NativeMixedNoise.mixed (fun i => total (s i) i) _ _ _ (B+A) c δ
    (by norm_num : (0:ℝ) < 1/8192) (by positivity : 0 < 8*(π/256)^2)
    (add_nonneg hB hA) hd hu (sumEnvelope s)
  filter_upwards [hx,hy,hc] with i a b h
  unfold total
  rw [abs_le] at a b ⊢
  constructor <;> linarith

#print axioms compare
#print axioms sumEnvelope
#print axioms criterion
end
end NativeGateSumRH
