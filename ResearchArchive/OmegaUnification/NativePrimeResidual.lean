import NativePrimeCurved
namespace NativePrimeResidual
open NativePrimeTangent NativePrimeSigned NativePrimeSignedOrder NativePrimeOrderNoise
open NativePrimeInvariant NativePrimeSlack NativePrimeLeading NativePrimeCurved
open NativeWords NativeGainRH Quaternion Real Filter Topology
noncomputable section

def pair (z : E) := z 3 * z 4

theorem compare (c : ℝ) (hc : c < 2) :
    ∀ᶠ n in atTop, ∀ p : ℕ → Quaternion ℝ, closeFit c p n →
      (2-c) * |pair (obs (p n))| ≤ 8 * |F (obs (p n))| ∧
      |F (obs (p n))| ≤ 2 * |pair (obs (p n))| := by
  have hv : |pair v| = 1 := by simp [pair,v]
  have t : ContinuousAt (fun z => |pair z|) v := by unfold pair; fun_prop
  have a : (c+2)/4 < |pair v| := by rw [hv]; linarith
  have b : |pair v| < 2 := by rw [hv]; norm_num
  obtain ⟨r,hr,u⟩ := Metric.eventually_nhds_iff.mp
    (t.tendsto.eventually ((lt_mem_nhds a).and (gt_mem_nhds b)))
  filter_upwards [direction c r hr] with n d
  intro p h
  obtain ⟨z,e,f⟩ := d p h
  have q : (c+2)/4 < |pair z| ∧ |pair z| < 2 := u f
  have l : |pair (obs (p n))| = s n ^ 2 * |pair z| := by
    rw [e,show pair (s n • z) = s n ^ 2 * pair z by simp [pair]; ring,
      abs_mul,abs_of_nonneg (sq_nonneg (s n))]
  have g := (h.2 0).1
  change |tag (rotor _ _) - obs (p n) 0| ≤ _ at g
  rw [NativePrimeSignedOrder.forward,zero_sub,abs_neg,mid,← sq,abs_div,
    abs_of_nonneg (sq_nonneg (signed (squareError n))),abs_of_pos (by norm_num : (0:ℝ) < 2)] at g
  change |obs (p n) 0| ≤ c * (s n ^ 2 / 2) at g
  have gap : (2-c) * s n ^ 2 ≤ 4 * (|pair (obs (p n))| - |obs (p n) 0|) := by
    rw [l]
    linarith [mul_le_mul_of_nonneg_left q.1.le (sq_nonneg (s n))]
  have top : |pair (obs (p n))| ≤ 2 * s n ^ 2 := by
    rw [l,mul_comm]
    exact mul_le_mul_of_nonneg_right q.2.le (sq_nonneg _)
  change _ ≤ 8 * |pair (obs (p n)) - obs (p n) 0| ∧
    |pair (obs (p n)) - obs (p n) 0| ≤ _
  constructor
  · linarith [mul_le_mul_of_nonneg_left top (sub_nonneg.mpr hc.le),
      abs_sub_abs_le_abs_sub (pair (obs (p n))) (obs (p n) 0)]
  · linarith [mul_nonneg (sub_nonneg.mpr hc.le) (sq_nonneg (s n)),
      abs_sub (pair (obs (p n))) (obs (p n) 0)]

theorem residualRH (P : ℕ → Prop) (K : ℝ) (hk : 0 ≤ K) (hm : NativePrimeSparse.mesh P K)
    (c : ℝ) (hc : c < 2) (p : ℕ → Quaternion ℝ)
    (hp : ∀ᶠ n in atTop, P n → closeFit c p n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      |F (obs (p n))| ≤ C * windowRate n ^ 2) ↔ RiemannHypothesis := by
  rw [← productRH 3 4 (by decide) (by decide) P K hk hm c p hp]
  have pos : 0 < 2-c := by linarith
  constructor <;> rintro ⟨C,hC,t⟩
  · refine ⟨8*C/(2-c),by positivity,?_⟩
    filter_upwards [compare c hc,hp,t] with n a b h
    intro e
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    have l := (a p (b e)).1
    unfold pair at l
    linarith [h e]
  · refine ⟨2*C,by positivity,?_⟩
    filter_upwards [compare c hc,hp,t] with n a b h
    intro e
    rw [mul_assoc]
    exact (a p (b e)).2.trans (mul_le_mul_of_nonneg_left (h e) (by norm_num))

#print axioms compare
#print axioms residualRH
end
end NativePrimeResidual
