import Mathlib.Analysis.Normed.Group.Tannery
import NativeSlotPrimeSeries
import NativeSlotWave
import D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
namespace NativeSlotPrimeHalf
open Real Filter NativeSlotWave NativeSlotPrimeSeries
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
open scoped Topology
noncomputable section

def w (x : ℝ) (n : ℕ) :=
  actualData.multiplicity n * (cos (x*(actualData.zero n).im)/((actualData.zero n).im^2+1/4))

theorem grouped (rh : RiemannHypothesis) (x : ℝ) (hx : 0 < x) :
    HasSum (w x) (prime x) := by
  let f := fun p : ActualZeroOccurrence =>
    cos (x*(actualData.zero p.1).im)/((actualData.zero p.1).im^2+1/4)
  have h : HasSum f (prime x) := actualOccurrenceEquiv.hasSum_iff.mp (series rh x hx)
  have j := h.sigma fun n => (hasSum_fintype (fun i => f ⟨n,i⟩))
  unfold w
  simpa only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using j

def cut (x T : ℝ) (n : ℕ) :=
  if 0 < (actualData.zero n).im ∧ (actualData.zero n).im ≤ T then w x n else 0

theorem finiteSum (x T : ℝ) : ∑' n, cut x T n = F x T := by
  classical
  let s := ((Zeta23.zerosIn_finite 0 T).preimage actualData.zero_injective.injOn).toFinset
  have mem (n : ℕ) : n ∈ s ↔ 0 < (actualData.zero n).im ∧ (actualData.zero n).im ≤ T := by
    simp only [s,Set.Finite.mem_toFinset,Set.mem_preimage,Zeta23.zerosIn,Set.mem_ofPred_eq]
    exact and_iff_right (actualData.zero_isNontrivial n)
  have r : ∀ n ∉ s, cut x T n = 0 := fun n hn => by simp [cut,mt (mem n).mpr hn]
  rw [tsum_eq_sum r]
  unfold F
  refine Finset.sum_bij (fun n _ => actualData.zero n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Set.Finite.mem_toFinset]
    exact ⟨actualData.zero_isNontrivial n,(mem n).mp hn⟩
  · exact fun _ _ _ _ h => actualData.zero_injective h
  · intro z hz
    simp only [Set.Finite.mem_toFinset] at hz
    have a := hz
    obtain ⟨n,rfl⟩ := actualData.zero_exhaustive a.1
    exact ⟨n,(mem n).mpr a.2,rfl⟩
  · intro n hn
    rw [cut,ite_eq_left ((mem n).mp hn),w,multiplicity_eq_zeroMult]
    ring

def upper (x : ℝ) (n : ℕ) := if 0 < (actualData.zero n).im then w x n else 0

theorem twice (rh : RiemannHypothesis) (x : ℝ) (hx : 0 < x) :
    prime x = 2 * G x := by
  have h := grouped rh x hx
  have l : Tendsto (fun T => ∑' n, cut x T n) atTop (𝓝 (∑' n, upper x n)) := by
    apply tendsto_tsum_of_dominated_convergence h.summable.norm
    · intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (actualData.zero n).im] with T ht
      simp [upper,cut,ht]
    · exact Eventually.of_forall fun T n => by unfold cut; split <;> simp
  simp only [finiteSum] at l
  have a : HasSum (upper x) (G x) := by
    rw [tendsto_nhds_unique (limit x) l]
    exact (h.summable.indicator {n | 0 < (actualData.zero n).im}).hasSum
  have b := actualData.conjugation.hasSum_iff.mpr a
  rw [two_mul]
  apply h.unique
  convert a.add b using 1
  funext n
  have k := actual_height_gt_ten _ (actualData.zero_isNontrivial n)
  simp only [upper,Function.comp_apply,w,actualData.zero_conjugation,
    actualData.multiplicity_conjugation,Complex.conj_im,mul_neg,cos_neg,neg_sq]
  rcases lt_or_gt_of_ne (ne_of_apply_ne abs (show |(actualData.zero n).im| ≠ |(0:ℝ)| by
    rw [abs_zero]; linarith)) with t|t
  · simp [t,not_lt.mpr t.le]
  · simp [t,not_lt.mpr t.le]

theorem truncation (rh : RiemannHypothesis) (x T : ℝ) (hx : 0 < x) :
    |prime x - 2 * F x T| ≤ 2 * (NativeSlotTail.Z - NativeSlotTail.M T) := by
  rw [twice rh x hx,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (NativeSlotWave.bound x T) (by norm_num)

#print axioms truncation
#print axioms grouped
#print axioms finiteSum
#print axioms twice
end
end NativeSlotPrimeHalf
