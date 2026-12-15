import NativeSlotFull
import NativeSlotSequence
namespace NativeSlotFloors
open Real Filter NativeSlotSequence NativeSlotTail NativeSlotLag NativeSlotWeights
open scoped Topology
noncomputable section

def W (T D : ℕ → ℝ) (n : ℕ) (k : ℤ) := weight (M (T n)) (lags D T n) k

theorem floors (T D : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => T n*D n / log (1/D n)) atTop (𝓝 (2/(π*coeff 6)))) :
    ∀ᶠ n in atTop,
      (∀ k ∈ ([2,4,8,10] : List ℤ), log (3/2)/(96*Z)*D n ≤ W T D n k) ∧
      (∀ k ∈ ([1,3,5,7,9,11] : List ℤ), 1/(96*Z)*(D n*log (1/D n)) ≤ W T D n k) :=
  actual T D _ hd hD hT hx NativeSlotFull.expansion

theorem common (T D : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => T n*D n / log (1/D n)) atTop (𝓝 (2/(π*coeff 6)))) :
    ∀ᶠ n in atTop, ∀ k : ℤ, 1 ≤ k → k ≤ 11 → k ≠ 6 →
      0 < log (3/2)/(96*Z)*D n ∧ log (3/2)/(96*Z)*D n ≤ W T D n k := by
  have hl : Tendsto (fun n => log (1/D n)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩))
  filter_upwards [hd, floors T D hd hD hT hx,hl.eventually (eventually_ge_atTop (log (3/2)))]
    with n p h l
  intro k a b c
  have z := NativeSlotSequence.positive
  have r := Real.log_pos (by norm_num : (1:ℝ)<3/2)
  refine ⟨by positivity,?_⟩
  by_cases e : k ∈ ([2,4,8,10] : List ℤ)
  · exact h.1 k e
  refine le_trans ?_ (h.2 k (by simp at e ⊢; omega))
  field_simp
  exact l

#print axioms floors
#print axioms common
end
end NativeSlotFloors
