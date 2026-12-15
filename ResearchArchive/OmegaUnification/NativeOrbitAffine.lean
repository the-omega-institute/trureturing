import NativeOrbitMultiplier
import NativeOrbitShift
namespace NativeOrbitAffine
open NativeWords NativeMeeting NativeOrbitShift Real Filter
noncomputable section

def observe (g d Y : ℕ → ℝ) (i : ℕ) := g i*Y i + d i

theorem probes (F : ℕ → ℕ) (g d : ℕ → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hg : ∀ i, a ≤ |g i| ∧ |g i| ≤ b) :
    (∀ Y : ℕ → ℝ, (∃ M : ℝ, 0 ≤ M ∧ ∀ i, |Y i| ≤ M) →
      (single F Y ↔ single F (observe g d Y))) ↔
    single F (observe g d (fun _ => 0)) ∧ single F (observe g d (fun _ => 1)) := by
  constructor
  · intro u
    have v (x : ℝ) : single F (observe g d (fun _ => x)) := by
      apply (u _ ⟨|x|,abs_nonneg _,fun _ => le_rfl⟩).mp
      refine ⟨0,le_rfl,?_⟩
      filter_upwards with i
      simp
    exact ⟨v 0,v 1⟩
  · rintro ⟨h,k⟩ Y m
    have eq : observe g d (fun _ => 0) = d := by funext i; simp [observe]
    have hd : single F d := eq ▸ h
    have u : single F g := by simpa [observe] using minus F _ d k hd
    have v := (NativeOrbitMultiplier.classification F g a b ha hb hg).mpr u Y m
    have w := (NativeOrbitShift.classification F d).mpr hd (observe g d Y)
    exact v.trans (by simpa [observe] using w.symm)

theorem affineRH (F : ℕ → ℕ) (g d : ℕ → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hg : ∀ i, a ≤ |g i| ∧ |g i| ≤ b)
    (hf : ∀ᶠ i in atTop, 2*i ≤ F i)
    (z : single F (observe g d (fun _ => 0))) (o : single F (observe g d (fun _ => 1))) :
    single F (observe g d (fun i => squareError i^2)) ↔ RiemannHypothesis := by
  obtain ⟨M,h⟩ := (NativeGainRH.vanishes.pow 2).bddAbove_range
  have m : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, |squareError i^2| ≤ K := by
    refine ⟨|M|,abs_nonneg _,fun i => ?_⟩
    rw [abs_of_nonneg (sq_nonneg (squareError i))]
    exact (h ⟨i,rfl⟩).trans (le_abs_self M)
  rw [← (probes F g d a b ha hb hg).mpr ⟨z,o⟩ _ m]
  apply NativeOrbitNoiseRH.criterion F _ (fun _ => 0) 1 1 0 hf
    (Eventually.of_forall fun _ => rfl) one_pos one_pos le_rfl
  filter_upwards with i
  simp

#print axioms affineRH
#print axioms probes
end
end NativeOrbitAffine
