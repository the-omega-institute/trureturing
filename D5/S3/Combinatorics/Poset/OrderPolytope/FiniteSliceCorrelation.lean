/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/FiniteSliceCorrelation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/FiniteSliceCorrelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform order slices satisfy finite truncation correlation. -/
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice

open scoped BigOperators

namespace AiresKahn

section FiniteLattice

variable {α : Type*} [Fintype α] [DistribLattice α]

/-- On a finite lattice, conditioning uniform mass on a down-set lowers the mean
of an increasing nonnegative function. The cross-multiplied form includes empty sets. -/
theorem uniform_truncation {s d : Set α}
    (hsinf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s)
    (hssup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (hd : ∀ ⦃x y⦄, x ≤ y → y ∈ d → x ∈ d)
    {f : α → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hf : Monotone f)
    [DecidablePred (· ∈ s)] [DecidablePred (· ∈ d)] :
    (∑ x, if x ∈ s then (1 : ℝ) else 0) *
        (∑ x, if x ∈ s ∧ x ∈ d then f x else 0) ≤
      (∑ x, if x ∈ s ∧ x ∈ d then (1 : ℝ) else 0) *
        (∑ x, if x ∈ s then f x else 0) := by
  let μ : α → ℝ := fun x => if x ∈ s then 1 else 0
  let g : α → ℝ := fun x => if x ∈ d then 0 else 1
  let cut : α → ℝ := fun x => if x ∈ d then 1 else 0
  have hμ₀ : 0 ≤ μ := fun x => by dsimp [μ]; split <;> simp
  have hg₀ : 0 ≤ g := fun x => by dsimp [g]; split <;> simp
  have hg : Monotone g := by
    intro x y hxy
    by_cases hy : y ∈ d
    · simp [g, hy, hd hxy hy]
    · by_cases hx : x ∈ d <;> simp [g, hx, hy]
  have hμ : ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y) := by
    intro x y
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · simp [μ, hx, hy, hsinf hx hy, hssup hx hy]
      · simpa [μ, hx, hy] using mul_nonneg (hμ₀ (x ⊓ y)) (hμ₀ (x ⊔ y))
    · simpa [μ, hx] using mul_nonneg (hμ₀ (x ⊓ y)) (hμ₀ (x ⊔ y))
  have hassoc := fkg f g μ hμ₀ hf₀ hg₀ hf hg hμ
  have hmass : (∑ x, μ x * g x) = (∑ x, μ x) - ∑ x, μ x * cut x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ d <;> simp [g, cut, hx]
  have hmom : (∑ x, μ x * (f x * g x)) =
      (∑ x, μ x * f x) - ∑ x, μ x * (f x * cut x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ d <;> simp [g, cut, hx]
  rw [hmass, hmom, mul_sub, mul_sub] at hassoc
  have hcut := (sub_le_sub_iff_left _).mp
    (show (∑ x, μ x * f x) * (∑ x, μ x) -
          (∑ x, μ x * f x) * (∑ x, μ x * cut x) ≤
        (∑ x, μ x * f x) * (∑ x, μ x) -
          (∑ x, μ x) * (∑ x, μ x * (f x * cut x)) by
      simpa only [mul_comm (∑ x, μ x) (∑ x, μ x * f x)] using hassoc)
  have hs_f (x : α) : μ x * f x = if x ∈ s then f x else 0 := by
    by_cases hx : x ∈ s <;> simp [μ, hx]
  have hs_d (x : α) : μ x * cut x = if x ∈ s ∧ x ∈ d then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ d <;> simp [μ, cut, hx, hy]
  have hs_df (x : α) : μ x * (f x * cut x) = if x ∈ s ∧ x ∈ d then f x else 0 := by
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ d <;> simp [μ, cut, hx, hy]
  simpa only [hs_f, hs_d, hs_df, μ, mul_comm (∑ x, if x ∈ s then f x else 0)] using hcut

end FiniteLattice

section OrderSlice

variable {ι γ : Type*} [Fintype ι] [Preorder ι] [LinearOrder γ]

/-- Coordinates below or above the removed mark inherit their bounds from its fixed value.
The remaining order comparisons use the induced order. -/
def orderSlice (below above : Set ι) (mark ceiling : γ) : Set (ι → γ) :=
  {z | Monotone z ∧ (∀ i ∈ below, z i ≤ mark) ∧
    (∀ i ∈ above, mark ≤ z i) ∧ ∀ i, z i ≤ ceiling}

theorem orderSlice_truncation [Fintype γ] (below above : Set ι)
    {mark lo hi : γ} (hlo : lo ≤ hi) {f : (ι → γ) → ℝ}
    (hf₀ : ∀ z, 0 ≤ f z) (hf : Monotone f) :
    letI := Classical.propDecidable
    (∑ z, if z ∈ orderSlice below above mark hi then (1 : ℝ) else 0) *
        (∑ z, if z ∈ orderSlice below above mark lo then f z else 0) ≤
      (∑ z, if z ∈ orderSlice below above mark lo then (1 : ℝ) else 0) *
        (∑ z, if z ∈ orderSlice below above mark hi then f z else 0) := by
  classical
  let s := orderSlice below above mark hi
  let d : Set (ι → γ) := {z | ∀ i, z i ≤ lo}
  have hinf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s := by
    intro x y hx hy
    exact ⟨fun _ _ hij => inf_le_inf (hx.1 hij) (hy.1 hij),
      fun i hi => inf_le_left.trans (hx.2.1 i hi),
      fun i hi => le_inf (hx.2.2.1 i hi) (hy.2.2.1 i hi),
      fun i => inf_le_left.trans (hx.2.2.2 i)⟩
  have hsup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s := by
    intro x y hx hy
    exact ⟨fun _ _ hij => sup_le_sup (hx.1 hij) (hy.1 hij),
      fun i hi => sup_le (hx.2.1 i hi) (hy.2.1 i hi),
      fun i hi => (hx.2.2.1 i hi).trans le_sup_left,
      fun i => sup_le (hx.2.2.2 i) (hy.2.2.2 i)⟩
  have hd : ∀ ⦃x y⦄, x ≤ y → y ∈ d → x ∈ d :=
    fun {_ _} hxy hy i => (hxy i).trans (hy i)
  have hcut (z : ι → γ) : (z ∈ s ∧ z ∈ d) ↔ z ∈ orderSlice below above mark lo := by
    constructor
    · rintro ⟨⟨hz, hb, ha, _⟩, hc⟩
      exact ⟨hz, hb, ha, hc⟩
    · rintro ⟨hz, hb, ha, hc⟩
      exact ⟨⟨hz, hb, ha, fun i => (hc i).trans hlo⟩, hc⟩
  simpa only [hcut, s] using uniform_truncation hinf hsup hd hf₀ hf

end OrderSlice

end AiresKahn
