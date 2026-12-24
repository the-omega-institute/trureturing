/- GID: D5/S3/Combinatorics/SquareTilings/FiniteExposure
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop finite exposure for the enumeration of square tilings of the binary cube. -/

import Mathlib

/-! Develop finite exposure for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

theorem weightedLog_partition_le {A : Type*} (s : Finset A) (count : A → ℝ)
    (hCount : ∀ a ∈ s, 0 < count a) (hSum : 0 < ∑ a ∈ s, count a) :
    (∑ a ∈ s, count a) * Real.log (∑ a ∈ s, count a) ≤
      (∑ a ∈ s, count a) * Real.log s.card + ∑ a ∈ s, count a * Real.log (count a) := by
  let total := ∑ a ∈ s, count a
  have hTotal : 0 < total := hSum
  let w := fun a => count a / total
  let ratio := fun a => total / count a
  have hW : ∀ a ∈ s, 0 ≤ w a := fun a ha => div_nonneg (hCount a ha).le hSum.le
  have hWsum : ∑ a ∈ s, w a = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hSum.ne'
  have hRatio : ∀ a ∈ s, ratio a ∈ Set.Ioi (0 : ℝ) :=
    fun a ha => div_pos hSum (hCount a ha)
  have hAvg : ∑ a ∈ s, w a • ratio a = (s.card : ℝ) := by
    calc
      _ = ∑ _ ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun a ha => by
        simp only [w, ratio, smul_eq_mul]
        field_simp [hTotal.ne', (hCount a ha).ne']
      _ = _ := by simp
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hW hWsum hRatio
  rw [hAvg] at hJ
  have hEach (a : A) (ha : a ∈ s) :
      total * (w a • Real.log (ratio a)) =
        count a * Real.log total - count a * Real.log (count a) := by
    simp only [w, ratio, smul_eq_mul, Real.log_div hTotal.ne' (hCount a ha).ne']
    field_simp [hTotal.ne']
    <;> ring
  have hScaled : total * (∑ a ∈ s, w a • Real.log (ratio a)) ≤ total * Real.log s.card :=
    mul_le_mul_of_nonneg_left hJ hTotal.le
  have hEq : total * (∑ a ∈ s, w a • Real.log (ratio a)) =
      total * Real.log total - ∑ a ∈ s, count a * Real.log (count a) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ a ∈ s, (count a * Real.log total - count a * Real.log (count a)) :=
        Finset.sum_congr rfl hEach
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hEq] at hScaled
  change total * Real.log total ≤ _
  linarith only [hScaled]

variable {A B : Type*} [DecidableEq B]

def exposureFiber (s : Finset A) (observe : A → B) (b : B) : Finset A :=
  s.filter (fun a => observe a = b)

noncomputable def exposureCost (s : Finset A) (a : A) : List (A → B) → ℝ
  | [] => 0
  | observe :: tail =>
    Real.log (s.image observe).card +
      exposureCost (exposureFiber s observe (observe a)) a tail

theorem exposureCost_sum_lower (s : Finset A) (observations : List (A → B))
    (hInjective : ∀ a ∈ s, ∀ b ∈ s, (∀ f ∈ observations, f a = f b) → a = b) :
    (s.card : ℝ) * Real.log s.card ≤ ∑ a ∈ s, exposureCost s a observations := by
  induction observations generalizing s with
  | nil =>
    have hSub : s.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
      hInjective a ha b hb (by simp))
    have hZero : s.card = 0 ∨ s.card = 1 := by omega
    rcases hZero with h | h <;> simp [exposureCost, h]
  | cons obs tail ih =>
    by_cases hEmpty : s = ∅
    · simp [hEmpty]
    let view := s.image obs
    let fiber := exposureFiber s obs
    have hCard : (s.card : ℝ) = ∑ b ∈ view, ((fiber b).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image_of_mem obs ha)
    have hPos (b : B) (hb : b ∈ view) : 0 < ((fiber b).card : ℝ) := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have hMem : a ∈ fiber (obs a) := Finset.mem_filter.mpr ⟨ha, rfl⟩
      exact_mod_cast Finset.card_pos.mpr ⟨a, hMem⟩
    have hSum : 0 < ∑ b ∈ view, ((fiber b).card : ℝ) := by
      rw [← hCard]
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
    have hJ := weightedLog_partition_le view (fun b => ((fiber b).card : ℝ)) hPos hSum
    rw [← hCard] at hJ
    have hInd (b : B) : ((fiber b).card : ℝ) * Real.log (fiber b).card ≤
        ∑ a ∈ fiber b, exposureCost (fiber b) a tail := by
      apply ih
      intro a ha c hc hEq
      have ha' := Finset.mem_filter.mp ha
      have hc' := Finset.mem_filter.mp hc
      apply hInjective a ha'.1 c hc'.1
      intro f hf
      rcases List.mem_cons.mp hf with rfl | htail
      · exact ha'.2.trans hc'.2.symm
      · exact hEq f htail
    have hReindex :
        (∑ b ∈ view, ∑ a ∈ fiber b, exposureCost (fiber b) a tail) =
          ∑ a ∈ s, exposureCost (fiber (obs a)) a tail := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := view) (g := obs)
        (fun a ha => Finset.mem_image_of_mem obs ha)]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    calc
      _ ≤ (s.card : ℝ) * Real.log view.card + ∑ b ∈ view, ((fiber b).card : ℝ) * Real.log (fiber b).card := hJ
      _ ≤ (s.card : ℝ) * Real.log view.card + ∑ b ∈ view, ∑ a ∈ fiber b, exposureCost (fiber b) a tail :=
        add_le_add_right (Finset.sum_le_sum fun b _ => hInd b) _
      _ = _ := by
        rw [hReindex]
        simp only [exposureCost, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rfl

end GKWSquareStage

end GKW
