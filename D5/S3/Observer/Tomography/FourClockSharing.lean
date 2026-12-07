/- GID: D5/S3/Observer/Tomography/FourClockSharing
   generality: G
   mirror-B: D5/B/S3/Observer/Tomography/FourClockSharing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three calibrated colours identify a four-slot sharing mixture exactly up to the uniform-colour obstruction. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Observer.Tomography.FourClockSharing

/-- The fifteen equivalence relations on four ordered slots, named by their nonsingleton blocks. -/
inductive Sharing where
  | free
  | tie01 | tie02 | tie03 | tie12 | tie13 | tie23
  | pair01_23 | pair02_13 | pair03_12
  | three012 | three013 | three023 | three123
  | all

/-- Conditional weight of a word. In each block the first slot contributes its colour weight,
and the remaining slots must have the same colour. -/
def likelihood (p : Fin 3 → ℝ) (i j k l : Fin 3) : Sharing → ℝ
  | .free => p i * p j * p k * p l
  | .tie01 => if j = i then p i * p k * p l else 0
  | .tie02 => if k = i then p i * p j * p l else 0
  | .tie03 => if l = i then p i * p j * p k else 0
  | .tie12 => if k = j then p i * p j * p l else 0
  | .tie13 => if l = j then p i * p j * p k else 0
  | .tie23 => if l = k then p i * p j * p k else 0
  | .pair01_23 => if j = i ∧ l = k then p i * p k else 0
  | .pair02_13 => if k = i ∧ l = j then p i * p j else 0
  | .pair03_12 => if k = j ∧ l = i then p i * p j else 0
  | .three012 => if j = i ∧ k = i then p i * p l else 0
  | .three013 => if j = i ∧ l = i then p i * p k else 0
  | .three023 => if k = i ∧ l = i then p i * p j else 0
  | .three123 => if k = j ∧ l = j then p i * p j else 0
  | .all => if j = i ∧ k = i ∧ l = i then p i else 0

/-- The observable ordered-word weight after mixing the hidden sharing partitions. -/
def wordLaw (p : Fin 3 → ℝ) (m : Sharing → ℝ) (i j k l : Fin 3) : ℝ :=
  let weight := fun b => m b * likelihood p i j k l b
  weight .free + weight .tie01 + weight .tie02 + weight .tie03 +
  weight .tie12 + weight .tie13 + weight .tie23 + weight .pair01_23 +
  weight .pair02_13 + weight .pair03_12 + weight .three012 + weight .three013 +
  weight .three023 + weight .three123 + weight .all

/-- Subtract two words which interchange colour zero with a colour of different weight.
The paired contribution cancels and the four-independent-slots coefficient remains. -/
private theorem free_weight (p : Fin 3 → ℝ) (hp : ∀ i, p i ≠ 0) (hne : p 0 ≠ p 1 ∨ p 0 ≠ p 2)
    (m n : Sharing → ℝ) (h : wordLaw p m = wordLaw p n) : m .free = n .free := by
  rcases hne with hne | hne
  · have h₀ := congrFun (congrFun (congrFun (congrFun h 0) 0) 1) 2
    have h₁ := congrFun (congrFun (congrFun (congrFun h 1) 1) 0) 2
    norm_num [wordLaw, likelihood] at h₀ h₁
    have cancel : p 0 * p 1 * p 2 * (p 0 - p 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)) (sub_ne_zero.mpr hne)
    apply mul_left_cancel₀ cancel
    linear_combination h₀-h₁
  · have h₀ := congrFun (congrFun (congrFun (congrFun h 0) 0) 2) 1
    have h₁ := congrFun (congrFun (congrFun (congrFun h 2) 2) 0) 1
    norm_num [wordLaw, likelihood] at h₀ h₁
    have cancel : p 0 * p 1 * p 2 * (p 0 - p 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)) (sub_ne_zero.mpr hne)
    apply mul_left_cancel₀ cancel
    linear_combination h₀-h₁

/-- Select one word with a different colour for each block. Its diagonal coefficient is
nonzero, while every other surviving column strictly refines that block pattern. -/
private theorem recover (p : Fin 3 → ℝ) (hp : ∀ i, p i ≠ 0) (hne : p 0 ≠ p 1 ∨ p 0 ≠ p 2) :
    Function.Injective (wordLaw p) := by
  intro m n h
  have free := free_weight p hp hne m n h
  have words (i j k l : Fin 3) := congrFun (congrFun (congrFun (congrFun h i) j) k) l
  have tie01 : m .tie01 = n .tie01 := by
    have e := words 0 0 1 2
    simpa [wordLaw, likelihood, free, hp] using e
  have tie02 : m .tie02 = n .tie02 := by
    have e := words 0 1 0 2
    simpa [wordLaw, likelihood, free, hp] using e
  have tie03 : m .tie03 = n .tie03 := by
    have e := words 0 1 2 0
    simpa [wordLaw, likelihood, free, hp] using e
  have tie12 : m .tie12 = n .tie12 := by
    have e := words 0 1 1 2
    simpa [wordLaw, likelihood, free, hp] using e
  have tie13 : m .tie13 = n .tie13 := by
    have e := words 0 1 2 1
    simpa [wordLaw, likelihood, free, hp] using e
  have tie23 : m .tie23 = n .tie23 := by
    have e := words 0 1 2 2
    simpa [wordLaw, likelihood, free, hp] using e
  have pair01_23 : m .pair01_23 = n .pair01_23 := by
    have e := words 0 0 1 1
    simpa [wordLaw, likelihood, free, tie01, tie23, hp] using e
  have pair02_13 : m .pair02_13 = n .pair02_13 := by
    have e := words 0 1 0 1
    simpa [wordLaw, likelihood, free, tie02, tie13, hp] using e
  have pair03_12 : m .pair03_12 = n .pair03_12 := by
    have e := words 0 1 1 0
    simpa [wordLaw, likelihood, free, tie03, tie12, hp] using e
  have three012 : m .three012 = n .three012 := by
    have e := words 0 0 0 1
    simpa [wordLaw, likelihood, free, tie01, tie02, tie12, hp] using e
  have three013 : m .three013 = n .three013 := by
    have e := words 0 0 1 0
    simpa [wordLaw, likelihood, free, tie01, tie03, tie13, hp] using e
  have three023 : m .three023 = n .three023 := by
    have e := words 0 1 0 0
    simpa [wordLaw, likelihood, free, tie02, tie03, tie23, hp] using e
  have three123 : m .three123 = n .three123 := by
    have e := words 0 1 1 1
    simpa [wordLaw, likelihood, free, tie12, tie13, tie23, hp] using e
  have all : m .all = n .all := by
    have e := words 0 0 0 0
    simpa [wordLaw, likelihood, free, tie01, tie02, tie03, tie12, tie13, tie23, pair01_23, pair02_13, pair03_12, three012, three013, three023, three123, hp] using e
  funext b
  cases b <;> assumption

/-- Invisible signed perturbation for three equally likely colours. -/
def uniformKernel : Sharing → ℝ
  | .free => 81
  | .tie01 | .tie02 | .tie03 | .tie12 | .tie13 | .tie23 => -27
  | .pair01_23 | .pair02_13 | .pair03_12 => 9
  | .three012 | .three013 | .three023 | .three123 => 18
  | .all => -18

private theorem invisible : wordLaw (fun _ => 1/3) uniformKernel =
    wordLaw (fun _ => 1/3) (fun _ => 0) := by
  funext i j k l
  set_option maxRecDepth 4096 in
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [wordLaw, likelihood, uniformKernel]

theorem calibrated_sharing (p : Fin 3 → ℝ) (hp : ∀ i, p i ≠ 0) (hne : p 0 ≠ p 1 ∨ p 0 ≠ p 2) :
    Function.Injective (wordLaw p) ∧
    (uniformKernel ≠ (fun _ => 0) ∧
      wordLaw (fun _ => 1/3) uniformKernel = wordLaw (fun _ => 1/3) (fun _ => 0)) := by
  refine ⟨recover p hp hne, ?_, invisible⟩
  intro he
  have atFree := congrFun he Sharing.free
  norm_num [uniformKernel] at atFree

end D5.S3.Observer.Tomography.FourClockSharing
