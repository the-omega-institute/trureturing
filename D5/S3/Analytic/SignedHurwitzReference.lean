/- GID: D5/S3/Analytic/SignedHurwitzReference
   generality: G
   mirror-B: D5/B/S3/Analytic/SignedHurwitzReference
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: prove the sharp signed Hurwitz reference margin -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.SignedHurwitzReference

abbrev V := Fin 4 → ℝ

noncomputable def normSq (w : V) : ℝ := ∑ i, w i ^ 2

noncomputable def gramMap (w : V) : V :=
  ![w 0 + w 1, w 0 - w 1, w 2 + w 3, w 2 - w 3]

/-- Root readings on all signed coordinate pairs, with the common denominator cleared. -/
def HasMargin (w : V) (m : ℝ) : Prop := ∀ i j : Fin 4, i ≠ j →
  2*m ≤ |gramMap w i + gramMap w j| ∧ 2*m ≤ |gramMap w i - gramMap w j|

noncomputable def K (d : ℝ) := (1+d)/2

theorem antipodal_probability (d : ℝ) : K d - K (-d) = d := by unfold K; ring

theorem gram_scaling (w : V) : normSq (gramMap w) = 2*normSq w := by
  simp [normSq,gramMap,Fin.sum_univ_succ]
  ring

theorem chamber_bound (a b c d g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hab : a+g ≤ b) (hbc : b+g ≤ c) (hcd : c+g ≤ d) :
    14*g^2 ≤ a^2+b^2+c^2+d^2 := by
  have h₁ : g ≤ b := by linarith
  have h₂ : 2*g ≤ c := by linarith
  have h₃ : 3*g ≤ d := by linarith
  nlinarith [sq_nonneg a, sq_le_sq' (by linarith : -b ≤ g) h₁,
    sq_le_sq' (by linarith : -c ≤ 2*g) h₂, sq_le_sq' (by linarith : -d ≤ 3*g) h₃]

private theorem ordered_gap (a b g : ℝ) (h : |a| ≤ |b|)
    (hp : g ≤ |b+a|) (hn : g ≤ |b-a|) : |a|+g ≤ |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb] at h ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ b-a)] at hn
    linarith
  · rw [abs_of_nonneg ha,abs_of_nonpos hb] at h ⊢
    rw [abs_of_nonpos (by linarith : b+a ≤ 0)] at hp
    linarith
  · rw [abs_of_nonpos ha,abs_of_nonneg hb] at h ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ b+a)] at hp
    linarith
  · rw [abs_of_nonpos ha,abs_of_nonpos hb] at h ⊢
    rw [abs_of_nonpos (by linarith : b-a ≤ 0)] at hn
    linarith

theorem signed_bound (w : V) (m : ℝ) (hm : 0 ≤ m) (hw : HasMargin w m) :
    28*m^2 ≤ normSq w := by
  let f : Fin 4 → ℝ := fun i => |gramMap w i|
  let σ := Tuple.sort f
  have sorted : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have gap {i j : Fin 4} (hij : i < j) : f (σ i)+2*m ≤ f (σ j) := by
    have hi := hw (σ j) (σ i) (fun e => hij.ne (σ.injective e.symm))
    exact ordered_gap _ _ _ (sorted hij.le) hi.1 hi.2
  have h := chamber_bound (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) (2*m)
    (abs_nonneg _) (by linarith) (gap (by decide)) (gap (by decide)) (gap (by decide))
  have perm : (∑ i, f (σ i)^2) = normSq (gramMap w) := by
    calc
      _ = ∑ i, f i^2 := Equiv.sum_comp σ (fun i => f i ^ 2)
      _ = _ := by simp [f,normSq]
  simp [Fin.sum_univ_succ] at perm
  nlinarith [gram_scaling w]

noncomputable def reference (s : ℝ) : V := ![5*s,s,s,s]

theorem reference_norm (s : ℝ) : normSq (reference s) = 28*s^2 := by
  simp [normSq,reference,Fin.sum_univ_succ]
  ring

private theorem root_coeff (i j : Fin 4) (h : i ≠ j) :
    2 ≤ |gramMap (reference 1) i + gramMap (reference 1) j| ∧
    2 ≤ |gramMap (reference 1) i - gramMap (reference 1) j| := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [gramMap,reference,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

theorem reference_margin (s : ℝ) (hs : 0 ≤ s) : HasMargin (reference s) s := by
  have scale (i : Fin 4) : gramMap (reference s) i = gramMap (reference 1) i * s := by
    fin_cases i <;> simp [gramMap,reference,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail] <;> ring
  intro i j hij
  rw [scale i,scale j,← add_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hs]
  exact ⟨mul_le_mul_of_nonneg_right (root_coeff i j hij).1 hs,
    mul_le_mul_of_nonneg_right (root_coeff i j hij).2 hs⟩

theorem optimal_reference : normSq (reference (1/Real.sqrt 28)) = 1 ∧
    HasMargin (reference (1/Real.sqrt 28)) (1/Real.sqrt 28) := by
  constructor
  · rw [reference_norm,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  · exact reference_margin _ (by positivity)

theorem unit_margin_le (w : V) (m : ℝ) (hm : 0 ≤ m) (hw : HasMargin w m)
    (hn : normSq w = 1) : m ≤ 1/Real.sqrt 28 := by
  have h := signed_bound w m hm hw
  have h₀ := (optimal_reference).1
  rw [reference_norm] at h₀
  rw [hn] at h
  have ht : 0 ≤ 1 / Real.sqrt 28 := by positivity
  nlinarith [sq_nonneg (m - 1 / Real.sqrt 28)]

theorem chamber_equality (a b c d g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hab : a+g ≤ b) (hbc : b+g ≤ c) (hcd : c+g ≤ d)
    (he : a^2+b^2+c^2+d^2 = 14*g^2) :
    a = 0 ∧ b = g ∧ c = 2*g ∧ d = 3*g := by
  have hb : g ≤ b := by linarith
  have hc : 2*g ≤ c := by linarith
  have hd : 3*g ≤ d := by linarith
  have sb := sq_le_sq' (by linarith : -b ≤ g) hb
  have sc := sq_le_sq' (by linarith : -c ≤ 2*g) hc
  have sd := sq_le_sq' (by linarith : -d ≤ 3*g) hd
  have sa := sq_nonneg a
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (b-g)]
  · nlinarith [sq_nonneg (c-2*g)]
  · nlinarith [sq_nonneg (d-3*g)]

end D5.S3.Analytic.SignedHurwitzReference
