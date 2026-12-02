/- GID: D5/S3/Quantum/Measurement/UniformCertification/Sampling
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/Sampling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simultaneous concentration of empirical event probabilities from finitely many independent copies. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open BigOperators
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]

/-- Product probability of independent labelled outcomes, with setting-dependent laws. -/
def sampleWeight (p : I → A → ℝ) (m : ℕ) (x : I × Fin m → A) : ℝ :=
  ∏ j, p j.1 (x j)

/-- Empirical frequency of the event belonging to coordinate i. -/
def frequency (E : I → A → Bool) (m : ℕ) (x : I × Fin m → A) (i : I) : ℝ :=
  (∑ j : Fin m, if E i (x (i,j)) then (1 : ℝ) else 0) / m

/-- Exact event probabilities. -/
def eventMean (p : I → A → ℝ) (E : I → A → Bool) (i : I) : ℝ :=
  ∑ a, p i a * (if E i a then 1 else 0)

lemma weight_sum (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1) (m : ℕ) :
    ∑ x, sampleWeight p m x = 1 := by
  unfold sampleWeight
  rw [← Fintype.prod_sum (κ := fun _ : I × Fin m => A)]
  simp [hp]

private lemma weighted_product (p : I → A → ℝ) (m : ℕ) (g : I × Fin m → A → ℝ) :
    ∑ x : I × Fin m → A, sampleWeight p m x * (∏ j, g j (x j)) =
      ∏ j, ∑ a, p j.1 a * g j a := by
  simp only [sampleWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : I × Fin m => A) (fun j a => p j.1 a * g j a)).symm

omit [Fintype I] [DecidableEq I] in
private lemma centered_mean (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (E : I → A → Bool) (i : I) :
    ∑ a, p i a * ((if E i a then 1 else 0) - eventMean p E i) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, eventMean, sub_self]

omit [Fintype I] [DecidableEq I] in
private lemma centered_sq_le (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hn : ∀ i a, 0 ≤ p i a) (E : I → A → Bool) (i : I) :
    ∑ a, p i a * ((if E i a then 1 else 0) - eventMean p E i)^2 ≤ 1 := by
  have h0 : 0 ≤ eventMean p E i := Finset.sum_nonneg fun a _ => by split <;> simp [hn]
  have h1 : eventMean p E i ≤ 1 := by
    rw [← hp i]
    apply Finset.sum_le_sum
    intro a _
    split <;> simp [hn]
  calc
    _ ≤ ∑ a, p i a := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_of_le_one_right (hn i a)
      split <;> nlinarith
    _ = 1 := hp i

private lemma cross_term (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (E : I → A → Bool) (m : ℕ) (i : I) (j k : Fin m) (h : j ≠ k) :
    ∑ x : I × Fin m → A, sampleWeight p m x *
      (((if E i (x (i,j)) then 1 else 0) - eventMean p E i) *
       ((if E i (x (i,k)) then 1 else 0) - eventMean p E i)) = 0 := by
  let f (a : A) := (if E i a then (1 : ℝ) else 0) - eventMean p E i
  let g (l : I × Fin m) (a : A) := if l = (i,j) ∨ l = (i,k) then f a else 1
  have he (x : I × Fin m → A) : ∏ l, g l (x l) = f (x (i,j)) * f (x (i,k)) := by
    have hne : (i,j) ≠ (i,k) := by simpa
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i,j))]
    have hmem : (i,k) ∈ (Finset.univ : Finset (I × Fin m)).erase (i,j) :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hh : ∏ l ∈ ((Finset.univ : Finset (I × Fin m)).erase (i,j)).erase (i,k),
        g l (x l) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      simp [g, (Finset.mem_erase.mp hl).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
    simp [g, hh, hne]
  change (∑ x, sampleWeight p m x * (f (x (i,j)) * f (x (i,k)))) = 0
  simp_rw [← he]
  rw [weighted_product]
  apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
  simpa [g, f] using centered_mean p hp E i

private lemma square_term (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hn : ∀ i a, 0 ≤ p i a) (E : I → A → Bool) (m : ℕ) (i : I) (j : Fin m) :
    ∑ x : I × Fin m → A, sampleWeight p m x *
      ((if E i (x (i,j)) then 1 else 0) - eventMean p E i)^2 ≤ 1 := by
  let f (a : A) := ((if E i a then (1 : ℝ) else 0) - eventMean p E i)^2
  let g (l : I × Fin m) (a : A) := if l = (i,j) then f a else 1
  have he (x : I × Fin m → A) : ∏ l, g l (x l) = f (x (i,j)) := by
    rw [Finset.prod_eq_single (i,j)]
    · simp [g]
    · intro b _ h
      simp [g, h]
    · simp
  change (∑ x, sampleWeight p m x * f (x (i,j))) ≤ 1
  simp_rw [← he]
  rw [weighted_product, Finset.prod_eq_single (i,j)]
  · simpa [g, f] using centered_sq_le p hp hn E i
  · intro b _ h
    simp [g, h, hp]
  · simp

private lemma variance_bound (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hn : ∀ i a, 0 ≤ p i a) (E : I → A → Bool) (m : ℕ) (hm : 0 < m) (i : I) :
    ∑ x, sampleWeight p m x * (frequency E m x i - eventMean p E i)^2 ≤ 1 / m := by
  let f (x : I × Fin m → A) (j : Fin m) :=
    (if E i (x (i,j)) then (1 : ℝ) else 0) - eventMean p E i
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he (x : I × Fin m → A) :
      frequency E m x i - eventMean p E i = (∑ j, f x j) / m := by
    simp [frequency, f, Finset.sum_sub_distrib]
    field_simp
  have h : ∑ x, sampleWeight p m x * (∑ j, f x j)^2 ≤ m := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (g := fun _ : Fin m => (1 : ℝ)) ?_).trans
    · simp
    · intro j _
      rw [Finset.sum_comm]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have hz : ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j,
          ∑ x, sampleWeight p m x * (f x k * f x j) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact cross_term p hp E m i k j (Finset.mem_erase.mp hk).1
      rw [hz, zero_add]
      simpa [f, pow_two] using square_term p hp hn E m i j
  simp_rw [he, div_pow, ← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul]
  change _ ≤ _
  rw [← div_eq_mul_inv]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (m : ℝ)^2)).trans
  field_simp
  rfl

/-- The total mass of histories with at least one inaccurate empirical coordinate. -/
theorem concentration (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hn : ∀ i a, 0 ≤ p i a) (E : I → A → Bool) (m : ℕ) (hm : 0 < m)
    (e : ℝ) (he : 0 < e) :
    ∑ x ∈ Finset.univ.filter (fun x : I × Fin m → A =>
      ∃ i, e ≤ |frequency E m x i - eventMean p E i|), sampleWeight p m x ≤
        (Fintype.card I : ℝ) / (m * e^2) := by
  classical
  let bad (x : I × Fin m → A) (i : I) := e ≤ |frequency E m x i - eventMean p E i|
  have h (i : I) :
      (∑ x ∈ Finset.univ.filter (fun x => bad x i), sampleWeight p m x) ≤ 1 / (m * e^2) := by
    have hn' (x : I × Fin m → A) : 0 ≤ sampleWeight p m x :=
      Finset.prod_nonneg fun j _ => hn j.1 _
    have hsq : e^2 * ∑ x ∈ Finset.univ.filter (fun x => bad x i), sampleWeight p m x ≤
        ∑ x, sampleWeight p m x * (frequency E m x i - eventMean p E i)^2 := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x => bad x i),
            sampleWeight p m x * (frequency E m x i - eventMean p E i)^2 := by
          apply Finset.sum_le_sum
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          have hh : e^2 ≤ (frequency E m x i - eventMean p E i)^2 := by
            exact (pow_le_pow_left₀ he.le hx' 2).trans_eq (sq_abs _)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hh (hn' x)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => mul_nonneg (hn' x) (sq_nonneg _))
    have hh := hsq.trans (variance_bound p hp hn E m hm i)
    apply (le_div_iff₀ (by positivity : 0 < (m : ℝ) * e^2)).2
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hhh := (le_div_iff₀ hm').mp hh
    nlinarith
  calc
    _ ≤ ∑ i, ∑ x ∈ Finset.univ.filter (fun x => bad x i), sampleWeight p m x := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      have hx : 0 ≤ sampleWeight p m x := Finset.prod_nonneg fun j _ => hn j.1 _
      split
      · rename_i hb
        obtain ⟨i, hi⟩ := hb
        have hh := Finset.single_le_sum
          (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
            show 0 ≤ (if bad x j then sampleWeight p m x else 0) from by split <;> simp [hx])
          (Finset.mem_univ i)
        simpa [bad, hi] using hh
      · exact Finset.sum_nonneg fun j _ => by split <;> simp [hx]
    _ ≤ ∑ _i : I, 1 / (m * e^2) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp; ring

end
end D5.S3.Quantum.Measurement.UniformCertification
