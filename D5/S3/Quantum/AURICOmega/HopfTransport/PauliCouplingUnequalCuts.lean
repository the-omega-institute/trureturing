/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Three sharp cuts characterize XOR laws with unequal Pauli marginals. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
import Mathlib.Tactic

set_option autoImplicit false

/-!
The three cuts characterize the possible XOR law of a joint Pauli label table.
This is the three-leaf case of Mauhar, Rusinko and Vernon's Kimura-3
polytope theorem. The proof below checks a finite elimination certificate.
-/

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts

open Finset PauliCouplingUnequal

private theorem real_interval_choice {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hzero : ∀ i, a i = 0 → 0 ≤ b i)
    (hpair : ∀ i j, 0 < a i → a j < 0 → 0 ≤ a i * b j - a j * b i) :
    ∃ x : ℝ, ∀ i, 0 ≤ a i * x + b i := by
  classical
  let lp := univ.filter fun i => 0 < a i
  let up := univ.filter fun i => a i < 0
  let e : ι → ℝ := fun i => -b i / a i
  have hle (i j : ι) (hi : i ∈ lp) (hj : j ∈ up) : e i ≤ e j := by
    have hip : 0 < a i := (mem_filter.mp hi).2
    have hjn : a j < 0 := (mem_filter.mp hj).2
    dsimp [e]
    rw [le_div_iff_of_neg hjn, div_mul_eq_mul_div, le_div_iff₀ hip]
    linarith [hpair i j hip hjn]
  have hpos (x : ℝ) (i : ι) (hi : 0 < a i) (hx : e i ≤ x) :
      0 ≤ a i * x + b i := by
    dsimp [e] at hx
    rw [div_le_iff₀ hi] at hx
    linarith
  have hneg (x : ℝ) (i : ι) (hi : a i < 0) (hx : x ≤ e i) :
      0 ≤ a i * x + b i := by
    dsimp [e] at hx
    rw [le_div_iff_of_neg hi] at hx
    linarith
  by_cases hp : lp.Nonempty
  · let x := lp.sup' hp e
    refine ⟨x, fun i => ?_⟩
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · apply hneg x i hi
      change lp.sup' hp e ≤ e i
      rw [Finset.sup'_le_iff]
      intro j hj
      exact hle j i hj (mem_filter.mpr ⟨mem_univ i, hi⟩)
    · simpa [hi] using hzero i hi
    · exact hpos x i hi (le_sup' e (mem_filter.mpr ⟨mem_univ i, hi⟩))
  · by_cases hn : up.Nonempty
    · let x := up.inf' hn e
      refine ⟨x, fun i => ?_⟩
      rcases lt_trichotomy (a i) 0 with hi | hi | hi
      · exact hneg x i hi (inf'_le e (mem_filter.mpr ⟨mem_univ i, hi⟩))
      · simpa [hi] using hzero i hi
      · exact (hp ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩).elim
    · refine ⟨0, fun i => ?_⟩
      have hi : a i = 0 := by
        rcases lt_trichotomy (a i) 0 with hlt | heq | hgt
        · exact (hn ⟨i, mem_filter.mpr ⟨mem_univ i, hlt⟩⟩).elim
        · exact heq
        · exact (hp ⟨i, mem_filter.mpr ⟨mem_univ i, hgt⟩⟩).elim
      simpa [hi] using hzero i hi


private abbrev Coefficients (n : ℕ) := Fin n → ℤ

private def evaluate {n : ℕ} (row : Coefficients n) (v : Fin n → ℝ) : ℝ :=
  ∑ k, (row k : ℝ) * v k

private structure ProofWeights (m : ℕ) where
  factor : ℕ
  first : Fin m
  firstWeight : ℕ
  second : Fin m
  secondWeight : ℕ
  third : Fin m
  thirdWeight : ℕ

private def Matches {n m : ℕ} (c : ProofWeights m) (target : Coefficients n)
    (rows : Fin m → Coefficients n) : Prop :=
  0 < c.factor ∧ ∀ j, (c.factor : ℤ) * target j =
    (c.firstWeight : ℤ) * rows c.first j +
    (c.secondWeight : ℤ) * rows c.second j +
    (c.thirdWeight : ℤ) * rows c.third j

private instance {n m : ℕ} (c : ProofWeights m) (target : Coefficients n)
    (rows : Fin m → Coefficients n) : Decidable (Matches c target rows) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem certified_nonneg {n m : ℕ} (rows : Fin m → Coefficients n)
    (v : Fin n → ℝ) (h : ∀ i, 0 ≤ evaluate (rows i) v)
    (target : Coefficients n) (c : ProofWeights m) (hc : Matches c target rows) :
    0 ≤ evaluate target v := by
  have hpos : 0 < (c.factor : ℝ) := by exact_mod_cast hc.1
  have hcast (j : Fin n) : (c.factor : ℝ) * (target j : ℝ) =
      (c.firstWeight : ℝ) * (rows c.first j : ℝ) +
      (c.secondWeight : ℝ) * (rows c.second j : ℝ) +
      (c.thirdWeight : ℝ) * (rows c.third j : ℝ) := by
    exact_mod_cast hc.2 j
  have heq : (c.factor : ℝ) * evaluate target v =
      (c.firstWeight : ℝ) * evaluate (rows c.first) v +
      (c.secondWeight : ℝ) * evaluate (rows c.second) v +
      (c.thirdWeight : ℝ) * evaluate (rows c.third) v := by
    simp only [evaluate, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, hcast]
  exact nonneg_of_mul_nonneg_right (heq.symm ▸
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h _))
      (mul_nonneg (Nat.cast_nonneg _) (h _))) (mul_nonneg (Nat.cast_nonneg _) (h _))) hpos

private def combinationRow {n : ℕ} (k : Fin n) (i j : Coefficients n) :
    Coefficients n :=
  fun u => i k * j u - j k * i u

private theorem project_one_step {n m l : ℕ} (k : Fin n)
    (rows : Fin m → Coefficients n) (reduced : Fin l → Coefficients n)
    (v : Fin n → ℝ) (hval : v k = 0) (h : ∀ j, 0 ≤ evaluate (reduced j) v)
    (zeroCert : Fin m → ProofWeights l)
    (crossCert : Fin m → Fin m → ProofWeights l)
    (hzero : ∀ i, rows i k = 0 → Matches (zeroCert i) (rows i) reduced)
    (hcross : ∀ i j, 0 < rows i k → rows j k < 0 →
      Matches (crossCert i j) (combinationRow k (rows i) (rows j)) reduced) :
    ∃ x : ℝ, ∀ i, 0 ≤ evaluate (rows i) (Function.update v k x) := by
  let a : Fin m → ℝ := fun i => rows i k
  let b : Fin m → ℝ := fun i => evaluate (rows i) v
  obtain ⟨x, hx⟩ := real_interval_choice a b
    (fun i hi => certified_nonneg reduced v h _ _ (hzero i (by dsimp [a] at hi; exact_mod_cast hi)))
    (fun i j hi hj => by
      have hc := certified_nonneg reduced v h _ _
        (hcross i j (by dsimp [a] at hi; exact_mod_cast hi) (by dsimp [a] at hj; exact_mod_cast hj))
      simpa [a, b, combinationRow, evaluate, Int.cast_sub, Int.cast_mul,
        sub_mul, sum_sub_distrib, mul_sum, mul_assoc] using hc)
  refine ⟨x, fun i => ?_⟩
  have he : evaluate (rows i) (Function.update v k x) = a i * x + b i := by
    have hs := sum_erase_add univ
      (fun j => (rows i j : ℝ) * Function.update v k x j) (mem_univ k)
    have ht := sum_erase_add univ (fun j => (rows i j : ℝ) * v j) (mem_univ k)
    have hh : ∑ j ∈ univ.erase k, (rows i j : ℝ) * Function.update v k x j =
        ∑ j ∈ univ.erase k, (rows i j : ℝ) * v j := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [hh, Function.update_self] at hs
    rw [hval, mul_zero, add_zero] at ht
    simp only [evaluate, a, b] at *
    linarith
  exact he.symm ▸ hx i

-- The first six coordinates are free cell entries. The last ten hold the total
-- mass and the three nonidentity weights of each law. Successive arrays describe
-- projections eliminating one free entry at a time. Zero and cross certificates
-- express each required bound as a nonnegative combination in the next array.
private def facet0 : Fin 16 → Coefficients 16 := ![
  ![-2, 0, 0, -2, 0, -2, 0, 1, 0, 1, 1, 0, 1, -1, 0, -1],
  ![-2, 2, -2, 0, -2, -2, 0, 1, 0, 1, -1, 0, 1, 1, 0, -1],
  ![-2, 2, 0, -2, -2, -2, 0, 0, -1, 1, 0, 1, 1, 0, 1, -1],
  ![-1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, -2, 0, 0, 2, 2, 0, 0, 1, -1, 0, -1, -1, 0, 1, 1],
  ![0, 0, -2, 0, -2, -2, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1],
  ![0, 0, 0, -1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, 1, 1, 1, 2, 0, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, -2, 0, 0, 0, 2, 0, -1, 0, -1, 1, 0, -1, 1, 0, 1],
  ![2, 0, 2, 2, 2, 2, 2, -1, -1, -2, -1, -1, -2, -1, -1, 0]
  ]

private def facet1 : Fin 19 → Coefficients 16 := ![
  ![-2, 0, -2, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0],
  ![-2, 0, 0, -2, 0, -2, 0, 1, 0, 1, 1, 0, 1, -1, 0, -1],
  ![-1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![-1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, -2, 0, -2, -2, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1],
  ![0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, -2, -2, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 2, 0, 0, 1, -1, 0, -1, -1, 0, 1, 1],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 2, 0, 2, 0, 1, 0, -1, -1, 0, -1, 1, 0, 1],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 0, 2, 0, 0, -1, -1, 0, 1, -1, 0, 1, 1],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 1, 1, 1, 2, 0, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  ![2, 0, 0, 0, 0, 2, 0, -1, 0, -1, 1, 0, -1, 1, 0, 1],
  ![2, 0, 2, 2, 2, 2, 2, -1, -1, -2, -1, -1, -2, -1, -1, 0]
  ]

private def facet2 : Fin 23 → Coefficients 16 := ![
  ![0, 0, -2, 0, -2, -2, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1],
  ![0, 0, -2, 0, 0, 0, 0, -1, 0, -1, 1, 0, 1, 1, 0, 1],
  ![0, 0, -2, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0],
  ![0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, -2, -2, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -2, 0, -2, 0, 1, 0, 1, 1, 0, 1, -1, 0, -1],
  ![0, 0, 0, -1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 2, 0, 0, 1, -1, 0, -1, -1, 0, 1, 1],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, 0],
  ![0, 0, 0, 2, 0, 2, 0, 1, 0, -1, -1, 0, -1, 1, 0, 1],
  ![0, 0, 0, 2, 2, 0, 2, -1, -1, -2, -1, -1, 0, -1, -1, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 0, 2, 0, 0, -1, -1, 0, 1, -1, 0, 1, 1],
  ![0, 0, 2, 0, 2, 0, 2, 0, -1, -1, 0, -1, -1, -2, -1, -1],
  ![0, 0, 2, 0, 2, 2, 0, 1, 0, -1, 1, 0, -1, -1, 0, 1],
  ![0, 0, 2, 0, 2, 2, 2, -1, -1, -2, -1, -1, -2, -1, 1, 0]
  ]

private def facet3 : Fin 24 → Coefficients 16 := ![
  ![0, 0, 0, -2, -2, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, -2, 0, -2, 0, 1, 0, 1, 1, 0, 1, -1, 0, -1],
  ![0, 0, 0, -1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -2, -2, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1],
  ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, 2, -1, 0, -1, -1, 0, -1, -1, 0, -1],
  ![0, 0, 0, 0, 0, 0, 2, 0, -1, -1, 0, -1, -1, 0, -1, -1],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 2, 0, 0, 1, -1, 0, -1, -1, 0, 1, 1],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, 0],
  ![0, 0, 0, 2, 0, 2, 0, 1, 0, -1, -1, 0, -1, 1, 0, 1],
  ![0, 0, 0, 2, 2, 0, 2, -1, -1, -2, -1, -1, 0, -1, -1, 0]
  ]

private def facet4 : Fin 37 → Coefficients 16 := ![
  ![0, 0, 0, 0, -2, -2, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1],
  ![0, 0, 0, 0, -2, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, 0, -2, 0, 0, 1, 0, 1, -1, 0, -1, 1, 0, 1],
  ![0, 0, 0, 0, -2, 2, 0, 0, -1, -1, 0, 1, -1, 2, 1, 1],
  ![0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -2, 0, 1, 0, 1, 1, 0, 1, -1, 0, -1],
  ![0, 0, 0, 0, 0, -2, 2, -1, -1, 0, -1, -1, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, -1, 0, -1, -1, 0, -1, -1, 0, -1],
  ![0, 0, 0, 0, 0, 0, 2, 0, -1, -1, 0, -1, -1, 0, -1, -1],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 0, -1, -1, -2, 1, 1, 0, 1, 1, 2],
  ![0, 0, 0, 0, 0, 2, 0, 1, 0, -1, -1, 0, -1, 1, 2, 1],
  ![0, 0, 0, 0, 0, 2, 0, 1, 0, -1, 1, 0, -1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 2, 2, -1, -1, -2, -1, -1, -2, 1, 1, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, 0, 1, 0],
  ![0, 0, 0, 0, 2, -2, 2, 0, -1, -1, 0, -1, 1, -2, -1, -1],
  ![0, 0, 0, 0, 2, 0, 0, 1, 0, -1, 1, 0, 1, -1, 0, 1],
  ![0, 0, 0, 0, 2, 0, 2, -1, -1, -2, -1, -1, 0, -1, 1, 0],
  ![0, 0, 0, 0, 2, 0, 2, -1, -1, -2, 1, -1, 0, -1, -1, 0],
  ![0, 0, 0, 0, 2, 0, 2, 1, 0, -1, -1, -2, -1, -1, 0, -1],
  ![0, 0, 0, 0, 2, 2, 0, 0, 1, -1, 0, -1, -1, 0, 1, 1]
  ]

private def facet5 : Fin 35 → Coefficients 16 := ![
  ![0, 0, 0, 0, 0, -2, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1],
  ![0, 0, 0, 0, 0, -2, 0, 1, 0, 1, 1, 0, 1, -1, 0, -1],
  ![0, 0, 0, 0, 0, -2, 2, -1, -1, 0, -1, -1, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, -1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, -1, 0, -1, -1, 0, -1, -1, 0, -1],
  ![0, 0, 0, 0, 0, 0, 2, 0, -1, -1, 0, -1, -1, 0, -1, -1],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 0, -1, -1, -2, 1, 1, 0, 1, 1, 2],
  ![0, 0, 0, 0, 0, 2, 0, -1, 0, -1, 1, 0, -1, 1, 2, 1],
  ![0, 0, 0, 0, 0, 2, 0, 0, -1, -1, 0, 1, -1, 2, 1, 1],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, -1, 1, 1, 1],
  ![0, 0, 0, 0, 0, 2, 0, 0, 1, -1, 0, -1, -1, 2, 1, 1],
  ![0, 0, 0, 0, 0, 2, 0, 0, 1, -1, 0, 1, -1, 0, 1, 1],
  ![0, 0, 0, 0, 0, 2, 0, 1, 0, -1, -1, 0, -1, 1, 2, 1],
  ![0, 0, 0, 0, 0, 2, 0, 1, 0, -1, 1, 0, -1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 2, 0, 1, 1, 0, -1, -1, -2, 1, 1, 2],
  ![0, 0, 0, 0, 0, 2, 2, -1, -1, -2, -1, -1, -2, 1, 1, 0]
  ]

private def facet6 : Fin 24 → Coefficients 16 := ![
  ![0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, -1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, -1, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 2, -1, -1, 0, -1, -1, 0, -1, -1, 0],
  ![0, 0, 0, 0, 0, 0, 2, -1, 0, -1, -1, 0, -1, -1, 0, -1],
  ![0, 0, 0, 0, 0, 0, 2, 0, -1, -1, 0, -1, -1, 0, -1, -1]
  ]

private def zero0 (i : Fin 16) : ProofWeights 19 := match i.val with
  | 0 => ⟨1, 1, 1, 0, 0, 0, 0⟩
  | 3 => ⟨1, 2, 1, 0, 0, 0, 0⟩
  | 5 => ⟨1, 4, 1, 0, 0, 0, 0⟩
  | 6 => ⟨1, 7, 1, 0, 0, 0, 0⟩
  | 7 => ⟨1, 8, 1, 0, 0, 0, 0⟩
  | 8 => ⟨1, 9, 1, 0, 0, 0, 0⟩
  | 9 => ⟨1, 11, 1, 0, 0, 0, 0⟩
  | 10 => ⟨1, 13, 1, 0, 0, 0, 0⟩
  | 13 => ⟨1, 15, 1, 0, 0, 0, 0⟩
  | 15 => ⟨1, 18, 1, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def cross0 (i j : Fin 16) : ProofWeights 19 := match i.val, j.val with
  | 1, 4 => ⟨1, 0, 2, 0, 0, 0, 0⟩
  | 1, 12 => ⟨1, 12, 1, 0, 0, 0, 0⟩
  | 1, 14 => ⟨1, 5, 4, 0, 0, 0, 0⟩
  | 2, 4 => ⟨1, 3, 4, 0, 0, 0, 0⟩
  | 2, 12 => ⟨1, 14, 1, 0, 0, 0, 0⟩
  | 2, 14 => ⟨1, 6, 2, 0, 0, 0, 0⟩
  | 11, 4 => ⟨1, 10, 1, 0, 0, 0, 0⟩
  | 11, 12 => ⟨1, 16, 1, 0, 0, 0, 0⟩
  | 11, 14 => ⟨1, 17, 1, 0, 0, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1200000 in
private theorem restore0 (v : Fin 16 → ℝ) (hv : v 1 = 0)
    (h : ∀ i, 0 ≤ evaluate (facet1 i) v) :
    ∃ x : ℝ, ∀ i, 0 ≤ evaluate (facet0 i) (Function.update v 1 x) :=
  project_one_step 1 facet0 facet1 v hv h zero0 cross0
    (by decide) (by decide)

private def zero1 (i : Fin 19) : ProofWeights 23 := match i.val with
  | 4 => ⟨1, 0, 1, 0, 0, 0, 0⟩
  | 5 => ⟨1, 3, 1, 0, 0, 0, 0⟩
  | 6 => ⟨1, 5, 1, 0, 0, 0, 0⟩
  | 7 => ⟨1, 7, 1, 0, 0, 0, 0⟩
  | 8 => ⟨1, 10, 1, 0, 0, 0, 0⟩
  | 9 => ⟨1, 11, 1, 0, 0, 0, 0⟩
  | 10 => ⟨1, 12, 1, 0, 0, 0, 0⟩
  | 11 => ⟨1, 13, 1, 0, 0, 0, 0⟩
  | 12 => ⟨1, 16, 1, 0, 0, 0, 0⟩
  | 13 => ⟨1, 18, 1, 0, 0, 0, 0⟩
  | 14 => ⟨1, 19, 1, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def cross1 (i j : Fin 19) : ProofWeights 23 := match i.val, j.val with
  | 15, 0 => ⟨1, 2, 1, 0, 0, 0, 0⟩
  | 15, 1 => ⟨1, 6, 1, 0, 0, 0, 0⟩
  | 15, 2 => ⟨1, 4, 1, 0, 0, 0, 0⟩
  | 15, 3 => ⟨1, 8, 1, 0, 0, 0, 0⟩
  | 16, 0 => ⟨1, 16, 1, 12, 1, 0, 0⟩
  | 16, 1 => ⟨1, 21, 1, 0, 0, 0, 0⟩
  | 16, 2 => ⟨1, 14, 1, 0, 0, 0, 0⟩
  | 16, 3 => ⟨2, 19, 1, 12, 1, 0, 0⟩
  | 17, 0 => ⟨1, 12, 2, 3, 4, 0, 0⟩
  | 17, 1 => ⟨1, 9, 4, 0, 0, 0, 0⟩
  | 17, 2 => ⟨1, 1, 1, 0, 0, 0, 0⟩
  | 17, 3 => ⟨1, 12, 1, 5, 1, 0, 0⟩
  | 18, 0 => ⟨1, 15, 4, 0, 0, 0, 0⟩
  | 18, 1 => ⟨1, 20, 2, 0, 0, 0, 0⟩
  | 18, 2 => ⟨1, 17, 1, 0, 0, 0, 0⟩
  | 18, 3 => ⟨1, 22, 1, 0, 0, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1200000 in
private theorem restore1 (v : Fin 16 → ℝ) (hv : v 0 = 0)
    (h : ∀ i, 0 ≤ evaluate (facet2 i) v) :
    ∃ x : ℝ, ∀ i, 0 ≤ evaluate (facet1 i) (Function.update v 0 x) :=
  project_one_step 0 facet1 facet2 v hv h zero1 cross1
    (by decide) (by decide)

private def zero2 (i : Fin 23) : ProofWeights 24 := match i.val with
  | 5 => ⟨1, 0, 1, 0, 0, 0, 0⟩
  | 6 => ⟨1, 1, 1, 0, 0, 0, 0⟩
  | 7 => ⟨1, 2, 1, 0, 0, 0, 0⟩
  | 8 => ⟨1, 3, 1, 0, 0, 0, 0⟩
  | 9 => ⟨1, 4, 1, 0, 0, 0, 0⟩
  | 10 => ⟨1, 16, 1, 0, 0, 0, 0⟩
  | 11 => ⟨1, 17, 1, 0, 0, 0, 0⟩
  | 12 => ⟨1, 18, 1, 0, 0, 0, 0⟩
  | 13 => ⟨1, 19, 1, 0, 0, 0, 0⟩
  | 14 => ⟨1, 20, 1, 0, 0, 0, 0⟩
  | 15 => ⟨1, 21, 1, 0, 0, 0, 0⟩
  | 16 => ⟨1, 22, 1, 0, 0, 0, 0⟩
  | 17 => ⟨1, 23, 1, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def cross2 (i j : Fin 23) : ProofWeights 24 := match i.val, j.val with
  | 18, 0 => ⟨1, 5, 1, 0, 0, 0, 0⟩
  | 18, 1 => ⟨1, 10, 1, 0, 0, 0, 0⟩
  | 18, 2 => ⟨1, 12, 1, 0, 0, 0, 0⟩
  | 18, 3 => ⟨1, 6, 1, 0, 0, 0, 0⟩
  | 18, 4 => ⟨1, 8, 1, 0, 0, 0, 0⟩
  | 19, 0 => ⟨1, 7, 4, 0, 0, 0, 0⟩
  | 19, 1 => ⟨1, 20, 4, 0, 2, 0, 0⟩
  | 19, 2 => ⟨1, 3, 4, 22, 2, 0, 0⟩
  | 19, 3 => ⟨1, 22, 1, 0, 1, 0, 0⟩
  | 19, 4 => ⟨1, 11, 1, 0, 0, 0, 0⟩
  | 20, 0 => ⟨1, 9, 4, 0, 0, 0, 0⟩
  | 20, 1 => ⟨1, 4, 4, 23, 2, 0, 0⟩
  | 20, 2 => ⟨1, 21, 4, 1, 2, 0, 0⟩
  | 20, 3 => ⟨1, 15, 1, 0, 0, 0, 0⟩
  | 20, 4 => ⟨1, 23, 1, 1, 1, 0, 0⟩
  | 21, 0 => ⟨1, 13, 2, 0, 0, 0, 0⟩
  | 21, 1 => ⟨1, 20, 4, 4, 4, 0, 0⟩
  | 21, 2 => ⟨1, 22, 2, 18, 2, 1, 2⟩
  | 21, 3 => ⟨1, 4, 2, 22, 1, 0, 0⟩
  | 21, 4 => ⟨1, 20, 2, 1, 1, 0, 0⟩
  | 22, 0 => ⟨1, 14, 2, 0, 0, 0, 0⟩
  | 22, 1 => ⟨1, 23, 2, 18, 2, 0, 2⟩
  | 22, 2 => ⟨1, 21, 4, 3, 4, 0, 0⟩
  | 22, 3 => ⟨1, 21, 2, 0, 1, 0, 0⟩
  | 22, 4 => ⟨1, 3, 2, 23, 1, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1200000 in
private theorem restore2 (v : Fin 16 → ℝ) (hv : v 2 = 0)
    (h : ∀ i, 0 ≤ evaluate (facet3 i) v) :
    ∃ x : ℝ, ∀ i, 0 ≤ evaluate (facet2 i) (Function.update v 2 x) :=
  project_one_step 2 facet2 facet3 v hv h zero2 cross2
    (by decide) (by decide)

private def zero3 (i : Fin 24) : ProofWeights 37 := match i.val with
  | 5 => ⟨1, 0, 1, 0, 0, 0, 0⟩
  | 6 => ⟨1, 5, 1, 0, 0, 0, 0⟩
  | 7 => ⟨1, 6, 1, 0, 0, 0, 0⟩
  | 8 => ⟨1, 9, 1, 0, 0, 0, 0⟩
  | 9 => ⟨1, 10, 1, 0, 0, 0, 0⟩
  | 10 => ⟨1, 11, 1, 0, 0, 0, 0⟩
  | 11 => ⟨1, 12, 1, 0, 0, 0, 0⟩
  | 12 => ⟨1, 17, 1, 0, 0, 0, 0⟩
  | 13 => ⟨1, 18, 1, 0, 0, 0, 0⟩
  | 14 => ⟨1, 21, 1, 0, 0, 0, 0⟩
  | 15 => ⟨1, 22, 1, 0, 0, 0, 0⟩
  | 16 => ⟨1, 23, 1, 0, 0, 0, 0⟩
  | 17 => ⟨1, 28, 1, 0, 0, 0, 0⟩
  | 18 => ⟨1, 36, 1, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def cross3 (i j : Fin 24) : ProofWeights 37 := match i.val, j.val with
  | 19, 0 => ⟨1, 1, 1, 0, 0, 0, 0⟩
  | 19, 1 => ⟨1, 7, 1, 0, 0, 0, 0⟩
  | 19, 2 => ⟨1, 4, 1, 0, 0, 0, 0⟩
  | 19, 3 => ⟨1, 14, 1, 0, 0, 0, 0⟩
  | 19, 4 => ⟨1, 15, 1, 0, 0, 0, 0⟩
  | 20, 0 => ⟨1, 24, 1, 0, 0, 0, 0⟩
  | 20, 1 => ⟨1, 32, 1, 0, 0, 0, 0⟩
  | 20, 2 => ⟨1, 13, 1, 0, 0, 0, 0⟩
  | 20, 3 => ⟨2, 12, 1, 36, 1, 0, 0⟩
  | 20, 4 => ⟨1, 29, 1, 0, 0, 0, 0⟩
  | 21, 0 => ⟨1, 27, 1, 0, 0, 0, 0⟩
  | 21, 1 => ⟨1, 35, 1, 0, 0, 0, 0⟩
  | 21, 2 => ⟨1, 20, 1, 0, 0, 0, 0⟩
  | 21, 3 => ⟨1, 30, 1, 0, 0, 0, 0⟩
  | 21, 4 => ⟨2, 22, 1, 36, 1, 0, 0⟩
  | 22, 0 => ⟨1, 3, 2, 0, 0, 0, 0⟩
  | 22, 1 => ⟨1, 16, 4, 0, 0, 0, 0⟩
  | 22, 2 => ⟨1, 2, 1, 0, 0, 0, 0⟩
  | 22, 3 => ⟨1, 25, 1, 0, 0, 0, 0⟩
  | 22, 4 => ⟨1, 26, 1, 0, 0, 0, 0⟩
  | 23, 0 => ⟨1, 19, 4, 0, 0, 0, 0⟩
  | 23, 1 => ⟨1, 31, 2, 0, 0, 0, 0⟩
  | 23, 2 => ⟨1, 8, 1, 0, 0, 0, 0⟩
  | 23, 3 => ⟨1, 33, 1, 0, 0, 0, 0⟩
  | 23, 4 => ⟨1, 34, 1, 0, 0, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1200000 in
private theorem restore3 (v : Fin 16 → ℝ) (hv : v 3 = 0)
    (h : ∀ i, 0 ≤ evaluate (facet4 i) v) :
    ∃ x : ℝ, ∀ i, 0 ≤ evaluate (facet3 i) (Function.update v 3 x) :=
  project_one_step 3 facet3 facet4 v hv h zero3 cross3
    (by decide) (by decide)

private def zero4 (i : Fin 37) : ProofWeights 35 := match i.val with
  | 7 => ⟨1, 1, 1, 0, 0, 0, 0⟩
  | 8 => ⟨1, 2, 1, 0, 0, 0, 0⟩
  | 9 => ⟨1, 3, 1, 0, 0, 0, 0⟩
  | 10 => ⟨1, 5, 1, 0, 0, 0, 0⟩
  | 11 => ⟨1, 7, 1, 0, 0, 0, 0⟩
  | 12 => ⟨1, 8, 1, 0, 0, 0, 0⟩
  | 13 => ⟨1, 9, 1, 0, 0, 0, 0⟩
  | 14 => ⟨1, 10, 1, 0, 0, 0, 0⟩
  | 15 => ⟨1, 13, 1, 0, 0, 0, 0⟩
  | 16 => ⟨1, 16, 1, 0, 0, 0, 0⟩
  | 17 => ⟨1, 18, 1, 0, 0, 0, 0⟩
  | 18 => ⟨1, 19, 1, 0, 0, 0, 0⟩
  | 19 => ⟨1, 20, 1, 0, 0, 0, 0⟩
  | 20 => ⟨1, 21, 1, 0, 0, 0, 0⟩
  | 21 => ⟨1, 22, 1, 0, 0, 0, 0⟩
  | 22 => ⟨1, 23, 1, 0, 0, 0, 0⟩
  | 23 => ⟨1, 24, 1, 0, 0, 0, 0⟩
  | 24 => ⟨1, 25, 1, 0, 0, 0, 0⟩
  | 25 => ⟨1, 31, 1, 0, 0, 0, 0⟩
  | 26 => ⟨1, 32, 1, 0, 0, 0, 0⟩
  | 27 => ⟨1, 34, 1, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def cross4 (i j : Fin 37) : ProofWeights 35 := match i.val, j.val with
  | 28, 0 => ⟨1, 0, 1, 0, 0, 0, 0⟩
  | 28, 1 => ⟨1, 6, 1, 0, 0, 0, 0⟩
  | 28, 2 => ⟨1, 17, 1, 0, 0, 0, 0⟩
  | 28, 3 => ⟨1, 27, 1, 0, 0, 0, 0⟩
  | 28, 4 => ⟨1, 4, 1, 0, 0, 0, 0⟩
  | 28, 5 => ⟨1, 11, 1, 0, 0, 0, 0⟩
  | 28, 6 => ⟨1, 12, 1, 0, 0, 0, 0⟩
  | 29, 0 => ⟨1, 19, 1, 7, 1, 0, 0⟩
  | 29, 1 => ⟨1, 25, 1, 13, 2, 0, 0⟩
  | 29, 2 => ⟨1, 32, 1, 9, 2, 0, 0⟩
  | 29, 3 => ⟨1, 32, 1, 25, 1, 0, 0⟩
  | 29, 4 => ⟨1, 13, 1, 9, 1, 0, 0⟩
  | 29, 5 => ⟨2, 32, 1, 7, 1, 0, 0⟩
  | 29, 6 => ⟨2, 25, 1, 19, 1, 0, 0⟩
  | 30, 0 => ⟨1, 22, 1, 18, 1, 0, 0⟩
  | 30, 1 => ⟨1, 34, 1, 10, 2, 0, 0⟩
  | 30, 2 => ⟨1, 31, 1, 21, 2, 0, 0⟩
  | 30, 3 => ⟨1, 34, 1, 31, 1, 0, 0⟩
  | 30, 4 => ⟨1, 21, 1, 10, 1, 0, 0⟩
  | 30, 5 => ⟨2, 34, 1, 18, 1, 0, 0⟩
  | 30, 6 => ⟨2, 31, 1, 22, 1, 0, 0⟩
  | 31, 0 => ⟨1, 5, 4, 3, 4, 0, 0⟩
  | 31, 1 => ⟨1, 20, 4, 1, 2, 0, 0⟩
  | 31, 2 => ⟨1, 16, 4, 2, 2, 0, 0⟩
  | 31, 3 => ⟨1, 23, 2, 8, 2, 0, 0⟩
  | 31, 4 => ⟨1, 2, 1, 1, 1, 0, 0⟩
  | 31, 5 => ⟨1, 23, 1, 3, 2, 0, 0⟩
  | 31, 6 => ⟨1, 8, 1, 5, 2, 0, 0⟩
  | 32, 0 => ⟨1, 19, 2, 3, 4, 0, 0⟩
  | 32, 1 => ⟨1, 25, 2, 1, 2, 0, 0⟩
  | 32, 2 => ⟨1, 16, 4, 9, 4, 0, 0⟩
  | 32, 3 => ⟨1, 32, 2, 8, 2, 0, 0⟩
  | 32, 4 => ⟨1, 9, 2, 1, 1, 0, 0⟩
  | 32, 5 => ⟨1, 32, 1, 3, 2, 0, 0⟩
  | 32, 6 => ⟨1, 19, 1, 8, 1, 0, 0⟩
  | 33, 0 => ⟨1, 22, 2, 3, 4, 0, 0⟩
  | 33, 1 => ⟨1, 20, 4, 10, 4, 0, 0⟩
  | 33, 2 => ⟨1, 31, 2, 2, 2, 0, 0⟩
  | 33, 3 => ⟨1, 34, 2, 8, 2, 0, 0⟩
  | 33, 4 => ⟨1, 10, 2, 2, 1, 0, 0⟩
  | 33, 5 => ⟨1, 34, 1, 3, 2, 0, 0⟩
  | 33, 6 => ⟨1, 22, 1, 8, 1, 0, 0⟩
  | 34, 0 => ⟨1, 7, 2, 5, 4, 0, 0⟩
  | 34, 1 => ⟨1, 20, 4, 13, 4, 0, 0⟩
  | 34, 2 => ⟨1, 32, 2, 2, 2, 0, 0⟩
  | 34, 3 => ⟨1, 32, 2, 20, 4, 0, 0⟩
  | 34, 4 => ⟨1, 13, 2, 2, 1, 0, 0⟩
  | 34, 5 => ⟨1, 23, 1, 7, 1, 0, 0⟩
  | 34, 6 => ⟨1, 25, 1, 5, 2, 0, 0⟩
  | 35, 0 => ⟨1, 18, 2, 5, 4, 0, 0⟩
  | 35, 1 => ⟨1, 34, 2, 1, 2, 0, 0⟩
  | 35, 2 => ⟨1, 21, 4, 16, 4, 0, 0⟩
  | 35, 3 => ⟨1, 34, 2, 16, 4, 0, 0⟩
  | 35, 4 => ⟨1, 21, 2, 1, 1, 0, 0⟩
  | 35, 5 => ⟨1, 23, 1, 18, 1, 0, 0⟩
  | 35, 6 => ⟨1, 31, 1, 5, 2, 0, 0⟩
  | 36, 0 => ⟨1, 14, 4, 0, 0, 0, 0⟩
  | 36, 1 => ⟨1, 26, 2, 0, 0, 0, 0⟩
  | 36, 2 => ⟨1, 33, 2, 0, 0, 0, 0⟩
  | 36, 3 => ⟨1, 28, 4, 0, 0, 0, 0⟩
  | 36, 4 => ⟨1, 15, 1, 0, 0, 0, 0⟩
  | 36, 5 => ⟨1, 29, 1, 0, 0, 0, 0⟩
  | 36, 6 => ⟨1, 30, 1, 0, 0, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1200000 in
private theorem restore4 (v : Fin 16 → ℝ) (hv : v 4 = 0)
    (h : ∀ i, 0 ≤ evaluate (facet5 i) v) :
    ∃ x : ℝ, ∀ i, 0 ≤ evaluate (facet4 i) (Function.update v 4 x) :=
  project_one_step 4 facet4 facet5 v hv h zero4 cross4
    (by decide) (by decide)

private def zero5 (i : Fin 35) : ProofWeights 24 := match i.val with
  | 6 => ⟨1, 0, 1, 0, 0, 0, 0⟩
  | 7 => ⟨1, 1, 1, 0, 0, 0, 0⟩
  | 8 => ⟨1, 2, 1, 0, 0, 0, 0⟩
  | 9 => ⟨1, 3, 1, 0, 0, 0, 0⟩
  | 10 => ⟨1, 4, 1, 0, 0, 0, 0⟩
  | 11 => ⟨1, 5, 1, 0, 0, 0, 0⟩
  | 12 => ⟨1, 7, 1, 0, 0, 0, 0⟩
  | 13 => ⟨1, 8, 1, 0, 0, 0, 0⟩
  | 14 => ⟨1, 10, 1, 0, 0, 0, 0⟩
  | 15 => ⟨1, 11, 1, 0, 0, 0, 0⟩
  | 16 => ⟨1, 13, 1, 0, 0, 0, 0⟩
  | 17 => ⟨1, 14, 1, 0, 0, 0, 0⟩
  | 18 => ⟨1, 16, 1, 0, 0, 0, 0⟩
  | 19 => ⟨1, 17, 1, 0, 0, 0, 0⟩
  | 20 => ⟨1, 18, 1, 0, 0, 0, 0⟩
  | 21 => ⟨1, 19, 1, 0, 0, 0, 0⟩
  | 22 => ⟨1, 22, 1, 0, 0, 0, 0⟩
  | 23 => ⟨1, 23, 1, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def cross5 (i j : Fin 35) : ProofWeights 24 := match i.val, j.val with
  | 24, 0 => ⟨1, 12, 1, 0, 0, 0, 0⟩
  | 24, 1 => ⟨1, 15, 1, 0, 0, 0, 0⟩
  | 24, 2 => ⟨1, 21, 1, 0, 0, 0, 0⟩
  | 24, 3 => ⟨1, 6, 1, 0, 0, 0, 0⟩
  | 24, 4 => ⟨1, 9, 1, 0, 0, 0, 0⟩
  | 24, 5 => ⟨1, 20, 1, 0, 0, 0, 0⟩
  | 25, 0 => ⟨1, 7, 4, 1, 2, 0, 0⟩
  | 25, 1 => ⟨1, 8, 4, 2, 2, 0, 0⟩
  | 25, 2 => ⟨1, 18, 4, 3, 4, 0, 0⟩
  | 25, 3 => ⟨1, 2, 1, 1, 1, 0, 0⟩
  | 25, 4 => ⟨1, 3, 2, 0, 1, 0, 0⟩
  | 25, 5 => ⟨1, 18, 2, 17, 1, 0, 0⟩
  | 26, 0 => ⟨1, 10, 4, 0, 2, 0, 0⟩
  | 26, 1 => ⟨1, 8, 4, 4, 4, 0, 0⟩
  | 26, 2 => ⟨1, 18, 4, 11, 2, 0, 0⟩
  | 26, 3 => ⟨1, 4, 2, 1, 1, 0, 0⟩
  | 26, 4 => ⟨1, 11, 1, 0, 1, 0, 0⟩
  | 26, 5 => ⟨1, 22, 1, 8, 2, 0, 0⟩
  | 27, 0 => ⟨1, 7, 4, 5, 4, 0, 0⟩
  | 27, 1 => ⟨1, 13, 4, 0, 2, 0, 0⟩
  | 27, 2 => ⟨1, 18, 4, 14, 2, 0, 0⟩
  | 27, 3 => ⟨1, 5, 2, 2, 1, 0, 0⟩
  | 27, 4 => ⟨1, 14, 1, 0, 1, 0, 0⟩
  | 27, 5 => ⟨1, 23, 1, 7, 2, 0, 0⟩
  | 28, 0 => ⟨1, 10, 2, 7, 2, 5, 2⟩
  | 28, 1 => ⟨1, 13, 2, 8, 2, 4, 2⟩
  | 28, 2 => ⟨1, 19, 2, 18, 2, 3, 2⟩
  | 28, 3 => ⟨2, 16, 1, 2, 1, 1, 1⟩
  | 28, 4 => ⟨2, 14, 1, 11, 1, 0, 1⟩
  | 28, 5 => ⟨2, 23, 1, 22, 1, 17, 1⟩
  | 29, 0 => ⟨1, 10, 4, 5, 4, 0, 0⟩
  | 29, 1 => ⟨1, 16, 2, 8, 4, 0, 0⟩
  | 29, 2 => ⟨1, 19, 4, 1, 2, 0, 0⟩
  | 29, 3 => ⟨1, 16, 1, 1, 1, 0, 0⟩
  | 29, 4 => ⟨1, 11, 1, 5, 2, 0, 0⟩
  | 29, 5 => ⟨1, 23, 1, 10, 2, 0, 0⟩
  | 30, 0 => ⟨1, 10, 4, 7, 4, 0, 0⟩
  | 30, 1 => ⟨1, 17, 2, 4, 4, 0, 0⟩
  | 30, 2 => ⟨1, 22, 2, 3, 4, 0, 0⟩
  | 30, 3 => ⟨1, 10, 2, 2, 1, 0, 0⟩
  | 30, 4 => ⟨1, 11, 1, 7, 2, 0, 0⟩
  | 30, 5 => ⟨1, 22, 1, 17, 1, 0, 0⟩
  | 31, 0 => ⟨1, 16, 2, 7, 4, 0, 0⟩
  | 31, 1 => ⟨1, 13, 4, 4, 4, 0, 0⟩
  | 31, 2 => ⟨1, 19, 4, 2, 2, 0, 0⟩
  | 31, 3 => ⟨1, 16, 1, 2, 1, 0, 0⟩
  | 31, 4 => ⟨1, 14, 1, 4, 2, 0, 0⟩
  | 31, 5 => ⟨1, 22, 1, 13, 2, 0, 0⟩
  | 32, 0 => ⟨1, 17, 2, 5, 4, 0, 0⟩
  | 32, 1 => ⟨1, 13, 4, 8, 4, 0, 0⟩
  | 32, 2 => ⟨1, 23, 2, 3, 4, 0, 0⟩
  | 32, 3 => ⟨1, 13, 2, 1, 1, 0, 0⟩
  | 32, 4 => ⟨1, 14, 1, 8, 2, 0, 0⟩
  | 32, 5 => ⟨1, 23, 1, 17, 1, 0, 0⟩
  | 33, 0 => ⟨1, 14, 2, 10, 4, 0, 0⟩
  | 33, 1 => ⟨1, 13, 4, 11, 2, 0, 0⟩
  | 33, 2 => ⟨1, 19, 4, 3, 4, 0, 0⟩
  | 33, 3 => ⟨1, 16, 1, 3, 2, 0, 0⟩
  | 33, 4 => ⟨1, 14, 1, 11, 1, 0, 0⟩
  | 33, 5 => ⟨1, 19, 2, 17, 1, 0, 0⟩
  | 34, 0 => ⟨1, 22, 2, 5, 4, 0, 0⟩
  | 34, 1 => ⟨1, 23, 2, 4, 4, 0, 0⟩
  | 34, 2 => ⟨1, 19, 4, 18, 4, 0, 0⟩
  | 34, 3 => ⟨1, 18, 2, 16, 1, 0, 0⟩
  | 34, 4 => ⟨1, 19, 2, 0, 1, 0, 0⟩
  | 34, 5 => ⟨1, 23, 1, 22, 1, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1200000 in
private theorem restore5 (v : Fin 16 → ℝ) (hv : v 5 = 0)
    (h : ∀ i, 0 ≤ evaluate (facet6 i) v) :
    ∃ x : ℝ, ∀ i, 0 ≤ evaluate (facet5 i) (Function.update v 5 x) :=
  project_one_step 5 facet5 facet6 v hv h zero5 cross5
    (by decide) (by decide)


private def inputVector (p1 p2 p3 r1 r2 r3 q1 q2 q3 : ℝ) : Fin 16 → ℝ :=
  ![0, 0, 0, 0, 0, 0, 1, p1, p2, p3, r1, r2, r3, q1, q2, q3]

private theorem initial_bounds (p1 p2 p3 r1 r2 r3 q1 q2 q3 : ℝ)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hp3 : 0 ≤ p3) (hp0 : 0 ≤ 1 - p1 - p2 - p3)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hr3 : 0 ≤ r3) (hr0 : 0 ≤ 1 - r1 - r2 - r3)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hq3 : 0 ≤ q3) (hq0 : 0 ≤ 1 - q1 - q2 - q3)
    (hc10 : 0 ≤ (r2+r3)+(q2+q3)-(p2+p3)) (hc11 : 0 ≤ (p2+p3)+(q2+q3)-(r2+r3))
    (hc12 : 0 ≤ (p2+p3)+(r2+r3)-(q2+q3)) (hc13 : 0 ≤ 2-(p2+p3)-(r2+r3)-(q2+q3))
    (hc20 : 0 ≤ (r1+r3)+(q1+q3)-(p1+p3)) (hc21 : 0 ≤ (p1+p3)+(q1+q3)-(r1+r3))
    (hc22 : 0 ≤ (p1+p3)+(r1+r3)-(q1+q3)) (hc23 : 0 ≤ 2-(p1+p3)-(r1+r3)-(q1+q3))
    (hc30 : 0 ≤ (r1+r2)+(q1+q2)-(p1+p2)) (hc31 : 0 ≤ (p1+p2)+(q1+q2)-(r1+r2))
    (hc32 : 0 ≤ (p1+p2)+(r1+r2)-(q1+q2)) (hc33 : 0 ≤ 2-(p1+p2)-(r1+r2)-(q1+q2))
    (i : Fin 24) :
    0 ≤ evaluate (facet6 i) (inputVector p1 p2 p3 r1 r2 r3 q1 q2 q3) := by
  fin_cases i <;> norm_num [evaluate, facet6, inputVector, Fin.sum_univ_succ] <;> linarith

private theorem restore_all (p1 p2 p3 r1 r2 r3 q1 q2 q3 : ℝ)
    (h : ∀ i, 0 ≤ evaluate (facet6 i) (inputVector p1 p2 p3 r1 r2 r3 q1 q2 q3)) :
    ∃ v : Fin 16 → ℝ, (∀ j : Fin 16, 6 ≤ j.val →
      v j = inputVector p1 p2 p3 r1 r2 r3 q1 q2 q3 j) ∧
      (∀ i, 0 ≤ evaluate (facet0 i) v) := by
  let v0 := inputVector p1 p2 p3 r1 r2 r3 q1 q2 q3

  obtain ⟨x0, h0⟩ := restore5 v0 (by simp [inputVector, v0]) h
  let v1 := Function.update v0 5 x0
  obtain ⟨x1, h1⟩ := restore4 v1 (by simp [inputVector, v0, v1]) h0
  let v2 := Function.update v1 4 x1
  obtain ⟨x2, h2⟩ := restore3 v2 (by simp [inputVector, v0, v1, v2]) h1
  let v3 := Function.update v2 3 x2
  obtain ⟨x3, h3⟩ := restore2 v3 (by simp [inputVector, v0, v1, v2, v3]) h2
  let v4 := Function.update v3 2 x3
  obtain ⟨x4, h4⟩ := restore1 v4 (by simp [inputVector, v0, v1, v2, v3, v4]) h3
  let v5 := Function.update v4 0 x4
  obtain ⟨x5, h5⟩ := restore0 v5 (by simp [inputVector, v0, v1, v2, v3, v4, v5]) h4
  let v6 := Function.update v5 1 x5
  refine ⟨v6, fun j hj => ?_, h5⟩
  have hne (k : Fin 16) (hk : k.val < 6) : j ≠ k := by
    intro eq
    omega
  simp only [v6, v5, v4, v3, v2, v1, v0,
    Function.update_of_ne (hne 0 (by decide)), Function.update_of_ne (hne 1 (by decide)),
    Function.update_of_ne (hne 2 (by decide)), Function.update_of_ne (hne 3 (by decide)),
    Function.update_of_ne (hne 4 (by decide)), Function.update_of_ne (hne 5 (by decide))]

private def entryIdx : Fin 16 → Fin 16 := ![15, 14, 2, 3, 1, 0, 12, 13, 4, 11, 5, 10, 6, 9, 8, 7]
private def entryScale : Fin 16 → ℕ := ![2, 2, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1]

private noncomputable def outputTable (v : Fin 16 → ℝ) (i j : Fin 4) : ℝ :=
  let e : Fin 16 := ⟨4*i.val + j.val, by omega⟩
  evaluate (facet0 (entryIdx e)) v / (entryScale e : ℝ)

private theorem table_nonneg (v : Fin 16 → ℝ)
    (h : ∀ i, 0 ≤ evaluate (facet0 i) v) (i j : Fin 4) :
    0 ≤ outputTable v i j :=
  div_nonneg (h _) (Nat.cast_nonneg _)

private theorem xorFour (i j : Fin 4) :
    i ^^^ j = (![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] :
      Fin 4 → Fin 4 → Fin 4) i j := by
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 1700000 in
private theorem outputTable_sums (v : Fin 16 → ℝ) :
    (∀ i : Fin 4, (∑ j, outputTable v i j) =
      (![v 6-v 7-v 8-v 9, v 7, v 8, v 9] : Fin 4 → ℝ) i) ∧
    (∀ j : Fin 4, (∑ i, outputTable v i j) =
      (![v 6-v 10-v 11-v 12, v 10, v 11, v 12] : Fin 4 → ℝ) j) ∧
    (∀ k : Fin 4, (∑ i : Fin 4, outputTable v i (i ^^^ k)) =
      (![v 6-v 13-v 14-v 15, v 13, v 14, v 15] : Fin 4 → ℝ) k) := by
  repeat' constructor
  all_goals
    intro i
    fin_cases i <;> norm_num [outputTable, facet0, entryIdx, entryScale,
      evaluate, Fin.sum_univ_four, Fin.sum_univ_succ, xorFour] <;> ring


open Convexity

private noncomputable def outsideWeight (p : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  1 - p 0 - p k

private abbrev Marginal := StdSimplex ℝ (Fin 4)

private def CutCondition (P R Q : Marginal) : Prop :=
  ∀ k : Fin 4, k ≠ 0 →
    let s := outsideWeight P.weights k
    let t := outsideWeight R.weights k
    let u := outsideWeight Q.weights k
    |s - t| ≤ u ∧ u ≤ min (s + t) (2 - s - t)

private theorem law_sum (P : Marginal) :
    P.weights 0 + P.weights 1 + P.weights 2 + P.weights 3 = 1 := by
  simpa only [Fin.sum_univ_four] using P.total_of_fintype

set_option maxHeartbeats 1400000 in
private theorem cut_sufficient (P R Q : Marginal) (h : CutCondition P R Q) :
    ∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k := by
  let p := P.weights
  let r := R.weights
  let q := Q.weights
  have hp := law_sum P
  have hr := law_sum R
  have hq := law_sum Q
  have hP0 : 0 ≤ P.weights (0 : Fin 4) := P.nonneg _
  have hR0 : 0 ≤ R.weights (0 : Fin 4) := R.nonneg _
  have hQ0 : 0 ≤ Q.weights (0 : Fin 4) := Q.nonneg _
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  simp only [outsideWeight, abs_le, le_min_iff] at h₁ h₂ h₃
  rcases h₁ with ⟨⟨c11,c12⟩,⟨c13,c14⟩⟩
  rcases h₂ with ⟨⟨c21,c22⟩,⟨c23,c24⟩⟩
  rcases h₃ with ⟨⟨c31,c32⟩,⟨c33,c34⟩⟩
  obtain ⟨v, hv, hnon⟩ := restore_all (p 1) (p 2) (p 3) (r 1) (r 2) (r 3)
    (q 1) (q 2) (q 3)
    (initial_bounds _ _ _ _ _ _ _ _ _
      (P.nonneg _) (P.nonneg _) (P.nonneg _) (by dsimp [p]; linarith)
      (R.nonneg _) (R.nonneg _) (R.nonneg _) (by dsimp [r]; linarith)
      (Q.nonneg _) (Q.nonneg _) (Q.nonneg _) (by dsimp [q]; linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith))
  obtain ⟨hrow, hcol, hxor⟩ := outputTable_sums v
  have h6 := hv 6 (by decide)
  have h7 := hv 7 (by decide)
  have h8 := hv 8 (by decide)
  have h9 := hv 9 (by decide)
  have h10 := hv 10 (by decide)
  have h11 := hv 11 (by decide)
  have h12 := hv 12 (by decide)
  have h13 := hv 13 (by decide)
  have h14 := hv 14 (by decide)
  have h15 := hv 15 (by decide)
  simp [inputVector] at h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  refine ⟨outputTable v, ⟨table_nonneg _ hnon, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hrow i]
    fin_cases i <;> simp [h6, h7, h8, h9, p]
    linarith
  · intro j
    rw [hcol j]
    fin_cases j <;> simp [h6, h10, h11, h12, r]
    linarith
  · intro k
    unfold xorWeight
    rw [hxor k]
    fin_cases k <;> simp [h6, h13, h14, h15, q]
    linarith

set_option maxHeartbeats 1200000 in
private theorem cut_necessary (P R Q : Marginal) (m : JointTable)
    (hm : HasMarginals P.weights R.weights m) (hq : ∀ k, xorWeight m k = Q.weights k) :
    CutCondition P R Q := by
  rcases hm with ⟨hn,hr,hc⟩
  have hP := law_sum P
  have hR := law_sum R
  have hQ := law_sum Q
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  have hr3 := hr 3
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hq0 := hq 0
  have hq1 := hq 1
  have hq2 := hq 2
  have hq3 := hq 3
  have h00 := hn 0 0
  have h01 := hn 0 1
  have h02 := hn 0 2
  have h03 := hn 0 3
  have h10 := hn 1 0
  have h11 := hn 1 1
  have h12 := hn 1 2
  have h13 := hn 1 3
  have h20 := hn 2 0
  have h21 := hn 2 1
  have h22 := hn 2 2
  have h23 := hn 2 3
  have h30 := hn 3 0
  have h31 := hn 3 1
  have h32 := hn 3 2
  have h33 := hn 3 3
  simp [xorWeight, xorFour, Fin.sum_univ_four] at hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3 hq0 hq1 hq2 hq3
  intro k hk
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    fin_cases k <;> decide
  rcases hkCases with rfl | rfl | rfl | rfl
  · exact (hk rfl).elim
  all_goals
    simp only [outsideWeight, abs_le, le_min_iff]
    repeat' apply And.intro
  all_goals linarith

/-- For prescribed left, right and XOR laws, the three nonidentity Pauli cuts
are necessary and sufficient to realize the laws by one joint table. -/
theorem exists_coupling_iff_cuts (P R Q : StdSimplex ℝ (Fin 4)) :
    (∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k) ↔
    ∀ k : Fin 4, k ≠ 0 →
      let s := 1 - P.weights 0 - P.weights k
      let t := 1 - R.weights 0 - R.weights k
      let u := 1 - Q.weights 0 - Q.weights k
      |s - t| ≤ u ∧ u ≤ min (s + t) (2 - s - t) := by
  constructor
  · rintro ⟨m, hm, hq⟩
    exact cut_necessary P R Q m hm hq
  · exact cut_sufficient P R Q

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts
