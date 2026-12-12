/- GID: D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: One two-coloring avoids monochromatic four-term Fibonacci-gap progressions globally and on every finite initial interval. -/

import D5.S3.Arith.Additive.FibonacciSuperAccessibility
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Two-color avoidance of four-term Fibonacci-gap progressions

A single coloring works on the positive integers and on every initial interval.
The interval conclusion is the second conjunct of Conjecture 1 in William J. Wesley,
*Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences*,
INTEGERS 25 (2025), A29, §4.3, DOI 10.5281/zenodo.15091079.
-/

namespace D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance

open D5.S3.Arith.Additive.FibonacciSuperAccessibility (fibSet HasAP)

noncomputable section

private def alpha : ℝ := (2 + Real.goldenRatio) / 5

private def phase (n : ℕ) : ℝ := Int.fract (alpha * n)

/-- Color the two half-open halves of the unit interval. -/
private def coloring (n : ℕ) : Fin 2 := if phase n < 1 / 2 then 0 else 1

private def numerator (m : ℕ) : ℕ := 2 * Nat.fib m + Nat.fib (m + 1)

private def residue (m : ℕ) : ℕ := numerator m % 5

private def residueBlock (m : ℕ) : ℕ :=
  match m % 4 with
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | _ => 2

private theorem residue_rec (m : ℕ) :
    residue (m + 2) = (residue m + residue (m + 1)) % 5 := by
  simp only [residue, numerator, Nat.fib_add_two]
  omega

private theorem residueBlock_rec (m : ℕ) :
    residueBlock (m + 2) = (residueBlock m + residueBlock (m + 1)) % 5 := by
  have h := Nat.mod_lt m (by norm_num : 0 < 4)
  interval_cases hm : m % 4 <;> norm_num [residueBlock, Nat.add_mod, hm]

private theorem residue_eq_block (m : ℕ) : residue m = residueBlock m := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [residue, numerator, residueBlock]
  | one => norm_num [residue, numerator, residueBlock]
  | more m ih₀ ih₁ => rw [residue_rec, ih₀, ih₁, ← residueBlock_rec]

private theorem residue_bounds (m : ℕ) : 1 ≤ residue m ∧ residue m ≤ 4 := by
  rw [residue_eq_block]
  have h := Nat.mod_lt m (by norm_num : 0 < 4)
  interval_cases hm : m % 4 <;> norm_num [residueBlock, hm]

private theorem alpha_fib (m : ℕ) :
    5 * (alpha * Nat.fib m) = (numerator m : ℝ) - Real.goldenConj ^ m := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib m
  dsimp [alpha, numerator]
  push_cast
  linarith

private theorem sqrt_five_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 := by
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private theorem goldenConj_pow_bound (m : ℕ) (hm : 4 ≤ m) :
    |Real.goldenConj ^ m| < 1 / 6 := by
  have hconj : |Real.goldenConj| ≤ (5 / 8 : ℝ) := by
    rw [abs_of_neg Real.goldenConj_neg]
    dsimp [Real.goldenConj]
    linarith [sqrt_five_bounds.2]
  rw [abs_pow]
  calc
    |Real.goldenConj| ^ m ≤ (5 / 8 : ℝ) ^ m := pow_le_pow_left₀ (abs_nonneg _) hconj _
    _ ≤ (5 / 8 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ < 1 / 6 := by norm_num

private theorem phase_large_fib (m : ℕ) (hm : 4 ≤ m) :
    (1 / 6 : ℝ) < phase (Nat.fib m) ∧ phase (Nat.fib m) < 5 / 6 := by
  have hres := residue_bounds m
  have hr₁ : (1 : ℝ) ≤ residue m := by exact_mod_cast hres.1
  have hr₄ : (residue m : ℝ) ≤ 4 := by exact_mod_cast hres.2
  have herr := abs_lt.mp (goldenConj_pow_bound m hm)
  let t : ℝ := ((residue m : ℝ) - Real.goldenConj ^ m) / 5
  have ht₁ : (1 / 6 : ℝ) < t := by dsimp [t]; linarith
  have ht₂ : t < (5 / 6 : ℝ) := by dsimp [t]; linarith
  have hphase : phase (Nat.fib m) = t := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith, by linarith, ((numerator m / 5 : ℕ) : ℤ), ?_⟩
    have hdiv : (residue m : ℝ) + 5 * ((numerator m / 5 : ℕ) : ℝ) =
        (numerator m : ℝ) := by
      exact_mod_cast Nat.mod_add_div (numerator m) 5
    simp only [Int.cast_natCast]
    dsimp [t]
    linarith [alpha_fib m]
  simpa only [hphase] using And.intro ht₁ ht₂

private theorem phase_one : (1 / 6 : ℝ) < phase 1 ∧ phase 1 < 5 / 6 := by
  have ⟨hl, hu⟩ := sqrt_five_bounds
  have ha₁ : (7 / 10 : ℝ) < alpha := by dsimp [alpha, Real.goldenRatio]; linarith
  have ha₂ : alpha < (29 / 40 : ℝ) := by dsimp [alpha, Real.goldenRatio]; linarith
  have hfract : Int.fract alpha = alpha :=
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  simp only [phase, Nat.cast_one, mul_one, hfract]
  constructor <;> linarith

private theorem phase_two : (1 / 6 : ℝ) < phase 2 ∧ phase 2 < 5 / 6 := by
  have ⟨hl, hu⟩ := sqrt_five_bounds
  have ha₁ : (2 / 5 : ℝ) < 2 * alpha - 1 := by dsimp [alpha, Real.goldenRatio]; linarith
  have ha₂ : 2 * alpha - 1 < (9 / 20 : ℝ) := by dsimp [alpha, Real.goldenRatio]; linarith
  have heq : phase 2 = 2 * alpha - 1 := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith, by linarith, 1, ?_⟩
    norm_num
    ring
  rw [heq]
  constructor <;> linarith

/-- Every positive-index Fibonacci gap has fractional phase strictly inside the required band. -/
private theorem fibonacci_phase_bounds (m : ℕ) (hm : 1 ≤ m) :
    (1 / 6 : ℝ) < Int.fract (alpha * Nat.fib m) ∧
      Int.fract (alpha * Nat.fib m) < 5 / 6 := by
  change (1 / 6 : ℝ) < phase (Nat.fib m) ∧ phase (Nat.fib m) < 5 / 6
  by_cases hlarge : 4 ≤ m
  · exact phase_large_fib m hlarge
  · interval_cases m
    · simpa using phase_one
    · simpa [Nat.fib_two] using phase_one
    · simpa [Nat.fib_add_two] using phase_two

private theorem phase_add (x d : ℕ) :
    phase (x + d) = Int.fract (phase x + phase d) := by
  simp only [phase, Nat.cast_add, mul_add, ThreeGap.fract_add_fract_eq]

private theorem fract_step (a δ : ℝ) (ha : 0 ≤ a ∧ a < 1) (hδ : 0 ≤ δ ∧ δ < 1) :
    Int.fract (a + δ) = a + δ ∨ Int.fract (a + δ) = a + δ - 1 := by
  by_cases h : a + δ < 1
  · exact Or.inl (Int.fract_eq_self.mpr ⟨by linarith, h⟩)
  · right
    calc
      Int.fract (a + δ) = Int.fract ((a + δ - 1) + 1) := by ring_nf
      _ = Int.fract (a + δ - 1) := Int.fract_add_one _
      _ = a + δ - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private theorem phase_mem_half {n : ℕ} {j : Fin 2} (h : coloring n = j) :
    (j.val : ℝ) / 2 ≤ phase n ∧ phase n < (j.val : ℝ) / 2 + 1 / 2 := by
  unfold coloring at h
  split at h
  · subst j
    norm_num
    exact ⟨Int.fract_nonneg _, by assumption⟩
  · subst j
    norm_num
    exact ⟨le_of_not_gt (by assumption), Int.fract_lt_one _⟩

private theorem no_monochromatic_AP (j : Fin 2) :
    ¬ HasAP fibSet {n | coloring n = j} 4 := by
  rintro ⟨x, d, _, hd, hcolor⟩
  let t (i : ℕ) : ℝ := phase (x + i * d)
  let δ : ℝ := phase d
  have hδ : (1 / 6 : ℝ) < δ ∧ δ < 5 / 6 := by
    obtain ⟨m, hm, rfl⟩ := hd
    exact fibonacci_phase_bounds m hm
  have hmem (i : ℕ) (hi : i < 4) :
      (j.val : ℝ) / 2 ≤ t i ∧ t i < (j.val : ℝ) / 2 + 1 / 2 :=
    phase_mem_half (hcolor i hi)
  have hstep (i : ℕ) (hi : i + 1 < 4) :
      (t (i + 1) = t i + δ ∧ δ < 1 / 2) ∨
        (t (i + 1) = t i + δ - 1 ∧ 1 / 2 < δ) := by
    have horbit : t (i + 1) = Int.fract (t i + δ) := by
      dsimp [t, δ]
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, phase_add]
    have h₀ := hmem i (by omega)
    have h₁ := hmem (i + 1) hi
    have ht : 0 ≤ t i ∧ t i < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rcases fract_step (t i) δ ht ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ with hf | hb
    · rw [← horbit] at hf
      exact Or.inl ⟨hf, by linarith [h₀.1, h₁.2]⟩
    · rw [← horbit] at hb
      exact Or.inr ⟨hb, by linarith [h₀.2, h₁.1]⟩
  have h₀ := hmem 0 (by norm_num)
  have h₃ := hmem 3 (by norm_num)
  rcases hstep 0 (by norm_num) with ⟨h01, hdir⟩ | ⟨h01, hdir⟩
  · have h12 := ((hstep 1 (by norm_num)).resolve_right (fun h => (not_lt_of_gt hdir) h.2)).1
    have h23 := ((hstep 2 (by norm_num)).resolve_right (fun h => (not_lt_of_gt hdir) h.2)).1
    linarith [hδ.1, h₀.1, h₃.2]
  · have h12 := ((hstep 1 (by norm_num)).resolve_left (fun h => (not_lt_of_gt hdir) h.2)).1
    have h23 := ((hstep 2 (by norm_num)).resolve_left (fun h => (not_lt_of_gt hdir) h.2)).1
    linarith [hδ.2, h₀.2, h₃.1]

/-- One two-coloring avoids four-term Fibonacci-gap progressions in each color class and in
its restriction to every initial interval, including the empty interval at `N = 0`. -/
theorem two_coloring :
    ∃ c : ℕ → Fin 2,
      (∀ j : Fin 2, ¬ HasAP fibSet {n | c n = j} 4) ∧
      (∀ (N : ℕ) (j : Fin 2),
        ¬ HasAP fibSet {n | ∃ _hn : n ∈ Set.Icc 1 N, c n = j} 4) := by
  refine ⟨coloring, no_monochromatic_AP, ?_⟩
  intro N j
  rintro ⟨x, d, hx, hd, hterms⟩
  apply no_monochromatic_AP j
  refine ⟨x, d, hx, hd, ?_⟩
  intro i hi
  obtain ⟨_, hcolor⟩ := hterms i hi
  exact hcolor

end

end D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance
