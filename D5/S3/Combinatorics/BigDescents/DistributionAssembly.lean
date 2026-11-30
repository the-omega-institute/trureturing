/- GID: D5/S3/Combinatorics/BigDescents/DistributionAssembly
   generality: G
   mirror-B: D5/B/S3/Combinatorics/BigDescents/DistributionAssembly
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The big-descent distribution for all length-three bases of size at least three. -/

import D5.S3.Combinatorics.BigDescents.FiniteMonotone
import D5.S3.Combinatorics.BigDescents.LayeredAvoidance
import D5.S3.Combinatorics.BigDescents.RemainingAvoidance
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.BigDescents

open D5.S3.Combinatorics.Nonnesting

/-! Coefficients for Problem 4.2 of Elizalde, Rivera, and Zhuang,
`Counting pattern-avoiding permutations by big descents` (arXiv:2408.15111v2). -/

/-- The one-line permutations of `[1, 2, 3]`. -/
private def s3Patterns : Finset (List ℕ) := finitePatterns.toFinset

@[simp] private theorem mem_s3Patterns (pattern : List ℕ) :
    pattern ∈ s3Patterns ↔ pattern.Perm (List.range' 1 3) := by
  rw [s3Patterns, List.mem_toFinset, finitePatterns_iff]

/-- All forbidden subsets of the source problem, with each pattern counted once. -/
def problem42Bases : Finset (Finset (List ℕ)) :=
  s3Patterns.powerset.filter (fun P => 3 ≤ P.card)

@[simp] theorem mem_problem42Bases (P : Finset (List ℕ)) :
    P ∈ problem42Bases ↔ (∀ p ∈ P, p.Perm (List.range' 1 3)) ∧ 3 ≤ P.card := by
  simp [problem42Bases, Finset.subset_iff]

theorem problem42Bases_card : problem42Bases.card = 42 := by decide

/-- Every classical set in the source domain has a unique representative in the finite catalog. -/
private theorem problem42Basis_of_set (P : Set (List ℕ))
    (hP : ∀ p ∈ P, p.Perm (List.range' 1 3)) (hcard : 3 ≤ P.ncard) :
    ∃! Q : Finset (List ℕ), Q ∈ problem42Bases ∧ (Q : Set (List ℕ)) = P := by
  classical
  let Q := s3Patterns.filter (fun p => p ∈ P)
  have hQ : (Q : Set (List ℕ)) = P := by
    ext p
    simp only [Q, Finset.mem_coe, Finset.mem_filter, mem_s3Patterns]
    exact ⟨And.right, fun hp => ⟨hP p hp, hp⟩⟩
  refine ⟨Q, ⟨(mem_problem42Bases Q).mpr ⟨?_, ?_⟩, hQ⟩, ?_⟩
  · intro p hp
    exact hP p (hQ ▸ hp)
  · rw [← hQ, Set.ncard_coe_finset] at hcard
    exact hcard
  · intro R hR
    exact Finset.coe_injective (hR.2.trans hQ.symm)

inductive Problem42Case where
  | F | L | C | R
  deriving DecidableEq, Repr

/-- The source solution's priority is F, L, C, then R. -/
def problem42Case (P : Finset (List ℕ)) : Problem42Case :=
  if [1, 2, 3] ∈ P ∧ [3, 2, 1] ∈ P then .F
  else if [2, 3, 1] ∈ P ∧ [3, 1, 2] ∈ P then .L
  else if [1, 3, 2] ∈ P ∧ [2, 1, 3] ∈ P then .C
  else .R

private theorem problem42Case_spec (P : Finset (List ℕ)) :
    match problem42Case P with
    | .F => [1, 2, 3] ∈ P ∧ [3, 2, 1] ∈ P
    | .L => ¬ ([1, 2, 3] ∈ P ∧ [3, 2, 1] ∈ P) ∧ ([2, 3, 1] ∈ P ∧ [3, 1, 2] ∈ P)
    | .C => ¬ ([1, 2, 3] ∈ P ∧ [3, 2, 1] ∈ P) ∧ ¬ ([2, 3, 1] ∈ P ∧ [3, 1, 2] ∈ P) ∧
        ([1, 3, 2] ∈ P ∧ [2, 1, 3] ∈ P)
    | .R => ¬ ([1, 2, 3] ∈ P ∧ [3, 2, 1] ∈ P) ∧ ¬ ([2, 3, 1] ∈ P ∧ [3, 1, 2] ∈ P) ∧
        ¬ ([1, 3, 2] ∈ P ∧ [2, 1, 3] ∈ P) := by
  by_cases hF : [1, 2, 3] ∈ P ∧ [3, 2, 1] ∈ P
  · simpa only [problem42Case, ite_eq_left hF] using hF
  by_cases hL : [2, 3, 1] ∈ P ∧ [3, 1, 2] ∈ P
  · simpa only [problem42Case, ite_eq_right hF, ite_eq_left hL] using And.intro hF hL
  by_cases hC : [1, 3, 2] ∈ P ∧ [2, 1, 3] ∈ P
  · simpa only [problem42Case, ite_eq_right hF, ite_eq_right hL, ite_eq_left hC] using
      ⟨hF, hL, hC⟩
  · simpa only [problem42Case, ite_eq_right hF, ite_eq_right hL, ite_eq_right hC] using
      ⟨hF, hL, hC⟩

theorem problem42Case_counts :
    (problem42Bases.filter (fun P => problem42Case P = .F)).card = 15 ∧
    (problem42Bases.filter (fun P => problem42Case P = .L)).card = 11 ∧
    (problem42Bases.filter (fun P => problem42Case P = .C)).card = 8 ∧
    (problem42Bases.filter (fun P => problem42Case P = .R)).card = 8 := by
  decide

/-- The source fibre uses adjacent pairs of a one-line permutation, with gap at least two. -/
def problem42Fibre (P : Finset (List ℕ)) (n k : ℕ) : Set (List ℕ) :=
  {w | w.Perm (List.range' 1 n) ∧ (∀ p ∈ P, ¬ NonnestingDefs.Occurs p w) ∧
    w.consecutivePairs.countP (fun pair => decide (pair.2 + 1 < pair.1)) = k}

theorem problem42Fibre_finite (P : Finset (List ℕ)) (n k : ℕ) :
    (problem42Fibre P n k).Finite := by
  refine (List.range' 1 n).permutations.toFinset.finite_toSet.subset ?_
  intro w hw
  exact List.mem_toFinset.mpr (List.mem_permutations.mpr hw.1)

noncomputable def problem42Frequency (P : Finset (List ℕ)) (n k : ℕ) : ℕ :=
  (problem42Fibre P n k).ncard

/-- Transfer a list-based case theorem using only equality of pattern membership. -/
private theorem problem42Frequency_eq_list (P : Finset (List ℕ)) (patterns : List (List ℕ))
    (hmem : ∀ p : List ℕ, p ∈ patterns ↔ p ∈ P) (n k : ℕ) :
    problem42Frequency P n k =
      {w : List ℕ | w.Perm (List.range' 1 n) ∧
        (∀ p ∈ patterns, ¬ NonnestingDefs.Occurs p w) ∧
        w.consecutivePairs.countP (fun pair => decide (pair.2 + 1 < pair.1)) = k}.ncard := by
  simp only [problem42Frequency, problem42Fibre, hmem]

/-- List interface for the case lemmas, with the fixed order of `finitePatterns`. -/
private def problem42PatternList (P : Finset (List ℕ)) : List (List ℕ) :=
  finitePatterns.filter (fun p => decide (p ∈ P))

@[simp] private theorem mem_problem42PatternList {P : Finset (List ℕ)} (hP : P ∈ problem42Bases)
    (p : List ℕ) : p ∈ problem42PatternList P ↔ p ∈ P := by
  simp only [problem42PatternList, List.mem_filter, decide_eq_true_eq, finitePatterns_iff]
  exact ⟨And.right, fun hp => ⟨(mem_problem42Bases P).mp hP |>.1 p hp, hp⟩⟩

private theorem problem42PatternList_classical (P : Finset (List ℕ)) :
    ∀ p ∈ problem42PatternList P,
      p ∈ ([[1, 3, 2], [2, 1, 3], [3, 2, 1], [1, 2, 3], [3, 1, 2], [2, 3, 1]] :
        List (List ℕ)) := by
  have h : ∀ p ∈ finitePatterns,
      p ∈ ([[1, 3, 2], [2, 1, 3], [3, 2, 1], [1, 2, 3], [3, 1, 2], [2, 3, 1]] :
        List (List ℕ)) := by decide
  exact fun p hp => h p (List.mem_filter.mp hp).1

private theorem problem42PatternList_contains {P : Finset (List ℕ)}
    (hP : P ∈ problem42Bases) (p : List ℕ) :
    (problem42PatternList P).contains p = decide (p ∈ P) := by
  rw [Bool.eq_iff_iff]
  simp [mem_problem42PatternList hP]

/-- The remaining cases have two zero-big-descent words and `n - 2` one-big-descent
words for `n ≥ 2`. The empty word and the singleton each contribute once. -/
private def caseRCoefficient (n k : ℕ) : ℕ :=
  if n ≤ 1 then if k = 0 then 1 else 0
  else remainingFrequency n k

/-- Explicit coefficient `[x^n t^k]` for Problem 4.2.
The layered coefficient sums the skew recurrence on the complemented basis at `k = 0`.
The skew recurrence uses permitted block sizes and adjacent-block weights. -/
def problem42Coefficient (P : Finset (List ℕ)) (n k : ℕ) : ℕ :=
  match problem42Case P with
  | .F => caseFDistribution (P : Set (List ℕ)) n k
  | .L => caseLCoefficient (problem42PatternList P) n k
  | .C => caseCCoefficient (decide ([3, 2, 1] ∈ P)) (decide ([1, 2, 3] ∈ P))
      (decide ([3, 1, 2] ∈ P)) (decide ([2, 3, 1] ∈ P)) n k
  | .R => caseRCoefficient n k

private theorem problem42_distribution_F {P : Finset (List ℕ)} (hP : P ∈ problem42Bases)
    (hcase : problem42Case P = .F) (n k : ℕ) :
    problem42Frequency P n k = problem42Coefficient P n k := by
  have ⟨hi, hd⟩ : [1, 2, 3] ∈ P ∧ [3, 2, 1] ∈ P := by
    simpa only [hcase] using problem42Case_spec P
  rw [problem42Coefficient, hcase]
  exact caseF_distribution (P : Set (List ℕ)) (mem_problem42Bases P |>.mp hP |>.1)
    hi hd (by simpa using (mem_problem42Bases P).mp hP |>.2) n k

private theorem problem42_distribution_L {P : Finset (List ℕ)} (hP : P ∈ problem42Bases)
    (hcase : problem42Case P = .L) (n k : ℕ) :
    problem42Frequency P n k = problem42Coefficient P n k := by
  have hspec := problem42Case_spec P
  rw [hcase] at hspec
  obtain ⟨h231, h312⟩ := hspec.2
  rw [problem42Coefficient, hcase,
    problem42Frequency_eq_list P (problem42PatternList P) (mem_problem42PatternList hP)]
  exact caseL_frequency_eq_coefficient n k _
    (problem42PatternList_classical P)
    ((mem_problem42PatternList hP _).mpr h231) ((mem_problem42PatternList hP _).mpr h312)

private theorem problem42_distribution_C {P : Finset (List ℕ)} (hP : P ∈ problem42Bases)
    (hcase : problem42Case P = .C) (n k : ℕ) :
    problem42Frequency P n k = problem42Coefficient P n k := by
  have hspec := problem42Case_spec P
  rw [hcase] at hspec
  obtain ⟨h132, h213⟩ := hspec.2.2
  rw [problem42Coefficient, hcase,
    problem42Frequency_eq_list P (problem42PatternList P) (mem_problem42PatternList hP)]
  simpa only [problem42PatternList_contains hP] using
    caseC_frequency_eq_coefficient n k _ (problem42PatternList_classical P)
      ((mem_problem42PatternList hP _).mpr h132) ((mem_problem42PatternList hP _).mpr h213)

/-- At length zero or one there is exactly one permutation, with zero big descents. -/
private theorem problem42Frequency_small {P : Finset (List ℕ)} (hP : P ∈ problem42Bases)
    {n : ℕ} (hn : n ≤ 1) (k : ℕ) :
    problem42Frequency P n k = if k = 0 then 1 else 0 := by
  rw [problem42Frequency_eq_list P (problem42PatternList P) (mem_problem42PatternList hP)]
  refine remainingFibre_ncard_small hn k _ ?_
  intro p hp
  have hperm := (mem_problem42Bases P).mp hP |>.1 p ((mem_problem42PatternList hP p).mp hp)
  have hlen : p.length = 3 := by simpa using hperm.length_eq
  exact hlen.ge

private theorem problem42_distribution_R {P : Finset (List ℕ)} (hP : P ∈ problem42Bases)
    (hcase : problem42Case P = .R) (n k : ℕ) :
    problem42Frequency P n k = problem42Coefficient P n k := by
  have hspec := problem42Case_spec P
  rw [hcase] at hspec
  obtain ⟨hmono, hlayered, hskew⟩ := hspec
  obtain ⟨hpatterns, hcard⟩ := (mem_problem42Bases P).mp hP
  rw [problem42Coefficient, hcase]
  exact remaining_case_R_ncard n k (P : Set (List ℕ)) hpatterns
    (by simpa using hcard) hmono hskew hlayered

/-- For every eligible forbidden set and every length and big-descent count,
`problem42Coefficient` gives the number of avoiders in the source fibre. -/
theorem problem42_distribution {P : Finset (List ℕ)} (hP : P ∈ problem42Bases) (n k : ℕ) :
    problem42Frequency P n k = problem42Coefficient P n k := by
  cases hcase : problem42Case P with
  | F => exact problem42_distribution_F hP hcase n k
  | L => exact problem42_distribution_L hP hcase n k
  | C => exact problem42_distribution_C hP hcase n k
  | R => exact problem42_distribution_R hP hcase n k

theorem problem42Coefficient_small {P : Finset (List ℕ)} (hP : P ∈ problem42Bases)
    {n : ℕ} (hn : n ≤ 1) (k : ℕ) :
    problem42Coefficient P n k = if k = 0 then 1 else 0 :=
  (problem42_distribution hP n k).symm.trans (problem42Frequency_small hP hn k)

/-- The coefficient theorem also applies directly to a set in the source domain. -/
theorem problem42_distribution_set (P : Set (List ℕ))
    (hP : ∀ p ∈ P, p.Perm (List.range' 1 3)) (hcard : 3 ≤ P.ncard) :
    ∃ Q ∈ problem42Bases, (Q : Set (List ℕ)) = P ∧
      ∀ n k, {w : List ℕ | w.Perm (List.range' 1 n) ∧
        (∀ p ∈ P, ¬ NonnestingDefs.Occurs p w) ∧
        w.consecutivePairs.countP (fun pair => decide (pair.2 + 1 < pair.1)) = k}.ncard =
          problem42Coefficient Q n k := by
  obtain ⟨Q, ⟨hQ, rfl⟩, _⟩ := problem42Basis_of_set P hP hcard
  exact ⟨Q, hQ, rfl, problem42_distribution hQ⟩

end D5.S3.Combinatorics.BigDescents
