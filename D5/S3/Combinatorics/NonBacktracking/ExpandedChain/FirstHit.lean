/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First-step uniqueness and convergence of finite-path first-hit means. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Fundamental
import D5.S3.Estimation.SequentialDecisionRisk.FiniteMarkovEverHit

/-! # First hitting times of finite Markov chains -/

open Matrix Relation Filter
open scoped Topology
open D5.S3.Estimation.SequentialDecisionRisk.FiniteMarkovEverHit

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The first-step equations with a zero boundary value at the target. -/
def IsFirstHit (P : Matrix S S ℝ) (t : S) (h : S → ℝ) : Prop :=
  ∀ a, h a = if a = t then 0 else 1 + (P *ᵥ h) a

/-- Censor the first visit to the target at the number of available transitions.
Time zero is included. -/
def firstVisit (t : S) : (n : ℕ) → S → Future S n → ℕ
  | 0 => fun _ _ => 0
  | n + 1 => fun a p => if a = t then 0 else firstVisit t n p.1 p.2 + 1

/-- Mean of the censored first visit under the product weights of finite paths. -/
noncomputable def truncatedFirstHit (P : Matrix S S ℝ) (t : S) (n : ℕ) (a : S) : ℝ :=
  ∑ p, futureMass P n a p * (firstVisit t n a p : ℝ)

/-- The mean first hitting time as the supremum of finite censored means. -/
noncomputable def firstHit (P : Matrix S S ℝ) (t a : S) : ℝ :=
  ⨆ n, truncatedFirstHit P t n a

private theorem truncated_zero (P : Matrix S S ℝ) (t a : S) :
    truncatedFirstHit P t 0 a = 0 := by
  simp [truncatedFirstHit, firstVisit]

theorem truncated_succ {P : Matrix S S ℝ} (hrow : P ∈ rowStochastic ℝ S)
    (t : S) (n : ℕ) (a : S) :
    truncatedFirstHit P t (n + 1) a =
      if a = t then 0 else 1 + (P *ᵥ truncatedFirstHit P t n) a := by
  by_cases h : a = t
  · simp [truncatedFirstHit, firstVisit, h]
  · rw [ite_eq_right h]
    change (∑ p : S × Future S n,
      (P a p.1 * futureMass P n p.1 p.2) * (firstVisit t (n + 1) a p : ℝ)) = _
    simp only [firstVisit, ite_eq_right h, Nat.cast_add, Nat.cast_one, Fintype.sum_prod_type,
      mul_assoc, ← Finset.mul_sum, mul_add, mul_one,
      Finset.sum_add_distrib, future_mass_sum P (sum_row_of_mem_rowStochastic hrow),
      sum_row_of_mem_rowStochastic hrow, Matrix.mulVec, dotProduct, truncatedFirstHit]
    exact add_comm _ _

/-- A first-step solution with zero boundary is unique if all states can reach
the target by positive transitions. -/
theorem first_hit_unique {P : Matrix S S ℝ} (hrow : P ∈ rowStochastic ℝ S) {t : S}
    (hreach : ∀ a, ReflTransGen (fun b c => 0 < P b c) a t)
    {f g : S → ℝ} (hf : IsFirstHit P t f) (hg : IsFirstHit P t g) : f = g := by
  suffices compare : ∀ {f g : S → ℝ}, IsFirstHit P t f → IsFirstHit P t g → f ≤ g by
    exact le_antisymm (compare hf hg) (compare hg hf)
  clear hf hg f g
  intro f g hf hg a
  let d := f - g
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ d ⟨t, Finset.mem_univ _⟩
  have hzero : d t = 0 := by
    change f t - g t = 0
    rw [hf t, hg t]
    simp
  have havg (c : S) (hc : c ≠ t) : (P *ᵥ d) c = d c := by
    have hfc := hf c
    have hgc := hg c
    rw [ite_eq_right hc] at hfc hgc
    simp only [d, mulVec_sub, Pi.sub_apply]
    linarith
  have hmax (c : S) : d c ≤ d b := hb c (Finset.mem_univ c)
  have hcarry (c : S) (hc : ReflTransGen (fun u v => 0 < P u v) b c) :
      d c = d b ∨ d t = d b := by
    induction hc with
    | refl => exact Or.inl rfl
    | @tail c e _ hce ih =>
      rcases ih with hcb | ht
      · by_cases hct : c = t
        · exact Or.inr (hct ▸ hcb)
        · exact Or.inl ((eq_of_positive_of_maximum hrow
            (fun j => (hmax j).trans_eq hcb.symm) (havg c hct) hce).trans hcb)
      · exact Or.inr ht
  have hbt := (hcarry t (hreach b)).elim id id
  have hda := hmax a
  rw [← hbt, hzero] at hda
  exact sub_nonpos.mp hda

/-- A first-step solution is the actual finite-path first-hit mean, with convergence
of the expectations of the censored waiting times. -/
theorem first_hit_of_solution {P : Matrix S S ℝ} (hrow : P ∈ rowStochastic ℝ S) {t : S}
    (hreach : ∀ a, ReflTransGen (fun b c => 0 < P b c) a t)
    {h : S → ℝ} (hh : IsFirstHit P t h) :
    firstHit P t = h ∧ ∀ a, Tendsto (fun n => truncatedFirstHit P t n a) atTop (𝓝 (h a)) := by
  have hnonneg (a : S) : 0 ≤ h a := by
    obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ h ⟨a, Finset.mem_univ _⟩
    apply le_trans _ (hb a (Finset.mem_univ a))
    by_cases hbt : b = t
    · rw [hh b, ite_eq_left hbt]
    · have havg : h b ≤ (P *ᵥ h) b := by
        calc
          h b = ∑ c, P b c * h b := by rw [← Finset.sum_mul,
            sum_row_of_mem_rowStochastic hrow, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun c _ =>
            mul_le_mul_of_nonneg_left (hb c (Finset.mem_univ c)) (hrow.1 b c))
      have heq := hh b
      rw [ite_eq_right hbt] at heq
      linarith
  have hmonoMul {f g : S → ℝ} (hfg : ∀ b, f b ≤ g b) (a : S) :
      (P *ᵥ f) a ≤ (P *ᵥ g) a :=
    Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hfg b) (hrow.1 a b))
  have hmono : ∀ n a, truncatedFirstHit P t n a ≤ truncatedFirstHit P t (n + 1) a := by
    intro n
    induction n with
    | zero =>
      intro a
      rw [truncated_zero, truncated_succ hrow]
      split
      · exact le_rfl
      · simp [Matrix.mulVec, dotProduct, truncated_zero]
    | succ n ih =>
      intro a
      rw [truncated_succ hrow t (n + 1), truncated_succ hrow t n]
      split
      · exact le_rfl
      · exact add_le_add_right (hmonoMul ih a) 1
  have hbound : ∀ n a, truncatedFirstHit P t n a ≤ h a := by
    intro n
    induction n with
    | zero => intro a; simpa [truncated_zero] using hnonneg a
    | succ n ih =>
      intro a
      rw [truncated_succ hrow, hh a]
      split
      · exact le_rfl
      · exact add_le_add_right (hmonoMul ih a) 1
  have ht (a : S) : Tendsto (fun n => truncatedFirstHit P t n a) atTop (𝓝 (firstHit P t a)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => hmono n a))
      ⟨h a, fun _ ⟨n, hn⟩ => hn ▸ hbound n a⟩
  have hsol : IsFirstHit P t (firstHit P t) := by
    intro a
    have hshift : Tendsto (fun n => truncatedFirstHit P t (n + 1) a) atTop
        (𝓝 (firstHit P t a)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (ht a)
    simp_rw [truncated_succ hrow] at hshift
    by_cases ha : a = t
    · simp only [ite_eq_left ha] at hshift ⊢
      exact tendsto_nhds_unique hshift tendsto_const_nhds
    · simp only [ite_eq_right ha] at hshift ⊢
      have hs := tendsto_finsetSum Finset.univ (fun b (_ : b ∈ Finset.univ) =>
        (ht b).const_mul (P a b))
      exact tendsto_nhds_unique hshift (hs.const_add 1)
  have heq := first_hit_unique hrow hreach hsol hh
  exact ⟨heq, fun a => heq ▸ ht a⟩

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain
