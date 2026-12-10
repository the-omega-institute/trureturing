/- GID: D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5.S3.Quantum.AURICOmega.NativeClock.SharedPreparationReturns.minimax_experiment; instance=D5.S3.Quantum.AURICOmega.NativeClock.SharedPreparationReturns.observedRayReturnOne; result=D5.S3.Quantum.AURICOmega.NativeClock.SharedPreparationReturns.minimax_experiment
   digest: Two return bits from a shared hidden ray have an exact minimax depth test. -/

import D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The physical rates come from the reflection-memory histogram. At each depth,
fresh gates are conditionally independent given the shared preparation ray. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.SharedPreparationReturns

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

open Matrix
open D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns

private def rationalReturnOne {I J n : Type} [Fintype I] [Fintype J] [Fintype n]
    (counts : I → J → ℕ) (rotation : I → J → Matrix n n ℚ)
    (normalization : ℚ) (v : n → ℚ) : ℚ :=
  let A := weightedBlock counts rotation
  (1 + dotProduct v (((1 / 2 : ℚ) • (A + Aᵀ)) *ᵥ v)) / normalization

private theorem rationalReturnOne_cast {I J n : Type} [Fintype I] [Fintype J] [Fintype n]
    (counts : I → J → ℕ) (rotation : I → J → Matrix n n ℚ)
    (normalization : ℚ) (v : n → ℚ) :
    (rationalReturnOne counts rotation normalization v : ℝ) =
      rayReturn normalization v (oneStep (positiveMean counts rotation)) := by
  have mean_cast (i j : n) :
      ((weightedBlock counts rotation i j : ℚ) : ℝ) = positiveMean counts rotation i j := by
    unfold weightedBlock positiveMean
    push_cast
    rfl
  unfold rationalReturnOne rayReturn oneStep
  simp only [dotProduct, mulVec, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.transpose_apply, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
    Rat.cast_one, Rat.cast_ofNat, mean_cast]

def observedRayReturnOne : Fin 12 → ℚ :=
  ![4963/20000, 5017/20000, 4997/20000, 5023/20000, 5029/20000, 199/800, 4987/20000, 5011/20000, 5019/20000, 4963/20000, 4997/20000, 5019/20000]

set_option maxHeartbeats 2000000 in
private theorem rayReturnOne_of_table (i : Fin 12) :
    rayReturnOne i = (observedRayReturnOne i : ℝ) := by
  unfold rayReturnOne
  rw [← rationalReturnOne_cast]
  congr 1
  fin_cases i <;> decide +kernel

open scoped BigOperators

variable {ι : Type} [Fintype ι]

noncomputable def mean (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

noncomputable def likelihood (r : ℝ) (success : Bool) : ℝ :=
  if success then r else 1-r

noncomputable def jointLaw (r : ι → ℝ) (pair : Bool × Bool) : ℝ :=
  mean fun i => likelihood (r i) pair.1 * likelihood (r i) pair.2

noncomputable def agreement (r : ι → ℝ) : ℝ :=
  mean fun i => (r i)^2 + (1-r i)^2

private theorem mean_add (f g : ι → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

private theorem mean_sub (f g : ι → ℝ) :
    mean (fun i => f i - g i) = mean f - mean g := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

private theorem mean_const [Nonempty ι] (a : ℝ) : mean (fun _ : ι => a) = a := by
  have c : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι).ne'
  simp [mean, mul_div_cancel_left₀, c]

private theorem sum_jointLaw [Nonempty ι] (r : ι → ℝ) :
    (∑ b, jointLaw r b) = 1 := by
  simp only [jointLaw, Fintype.sum_prod_type, Fintype.sum_bool, likelihood, Bool.false_eq_true,
    ↓reduceIte, ← mean_add]
  convert mean_const (ι := ι) 1 using 1
  congr 1
  funext i
  ring

/-- With equal priors, the decoder's output is its conditional probability of choosing depth two. -/
noncomputable def success (r₁ r₂ : ι → ℝ) (decoder : Bool × Bool → ℝ) : ℝ :=
  (∑ b, ((1-decoder b) * jointLaw r₁ b + decoder b * jointLaw r₂ b)) / 2

noncomputable def disagreement (b : Bool × Bool) : ℝ := if b.1 = b.2 then 0 else 1

private theorem disagreement_success [Nonempty ι] (r₁ r₂ : ι → ℝ) :
    success r₁ r₂ disagreement = 1/2 - (agreement r₂ - agreement r₁)/2 := by
  have agrees (r : ι → ℝ) : jointLaw r (true,true) + jointLaw r (false,false) = agreement r := by
    unfold agreement
    simp only [jointLaw, likelihood, Bool.false_eq_true, ↓reduceIte, ← mean_add, pow_two]
  have total := sum_jointLaw r₂
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at total
  unfold success
  simp [Fintype.sum_prod_type, disagreement]
  linarith [agrees r₁, agrees r₂]

private theorem randomized_le_disagreement (r₁ r₂ : ι → ℝ) (decoder : Bool × Bool → ℝ)
    (valid : ∀ b, decoder b ∈ Set.Icc 0 1)
    (agrees : ∀ b : Bool × Bool, b.1 = b.2 → jointLaw r₂ b < jointLaw r₁ b)
    (differs : ∀ b : Bool × Bool, b.1 ≠ b.2 → jointLaw r₁ b < jointLaw r₂ b) :
    success r₁ r₂ decoder ≤ success r₁ r₂ disagreement ∧
    (success r₁ r₂ decoder = success r₁ r₂ disagreement → decoder = disagreement) := by
  let weight (d : Bool × Bool → ℝ) (b : Bool × Bool) :=
    (1-d b) * jointLaw r₁ b + d b * jointLaw r₂ b
  have better (b : Bool × Bool) : weight decoder b ≤ weight disagreement b := by
    by_cases agreement : b.1 = b.2
    · simp only [weight, disagreement, ite_eq_left agreement, sub_zero, one_mul, zero_mul,
        add_zero]
      have h := mul_nonneg (valid b).1 (sub_nonneg.mpr (agrees b agreement).le)
      linarith
    · simp only [weight, disagreement, ite_eq_right agreement, sub_self, zero_mul, one_mul,
        zero_add]
      have h := mul_nonneg (sub_nonneg.mpr (valid b).2) (sub_nonneg.mpr (differs b agreement).le)
      nlinarith
  change (∑ b, weight decoder b)/2 ≤ (∑ b, weight disagreement b)/2 ∧
    ((∑ b, weight decoder b)/2 = (∑ b, weight disagreement b)/2 → decoder = disagreement)
  refine ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => better b) (by norm_num), ?_⟩
  intro equal
  have sums : (∑ b, weight decoder b) = (∑ b, weight disagreement b) := by linarith
  have point := (Finset.sum_eq_sum_iff_of_le (fun b _ => better b)).1 sums
  funext b
  have weightsEqual := point b (Finset.mem_univ b)
  by_cases agreement : b.1 = b.2
  · simp only [weight, disagreement, ite_eq_left agreement, sub_zero, one_mul, zero_mul,
      add_zero] at weightsEqual ⊢
    have factor : decoder b * (jointLaw r₁ b - jointLaw r₂ b) = 0 := by linarith
    exact (mul_eq_zero.mp factor).resolve_right (sub_pos.mpr (agrees b agreement)).ne'
  · simp only [weight, disagreement, ite_eq_right agreement, sub_self, zero_mul, one_mul,
      zero_add] at weightsEqual ⊢
    have factor : (1-decoder b) * (jointLaw r₂ b - jointLaw r₁ b) = 0 := by linarith
    have h := (mul_eq_zero.mp factor).resolve_right (sub_pos.mpr (differs b agreement)).ne'
    linarith

/-- The four likelihood differences follow from the agreement and single-return changes. -/
private theorem jointLaw_change (r₁ r₂ : ι → ℝ) :
    let g := agreement r₂ - agreement r₁
    let m := mean r₂ - mean r₁
    jointLaw r₂ (true,true) - jointLaw r₁ (true,true) = g/2 + m ∧
    jointLaw r₂ (false,false) - jointLaw r₁ (false,false) = g/2 - m ∧
    jointLaw r₂ (true,false) - jointLaw r₁ (true,false) = -g/2 ∧
    jointLaw r₂ (false,true) - jointLaw r₁ (false,true) = -g/2 := by
  simp [jointLaw, agreement, likelihood]
  simp only [← mean_sub]
  constructor
  · have h : mean (fun i => r₂ i * r₂ i - r₁ i * r₁ i) +
        mean (fun i => r₂ i * r₂ i - r₁ i * r₁ i) =
        mean (fun i => r₂ i ^ 2 + (1-r₂ i)^2 - (r₁ i^2 + (1-r₁ i)^2)) +
          (mean (fun i => r₂ i-r₁ i) + mean (fun i => r₂ i-r₁ i)) := by
      simp only [← mean_add]
      congr 1
      funext i
      ring
    linarith
  constructor
  · have h : mean (fun i => (1-r₂ i) * (1-r₂ i) - (1-r₁ i) * (1-r₁ i)) +
        mean (fun i => (1-r₂ i) * (1-r₂ i) - (1-r₁ i) * (1-r₁ i)) +
        (mean (fun i => r₂ i-r₁ i) + mean (fun i => r₂ i-r₁ i)) =
        mean (fun i => r₂ i ^ 2 + (1-r₂ i)^2 - (r₁ i^2 + (1-r₁ i)^2)) := by
      simp only [← mean_add]
      congr 1
      funext i
      ring
    linarith
  constructor
  · have h : mean (fun i => r₂ i * (1-r₂ i) - r₁ i * (1-r₁ i)) +
        mean (fun i => r₂ i * (1-r₂ i) - r₁ i * (1-r₁ i)) +
        mean (fun i => r₂ i ^ 2 + (1-r₂ i)^2 - (r₁ i^2 + (1-r₁ i)^2)) = 0 := by
      simp only [← mean_add]
      convert (show mean (fun _ : ι => 0) = 0 by simp [mean]) using 1
      congr 1
      funext i
      ring
    simp only [mean_sub] at h ⊢
    linarith
  · have h : (fun i => (1-r₂ i) * r₂ i - (1-r₁ i) * r₁ i) =
        (fun i => r₂ i * (1-r₂ i) - r₁ i * (1-r₁ i)) := by
      funext i
      ring
    rw [h]
    have ident : mean (fun i => r₂ i * (1-r₂ i) - r₁ i * (1-r₁ i)) +
        mean (fun i => r₂ i * (1-r₂ i) - r₁ i * (1-r₁ i)) +
        mean (fun i => r₂ i ^ 2 + (1-r₂ i)^2 - (r₁ i^2 + (1-r₁ i)^2)) = 0 := by
      simp only [← mean_add]
      convert (show mean (fun _ : ι => 0) = 0 by simp [mean]) using 1
      congr 1
      funext i
      ring
    simp only [mean_sub] at ident ⊢
    linarith

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- An agreement rule is optimal in the worst case when its agreement gap is largest at the
chosen parameter and the individual likelihood comparisons agree with it there. -/
private theorem minimax_at_endpoint (r₁ : ι → ℝ) (r₂ : ℝ → ι → ℝ) (c₀ : ℝ)
    (gmax : ∀ c ∈ Set.Icc (-1 : ℝ) 1, agreement (r₂ c) ≤ agreement (r₂ c₀))
    (sign : (agreement (r₂ c₀) - agreement r₁) / 2 +
      |mean (r₂ c₀) - mean r₁| < 0) :
    (∀ c ∈ Set.Icc (-1 : ℝ) 1, success r₁ (r₂ c₀) disagreement ≤
      success r₁ (r₂ c) disagreement) ∧
    ∀ decoder : Bool × Bool → ℝ, (∀ b, decoder b ∈ Set.Icc 0 1) →
      success r₁ (r₂ c₀) decoder ≤ success r₁ (r₂ c₀) disagreement ∧
      (success r₁ (r₂ c₀) decoder = success r₁ (r₂ c₀) disagreement →
        decoder = disagreement) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rw [disagreement_success, disagreement_success]
    linarith [gmax c hc]
  · intro decoder hd
    have change := jointLaw_change r₁ (r₂ c₀)
    dsimp only at change
    have u := le_abs_self (mean (r₂ c₀) - mean r₁)
    have v := neg_le_abs (mean (r₂ c₀) - mean r₁)
    apply randomized_le_disagreement r₁ (r₂ c₀) decoder hd
    · rintro ⟨x,y⟩ h
      change x = y at h
      subst y
      cases x
      · linarith [change.2.1]
      · linarith [change.1]
    · rintro ⟨x,y⟩ h
      change x ≠ y at h
      cases x <;> cases y <;> try contradiction
      · linarith [change.2.2.2, abs_nonneg (mean (r₂ c₀) - mean r₁)]
      · linarith [change.2.2.1, abs_nonneg (mean (r₂ c₀) - mean r₁)]

private theorem agreement_polynomial_increasing :
    StrictMonoOn
      (fun c : ℝ => (-492295796373 + 363792263614*c + 6503951*c^2) /
        60000000000000000) (Set.Icc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  have factor : 0 < 363792263614 + 6503951*(x+y) := by linarith [hx.1, hy.1]
  apply (div_lt_div_iff_of_pos_right (by norm_num)).2
  nlinarith [mul_pos (sub_pos.mpr hxy) factor]

private def base (i : Fin 12) : ℚ := observedRayReturnOne i

private def zeroRate (i : Fin 12) : ℚ := base i + (observedCertificate.ray i).intercept

private def slope (i : Fin 12) : ℚ := (observedCertificate.ray i).slope

private def twoRate (c : ℚ) (i : Fin 12) : ℚ := zeroRate i + c * slope i

private theorem rayTwo_affine (c : ℝ) (i : Fin 12) :
    rayReturnTwo c i = (zeroRate i : ℝ) + c * (slope i : ℝ) := by
  have h := rayGap_of_table c i
  rw [rayReturnOne_of_table] at h
  simp only [zeroRate, base, slope, observedCertificate, Rat.cast_add,
    Rat.cast_neg]
  unfold difference at h
  linarith

private theorem rayTwo_cast (c : ℚ) (i : Fin 12) :
    rayReturnTwo (c : ℝ) i = (twoRate c i : ℝ) := by
  rw [rayTwo_affine]
  push_cast [twoRate]
  rfl

private def g₀ (i : Fin 12) : ℚ :=
  2 * (zeroRate i ^ 2 - base i ^ 2) - 2 * (zeroRate i - base i)
private def g₁ (i : Fin 12) : ℚ := (4 * zeroRate i - 2) * slope i
private def g₂ (i : Fin 12) : ℚ := 2 * slope i ^ 2

private theorem mean_g₀ : (∑ i, g₀ i) / 12 = -164098598791/20000000000000000 := by
  decide +kernel
private theorem mean_g₁ : (∑ i, g₁ i) / 12 = 181896131807/30000000000000000 := by
  decide +kernel
private theorem mean_g₂ : (∑ i, g₂ i) / 12 = 6503951/60000000000000000 := by
  decide +kernel

private theorem mean_rat (f : Fin 12 → ℚ) (a : ℚ) (h : (∑ i, f i) / 12 = a) :
    mean (fun i => (f i : ℝ)) = (a : ℝ) := by
  have hc := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at hc
  simpa [mean] using hc

theorem agreement_gap (c : ℝ) :
    agreement (rayReturnTwo c) - agreement rayReturnOne =
      (-492295796373 + 363792263614*c + 6503951*c^2) / 60000000000000000 := by
  have expansion (i : Fin 12) :
      ((rayReturnTwo c i)^2 + (1-rayReturnTwo c i)^2) -
        ((rayReturnOne i)^2 + (1-rayReturnOne i)^2) =
        (g₀ i : ℝ) + c * (g₁ i : ℝ) + c^2 * (g₂ i : ℝ) := by
    rw [rayTwo_affine, rayReturnOne_of_table]
    push_cast [g₀, g₁, g₂, base]
    ring
  unfold agreement
  unfold mean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp only [expansion, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  have h₀ := mean_rat g₀ _ mean_g₀
  have h₁ := mean_rat g₁ _ mean_g₁
  have h₂ := mean_rat g₂ _ mean_g₂
  norm_num [mean] at h₀ h₁ h₂
  norm_num
  rw [h₀, h₁, h₂]
  ring

private theorem mean_change (c : ℝ) :
    mean (rayReturnTwo c) - mean rayReturnOne = (1705 - 1819*c) / 300000000 := by
  rw [← ray_mean_difference]
  simp [mean, rayMeanDifference, Finset.sum_sub_distrib, sub_div]

theorem minimax_experiment :
    success rayReturnOne (rayReturnTwo 1) disagreement =
      1/2 + 5354042867/5000000000000000 ∧
    (∀ c ∈ Set.Icc (-1 : ℝ) 1, 1/2 + 5354042867/5000000000000000 ≤
      success rayReturnOne (rayReturnTwo c) disagreement) ∧
    ∀ decoder : Bool × Bool → ℝ, (∀ b, decoder b ∈ Set.Icc 0 1) →
      success rayReturnOne (rayReturnTwo 1) decoder ≤ 1/2 + 5354042867/5000000000000000 ∧
      (success rayReturnOne (rayReturnTwo 1) decoder = 1/2 + 5354042867/5000000000000000 →
        decoder = disagreement) := by
  have attained : success rayReturnOne (rayReturnTwo 1) disagreement =
      1/2 + 5354042867/5000000000000000 := by
    rw [disagreement_success, agreement_gap]
    norm_num
  have h := minimax_at_endpoint rayReturnOne rayReturnTwo 1
    (by
      intro c hc
      apply sub_le_sub_iff_right (agreement rayReturnOne) |>.mp
      rw [agreement_gap, agreement_gap]
      exact agreement_polynomial_increasing.monotoneOn hc (by norm_num) hc.2)
    (by rw [agreement_gap, mean_change]; norm_num)
  rw [attained] at h
  exact ⟨attained, h⟩

def cancellation : ℚ := 1705/1819

private theorem mean_base : (∑ i, base i) / 12 = (1 : ℚ) / 4 := by decide +kernel

theorem mean_at_cancellation :
    mean rayReturnOne = 1/4 ∧ mean (rayReturnTwo (cancellation : ℝ)) = 1/4 := by
  have one : mean rayReturnOne = 1/4 := by
    have h : (fun i => rayReturnOne i) = fun i => (base i : ℝ) :=
      funext rayReturnOne_of_table
    rw [show rayReturnOne = fun i => (base i : ℝ) from h]
    simpa using mean_rat base _ mean_base
  have two := mean_change (cancellation : ℝ)
  norm_num [one, cancellation] at two
  refine ⟨one, ?_⟩
  norm_num [cancellation]
  linarith

private theorem second_moment_checked :
    (∑ i, ((twoRate cancellation i)^2 - (base i)^2)) / 12 =
        (-41717226411968879 : ℚ) / 33087610000000000000000 := by decide +kernel

theorem shared_pair_second_moment :
    jointLaw (rayReturnTwo (cancellation : ℝ)) (true,true) -
      jointLaw rayReturnOne (true,true) =
        -41717226411968879 / 33087610000000000000000 := by
  have h := mean_rat (fun i => (twoRate cancellation i)^2 - (base i)^2) _
    second_moment_checked
  push_cast at h
  simp only [jointLaw, likelihood, ↓reduceIte, rayTwo_cast, rayReturnOne_of_table, mean,
    ← sub_div, ← Finset.sum_sub_distrib, ← pow_two]
  simpa [base, mean] using h

noncomputable def redrawLaw {n : ℕ} (r : Fin 12 → ℝ) (reports : Fin n → Bool) : ℝ :=
  ∏ k, mean fun i => likelihood (r i) (reports k)

theorem redraw_equal_at_cancellation {n : ℕ} (reports : Fin n → Bool) :
    redrawLaw rayReturnOne reports =
      redrawLaw (rayReturnTwo (cancellation : ℝ)) reports := by
  apply Finset.prod_congr rfl
  intro k _
  have h := mean_at_cancellation
  cases reports k
  · simp only [likelihood, Bool.false_eq_true, ↓reduceIte, mean, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div]
    change 12 / 12 - mean rayReturnOne = 12 / 12 - mean (rayReturnTwo (cancellation : ℝ))
    rw [h.1, h.2]
  · simpa [likelihood] using h.1.trans h.2.symm

def separation : ℚ := 1584953/11368750000

private theorem separation_checked :
    ∀ i j, separation ≤ |base i - twoRate cancellation j| := by decide +kernel

private theorem separated_at_cancellation (i j : Fin 12) :
    (0 : ℝ) < (separation : ℝ) ∧
      (separation : ℝ) ≤ |rayReturnOne i - rayReturnTwo (cancellation : ℝ) j| := by
  constructor
  · norm_num [separation]
  · rw [rayReturnOne_of_table, rayTwo_cast]
    exact_mod_cast separation_checked i j

noncomputable def frequency {Ω : Type} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k, X k ω

/-- Choose depth two when some depth-two rate lies strictly closer than every
depth-one rate. For a finite rate set this compares the two minimum distances. -/
noncomputable def chooseTwo {ι : Type} (r₁ r₂ : ι → ℝ) (y : ℝ) : Bool := by
  classical
  exact if ∃ j, ∀ i, |y - r₂ j| < |y - r₁ i| then true else false

private theorem correctOne {ι : Type} (r₁ r₂ : ι → ℝ) {δ y : ℝ}
    (gap : ∀ i j, δ ≤ |r₁ i - r₂ j|) (i : ι)
    (close : |y - r₁ i| < δ / 2) : chooseTwo r₁ r₂ y = false := by
  classical
  have notCloser : ¬ ∃ j, ∀ k, |y - r₂ j| < |y - r₁ k| := by
    rintro ⟨j, nearer⟩
    have triangle : |r₁ i - r₂ j| ≤ |y - r₁ i| + |y - r₂ j| := by
      simpa only [abs_sub_comm (r₁ i) y] using abs_sub_le (r₁ i) y (r₂ j)
    linarith [gap i j, nearer i]
  simp [chooseTwo, notCloser]

private theorem correctTwo {ι : Type} (r₁ r₂ : ι → ℝ) {δ y : ℝ}
    (gap : ∀ i j, δ ≤ |r₁ i - r₂ j|) (j : ι)
    (close : |y - r₂ j| < δ / 2) : chooseTwo r₁ r₂ y = true := by
  classical
  have nearer : ∀ i, |y - r₂ j| < |y - r₁ i| := by
    intro i
    have triangle : |r₁ i - r₂ j| ≤ |y - r₁ i| + |y - r₂ j| := by
      simpa only [abs_sub_comm (r₁ i) y] using abs_sub_le (r₁ i) y (r₂ j)
    linarith [gap i j]
  simp [chooseTwo, show ∃ k, ∀ i, |y - r₂ k| < |y - r₁ i| from ⟨j, nearer⟩]

private theorem frequency_deviation {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (r δ : ℝ) (hδ : 0 < δ)
    (meas : ∀ k, AEMeasurable (X k) μ)
    (bounded : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (sameMean : ∀ k, μ[X k] = r)
    (independent : Pairwise fun i j => X i ⟂ᵢ[μ] X j) :
    μ {ω | δ / 2 ≤ |frequency X ω - r|} ≤ ENNReal.ofReal (1 / ((n : ℝ) * δ^2)) := by
  have positive : (0 : ℝ) < n := by exact_mod_cast hn
  have nonzero := positive.ne'
  have hX (k : Fin n) : MemLp (X k) 2 μ :=
    memLp_of_bounded (bounded k) (meas k).aestronglyMeasurable 2
  let S : Ω → ℝ := ∑ k, X k
  have hS : MemLp S 2 μ := memLp_finsetSum' _ fun k _ => hX k
  have freq : frequency X = (n : ℝ)⁻¹ • S := by
    ext ω
    simp [frequency, S, Finset.sum_apply]
  have meanFreq : μ[frequency X] = r := by
    rw [freq]
    change (∫ ω, (n : ℝ)⁻¹ * S ω ∂μ) = r
    rw [integral_const_mul]
    have meanS : μ[S] = ∑ k, μ[X k] := by
      unfold S
      simp only [Finset.sum_apply]
      exact integral_finsetSum _ fun k _ => (hX k).integrable (by norm_num)
    rw [meanS]
    simp [sameMean, nonzero]
  have varianceSum : variance S μ ≤ (n : ℝ) * (1 / 4) := by
    unfold S
    rw [IndepFun.variance_sum (fun k _ => hX k) (fun _ _ _ _ hij => independent hij)]
    calc
      _ ≤ ∑ _k : Fin n, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun k _ => by
          have h := variance_le_sq_of_bounded (bounded k) (meas k)
          norm_num at h ⊢
          exact h
      _ = _ := by simp
  have varianceFreq : variance (frequency X) μ ≤ 1 / (4 * (n : ℝ)) := by
    rw [freq]
    change variance (fun ω => (n : ℝ)⁻¹ * S ω) μ ≤ _
    rw [variance_const_mul]
    calc
      _ ≤ ((n : ℝ)⁻¹)^2 * ((n : ℝ) * (1 / 4)) :=
        mul_le_mul_of_nonneg_left varianceSum (sq_nonneg _)
      _ = _ := by field_simp
  have hfreq : MemLp (frequency X) 2 μ := by
    rw [freq]
    exact hS.const_smul _
  have h := meas_ge_le_variance_div_sq hfreq (show 0 < δ / 2 by positivity)
  rw [meanFreq] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (1 / (4 * (n : ℝ))) / (δ / 2)^2 :=
      div_le_div_of_nonneg_right varianceFreq (sq_nonneg _)
    _ = _ := by field_simp [hδ.ne']; norm_num

/-- At either depth the same rule has conditional error at most the inverse sample size
times the inverse square of the cross-depth separation. -/
private theorem error_le {ι Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (r₁ r₂ : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (gap : ∀ i j, δ ≤ |r₁ i - r₂ j|)
    (meas : ∀ k, AEMeasurable (X k) μ)
    (bounded : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (independent : Pairwise fun i j => X i ⟂ᵢ[μ] X j) (i : ι) :
    ((∀ k, μ[X k] = r₁ i) →
      μ {ω | chooseTwo r₁ r₂ (frequency X ω) ≠ false} ≤
        ENNReal.ofReal (1 / ((n : ℝ) * δ^2))) ∧
    ((∀ k, μ[X k] = r₂ i) →
      μ {ω | chooseTwo r₁ r₂ (frequency X ω) ≠ true} ≤
        ENNReal.ofReal (1 / ((n : ℝ) * δ^2))) := by
  constructor <;> intro means
  · refine (measure_mono ?_).trans
      (frequency_deviation μ hn X (r₁ i) δ hδ meas bounded means independent)
    intro ω hω
    exact le_of_not_gt (fun close => hω (correctOne r₁ r₂ gap i close))
  · refine (measure_mono ?_).trans
      (frequency_deviation μ hn X (r₂ i) δ hδ meas bounded means independent)
    intro ω hω
    exact le_of_not_gt (fun close => hω (correctTwo r₁ r₂ gap i close))

/-- The agreement gap is strictly increasing and strictly negative on the physical interval. -/
theorem agreement_gap_increases :
    StrictMonoOn (fun c => agreement (rayReturnTwo c) - agreement rayReturnOne)
      (Set.Icc (-1 : ℝ) 1) ∧
    ∀ c ∈ Set.Icc (-1 : ℝ) 1, agreement (rayReturnTwo c) < agreement rayReturnOne := by
  have monotone : StrictMonoOn (fun c => agreement (rayReturnTwo c) - agreement rayReturnOne)
      (Set.Icc (-1 : ℝ) 1) := by
    intro a ha b hb hab
    change agreement (rayReturnTwo a) - agreement rayReturnOne <
      agreement (rayReturnTwo b) - agreement rayReturnOne
    rw [agreement_gap, agreement_gap]
    exact agreement_polynomial_increasing ha hb hab
  refine ⟨monotone, fun c hc => sub_neg.mp ?_⟩
  have upper := monotone.monotoneOn hc (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num) hc.2
  rw [agreement_gap 1] at upper
  norm_num at upper
  linarith

private noncomputable def singleSuccess (r₁ r₂ : Fin 12 → ℝ) (decoder : Bool → ℝ) : ℝ :=
  (∑ b, ((1-decoder b) * mean (fun i => likelihood (r₁ i) b) +
    decoder b * mean (fun i => likelihood (r₂ i) b))) / 2

private theorem likelihood_false_mean (r : Fin 12 → ℝ) :
    mean (fun i => likelihood (r i) false) = 1 - mean r := by
  simp [likelihood, mean, Finset.sum_sub_distrib, sub_div]

/-- The best worst-case success with a single unlabelled report is exactly one half. -/
theorem single_return_minimax :
    (∀ c : ℝ, singleSuccess rayReturnOne (rayReturnTwo c) (fun _ => 0) = 1/2) ∧
    (∀ decoder : Bool → ℝ, singleSuccess rayReturnOne (rayReturnTwo (cancellation : ℝ))
      decoder = 1/2) := by
  refine ⟨?_, ?_⟩
  · intro c
    unfold singleSuccess
    rw [Fintype.sum_bool, likelihood_false_mean]
    simp [likelihood]
  · intro decoder
    unfold singleSuccess
    rw [Fintype.sum_bool, likelihood_false_mean, likelihood_false_mean]
    simp only [likelihood, ↓reduceIte, mean_at_cancellation.1, mean_at_cancellation.2]
    ring

theorem separation_is_minimum :
    IsLeast (Set.range (fun ij : Fin 12 × Fin 12 =>
      |rayReturnOne ij.1 - rayReturnTwo (cancellation : ℝ) ij.2|)) (separation : ℝ) := by
  refine ⟨⟨(2, 2), ?_⟩, ?_⟩
  · change |rayReturnOne 2 - rayReturnTwo (cancellation : ℝ) 2| = (separation : ℝ)
    rw [rayReturnOne_of_table, rayTwo_cast]
    exact_mod_cast (show |base 2 - twoRate cancellation 2| = separation by decide +kernel)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact (separated_at_cancellation i j).2

private theorem base_valid (i : Fin 12) : base i ∈ Set.Icc 0 1 := by
  fin_cases i <;> decide +kernel

private theorem endpoint_valid (i : Fin 12) :
    twoRate (-1) i ∈ Set.Icc 0 1 ∧ twoRate 1 i ∈ Set.Icc 0 1 := by
  fin_cases i <;> decide +kernel

theorem physical_rates (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) (i : Fin 12) :
    rayReturnOne i ∈ Set.Icc 0 1 ∧ rayReturnTwo c i ∈ Set.Icc 0 1 := by
  constructor
  · rw [rayReturnOne_of_table]
    exact ⟨by exact_mod_cast (base_valid i).1, by exact_mod_cast (base_valid i).2⟩
  · have lo : rayReturnTwo (-1) i ∈ Set.Icc 0 1 := by
      have e : rayReturnTwo (-1) i = (twoRate (-1) i : ℝ) := by
        simpa using rayTwo_cast (-1) i
      rw [e]
      exact ⟨by exact_mod_cast (endpoint_valid i).1.1, by exact_mod_cast (endpoint_valid i).1.2⟩
    have hi : rayReturnTwo 1 i ∈ Set.Icc 0 1 := by
      have e : rayReturnTwo 1 i = (twoRate 1 i : ℝ) := by
        simpa only [Rat.cast_one] using rayTwo_cast 1 i
      rw [e]
      exact ⟨by exact_mod_cast (endpoint_valid i).2.1, by exact_mod_cast (endpoint_valid i).2.2⟩
    have blend : rayReturnTwo c i =
        ((1-c)/2) * rayReturnTwo (-1) i + ((1+c)/2) * rayReturnTwo 1 i := by
      simp only [rayTwo_affine]
      ring
    have ha : 0 ≤ (1-c)/2 := by linarith [hc.2]
    have hb : 0 ≤ (1+c)/2 := by linarith [hc.1]
    rw [blend]
    refine ⟨add_nonneg (mul_nonneg ha lo.1) (mul_nonneg hb hi.1), ?_⟩
    have h₀ := mul_le_mul_of_nonneg_left lo.2 ha
    have h₁ := mul_le_mul_of_nonneg_left hi.2 hb
    linarith

open Filter in
private theorem inverse_sample_bound_tends_to_zero :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) * (separation : ℝ)^2)) atTop (𝓝 0) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa only [one_div, _root_.mul_inv_rev, mul_comm, zero_mul] using
    h.mul_const ((separation : ℝ)^2)⁻¹

/-- Conditional on any shared ray at the cancellation correlation, the empirical-frequency
rule has the same vanishing error bound at either depth. -/
theorem repeated_error_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (meas : ∀ k, AEMeasurable (X k) μ)
    (bounded : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (independent : Pairwise fun i j => X i ⟂ᵢ[μ] X j) (i : Fin 12) :
    ((∀ k, μ[X k] = rayReturnOne i) →
      μ {ω | chooseTwo rayReturnOne (rayReturnTwo (cancellation : ℝ)) (frequency X ω) ≠ false} ≤
        ENNReal.ofReal (1 / ((n : ℝ) * (separation : ℝ)^2))) ∧
    ((∀ k, μ[X k] = rayReturnTwo (cancellation : ℝ) i) →
      μ {ω | chooseTwo rayReturnOne (rayReturnTwo (cancellation : ℝ)) (frequency X ω) ≠ true} ≤
        ENNReal.ofReal (1 / ((n : ℝ) * (separation : ℝ)^2))) :=
  error_le μ hn X rayReturnOne (rayReturnTwo (cancellation : ℝ)) separation
    (separated_at_cancellation 0 0).1 (fun a b => (separated_at_cancellation a b).2)
    meas bounded independent i

/-- With the preparation held at a fixed hidden ray, the actual error probability
of nearest-rate testing tends to zero at either depth. -/
theorem repeated_error_tends_to_zero {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (i : Fin 12) (depth : Bool)
    (X : (n : ℕ) → Fin n → Ω → ℝ)
    (meas : ∀ n k, AEMeasurable (X n k) μ)
    (bounded : ∀ n k, ∀ᵐ ω ∂μ, X n k ω ∈ Set.Icc (0 : ℝ) 1)
    (independent : ∀ n, Pairwise fun i j => X n i ⟂ᵢ[μ] X n j)
    (rates : ∀ n k, μ[X n k] =
      if depth then rayReturnTwo (cancellation : ℝ) i else rayReturnOne i) :
    Filter.Tendsto (fun n => μ {ω | chooseTwo rayReturnOne
      (rayReturnTwo (cancellation : ℝ)) (frequency (X n) ω) ≠ depth})
      Filter.atTop (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp inverse_sample_bound_tends_to_zero
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Filter.Eventually.of_forall (fun _ => zero_le)) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  have errors := repeated_error_le μ hn (X n) (meas n) (bounded n) (independent n) i
  cases depth
  · exact errors.1 (fun k => by simpa using rates n k)
  · exact errors.2 (fun k => by simpa using rates n k)

end D5.S3.Quantum.AURICOmega.NativeClock.SharedPreparationReturns
