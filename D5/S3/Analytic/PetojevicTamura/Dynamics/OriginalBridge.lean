/- GID: D5/S3/Analytic/PetojevicTamura/Dynamics/OriginalBridge
   generality: G
   mirror-B: D5/B/S3/Analytic/PetojevicTamura/Dynamics/OriginalBridge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform survival tail on the signed relation chain. -/

module

public import D5.S3.Analytic.PetojevicTamura.Dynamics.UniformCoalescence
import D5.S3.Analytic.PetojevicTamura.Dynamics.OriginalBridge.Transitions
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Survival on the signed relation chain

A level barrier bounds the time to a finite target. A common absorption bound
on that target and a renewal estimate give the signed-state tail needed for
Petojević–Tamura, arXiv:2611.39424v1, §§11.3–12.1.
-/

public section

namespace PetojevicTamura.OriginalBridge

open UniformCoalescence
open scoped BigOperators

/-- A finite-horizon comparison from a potential with unit drift outside a target and barrier. -/
private theorem avoid_le_of_potential (F U : PairState → Prop) [DecidablePred F]
    (V : PairState → ℝ) (B : ℝ) (hB : 0 ≤ B) (hV : ∀ s, 0 ≤ V s)
    (hU : ∀ s, U s → B ≤ V s)
    (hstep : ∀ s, ¬ F s → ¬ U s →
      1 + (V (step s false) + V (step s true)) / 2 ≤ V s)
    (n : ℕ) (s : PairState) : min (n : ℝ) B * avoid F n s ≤ V s := by
  have havoid (t : ℕ) (x : PairState) : avoid F t x ≤ 1 := by
    induction t generalizing x with
    | zero => simp only [avoid]; split <;> norm_num
    | succ t ih =>
      simp only [avoid]
      split
      · norm_num
      · linarith [ih (step x false), ih (step x true)]
  induction n generalizing s with
  | zero => simpa [min_eq_left hB] using hV s
  | succ n ih =>
    by_cases hf : F s
    · simpa [avoid, hf] using hV s
    by_cases hu : U s
    · refine (mul_le_of_le_one_right (by positivity) (havoid _ _)).trans ?_
      exact (min_le_right _ _).trans (hU s hu)
    have havg : avoid F (n + 1) s ≤ 1 := havoid _ _
    have key : min ((n + 1 : ℕ) : ℝ) B ≤ min (n : ℝ) B + 1 := by
      push_cast
      rcases le_total B (n : ℝ) with h | h
      · rw [min_eq_right h]
        linarith [min_le_right ((n : ℝ) + 1) B]
      · rw [min_eq_left h]
        exact min_le_left _ _
    have hnonneg (m : ℕ) (s : PairState) : 0 ≤ avoid F m s := by
      induction m generalizing s with
      | zero => simp only [avoid]; split <;> norm_num
      | succ m ih =>
        simp only [avoid]
        split
        · exact le_rfl
        · exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
    have h₀ := ih (step s false)
    have h₁ := ih (step s true)
    have hcost := hstep s hf hu
    calc
      _ ≤ (min (n : ℝ) B + 1) * avoid F (n + 1) s :=
        mul_le_mul_of_nonneg_right key (hnonneg _ _)
      _ ≤ V s := by
        rw [add_mul, one_mul]
        simp only [avoid, hf, ite_false] at havg ⊢
        linarith only [havg, h₀, h₁, hcost]

private noncomputable abbrev theta : ℝ := 63 / 64

private noncomputable def phaseWeight (L d : ℕ) : ℝ := 1 + 2 * L * theta ^ d
private noncomputable def charge (L d : ℕ) : ℝ := phaseWeight L d * (threshold d + 1 : ℕ)
private noncomputable def cost (L j : ℕ) : ℝ :=
  charge L j + charge L (j + 1) + charge L (j + 2)

private theorem phaseWeight_nonneg (L d : ℕ) : 0 ≤ phaseWeight L d := by
  unfold phaseWeight
  positivity

private theorem charge_nonneg (L d : ℕ) : 0 ≤ charge L d :=
  mul_nonneg (phaseWeight_nonneg _ _) (Nat.cast_nonneg _)

private theorem cost_nonneg (L j : ℕ) : 0 ≤ cost L j := by
  unfold cost
  linarith [charge_nonneg L j, charge_nonneg L (j + 1), charge_nonneg L (j + 2)]

private theorem weighted_holding_sum :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      (∑ d ∈ Finset.range n, theta ^ d * (threshold d + 1 : ℕ)) ≤ A := by
  let f : ℕ → ℝ := fun d => (d + 3 : ℝ) * theta ^ d
  have ht : ‖theta‖ < 1 := by norm_num [Real.norm_eq_abs, theta]
  have h₁ : Summable (fun d : ℕ => (d : ℝ) * theta ^ d) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 ht
  have h₂ : Summable (fun d : ℕ => (3 : ℝ) * theta ^ d) :=
    (summable_geometric_of_norm_lt_one ht).mul_left 3
  have hf : Summable f := by simpa only [f, add_mul] using h₁.add h₂
  have hnonneg (d : ℕ) : 0 ≤ f d := by dsimp [f]; positivity
  refine ⟨∑' d, f d, tsum_nonneg hnonneg, fun n => ?_⟩
  refine (Finset.sum_le_sum (fun d _ => ?_)).trans (hf.sum_le_tsum _ (fun d _ => hnonneg d))
  dsimp [f]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast threshold_le_level d) (by positivity)

private theorem sum_charge (A : ℝ) (hA : ∀ n : ℕ,
    (∑ d ∈ Finset.range n, theta ^ d * (threshold d + 1 : ℕ)) ≤ A) (L n : ℕ) :
    (∑ d ∈ Finset.range n, charge L d) ≤ 4 * n + 2 * L * A := by
  have hsum : (∑ d ∈ Finset.range n, ((threshold d + 1 : ℕ) : ℝ)) ≤ 4 * n := by
    exact_mod_cast sum_threshold n
  calc
    _ = (∑ d ∈ Finset.range n, ((threshold d + 1 : ℕ) : ℝ)) +
        (2 * L) * ∑ d ∈ Finset.range n, theta ^ d * (threshold d + 1 : ℕ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun d _ => by unfold charge phaseWeight; ring)
    _ ≤ _ := add_le_add hsum (mul_le_mul_of_nonneg_left (hA _) (by positivity))

private theorem sum_cost (A : ℝ) (hA : ∀ n : ℕ,
    (∑ d ∈ Finset.range n, theta ^ d * (threshold d + 1 : ℕ)) ≤ A)
    (L : ℕ) (hL : 1 ≤ L) :
    (∑ j ∈ Finset.range L, cost L j) ≤ (36 + 6 * A) * L := by
  let f := charge L
  have hs₀ : (∑ d ∈ Finset.range L, f d) ≤ ∑ d ∈ Finset.range (L + 2), f d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun d _ _ => charge_nonneg _ _)
  have hsplit : (∑ d ∈ Finset.range (L + 2), f d) =
      (∑ d ∈ Finset.range L, f (d + 2)) + f 1 + f 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hs₂ : (∑ d ∈ Finset.range L, f (d + 2)) ≤ ∑ d ∈ Finset.range (L + 2), f d := by
    rw [hsplit]
    linarith [charge_nonneg L 0, charge_nonneg L 1]
  have hs₁ : (∑ d ∈ Finset.range L, f (d + 1)) ≤ ∑ d ∈ Finset.range (L + 2), f d := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
      (Finset.range_mono (show L + 1 ≤ L + 2 by omega)) (fun d _ _ => charge_nonneg L d)
    rw [Finset.sum_range_succ'] at h
    linarith [charge_nonneg L 0]
  have hs := sum_charge A hA L (L + 2)
  have hLn : (1 : ℝ) ≤ L := by exact_mod_cast hL
  simp only [cost, Finset.sum_add_distrib]
  change (∑ d ∈ Finset.range L, f d) + (∑ d ∈ Finset.range L, f (d + 1)) +
    (∑ d ∈ Finset.range L, f (d + 2)) ≤ _
  push_cast at hs
  linarith only [hs₀, hs₁, hs₂, hs, hLn]

private noncomputable def levelPotential (L d : ℕ) : ℝ :=
  (L : ℝ) * d + ∑ j ∈ Finset.range L, 2 * (min d (j + 1) : ℕ) * cost L j

private theorem levelPotential_low (L d : ℕ) : (L : ℝ) * d ≤ levelPotential L d := by
  unfold levelPotential
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (by positivity) (cost_nonneg L j)))

private theorem levelPotential_zero (L : ℕ) : levelPotential L 0 = 0 := by
  simp [levelPotential]

private theorem levelPotential_high (L d : ℕ) (G : ℝ)
    (hG : (∑ j ∈ Finset.range L, cost L j) ≤ G * L) :
    levelPotential L d ≤ (1 + 2 * G) * (L : ℝ) * d := by
  have hb (j : ℕ) : (2 : ℝ) * (min d (j + 1) : ℕ) * cost L j ≤ 2 * d * cost L j := by
    have h : (min d (j + 1) : ℕ) ≤ d := min_le_left _ _
    gcongr
    exact cost_nonneg L j
  calc
    _ ≤ (L : ℝ) * d + ∑ j ∈ Finset.range L, 2 * d * cost L j :=
      add_le_add_right (Finset.sum_le_sum (fun j _ => hb j)) _
    _ = (L : ℝ) * d + (2 * d) * ∑ j ∈ Finset.range L, cost L j := by rw [Finset.mul_sum]
    _ ≤ (L : ℝ) * d + (2 * d) * (G * L) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg d))) _
    _ = _ := by ring

private theorem levelPotential_second (L d : ℕ) (hd : d < L) :
    (levelPotential L d + levelPotential L (d + 2)) / 2 =
      levelPotential L (d + 1) - cost L d := by
  have ht (j : ℕ) : (2 : ℝ) * (min d (j + 1) : ℕ) * cost L j +
      2 * (min (d + 2) (j + 1) : ℕ) * cost L j -
      2 * (2 * (min (d + 1) (j + 1) : ℕ) * cost L j) =
      if j = d then -2 * cost L d else 0 := by
    rcases lt_trichotomy j d with h | rfl | h
    · rw [ite_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega),
        min_eq_right (by omega)]
      ring
    · simp only [min_self, min_eq_left (show j ≤ j + 1 by omega),
        min_eq_right (show j + 1 ≤ j + 2 by omega), ite_true]
      push_cast
      ring
    · rw [ite_eq_right (by omega), min_eq_left (by omega), min_eq_left (by omega),
        min_eq_left (by omega)]
      push_cast
      ring
  have hs := Finset.sum_congr (s₁ := Finset.range L) rfl (fun j _ => ht j)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_range.mpr hd, ite_true] at hs
  unfold levelPotential
  simp only [Nat.cast_add, Nat.cast_ofNat]
  linarith

private noncomputable def phasePotential (L : ℕ) (s : PairState) : ℝ :=
  phaseWeight L s.level * holdingPhase s

private theorem phasePotential_le (L : ℕ) (s : PairState) :
    phasePotential L s ≤ charge L s.level :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast holdingPhase_le s) (phaseWeight_nonneg _ _)

private noncomputable def offsetPotential (L : ℕ) (s : PairState) : ℝ :=
  (L : ℝ) * theta ^ s.level * offsetMoment s

private noncomputable def potential (L : ℕ) (s : PairState) : ℝ :=
  levelPotential L s.level + phasePotential L s + offsetPotential L s

private theorem potential_level_le (L : ℕ) (s : PairState) :
    (L : ℝ) * s.level ≤ potential L s := by
  have hp : 0 ≤ phasePotential L s :=
    mul_nonneg (phaseWeight_nonneg _ _) (Nat.cast_nonneg _)
  have ho : 0 ≤ offsetPotential L s := by unfold offsetPotential offsetMoment; positivity
  unfold potential
  linarith [levelPotential_low L s.level]

private theorem weighted_offset_step (L : ℕ) (s : PairState) :
    (offsetPotential L (step s false) + offsetPotential L (step s true)) / 2 ≤
      (62 / 63 : ℝ) * offsetPotential L s + 2 * L * theta ^ s.level := by
  have hlevel (b : Bool) : s.level ≤ (step s b).level + 1 := by
    obtain ⟨d, x⟩ := s
    cases d <;> cases b <;> by_cases he : x % 2 = 0 <;> simp [step, he]
  have htheta (b : Bool) : theta ^ (step s b).level ≤ theta ^ s.level / theta := by
    apply (le_div_iff₀ (by norm_num [theta])).2
    rw [← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num [theta]) (by norm_num [theta]) (hlevel b)
  have hchild (b : Bool) : offsetPotential L (step s b) ≤
      (L * (theta ^ s.level / theta)) * offsetMoment (step s b) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htheta b) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hm := offset_drift s
  change (offsetMoment (step s false) + offsetMoment (step s true)) / 2 ≤ _ at hm
  have hmul := mul_le_mul_of_nonneg_left hm
    (by positivity : (0 : ℝ) ≤ L * (theta ^ s.level / theta))
  have hpow : (0 : ℝ) ≤ (L : ℝ) * theta ^ s.level := by positivity
  unfold offsetPotential
  unfold offsetPotential at hchild
  norm_num [div_eq_mul_inv, theta] at hmul ⊢
  have h₀ := hchild false
  have h₁ := hchild true
  norm_num [div_eq_mul_inv, theta] at h₀ h₁
  change (0 : ℝ) ≤ (L : ℝ) * (63 / 64 : ℝ) ^ s.level at hpow
  linarith only [hmul, h₀, h₁, hpow]

private theorem positive_level_drift (L d : ℕ) (b : ℤ) (hd : 0 < d) (hdL : d < L) :
    1 + (potential L (step ⟨d, b⟩ false) + potential L (step ⟨d, b⟩ true)) / 2 ≤
      potential L ⟨d, b⟩ := by
  have hm := weighted_offset_step L ⟨d, b⟩
  have hnonneg : 0 ≤ offsetPotential L ⟨d, b⟩ := by unfold offsetPotential offsetMoment; positivity
  by_cases he : b % 2 = 0
  · have hh := holdingPhase_even d b hd he
    have h₀ : (step ⟨d, b⟩ false).level = d := by simp [step, he]
    have h₁ : (step ⟨d, b⟩ true).level = d := by simp [step, he]
    have hh' : ((holdingPhase (step ⟨d, b⟩ false) : ℝ) +
        (holdingPhase (step ⟨d, b⟩ true) : ℝ) + 2) =
        2 * (holdingPhase ⟨d, b⟩ : ℝ) := by exact_mod_cast hh
    have hp := congrArg (fun x : ℝ => phaseWeight L d * x) hh'
    dsimp only at hp hm
    unfold potential phasePotential
    rw [h₀, h₁]
    dsimp only
    unfold phaseWeight at hp ⊢
    linarith only [hp, hm, hnonneg]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have h₀ : (step ⟨k + 1, b⟩ false).level = k + 2 := by simp [step, he]
    have h₁ : (step ⟨k + 1, b⟩ true).level = k := by simp [step, he]
    have hphase : phasePotential L ⟨k + 1, b⟩ = 0 := by
      simp [phasePotential, holdingPhase_odd _ b (by omega : b % 2 = 1)]
    have hp₀ := phasePotential_le L (step ⟨k + 1, b⟩ false)
    have hp₁ := phasePotential_le L (step ⟨k + 1, b⟩ true)
    rw [h₀] at hp₀
    rw [h₁] at hp₁
    have hcost := levelPotential_second L k (by omega)
    have hcharge : phaseWeight L (k + 1) ≤ charge L (k + 1) := by
      unfold charge
      exact le_mul_of_one_le_right (phaseWeight_nonneg _ _) (by exact_mod_cast Nat.succ_pos _)
    have hh₀ := charge_nonneg L k
    have hh₁ := charge_nonneg L (k + 2)
    unfold cost at hcost
    unfold phaseWeight at hcharge
    unfold potential
    rw [h₀, h₁, hphase]
    dsimp only at hm ⊢
    simp only [Nat.succ_eq_add_one] at hm hnonneg ⊢
    linarith only [hm, hnonneg, hp₀, hp₁, hcost, hcharge, hh₀, hh₁]

private theorem zero_level_drift (L : ℕ) (hL : 1 ≤ L) (G : ℝ) (hG0 : 0 ≤ G)
    (hG : (∑ j ∈ Finset.range L, cost L j) ≤ G * L) (b : ℤ)
    (hb : 63 * (10 + 2 * G) < offsetMoment ⟨0, b⟩) :
    1 + (potential L (step ⟨0, b⟩ false) + potential L (step ⟨0, b⟩ true)) / 2 ≤
      potential L ⟨0, b⟩ := by
  have hLn : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlevel (c : Bool) : (step ⟨0, b⟩ c).level ≤ 1 := by
    cases c <;> by_cases he : b % 2 = 0 <;> simp [step, he]
  have hcharge (d : ℕ) (hd : d ≤ 1) : charge L d ≤ 6 * L := by
    interval_cases d
    · simp [charge, phaseWeight, threshold]
      linarith
    · have ht : threshold 1 = 1 := by rw [threshold_eq 1 (by decide)]; decide
      simp [charge, phaseWeight, ht, theta]
      linarith
  have hchild (c : Bool) : levelPotential L (step ⟨0, b⟩ c).level +
      phasePotential L (step ⟨0, b⟩ c) ≤ (7 + 2 * G) * L := by
    have h := levelPotential_high L (step ⟨0, b⟩ c).level G hG
    have hlev : ((step ⟨0, b⟩ c).level : ℝ) ≤ 1 := by exact_mod_cast hlevel c
    have hlev' := mul_le_mul_of_nonneg_left hlev
      (by positivity : 0 ≤ (1 + 2 * G) * (L : ℝ))
    have hphase := (phasePotential_le L (step ⟨0, b⟩ c)).trans (hcharge _ (hlevel c))
    linarith only [h, hlev', hphase]
  have hm := weighted_offset_step L ⟨0, b⟩
  have hmul := mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg (α := ℝ) L)
  have hz : phasePotential L ⟨0, b⟩ = 0 := by simp [phasePotential, holdingPhase]
  simp only [potential, hz, levelPotential_zero, zero_add]
  have hzero : offsetPotential L ⟨0, b⟩ = (L : ℝ) * offsetMoment ⟨0, b⟩ := by
    simp [offsetPotential]
  rw [hzero] at hm ⊢
  dsimp only at hm
  rw [pow_zero, mul_one] at hm
  linarith only [hchild false, hchild true, hm, hmul, hLn]

private noncomputable def stateWeight (s : PairState) : ℝ :=
  (s.level : ℝ) + 1 + offsetMoment s

private theorem stateWeight_ge_one (s : PairState) : 1 ≤ stateWeight s := by
  unfold stateWeight
  have hm : 0 ≤ offsetMoment s := Real.sqrt_nonneg _
  linarith only [Nat.cast_nonneg (α := ℝ) s.level, hm]

private theorem upper_potential (L : ℕ) (hL : 1 ≤ L) (G : ℝ) (hG0 : 0 ≤ G)
    (hG : (∑ j ∈ Finset.range L, cost L j) ≤ G * L) (s : PairState) :
    potential L s ≤ (10 + 2 * G) * (L : ℝ) * stateWeight s := by
  have ht : theta ^ s.level ≤ 1 := pow_le_one₀ (by norm_num [theta]) (by norm_num [theta])
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hθ : (0 : ℝ) ≤ (L : ℝ) * theta ^ s.level := by positivity
  have hθ' := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) L)
  have hW : phaseWeight L s.level ≤ 3 * L := by
    unfold phaseWeight
    linarith only [hθ', hL']
  have hphase := phasePotential_le L s
  have hphase' : charge L s.level ≤ 3 * L * (s.level + 3 : ℝ) := by
    unfold charge
    exact mul_le_mul hW (by exact_mod_cast threshold_le_level s.level)
      (Nat.cast_nonneg _) (by positivity)
  have hm : 0 ≤ offsetMoment s := Real.sqrt_nonneg _
  have hoff := mul_le_mul_of_nonneg_right hθ' hm
  have hlevel := levelPotential_high L s.level G hG
  have h₁ : 0 ≤ (G * (L : ℝ)) * (1 + offsetMoment s) := by positivity
  have h₂ : 0 ≤ (L : ℝ) * (s.level : ℝ) := by positivity
  have h₃ : 0 ≤ (L : ℝ) * offsetMoment s := by positivity
  unfold potential stateWeight offsetPotential
  linarith only [hphase, hphase', hoff, hlevel, h₁, h₂, h₃, hL']

private def target (R : ℕ) (s : PairState) : Prop :=
  s.level = 0 ∧ s.offset.natAbs ≤ R

private instance (R : ℕ) : DecidablePred (target R) := fun s =>
  inferInstanceAs (Decidable (s.level = 0 ∧ s.offset.natAbs ≤ R))

private theorem target_finite (R : ℕ) : ∃ F : Finset PairState, ∀ s, target R s ↔ s ∈ F := by
  let F := (Finset.Icc (-(R : ℤ)) (R : ℤ)).image (fun b => (⟨0, b⟩ : PairState))
  refine ⟨F, ?_⟩
  rintro ⟨d, b⟩
  simp only [target, F, Finset.mem_image, Finset.mem_Icc, PairState.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨b, ⟨by omega, by omega⟩, rfl, rfl⟩
  · rintro ⟨c, ⟨hc₀, hc₁⟩, rfl, rfl⟩
    exact ⟨rfl, by omega⟩

/-- The signed chain hits a fixed finite target with a square-root time bound. -/
private theorem exists_target_tail :
    ∃ R : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ (s : PairState) (n : ℕ), 1 ≤ n →
      avoid (target R) n s ≤ A * stateWeight s / Real.sqrt n := by
  obtain ⟨S, hS0, hS⟩ := weighted_holding_sum
  let G := 36 + 6 * S
  have hG0 : 0 ≤ G := by dsimp [G]; linarith
  let R : ℕ := ⌈(63 * (10 + 2 * G)) ^ 2⌉₊
  have hR : (63 * (10 + 2 * G)) ^ 2 ≤ (R : ℝ) := Nat.le_ceil _
  refine ⟨R, 2 * (10 + 2 * G), by positivity, fun s n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := Real.sqrt (n : ℝ)
  have hx : 1 ≤ x := Real.one_le_sqrt.mpr hn'
  have hx0 : 0 < x := by linarith
  have hxx : x ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  let L := ⌈x⌉₊
  have hL' : x ≤ (L : ℝ) := Nat.le_ceil _
  have hL'' : (L : ℝ) ≤ 2 * x := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hL : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by linarith)
  have hG : (∑ j ∈ Finset.range L, cost L j) ≤ G * L := sum_cost S hS L hL
  have hB : (n : ℝ) ≤ (L : ℝ) ^ 2 := by
    rw [← hxx]
    exact pow_le_pow_left₀ hx0.le hL' 2
  have hpot (s : PairState) : 0 ≤ potential L s :=
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (potential_level_le L s)
  have hbarrier (s : PairState) (hs : L ≤ s.level) : (n : ℝ) ≤ potential L s := by
    apply hB.trans
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (Nat.cast_nonneg _)).trans
      (potential_level_le L s)
  have hdrift (s : PairState) (hs : ¬target R s) (hbar : ¬ L ≤ s.level) :
      1 + (potential L (step s false) + potential L (step s true)) / 2 ≤ potential L s := by
    obtain ⟨d, b⟩ := s
    cases d with
    | zero =>
      have hlarge : (R : ℝ) < b.natAbs := by
        apply Nat.cast_lt.mpr
        simpa [target] using hs
      have hmoment : (offsetMoment ⟨0, b⟩) ^ 2 = (b.natAbs : ℝ) := by
        unfold offsetMoment normalizedOffset
        simp [← Int.cast_abs]
      have hpos : 0 ≤ offsetMoment ⟨0, b⟩ := Real.sqrt_nonneg _
      exact zero_level_drift L hL G hG0 hG b (by nlinarith only [hR, hlarge, hmoment, hG0, hpos])
    | succ d => exact positive_level_drift L (d + 1) b (Nat.succ_pos _) (Nat.lt_of_not_ge hbar)
  have ha := avoid_le_of_potential (target R) (fun s => L ≤ s.level) (potential L) n
    (by positivity) hpot hbarrier hdrift n s
  rw [min_self] at ha
  have hp := upper_potential L hL G hG0 hG s
  have hratio : (10 + 2 * G) * (L : ℝ) * stateWeight s ≤
      2 * (10 + 2 * G) * x * stateWeight s := by
    have hmul := mul_le_mul_of_nonneg_right hL''
      (show 0 ≤ (10 + 2 * G) * stateWeight s by
        exact mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 1).trans (stateWeight_ge_one s)))
    linarith only [hmul]
  change avoid (target R) n s ≤ 2 * (10 + 2 * G) * stateWeight s / x
  apply (le_div_iff₀ hx0).2
  have hle := (ha.trans hp).trans hratio
  rw [← hxx, pow_two] at hle
  exact le_of_mul_le_mul_left (by linarith only [hle]) hx0

private def support : ℕ → PairState → Finset PairState
  | 0, s => {s}
  | n + 1, s => support n (step s false) ∪ support n (step s true)

private theorem mean_le_on_support (f g : PairState → ℝ) (n : ℕ) (s : PairState)
    (h : ∀ x ∈ support n s, f x ≤ g x) : mean f n s ≤ mean g n s := by
  induction n generalizing s with
  | zero => exact h s (Finset.mem_singleton_self s)
  | succ n ih =>
    have h₀ := ih (step s false) (fun x hx => h x (Finset.mem_union_left _ hx))
    have h₁ := ih (step s true) (fun x hx => h x (Finset.mem_union_right _ hx))
    simp only [mean]
    linarith only [h₀, h₁]

private theorem mean_scale (f : PairState → ℝ) (c : ℝ) (n : ℕ) (s : PairState) :
    mean (fun x => c * f x) n s = c * mean f n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [mean, ih]
    ring

private theorem survival_after_block (K n : ℕ) (s : PairState) :
    survival (K + n) s = mean (survival n) K s := by
  induction K generalizing s with
  | zero => simp [mean]
  | succ K ih =>
    rw [Nat.succ_add, survival_step]
    simp only [mean, ih]

private theorem survival_mul_block (K n : ℕ) (s : PairState) (B : ℝ)
    (h : ∀ x ∈ support K s, survival n x ≤ B) :
    survival (K + n) s ≤ B * survival K s := by
  rw [survival_after_block]
  calc
    _ ≤ mean (fun x => B * (if x = absorbed then 0 else 1)) K s := by
      apply mean_le_on_support
      intro x hx
      by_cases hzero : x = absorbed
      · simp [hzero, survival_at_absorbed]
      · simpa [hzero] using h x hx
    _ = _ := mean_scale _ _ _ _

private theorem sqrt_scale {a b r : ℝ} (ha : 0 ≤ a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : r * a ≤ b) :
    r * Real.sqrt a ≤ Real.sqrt b := by
  have hsq : r ^ 2 ≤ r := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  calc
    _ = Real.sqrt (r ^ 2 * a) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr0]
    _ ≤ _ := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hsq ha).trans h)

private theorem renewal_split (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ N : ℕ, ∃ D r : ℝ, 0 < D ∧ p < r ∧ r ≤ 1 ∧
      ∀ n : ℕ, N ≤ n → ∃ m u : ℕ, 1 ≤ m ∧ 1 ≤ u ∧ u < n ∧ n = K + (m + u) ∧
        Real.sqrt (n : ℝ) ≤ D * Real.sqrt (m : ℝ) ∧
        r * Real.sqrt (n : ℝ) ≤ Real.sqrt (u : ℝ) := by
  let r := (p + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hpr : p < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨q, hq⟩ := exists_nat_ge (2 / (1 - r))
  have hq' : (2 : ℝ) ≤ (q : ℝ) * (1 - r) := (div_le_iff₀ (by linarith)).1 hq
  have hq2 : (2 : ℝ) ≤ q := by
    nlinarith only [hq', mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hr0.le]
  have hqN : 2 ≤ q := by exact_mod_cast hq2
  refine ⟨q * (K + 2), 2 * q, r, by positivity, hpr, hr1.le, fun n hn => ?_⟩
  let m := n / q
  have hmlo : K + 2 ≤ m := by
    dsimp [m]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [Nat.mul_comm] using hn)
  have hmhi : m * q ≤ n := Nat.div_mul_le_self _ _
  have hmhi₂ : 2 * m ≤ n := by
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_left m hqN).trans hmhi
  let u := n - m - K
  have hun : u < n := by dsimp [u]; omega
  have hsum : n = K + (m + u) := by dsimp [u]; omega
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hmod : n % q < q := Nat.mod_lt _ (by omega)
  have hdiv : n % q + m * q = n := by
    simpa [Nat.mul_comm] using Nat.mod_add_div n q
  have hnm : n ≤ (2 * q) * m := by
    have hqm : q ≤ m * q := by
      simpa using Nat.mul_le_mul_right q (show 1 ≤ m by omega)
    rw [show 2 * q * m = 2 * (m * q) by ring]
    omega
  have hnmr : (n : ℝ) ≤ (2 * q) * m := by exact_mod_cast hnm
  have hmr := sqrt_scale (Nat.cast_nonneg (α := ℝ) n)
    (show 0 ≤ (1 : ℝ) / (2 * q) by positivity)
    (show (1 : ℝ) / (2 * q) ≤ 1 by
      apply (div_le_iff₀ (by positivity)).2
      linarith only [hq2])
    (show (1 : ℝ) / (2 * q) * n ≤ m by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_iff₀ (by positivity)).2 (by linarith only [hnmr]))
  have hsqrtm : Real.sqrt (n : ℝ) ≤ (2 * q) * Real.sqrt (m : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul] at hmr
    exact (div_le_iff₀ (by positivity)).1 hmr |>.trans_eq (mul_comm _ _)
  have ht : (m : ℝ) * q ≤ n := by exact_mod_cast hmhi
  have hK' : (K : ℝ) ≤ m := by exact_mod_cast (show K ≤ m by omega)
  have hsum' : (n : ℝ) = K + (m + u) := by exact_mod_cast hsum
  have hq_mul := mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) m)
  have hqr := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1 - r by linarith)
  have hru : r * (n : ℝ) ≤ u := by
    linarith only [hK', hsum', hq_mul, hqr]
  exact ⟨m, u, by omega, hu, hun, hsum, hsqrtm,
    sqrt_scale (Nat.cast_nonneg _) hr0.le hr1.le hru⟩

private theorem survival_on_target (R : ℕ) (A : ℝ) (hA : 0 < A)
    (havoid : ∀ (s : PairState) (n : ℕ), 1 ≤ n →
      avoid (target R) n s ≤ A * stateWeight s / Real.sqrt n) :
    ∃ B : ℝ, 0 < B ∧ ∀ s, target R s → ∀ n : ℕ, 1 ≤ n →
      survival n s ≤ B / Real.sqrt n := by
  obtain ⟨F, hF⟩ := target_finite R
  obtain ⟨K, hK, hsuccess⟩ := finite_set_absorption F
  let p : ℝ := 1 - (1 / 2 : ℝ) ^ K
  have hp : 0 ≤ p := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hp1 : p < 1 := sub_lt_self _ (by positivity)
  obtain ⟨N, D, r, hD, hpr, _, hsplit⟩ := renewal_split p hp hp1 K hK
  have hr : 0 < r := hp.trans_lt hpr
  let S : Finset PairState := F.biUnion (support K)
  let W : ℝ := 1 + ∑ s ∈ S, stateWeight s
  have hW : 0 ≤ W :=
    add_nonneg zero_le_one (Finset.sum_nonneg (fun s _ => zero_le_one.trans (stateWeight_ge_one s)))
  have hw (s : PairState) (hs : target R s) (x : PairState) (hx : x ∈ support K s) :
      stateWeight x ≤ W := by
    have hx' : x ∈ S := Finset.mem_biUnion.mpr ⟨s, (hF s).mp hs, hx⟩
    have hb := Finset.single_le_sum (f := stateWeight)
      (fun s _ => zero_le_one.trans (stateWeight_ge_one s)) hx'
    dsimp [W]
    linarith only [hb]
  let H := A * W
  have hH : 0 ≤ H := mul_nonneg hA.le hW
  have hgap : 0 < 1 - p / r := sub_pos.mpr ((div_lt_one hr).mpr hpr)
  let B := max (Real.sqrt (N : ℝ) + 1) (D * H / (1 - p / r))
  have hBN : Real.sqrt (N : ℝ) + 1 ≤ B := le_max_left _ _
  have hB : 0 < B := by linarith [Real.sqrt_nonneg (N : ℝ)]
  have hbudget : D * H + (p / r) * B ≤ B := by
    have h := (div_le_iff₀ hgap).1 (le_max_right (Real.sqrt (N : ℝ) + 1)
      (D * H / (1 - p / r)))
    change D * H ≤ B * (1 - p / r) at h
    linarith only [h]
  refine ⟨B, hB, ?_⟩
  suffices ht : ∀ n : ℕ, 1 ≤ n → ∀ s, target R s → survival n s ≤ B / Real.sqrt n by
    exact fun s hs n hn => ht n hn s hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn s hs
    have hn0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    by_cases hN : N ≤ n
    · obtain ⟨m, u, hm, hu, hun, hsum, hscaleM, hscaleU⟩ := hsplit n hN
      have hm0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
      have hu0 : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hu)
      have hc (x : PairState) (hx : x ∈ support K s) :
          survival (m + u) x ≤ H / Real.sqrt m + B / Real.sqrt u := by
        have h := survival_le_avoid_add (target R) m u (B / Real.sqrt u)
          (by positivity) (fun y hy => ih u hun hu y hy) x
        have hax := (havoid x m hm).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hw s hs x hx) hA.le) hm0.le)
        linarith only [h, hax]
      have hb := survival_mul_block K (m + u) s _ hc
      rw [← hsum] at hb
      have hstep : survival n s ≤ (H / Real.sqrt m + B / Real.sqrt u) * p :=
        hb.trans (mul_le_mul_of_nonneg_left (hsuccess s ((hF s).mp hs)) (by positivity))
      have hM : H / Real.sqrt m ≤ (D * H) / Real.sqrt n := by
        apply (div_le_div_iff₀ hm0 hn0).2
        linarith only [mul_le_mul_of_nonneg_left hscaleM hH]
      have hU : B / Real.sqrt u ≤ (B / r) / Real.sqrt n := by
        apply (div_le_div_iff₀ hu0 hn0).2
        have h := mul_le_mul_of_nonneg_left hscaleU (div_nonneg hB.le hr.le)
        have he : (B / r) * (r * Real.sqrt (n : ℝ)) = B * Real.sqrt n := by
          rw [← mul_assoc, div_mul_cancel₀ _ hr.ne']
        rwa [he] at h
      calc
        _ ≤ ((D * H) / Real.sqrt n + (B / r) / Real.sqrt n) * p :=
          hstep.trans (mul_le_mul_of_nonneg_right (add_le_add hM hU) hp)
        _ ≤ ((D * H) / Real.sqrt n) + ((p / r) * B) / Real.sqrt n := by
          rw [add_mul]
          have h₁ : (D * H) / Real.sqrt n * p ≤ (D * H) / Real.sqrt n :=
            mul_le_of_le_one_right (by positivity) hp1.le
          have h₂ : (B / r) / Real.sqrt n * p = ((p / r) * B) / Real.sqrt n := by ring
          linarith only [h₁, h₂]
        _ ≤ _ := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hbudget hn0.le
    · have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_of_not_ge hN))
      exact (survival_bounded n s).trans ((le_div_iff₀ hn0).2 (by linarith only [hsqrt, hBN]))

private theorem half_horizon_scale (t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) (h : t ≤ 4 * k)
    (B : ℝ) (hB : 0 ≤ B) : B / Real.sqrt k ≤ 2 * B / Real.sqrt t := by
  have ht0 : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ht)
  have hk0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hs : Real.sqrt (t : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    calc
      _ ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast h)
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  exact (div_le_div_iff₀ hk0 ht0).2 (by linarith only [mul_le_mul_of_nonneg_left hs hB])

/-- The survival estimate required by the original signed oriented consumer. -/
theorem state_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : PairState) (t : ℕ), 1 ≤ t →
      survival t s ≤ C * ((s.level : ℝ) + 1 + offsetMoment s) / Real.sqrt t := by
  obtain ⟨R, A, hA, havoid⟩ := exists_target_tail
  obtain ⟨B, hB, htarget⟩ := survival_on_target R A hA havoid
  refine ⟨2 * (A + B) + 1, by positivity, fun s t ht => ?_⟩
  change survival t s ≤ (2 * (A + B) + 1) * stateWeight s / Real.sqrt t
  have hW := stateWeight_ge_one s
  have hW0 : 0 ≤ stateWeight s := zero_le_one.trans hW
  by_cases ht1 : t = 1
  · subst t
    simp only [Nat.cast_one, Real.sqrt_one, div_one]
    exact (survival_bounded 1 s).trans
      (by nlinarith only [hW, mul_nonneg hA.le hW0, mul_nonneg hB.le hW0])
  · let m := t / 2
    let u := t - m
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hu : 1 ≤ u := by dsimp [u, m]; omega
    have htm : t ≤ 4 * m := by dsimp [m]; omega
    have htu : t ≤ 4 * u := by dsimp [u, m]; omega
    have hsum : m + u = t := by dsimp [u, m]; omega
    have h := survival_le_avoid_add (target R) m u (B / Real.sqrt u) (by positivity)
      (fun x hx => htarget x hx u hu) s
    rw [hsum] at h
    have ha := (havoid s m hm).trans (half_horizon_scale t m ht hm htm _
      (mul_nonneg hA.le hW0))
    have hb := half_horizon_scale t u ht hu htu B hB.le
    calc
      _ ≤ 2 * (A * stateWeight s) / Real.sqrt t + 2 * B / Real.sqrt t := by
        linarith only [h, ha, hb]
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        nlinarith only [hW0, mul_nonneg hB.le (sub_nonneg.mpr hW)]

end PetojevicTamura.OriginalBridge
