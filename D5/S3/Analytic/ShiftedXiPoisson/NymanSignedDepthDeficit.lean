/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanSignedDepthDeficit
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanSignedDepthDeficit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Basic]
   utility: none
   digest: Determine the signed first correction for a repeated maximal depth rate. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit

/-! # Signed correction at a repeated maximal depth rate -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit

open NymanFiniteGapMovingDepth NymanCriticalPairing NymanUniformDepthDeficit
open scoped BigOperators
local notation "P" => positiveRemainder
local notation "R" => reciprocalProduct
local notation "W" => binomialWeight

/-- The lower binomial degree divided by the next one. -/
private theorem lowerWeight_ratio (d n : ℕ) :
    W d n / W (d + 1) n = ((d : ℝ) + 1) / ((n : ℝ) + d + 1) := by
  have hNat : (n + d + 1) * (n + d).choose d =
      (n + (d + 1)).choose (d + 1) * (d + 1) := by
    simpa only [Nat.add_assoc] using Nat.add_one_mul_choose_eq (n + d) d
  have h : ((n : ℝ) + d + 1) * W d n = W (d + 1) n * ((d : ℝ) + 1) := by
    unfold binomialWeight
    exact_mod_cast hNat
  have hp : 0 < W (d + 1) n := zero_lt_one.trans_le (binomialWeight_one_le _ _)
  apply (div_eq_div_iff hp.ne' (by positivity)).2
  linarith only [h, mul_comm (W d n) ((n : ℝ) + d + 1),
    mul_comm (W (d + 1) n) ((d : ℝ) + 1)]

private theorem twoLowerWeight_ratio_le (d n : ℕ) :
    W d n / W (d + 2) n ≤
      (((d : ℝ) + 1) * ((d : ℝ) + 2)) / ((n : ℝ) + 1) ^ 2 := by
  have hp : 0 < W (d + 1) n := zero_lt_one.trans_le (binomialWeight_one_le _ _)
  calc
    _ = (W d n / W (d + 1) n) * (W (d + 1) n / W (d + 2) n) := by field_simp
    _ = (((d : ℝ) + 1) / ((n : ℝ) + d + 1)) * (((d : ℝ) + 2) / ((n : ℝ) + d + 2)) := by
      rw [lowerWeight_ratio, show d + 2 = (d + 1) + 1 by omega, lowerWeight_ratio]
      push_cast
      ring
    _ ≤ (((d : ℝ) + 1) / ((n : ℝ) + 1)) * (((d : ℝ) + 2) / ((n : ℝ) + 1)) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) d])
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) d])
      · positivity
      · positivity
    _ = _ := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hn.ne']

private theorem geom_moment_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (n : ℕ) :
    ((n : ℝ) + 1) * ρ ^ n ≤ (1-ρ)⁻¹ := by
  calc
    _ = ∑ _j ∈ Finset.range (n + 1), ρ ^ n := by simp
    _ ≤ ∑ j ∈ Finset.range (n + 1), ρ ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact pow_le_pow_of_le_one hρ hρ'.le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ _ := by
      rw [← tsum_geometric_of_lt_one hρ hρ']
      exact (summable_geometric_of_lt_one hρ hρ').sum_le_tsum _ (fun j _ => pow_nonneg hρ j)

private theorem signed_prefix_bound (F : ℕ → ℕ → ℝ → ℝ) (B : ℕ → ℝ → ℝ) (K : ℝ → ℝ)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hbase : ∀ n s, 0 ≤ s → |F 1 n s - K s| ≤ A * ρ ^ n)
    (hstep : ∀ d n s, 0 ≤ s → F (d + 1) n s = (∑ j ∈ Finset.range (n + 1), F d j s) + B d s)
    (hboundary : ∀ d s, 0 ≤ s → |B d s| ≤ 1) :
    ∀ d, ∃ C : ℝ, 0 ≤ C ∧ ∀ n s, 0 ≤ s →
      |F (d + 1) n s - K s * W d n| / W (d + 1) n ≤ C / ((n : ℝ) + 1) ^ 2 := by
  have hW0 (n : ℕ) : W 0 n = 1 := by simp [binomialWeight]
  have hW1 (n : ℕ) : W 1 n = (n : ℝ) + 1 := by simp [binomialWeight]
  let E (d n : ℕ) (s : ℝ) := F (d + 1) n s - K s * W d n
  have hrec (d n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      E (d + 1) n s = (∑ j ∈ Finset.range (n + 1), E d j s) + B (d + 1) s := by
    dsimp [E]
    rw [hstep _ _ _ hs, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binomialWeight]
    ring
  have hgeom (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : |E 0 n s| ≤ A * ρ ^ n := by
    simpa [E, hW0] using hbase n s hs
  have hpoly (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n s, 0 ≤ s → |E (d + 1) n s| ≤ C * W d n := by
    induction d with
    | zero =>
      refine ⟨A * (1-ρ)⁻¹ + 1, by positivity, ?_⟩
      intro n s hs
      rw [hrec 0 n s hs, hW0, mul_one]
      calc
        _ ≤ (∑ j ∈ Finset.range (n + 1), |E 0 j s|) + |B 1 s| :=
          (abs_add_le ..).trans (add_le_add (Finset.abs_sum_le_sum_abs ..) le_rfl)
        _ ≤ (∑ j ∈ Finset.range (n + 1), A * ρ ^ j) + 1 :=
          add_le_add (Finset.sum_le_sum fun j _ => hgeom j s hs) (hboundary 1 s hs)
        _ ≤ _ := by
          rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hρ hρ']
          exact add_le_add (mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one hρ hρ').sum_le_tsum _ (fun j _ => pow_nonneg hρ j)) hA) le_rfl
    | succ d ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      refine ⟨C + 1, by positivity, ?_⟩
      intro n s hs
      rw [hrec (d + 1) n s hs]
      calc
        _ ≤ (∑ j ∈ Finset.range (n + 1), |E (d + 1) j s|) + |B (d + 1 + 1) s| :=
          (abs_add_le ..).trans (add_le_add (Finset.abs_sum_le_sum_abs ..) le_rfl)
        _ ≤ (∑ j ∈ Finset.range (n + 1), C * W d j) + 1 :=
          add_le_add (Finset.sum_le_sum fun j _ => hbound j s hs) (hboundary (d + 1 + 1) s hs)
        _ = C * W (d + 1) n + 1 := by rw [← Finset.mul_sum, sum_binomialWeight]
        _ ≤ (C + 1) * W (d + 1) n := by rw [add_mul, one_mul]; exact add_le_add le_rfl (binomialWeight_one_le ..)
  intro d
  cases d with
  | zero =>
    refine ⟨A * (1-ρ)⁻¹, by positivity, ?_⟩
    intro n s hs
    change |E 0 n s| / W 1 n ≤ _
    rw [hW1]
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    calc
      _ ≤ A * ρ ^ n / ((n : ℝ) + 1) := div_le_div_of_nonneg_right (hgeom n s hs) hpos.le
      _ = (A * (((n:ℝ) + 1) * ρ ^ n)) / ((n:ℝ) + 1) ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_moment_le hρ hρ' n) hA) (sq_nonneg _)
  | succ d =>
    obtain ⟨C, hC, hbound⟩ := hpoly d
    refine ⟨C * ((d:ℝ) + 1) * ((d:ℝ) + 2), by positivity, ?_⟩
    intro n s hs
    change |E (d + 1) n s| / W (d + 2) n ≤ _
    have hp : 0 ≤ W (d + 2) n := zero_le_one.trans (binomialWeight_one_le ..)
    calc
      _ ≤ C * W d n / W (d + 2) n := div_le_div_of_nonneg_right (hbound n s hs) hp
      _ = C * (W d n / W (d + 2) n) := by ring
      _ ≤ C * ((((d : ℝ) + 1) * ((d : ℝ) + 2)) / ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (twoLowerWeight_ratio_le d n) hC
      _ = _ := by ring

private noncomputable def omittedTailMass (T : List ℝ) (n : ℕ) : ℝ :=
  R T (-1) - ∑ j ∈ Finset.range n, positiveRemainder T j 0

private noncomputable def meanTailCount (T : List ℝ) : ℝ := (T.map fun t => t / (1 - t)).sum

private theorem remainder_zero (T : List ℝ) : positiveRemainder T 0 0 = 1 := by
  simp [positiveRemainder.eq_1, reciprocalProduct]

private theorem prefix_cons (t : ℝ) (T : List ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), positiveRemainder (t :: T) j 0) =
      (∑ j ∈ Finset.range (n + 1), positiveRemainder T j 0) + t * (∑ j ∈ Finset.range n, positiveRemainder (t :: T) j 0) := by
  rw [Finset.sum_range_succ' (fun j => positiveRemainder (t :: T) j 0),
    Finset.sum_range_succ' (fun j => positiveRemainder T j 0)]
  simp only [positiveRemainder.eq_3, Finset.sum_add_distrib, ← Finset.mul_sum,
    remainder_zero]
  ring

private theorem tailMass_cons_mul (t : ℝ) (T : List ℝ) (ht : t ≠ 1) :
    (1 - t) * R (t :: T) (-1) = R T (-1) := by
  simp only [reciprocalProduct, List.map_cons, List.prod_cons, neg_one_mul, ← sub_eq_add_neg]
  field_simp [sub_ne_zero.mpr ht.symm]

private theorem omittedTailMass_cons (t : ℝ) (T : List ℝ) (ht : t ≠ 1) (n : ℕ) :
    omittedTailMass (t :: T) (n + 1) = omittedTailMass T (n + 1) + t * omittedTailMass (t :: T) n := by
  rw [omittedTailMass, prefix_cons]
  unfold omittedTailMass
  linear_combination tailMass_cons_mul t T ht

private theorem omittedTailMass_zero (T : List ℝ) : omittedTailMass T 0 = R T (-1) := by
  simp [omittedTailMass]

private theorem omittedTailMass_eq_tsum (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) (n : ℕ) :
    omittedTailMass T n = ∑' j : ℕ, positiveRemainder T (j + n) 0 := by
  have htotal := hasSum_tail_zero T hT
  have hsplit := htotal.summable.sum_add_tsum_nat_add n
  rw [htotal.tsum_eq] at hsplit
  unfold omittedTailMass
  linarith only [hsplit]

private theorem depthDeficit_zero (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    depthDeficit T 0 n s = omittedTailMass T n - P T n s := by
  simp only [depthDeficit, binomialWeight, Nat.add_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, Nat.zero_add, List.replicate_succ, List.replicate_zero,
    List.singleton_append, one_rate_sum_identity T hT hs n, omittedTailMass, sub_sub] 

private theorem unit_depth_deficit_abs_geometric (T : List ℝ)
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    ∃ A ρ : ℝ, 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      |depthDeficit T 0 n s| ≤ A * ρ ^ n := by
  obtain ⟨A, ρ, hA, hρ, hρ', hbound⟩ := unit_rate_deficit_geometric T hT
  refine ⟨A, ρ, hA, hρ, hρ', ?_⟩
  intro n s hs
  have hpos := ((normalizedRemainder_limit_and_bound (b := 1) one_pos
    hT 0 (List.Perm.refl (List.replicate (0 + 1) (1 : ℝ) ++ T)) s hs).2 n).2
  have hspec : 0 < 1 + s := by positivity
  have hnonneg : 0 ≤ depthDeficit T 0 n s := by
    apply sub_nonneg.mpr
    simpa [binomialWeight, List.map_id', mul_comm (1 + s)] using
      ((le_div_iff₀ hspec).1 (by simpa [binomialWeight] using hpos))
  rw [abs_of_nonneg hnonneg]
  simpa only [depthDeficit, binomialWeight, Nat.add_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, List.replicate_succ, List.replicate_zero, List.nil_append,
    List.singleton_append] using hbound n s hs

private theorem summable_omittedTailMass (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    Summable (omittedTailMass T) := by
  obtain ⟨A, ρ, _, hρ, hρ', hbound⟩ := unit_depth_deficit_abs_geometric T hT
  have hgeom := (summable_geometric_of_lt_one hρ.le hρ').mul_left A
  have hF : Summable (fun n => depthDeficit T 0 n 0) :=
    Summable.of_norm_bounded hgeom (fun n => by simpa only [Real.norm_eq_abs] using hbound n 0 le_rfl)
  have h := hF.add (hasSum_tail_zero T hT).summable
  simpa only [depthDeficit_zero T (fun t ht => (hT t ht).1) le_rfl, sub_add_cancel] using h

private theorem tsum_omittedTailMass_cons (t : ℝ) (T : List ℝ) (hT : ∀ x ∈ t :: T, 0 ≤ x ∧ x < 1) :
    (1 - t) * (∑' n : ℕ, omittedTailMass (t :: T) n) =
      (∑' n : ℕ, omittedTailMass T n) + (R (t :: T) (-1) - R T (-1)) := by
  have ht := (hT t (List.mem_cons_self ..)).2
  have hcons := summable_omittedTailMass (t :: T) hT
  have htail := summable_omittedTailMass T (fun x hx => hT x (List.mem_cons_of_mem t hx))
  have htailShift := (summable_nat_add_iff 1).2 htail
  have hshift : (∑' n : ℕ, omittedTailMass (t :: T) (n + 1)) =
      (∑' n : ℕ, omittedTailMass T (n + 1)) + t * (∑' n : ℕ, omittedTailMass (t :: T) n) := by
    calc
      _ = ∑' n : ℕ, (omittedTailMass T (n + 1) + t * omittedTailMass (t :: T) n) :=
        tsum_congr (omittedTailMass_cons t T ht.ne)
      _ = _ := by rw [htailShift.tsum_add (hcons.mul_left t), tsum_mul_left]
  have hcons₀ := hcons.tsum_eq_zero_add
  have htail₀ := htail.tsum_eq_zero_add
  simp only [omittedTailMass_zero] at hcons₀ htail₀
  linear_combination hcons₀ + hshift - htail₀

private theorem tsum_omittedTailMass (T : List ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    (∑' n : ℕ, omittedTailMass T n) = R T (-1) * (1 + meanTailCount T) := by
  induction T with
  | nil =>
    have hJ (n : ℕ) : omittedTailMass [] n = if n = 0 then 1 else 0 := by
      cases n with
      | zero => simp [omittedTailMass_zero, reciprocalProduct]
      | succ n =>
        rw [omittedTailMass_eq_tsum [] hT]
        change (∑' j : ℕ, positiveRemainder [] (Nat.succ (j + n)) 0) = 0
        simp only [positiveRemainder.eq_2, tsum_zero]
    simp [hJ, meanTailCount, reciprocalProduct, tsum_ite_eq]
  | cons t T ih =>
    have ht := (hT t (List.mem_cons_self ..)).2
    have hM := tailMass_cons_mul t T ht.ne
    have hsum := tsum_omittedTailMass_cons t T hT
    rw [ih (fun x hx => hT x (List.mem_cons_of_mem t hx))] at hsum
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht.ne.symm)
    change (1 - t) * (∑' n : ℕ, omittedTailMass (t :: T) n) =
      (1 - t) * (R (t :: T) (-1) * (1 + (t / (1 - t) + meanTailCount T)))
    rw [mul_comm (R (t :: T) (-1)), ← mul_assoc]
    rw [hsum, ← hM]
    field_simp [sub_ne_zero.mpr ht.ne.symm]
    ring

private theorem depthBoundary_zero (T : List ℝ) (s : ℝ) :
    s * P (1 :: T) 0 s = s * R T s / (1 + s) := by
  simp only [positiveRemainder.eq_1, reciprocalProduct, List.map_cons, List.prod_cons, mul_one]
  ring

private theorem two_rate_signed_geometric (T : List ℝ)
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1) :
    ∃ A ρ : ℝ, 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      |depthDeficit T 1 n s - R T (-1) * (meanTailCount T + s / (1 + s))| ≤ A * ρ ^ n := by
  obtain ⟨A, ρ, hA, hρ, hρ', hterm⟩ := unit_depth_deficit_abs_geometric T hT
  have hpos : ∀ t ∈ T, 0 ≤ t := fun t ht => (hT t ht).1
  refine ⟨A * (1 - ρ)⁻¹, ρ, by positivity, hρ, hρ', ?_⟩
  intro n s hs
  let F (j : ℕ) := depthDeficit T 0 j s
  have hJs := summable_omittedTailMass T hT
  have hPs := summable_positiveRemainder T s hs hT
  have hF : Summable F := by
    simpa only [F, depthDeficit_zero T hpos hs] using hJs.sub hPs
  have hsum : (∑' j, F j) + s * P (1 :: T) 0 s = R T (-1) * (meanTailCount T + s / (1 + s)) := by
    simp only [F, depthDeficit_zero T hpos hs, hJs.tsum_sub hPs, tsum_omittedTailMass T hT,
      tsum_positiveRemainder T s hs hT, depthBoundary_zero T s]
    field_simp [show 1 + s ≠ 0 by positivity]
    ring
  have hsubtract : depthDeficit T 1 n s - R T (-1) * (meanTailCount T + s / (1 + s)) =
      -(∑' j, F (j + (n + 1))) := by
    have hstep := depthDeficit_step T hs 0 n
    change depthDeficit T 1 n s = (∑ j ∈ Finset.range (n + 1), F j) + s * P (1 :: T) 0 s at hstep
    linarith only [hstep, hsum, hF.sum_add_tsum_nat_add (n + 1)]
  have hgeom := summable_geometric_of_lt_one hρ.le hρ'
  have hshift := (summable_nat_add_iff (n + 1)).2 hF
  rw [hsubtract, abs_neg]
  calc
    _ ≤ ∑' j : ℕ, |F (j + (n + 1))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift.norm
    _ ≤ ∑' j : ℕ, (A * ρ ^ n) * ρ ^ j := by
      refine hshift.abs.tsum_le_tsum (fun j => (hterm _ s hs).trans ?_) (hgeom.mul_left _)
      rw [mul_assoc, ← pow_add, add_comm n j]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ.le hρ'.le (by omega)) hA
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ.le hρ']
      ring

/-- At a repeated maximal depth rate, the signed first correction has a uniform
inverse-square remainder over all nonnegative spectral arguments. -/
theorem normalizedRemainder_signed_deficit {tail : List ℝ} {b : ℝ}
    (hb : 0 < b) (ht : ∀ r ∈ tail, 0 ≤ r ∧ r < b) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : List ℝ),
      D.Perm (List.replicate (d + 2) b ++ tail) → ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
        let T := tail.map (· / b)
        let M := R T (-1)
        let μ := (T.map fun t => t / (1 - t)).sum
        |M - (1 + b * s) * (P D n s / (b ^ n * W (d + 1) n)) -
          M * (μ + b * s / (1 + b * s)) * (((d : ℝ) + 1) / ((n : ℝ) + d + 1))| ≤
            C / ((n : ℝ) + 1) ^ 2 := by
  let T := tail.map (· / b)
  have hT : ∀ r ∈ T, 0 ≤ r ∧ r < 1 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨div_nonneg (ht x hx).1 hb.le, (div_lt_one hb).2 (ht x hx).2⟩
  obtain ⟨A, ρ, hA, hρ, hρ', hbase⟩ := two_rate_signed_geometric T hT
  obtain ⟨C, hC, hbound⟩ := signed_prefix_bound (depthDeficit T)
      (fun j s => s * P (List.replicate (j + 1) 1 ++ T) 0 s)
      (fun s => R T (-1) * (meanTailCount T + s / (1 + s))) hA hρ.le hρ' hbase
      (fun j n s hs => depthDeficit_step T hs j n) (fun j s hs => by
        have hpos : ∀ r ∈ List.replicate (j + 1) (1 : ℝ) ++ T, 0 ≤ r := by
          intro r hr
          rcases List.mem_append.mp hr with hu | ht
          · rw [List.eq_of_mem_replicate hu]
            exact zero_le_one
          · exact (hT r ht).1
        rw [abs_of_nonneg (mul_nonneg hs (positiveRemainder_nonneg _ hpos s hs 0))]
        exact depth_boundary_le T (fun r hr => (hT r hr).1) hs j) d
  refine ⟨C, hC, ?_⟩
  intro D hp n s hs
  dsimp only
  rw [positiveRemainder_normalize hb (fun r hr => (ht r hr).1) (d + 1) hp s hs n,
    ← lowerWeight_ratio d n]
  have hw : 0 < W (d + 1) n := zero_lt_one.trans_le (binomialWeight_one_le _ _)
  have h := hbound n (b * s) (mul_nonneg hb.le hs)
  rw [← abs_of_pos hw, ← abs_div, sub_div, mul_div_assoc, depthDeficit, sub_div,
    mul_div_cancel_right₀ _ hw.ne', mul_div_assoc] at h
  exact h

end D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit
