/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNonuniformTolerance
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNonuniformTolerance
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: The Pauli cycle tolerance under arbitrary fixed feasible laws is attained by a common table. -/

import D5.S3.Analytic.Convexity.FarkasAlternative
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! Omega original. -/

open Convexity Finset
open scoped BigOperators Matrix
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance

/-! ### Finite box feasibility -/

/-- Feasibility in a coordinate box is equivalent to nonnegative support in every
nonnegative combination of the affine constraints. -/
private theorem finite_box_iff {I K : Type*} [Fintype I] [Fintype K]
    (c : I → ℝ) (signs : I → K → ℝ) (e : ℝ) (he : 0 ≤ e) :
    (∃ δ : K → ℝ, (∀ k, |δ k| ≤ e) ∧ (∀ i, 0 ≤ c i + ∑ k, signs i k * δ k)) ↔
      ∀ y : I → ℝ, (∀ i, 0 ≤ y i) →
        0 ≤ (∑ i, y i * c i) + e * ∑ k, |∑ i, y i * signs i k| := by
  classical
  constructor
  · rintro ⟨δ, hbox, hrows⟩ y hy
    have hn := Finset.sum_nonneg (fun i (_ : i ∈ univ) => mul_nonneg (hy i) (hrows i))
    simp_rw [mul_add, mul_sum, ← mul_assoc] at hn
    rw [sum_add_distrib] at hn
    have hswap : (∑ i, ∑ k, y i * signs i k * δ k) =
        ∑ k, (∑ i, y i * signs i k) * δ k := by
      rw [sum_comm]
      simp only [sum_mul]
    rw [hswap] at hn
    have hm (k : K) : (∑ i, y i * signs i k) * δ k ≤ e * |∑ i, y i * signs i k| := by
      calc
        _ ≤ |(∑ i, y i * signs i k) * δ k| := le_abs_self _
        _ = |∑ i, y i * signs i k| * |δ k| := abs_mul _ _
        _ ≤ |∑ i, y i * signs i k| * e := mul_le_mul_of_nonneg_left (hbox k) (abs_nonneg _)
        _ = _ := mul_comm _ _
    rw [mul_sum]
    exact hn.trans (add_le_add_right (sum_le_sum fun k _ => hm k) _)
  · intro dual
    let A : Matrix (I ⊕ K) K ℝ := fun row k => match row with
      | .inl i => -signs i k
      | .inr l => if l = k then 1 else 0
    let b : I ⊕ K → ℝ := Sum.elim (fun i => c i - e * ∑ k, signs i k) (fun _ => 2 * e)
    have alt := D5.S3.Analytic.Convexity.FarkasAlternative.inequality_farkas A b
    by_cases hprimal : ∃ x : K → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b
    · obtain ⟨x, hx, hxA⟩ := hprimal
      refine ⟨fun k => x k - e, ?_, ?_⟩
      · intro k
        have h := hxA (Sum.inr k)
        have hu : x k ≤ 2 * e := by
          simpa [Matrix.mulVec, dotProduct, A, b, ite_mul] using h
        change |x k - e| ≤ e
        have hn : 0 ≤ x k := hx k
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro i
        have h := hxA (Sum.inl i)
        change (∑ k, -signs i k * x k) ≤ c i - e * ∑ k, signs i k at h
        simp only [neg_mul, sum_neg_distrib] at h
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_comm (∑ k, signs i k) e]
        linarith
    · have hcert : ∃ v : I ⊕ K → ℝ, 0 ≤ v ∧ 0 ≤ Aᵀ *ᵥ v ∧ b ⬝ᵥ v < 0 := by
        by_contra hn
        exact alt (propext ⟨fun h => (hprimal h).elim, fun h => (hn h).elim⟩)
      obtain ⟨v, hv, hA, hb⟩ := hcert
      let y : I → ℝ := fun i => v (Sum.inl i)
      let z : K → ℝ := fun k => v (Sum.inr k)
      let a : K → ℝ := fun k => ∑ i, y i * signs i k
      have hz (k : K) : a k ≤ z k := by
        have h := hA k
        change 0 ≤ ∑ r, A r k * v r at h
        simp only [Fintype.sum_sum_type, A, neg_mul, sum_neg_distrib, ite_mul, one_mul,
          zero_mul, sum_ite_eq', mem_univ, ite_true] at h
        change 0 ≤ -(∑ i, signs i k * y i) + z k at h
        rw [show (∑ i, signs i k * y i) = a k from
          sum_congr rfl fun i _ => mul_comm _ _] at h
        linarith only [h]
      have habs (k : K) : |a k| ≤ 2 * z k - a k := by
        have hnon : 0 ≤ z k := hv (Sum.inr k)
        exact abs_le.mpr ⟨by linarith only [hnon], by linarith only [hz k]⟩
      have hrearrange : b ⬝ᵥ v = (∑ i, y i * c i) + e * ∑ k, (2 * z k - a k) := by
        unfold dotProduct
        rw [Fintype.sum_sum_type]
        change (∑ i, (c i - e * ∑ k, signs i k) * y i) +
          (∑ k, (2 * e) * z k) = _
        have hswitch : (∑ i, (∑ k, signs i k) * y i) = ∑ k, a k := by
          simp only [sum_mul, a]
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => mul_comm _ _
        have hweighted : (∑ i, (c i - e * ∑ k, signs i k) * y i) =
            (∑ i, y i * c i) - e * (∑ k, a k) := by
          simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hswitch]
          rw [show (∑ i, c i * y i) = ∑ i, y i * c i from
            sum_congr rfl fun i _ => mul_comm _ _]
        rw [hweighted, sum_sub_distrib]
        simp only [← mul_sum]
        ring
      have hdual := dual y (fun i => hv (Sum.inl i))
      change 0 ≤ (∑ i, y i * c i) + e * ∑ k, |a k| at hdual
      have hsum : e * (∑ k, |a k|) ≤ e * ∑ k, (2 * z k - a k) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => habs k) he
      rw [hrearrange] at hb
      linarith

private theorem row_marginal_sum {R J : Type*} [Fintype R] [Fintype J] [DecidableEq R] [DecidableEq J]
    (q : (R → J) → ℝ) (r : R) (v : J → ℝ) :
    (∑ j, (∑ f : R → J, if f r = j then q f else 0) * v j) =
      ∑ f : R → J, q f * v (f r) := by
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private theorem box_row_choice_iff {R J K : Type*} [Fintype R] [Fintype J] [Nonempty J] [Fintype K]
    (c : R → J → ℝ) (signs : J → K → ℝ) (e : ℝ) (he : 0 ≤ e) :
    (∃ δ : K → ℝ, (∀ k, |δ k| ≤ e) ∧
      (∀ f : R → J, 0 ≤ ∑ r, (c r (f r) + ∑ k, signs (f r) k * δ k))) ↔
    ∀ W : R → J → ℝ, (∀ r j, 0 ≤ W r j) → (∀ r, ∑ j, W r j = 1) →
      0 ≤ (∑ r, ∑ j, W r j * c r j) +
        e * ∑ k, |∑ r, ∑ j, W r j * signs j k| := by
  classical
  constructor
  · rintro ⟨δ, hbox, hδ⟩ W hW hsum
    let payoff (r : R) (j : J) : ℝ := c r j + ∑ k, signs j k * δ k
    have minimum (r : R) : ∃ j : J, ∀ k : J, payoff r j ≤ payoff r k := by
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image (univ : Finset J) (payoff r) univ_nonempty
      exact ⟨j, fun k => hj k (mem_univ k)⟩
    choose f hf using minimum
    have hrow (r : R) : payoff r (f r) ≤ ∑ j, W r j * payoff r j := by
      calc
        _ = ∑ j, W r j * payoff r (f r) := by rw [← sum_mul, hsum, one_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf r j) (hW r j)
    have htotal := (hδ f).trans (sum_le_sum fun r _ => hrow r)
    have heval : (∑ r, ∑ j, W r j * payoff r j) =
        (∑ r, ∑ j, W r j * c r j) + ∑ k, (∑ r, ∑ j, W r j * signs j k) * δ k := by
      simp_rw [payoff, mul_add, mul_sum, ← mul_assoc, sum_add_distrib]
      congr 1
      calc
        (∑ r, ∑ j, ∑ k, W r j * signs j k * δ k) =
            ∑ r, ∑ k, ∑ j, W r j * signs j k * δ k :=
          sum_congr rfl fun r _ => sum_comm
        _ = _ := by
          rw [sum_comm]
          simp only [sum_mul]
    rw [heval] at htotal
    rw [mul_sum]
    refine htotal.trans (add_le_add_right (sum_le_sum fun k _ => ?_) _)
    calc
      _ ≤ |(∑ r, ∑ j, W r j * signs j k) * δ k| := le_abs_self _
      _ = |∑ r, ∑ j, W r j * signs j k| * |δ k| := abs_mul _ _
      _ ≤ |∑ r, ∑ j, W r j * signs j k| * e :=
        mul_le_mul_of_nonneg_left (hbox k) (abs_nonneg _)
      _ = _ := mul_comm _ _
  · intro dual
    let C (f : R → J) := ∑ r, c r (f r)
    let S (f : R → J) (k : K) := ∑ r, signs (f r) k
    have hsupport : ∀ y : (R → J) → ℝ, (∀ f, 0 ≤ y f) →
        0 ≤ (∑ f, y f * C f) + e * ∑ k, |∑ f, y f * S f k| := by
      intro y hy
      let T := ∑ f, y f
      have hT : 0 ≤ T := sum_nonneg fun f _ => hy f
      rcases hT.eq_or_lt with hzero | hpos
      · have zy (f : R → J) : y f = 0 :=
          (sum_eq_zero_iff_of_nonneg (fun f _ => hy f)).mp hzero.symm f (mem_univ f)
        simp [zy]
      · let q (f : R → J) := y f / T
        let W (r : R) (j : J) := ∑ f : R → J, if f r = j then q f else 0
        have hn (r : R) (j : J) : 0 ≤ W r j := by
          exact sum_nonneg fun f _ => by
            split
            · exact div_nonneg (hy f) hpos.le
            · exact le_rfl
        have hsum (r : R) : (∑ j, W r j) = 1 := by
          calc
            _ = ∑ f, q f := by
              simpa only [W, mul_one] using row_marginal_sum q r (fun _ => (1 : ℝ))
            _ = 1 := by
              change (∑ f : R → J, y f / T) = 1
              rw [← sum_div]
              change T / T = 1
              exact div_self hpos.ne'
        have extract (v : R → J → ℝ) :
            (∑ r, ∑ j, W r j * v r j) = (∑ f : R → J, y f * ∑ r, v r (f r)) / T := by
          calc
            _ = ∑ r, ∑ f : R → J, q f * v r (f r) :=
              sum_congr rfl fun r _ => row_marginal_sum q r (v r)
            _ = _ := by
              rw [sum_comm, Finset.sum_div]
              exact sum_congr rfl fun f _ => by
                rw [← mul_sum]
                simp only [q]
                ring
        have hid (k : K) : (∑ r, ∑ j, W r j * signs j k) = (∑ f, y f * S f k) / T :=
          extract (fun _ j => signs j k)
        have hw := dual W hn hsum
        rw [extract c] at hw
        have hnorm : (∑ k, |∑ r, ∑ j, W r j * signs j k|) =
            (∑ k, |∑ f, y f * S f k|) / T := by
          rw [sum_div]
          exact sum_congr rfl fun k _ => by rw [hid, abs_div, abs_of_pos hpos]
        rw [hnorm, ← mul_div_assoc, ← add_div] at hw
        have hfinal := (le_div_iff₀ hpos).mp hw
        simpa only [zero_mul] using hfinal
    obtain ⟨δ, hδ, hr⟩ := (finite_box_iff C S e he).2 hsupport
    refine ⟨δ, hδ, fun f => ?_⟩
    have hf := hr f
    dsimp only [C, S] at hf
    rw [sum_add_distrib]
    have hswap : (∑ r, ∑ k, signs (f r) k * δ k) =
        ∑ k, (∑ r, signs (f r) k) * δ k := by rw [sum_comm]; simp only [sum_mul]
    rwa [hswap]

/-! ### Orthant extrema and active constraints -/

private lemma stays_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i = 0 → b i = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ a i + t * b i ∧ 0 ≤ a i - t * b i := by
  classical
  let bound (i : ι) := if a i = 0 then 1 else a i / (|b i| + 1)
  let caps := (univ : Finset ι).image bound
  have hc : caps.Nonempty := univ_nonempty.image _
  let t := caps.min' hc
  have bound_pos (i : ι) : 0 < bound i := by
    by_cases hi : a i = 0
    · simp [bound, hi]
    · have hapos := lt_of_le_of_ne (ha i) (Ne.symm hi)
      simp only [bound, ite_eq_right hi]
      positivity
  have ht : 0 < t := by
    obtain ⟨i, -, hi⟩ := mem_image.mp (min'_mem caps hc)
    change 0 < caps.min' hc
    rw [← hi]
    exact bound_pos i
  refine ⟨t, ht, fun i => ?_⟩
  by_cases hi : a i = 0
  · simp [hi, hb i hi]
  · have hti : t ≤ bound i := min'_le _ _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    simp only [bound, ite_eq_right hi] at hti
    have hdenom : 0 < |b i| + 1 := by positivity
    have hcap : t * (|b i| + 1) ≤ a i := (le_div_iff₀ hdenom).mp hti
    have abs_cap : |t * b i| ≤ a i := by
      rw [abs_mul, abs_of_pos ht]
      linarith
    exact ⟨by linarith [(abs_le.mp abs_cap).1], by linarith [(abs_le.mp abs_cap).2]⟩

private abbrev Weight := Fin 4 → Fin 4 → ℝ

private def mass (W : Weight) (r : Fin 4) : ℝ := ∑ j, W r j

private def score (S : Fin 4 → Fin 3 → ℝ) (W : Weight) (k : Fin 3) : ℝ :=
  ∑ r, ∑ j, W r j * S j k

private def rowStochastic (W : Weight) : Prop :=
  (∀ r j, 0 ≤ W r j) ∧ ∀ r, mass W r = 1

private def orthant (S : Fin 4 → Fin 3 → ℝ) (σ : Fin 3 → ℝ) : Set Weight :=
  {W | rowStochastic W ∧ ∀ k, 0 ≤ σ k * score S W k}

private lemma mass_add (X Y : Weight) (r : Fin 4) :
    mass (X + Y) r = mass X r + mass Y r := by
  simp [mass, sum_add_distrib]

private lemma mass_sub (X Y : Weight) (r : Fin 4) :
    mass (X - Y) r = mass X r - mass Y r := by
  simp [mass, sum_sub_distrib]

private lemma mass_smul (t : ℝ) (X : Weight) (r : Fin 4) :
    mass (t • X) r = t * mass X r := by
  simp [mass, mul_sum]

private lemma score_add (S : Fin 4 → Fin 3 → ℝ) (X Y : Weight) (k : Fin 3) :
    score S (X + Y) k = score S X k + score S Y k := by
  simp [score, add_mul, sum_add_distrib]

private lemma score_sub (S : Fin 4 → Fin 3 → ℝ) (X Y : Weight) (k : Fin 3) :
    score S (X - Y) k = score S X k - score S Y k := by
  simp [score, sub_mul, sum_sub_distrib]

private lemma score_smul (S : Fin 4 → Fin 3 → ℝ) (t : ℝ) (X : Weight) (k : Fin 3) :
    score S (t • X) k = t * score S X k := by
  simp [score, mul_assoc, mul_sum]

/-- At an orthant extreme point, the active constraints and support determine the weights. -/
private theorem extreme_supported_eq (S : Fin 4 → Fin 3 → ℝ) (σ : Fin 3 → ℝ)
    {W V : Weight} (hW : W ∈ (orthant S σ).extremePoints ℝ) (hV : rowStochastic V)
    (hsupp : ∀ r j, W r j = 0 → V r j = 0)
    (hactive : ∀ k, score S W k = 0 → score S V k = 0) :
    V = W := by
  let a : (Fin 4 × Fin 4) ⊕ Fin 3 → ℝ :=
    Sum.elim (fun ij => W ij.1 ij.2) (fun k => σ k * score S W k)
  let b : (Fin 4 × Fin 4) ⊕ Fin 3 → ℝ :=
    Sum.elim (fun ij => V ij.1 ij.2 - W ij.1 ij.2)
      (fun k => σ k * (score S V k - score S W k))
  have ha (i : (Fin 4 × Fin 4) ⊕ Fin 3) : 0 ≤ a i := by
    cases i with
    | inl ij => exact hW.1.1.1 ij.1 ij.2
    | inr k => exact hW.1.2 k
  have hb (i : (Fin 4 × Fin 4) ⊕ Fin 3) (h : a i = 0) : b i = 0 := by
    cases i with
    | inl ij =>
      change W ij.1 ij.2 = 0 at h
      simp [b, h, hsupp _ _ h]
    | inr k =>
      change σ k * score S W k = 0 at h
      rcases mul_eq_zero.mp h with hσ | hn
      · simp [b, hσ]
      · simp [b, hn, hactive k hn]
  obtain ⟨t, ht, hmove⟩ := stays_nonneg a b ha hb
  let Y := W + t • (V - W)
  let Z := W - t • (V - W)
  have hy : Y ∈ orthant S σ := by
    refine ⟨⟨fun r j => (hmove (.inl (r, j))).1, fun r => ?_⟩, fun k => ?_⟩
    · simp [Y, mass_add, mass_smul, mass_sub, hW.1.1.2, hV.2]
    · change 0 ≤ σ k * score S (W + t • (V - W)) k
      rw [score_add, score_smul, score_sub]
      have h := (hmove (.inr k)).1
      dsimp [a, b] at h
      convert h using 1
      ring
  have hz : Z ∈ orthant S σ := by
    refine ⟨⟨fun r j => (hmove (.inl (r, j))).2, fun r => ?_⟩, fun k => ?_⟩
    · simp [Z, mass_sub, mass_smul, hW.1.1.2, hV.2]
    · change 0 ≤ σ k * score S (W - t • (V - W)) k
      rw [score_sub, score_smul, score_sub]
      have h := (hmove (.inr k)).2
      dsimp [a, b] at h
      convert h using 1
      ring
  have hmid : W ∈ openSegment ℝ Y Z := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext r j
    change (1 / 2 : ℝ) * (W r j + t * (V r j - W r j)) +
      (1 / 2 : ℝ) * (W r j - t * (V r j - W r j)) = W r j
    ring
  have heq := (mem_extremePoints_iff_left.mp hW).2 Y hy Z hz hmid
  funext r j
  have h := congrFun (congrFun heq r) j
  change W r j + t * (V r j - W r j) = W r j at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : t * (V r j - W r j) = 0)).resolve_left ht.ne')


private def linearCost (c : Weight) (W : Weight) : ℝ := ∑ r, ∑ j, W r j * c r j

private def signedCost (c : Weight) (S : Fin 4 → Fin 3 → ℝ) (σ : Fin 3 → ℝ)
    (e : ℝ) (W : Weight) : ℝ :=
  linearCost c W + e * ∑ k, σ k * score S W k

private def negativeCost (c : Weight) (S : Fin 4 → Fin 3 → ℝ) (σ : Fin 3 → ℝ)
    (e : ℝ) : Weight →ₗ[ℝ] ℝ where
  toFun W := -signedCost c S σ e W
  map_add' X Y := by
    simp_rw [signedCost, linearCost, Pi.add_apply, add_mul, sum_add_distrib, score_add, mul_add]
    simp only [sum_add_distrib]
    ring
  map_smul' t X := by
    change -signedCost c S σ e (t • X) = t * -signedCost c S σ e X
    have hc : linearCost c (t • X) = t * linearCost c X := by
      simp [linearCost, mul_sum, mul_assoc]
    have hs : (∑ k, σ k * score S (t • X) k) = t * ∑ k, σ k * score S X k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by
        rw [score_smul]
        ring
    rw [signedCost, signedCost, hc, hs]
    ring

private lemma continuous_entry (r j : Fin 4) : Continuous (fun W : Weight => W r j) :=
  (continuous_apply j).comp (continuous_apply r)

private lemma continuous_mass (r : Fin 4) : Continuous (fun W : Weight => mass W r) := by
  unfold mass
  exact continuous_finsetSum _ (fun j _ => continuous_entry r j)

private lemma continuous_score (S : Fin 4 → Fin 3 → ℝ) (k : Fin 3) :
    Continuous (fun W : Weight => score S W k) := by
  unfold score
  exact continuous_finsetSum _ (fun r _ =>
    continuous_finsetSum _ (fun j _ => (continuous_entry r j).mul continuous_const))

private lemma orthant_closed (S : Fin 4 → Fin 3 → ℝ) (σ : Fin 3 → ℝ) :
    IsClosed (orthant S σ) := by
  rw [show orthant S σ =
      (⋂ r, ⋂ j, {W | 0 ≤ W r j}) ∩
      (⋂ r, {W | mass W r = 1}) ∩
      (⋂ k, {W | 0 ≤ σ k * score S W k}) by
    ext W
    simp [orthant, rowStochastic, and_assoc]]
  exact
    ((isClosed_iInter fun r => isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_entry r j)).inter
      (isClosed_iInter fun r => isClosed_eq (continuous_mass r) continuous_const)).inter
      (isClosed_iInter fun k => isClosed_le continuous_const
        (continuous_const.mul (continuous_score S k)))

private lemma orthant_compact (S : Fin 4 → Fin 3 → ℝ) (σ : Fin 3 → ℝ) :
    IsCompact (orthant S σ) := by
  apply isCompact_Icc.of_isClosed_subset (orthant_closed S σ)
  intro W hW
  refine ⟨hW.1.1, fun r j => ?_⟩
  change W r j ≤ 1
  rw [← hW.1.2 r]
  exact single_le_sum (fun i _ => hW.1.1 r i) (mem_univ j)

private lemma signed_abs (a s : ℝ) (hs : s = 1 ∨ s = -1) (h : 0 ≤ s * a) :
    |a| = s * a := by
  rcases hs with rfl | rfl
  · simpa only [one_mul] using abs_of_nonneg (by simpa only [one_mul] using h : 0 ≤ a)
  · simp only [neg_mul, one_mul] at h ⊢
    exact abs_of_nonpos (neg_nonneg.mp h)

private def dualCost (c : Weight) (S : Fin 4 → Fin 3 → ℝ) (e : ℝ) (W : Weight) : ℝ :=
  linearCost c W + e * ∑ k, |score S W k|

/-- Any stochastic matrix has an orthant-extreme certificate with no larger dual cost. -/
private theorem exists_extreme_le (c : Weight) (S : Fin 4 → Fin 3 → ℝ) (e : ℝ)
    {W : Weight} (hW : rowStochastic W) :
    ∃ σ V, V ∈ (orthant S σ).extremePoints ℝ ∧ dualCost c S e V ≤ dualCost c S e W := by
  let σ (k : Fin 3) : ℝ := if 0 ≤ score S W k then 1 else -1
  have hσ (k : Fin 3) : σ k = 1 ∨ σ k = -1 := by
    unfold σ
    split <;> simp
  have hWo : W ∈ orthant S σ := by
    refine ⟨hW, fun k => ?_⟩
    unfold σ
    split
    · simpa using ‹0 ≤ score S W k›
    · have hneg : score S W k ≤ 0 := le_of_not_ge ‹¬0 ≤ score S W k›
      simpa using hneg
  let L := (negativeCost c S σ e).toContinuousLinearMap
  have compact := orthant_compact S σ
  obtain ⟨M, hM, hopt⟩ := compact.exists_isMaxOn ⟨W, hWo⟩ L.continuous.continuousOn
  let face := L.toExposed (orthant S σ)
  have face_exposed : IsExposed ℝ (orthant S σ) face := ContinuousLinearMap.toExposed.isExposed
  have hface : face.Nonempty := ⟨M, hM, fun V hV => hopt hV⟩
  obtain ⟨V, hV⟩ := (face_exposed.isCompact compact).extremePoints_nonempty hface
  have hVe := face_exposed.isExtreme.extremePoints_subset_extremePoints hV
  refine ⟨σ, V, hVe, ?_⟩
  have hvw : L W ≤ L V := hV.1.2 W hWo
  change -signedCost c S σ e W ≤ -signedCost c S σ e V at hvw
  have rewrite (X : Weight) (hX : X ∈ orthant S σ) :
      dualCost c S e X = signedCost c S σ e X := by
    unfold dualCost signedCost
    congr 2
    exact sum_congr rfl fun k _ => signed_abs (score S X k) (σ k) (hσ k) (hX.2 k)
  rw [rewrite W hWo, rewrite V hVe.1]
  exact neg_le_neg_iff.mp hvw

/-! ### Half-integral support on an axis -/

/-- Integer twice the greatest half-integer in `[0,1]` below `t`. -/
private noncomputable def axisStep (t : ℝ) : ℕ :=
  if t < 1 / 2 then 0 else if t < 1 then 1 else 2

private theorem axisStep_le_two (t : ℝ) : axisStep t ≤ 2 := by
  unfold axisStep
  split_ifs <;> decide



private theorem axisStep_preserves_cut (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (intercept slope : ℤ) (hslope : slope ≤ 2)
    (hcut : (intercept : ℝ) ≤ (slope : ℝ) * t) :
    (intercept : ℝ) ≤ (slope : ℝ) * ((axisStep t : ℝ) / 2) := by
  have rounded_le : (axisStep t : ℝ) / 2 ≤ t := by
    unfold axisStep
    split_ifs <;> push_cast <;> linarith
  by_cases hs : slope ≤ 0
  · exact hcut.trans (mul_le_mul_of_nonpos_left rounded_le (by exact_mod_cast hs))
  · have h : slope = 1 ∨ slope = 2 := by omega
    have hcast0 : ∀ {z : ℤ}, (z : ℝ) < 1 → (z : ℝ) ≤ 0 := by
      intro z hz
      have hz' : z < 1 := by exact_mod_cast hz
      exact_mod_cast (show z ≤ 0 by omega)
    have hcast1 : ∀ {z : ℤ}, (z : ℝ) < 2 → (z : ℝ) ≤ 1 := by
      intro z hz
      have hz' : z < 2 := by exact_mod_cast hz
      exact_mod_cast (show z ≤ 1 by omega)
    rcases h with h | h <;> subst slope <;> unfold axisStep <;> split_ifs <;>
      simp only [Int.cast_one, Int.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        zero_div, mul_zero, one_mul] at hcut ⊢
    · exact hcast0 (lt_of_le_of_lt hcut (by linarith))
    · have hlt := hcast0 (lt_of_le_of_lt hcut (by linarith))
      linarith
    · linarith
    · exact hcast0 (lt_of_le_of_lt hcut (by linarith))
    · have hle := hcast1 (lt_of_le_of_lt hcut (by linarith))
      linarith
    · linarith


private def axisSign (j : Fin 4) : ℤ := if j.val < 2 then 1 else -1

private def columnCount (step : ℕ) (j : Fin 4) : ℕ :=
  if j.val < 2 then 2 + step else 2 - step

private theorem columnCount_cast (step : ℕ) (hs : step ≤ 2) (j : Fin 4) :
    (columnCount step j : ℝ) = 2 + (axisSign j : ℝ) * (step : ℝ) := by
  unfold columnCount axisSign
  split_ifs <;> push_cast [Nat.cast_sub hs] <;> ring

private theorem columnCount_total (step : ℕ) (hs : step ≤ 2) :
    ∑ j, columnCount step j = 8 := by
  simp [columnCount, Fin.sum_univ_four]
  omega

private theorem sum_axisSign_le_two (S : Finset (Fin 4)) :
    ∑ j ∈ S, axisSign j ≤ 2 := by
  let plus (j : Fin 4) : ℤ := if j.val < 2 then 1 else 0
  have hplus (j : Fin 4) : 0 ≤ plus j := by unfold plus; split_ifs <;> decide
  calc
    _ ≤ ∑ j ∈ S, plus j := sum_le_sum fun j _ => by
      unfold plus axisSign
      split_ifs <;> decide
    _ ≤ ∑ j, plus j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hplus j
    _ = 2 := by
      rw [Fin.sum_univ_four]
      norm_num [plus]

private abbrev RowClone := Fin 4 × Fin 2

private abbrev ColClone (count : Fin 4 → ℕ) := Σ j : Fin 4, Fin (count j)

private theorem supported_clone_bijection (neighbors : Fin 4 → Finset (Fin 4))
    (count : Fin 4 → ℕ) (htotal : ∑ j, count j = 8)
    (hcut : ∀ S : Finset (Fin 4), 2 * S.card ≤ ∑ j ∈ S.biUnion neighbors, count j) :
    ∃ f : RowClone → ColClone count, Function.Bijective f ∧
      ∀ a, (f a).1 ∈ neighbors a.1 := by
  classical
  let rel (a : RowClone) (b : ColClone count) : Prop := b.1 ∈ neighbors a.1
  have hall (T : Finset RowClone) :
      T.card ≤ (univ.filter fun b : ColClone count => ∃ a ∈ T, rel a b).card := by
    let S := T.image Prod.fst
    have hsubset : T ⊆ S ×ˢ (univ : Finset (Fin 2)) := by
      intro a ha
      exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_univ _⟩
    have hrel : (univ.filter fun b : ColClone count => ∃ a ∈ T, rel a b) =
        (S.biUnion neighbors).sigma (fun j => (univ : Finset (Fin (count j)))) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_sigma, mem_biUnion, and_true, S, mem_image]
      constructor
      · rintro ⟨a, ha, hab⟩
        exact ⟨a.1, ⟨a, ha, rfl⟩, hab⟩
      · rintro ⟨j, ⟨a, ha, haj⟩, hj⟩
        exact ⟨a, ha, by simpa only [rel, haj] using hj⟩
    calc
      _ ≤ (S ×ˢ (univ : Finset (Fin 2))).card := card_le_card hsubset
      _ = 2 * S.card := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ S.biUnion neighbors, count j := hcut S
      _ = _ := by rw [hrel, card_sigma]; simp
  obtain ⟨f, hf, hs⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hall
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [RowClone, ColClone, Fintype.card_prod, htotal]⟩, hs⟩

private theorem axis_supported_assignments (W : Fin 4 → Fin 4 → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hnonneg : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j = 1)
    (hcol : ∀ j, ∑ i, W i j = 1 + (axisSign j : ℝ) * t) :
    ∃ chooseColumn : Fin 4 → Fin 2 → Fin 4,
      (∀ i u, 0 < W i (chooseColumn i u)) ∧
      ∀ j, (∑ i, ∑ u : Fin 2, if chooseColumn i u = j then (1 : ℕ) else 0) =
        columnCount (axisStep t) j := by
  classical
  let neighbors (i : Fin 4) := univ.filter (fun j => 0 < W i j)
  have cuts (S : Finset (Fin 4)) :
      2 * S.card ≤ ∑ j ∈ S.biUnion neighbors, columnCount (axisStep t) j := by
    let N := S.biUnion neighbors
    have charge : (S.card : ℝ) ≤ ∑ j ∈ N, (1 + (axisSign j : ℝ) * t) := by
      calc
        _ = ∑ i ∈ S, ∑ j, W i j := by simp [hrow]
        _ = ∑ i ∈ S, ∑ j ∈ N, W i j := by
          apply sum_congr rfl
          intro i hi
          symm
          apply sum_subset (subset_univ N)
          intro j _ hj
          have hj' : ¬ 0 < W i j := fun hp => hj
            (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)
          exact le_antisymm (not_lt.mp hj') (hnonneg i j)
        _ = ∑ j ∈ N, ∑ i ∈ S, W i j := sum_comm
        _ ≤ ∑ j ∈ N, ∑ i, W i j := sum_le_sum fun j _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => hnonneg i j
        _ = _ := by simp only [hcol]
    have rawCut : (((S.card : ℤ) - (N.card : ℤ)) : ℝ) ≤
        ((∑ j ∈ N, axisSign j : ℤ) : ℝ) * t := by
      push_cast
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul] at charge
      linarith
    have rounded := axisStep_preserves_cut t ht0 ht1 ((S.card : ℤ) - (N.card : ℤ))
      (∑ j ∈ N, axisSign j) (sum_axisSign_le_two N) (by simpa only [Int.cast_sub] using rawCut)
    change 2 * S.card ≤ ∑ j ∈ N, columnCount (axisStep t) j
    exact_mod_cast (show (2 : ℝ) * S.card ≤ ∑ j ∈ N, (columnCount (axisStep t) j : ℝ) by
      push_cast at rounded
      simp_rw [columnCount_cast _ (axisStep_le_two t)]
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
      linarith)
  obtain ⟨f, hf, hsupport⟩ := supported_clone_bijection neighbors _
    (columnCount_total _ (axisStep_le_two t)) cuts
  refine ⟨fun i u => (f (i,u)).1, fun i u => (mem_filter.mp (hsupport (i,u))).2, ?_⟩
  intro j
  calc
    _ = ∑ a : RowClone, if (f a).1 = j then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ b : ColClone (columnCount (axisStep t)), if b.1 = j then (1 : ℕ) else 0 :=
      (Equiv.ofBijective f hf).sum_comp
        (fun b : ColClone (columnCount (axisStep t)) => if b.1 = j then (1 : ℕ) else 0)
    _ = columnCount (axisStep t) j := by
      rw [Fintype.sum_sigma]
      have hinner (x : Fin 4) :
          (∑ _ : Fin (columnCount (axisStep t) x), if x = j then (1 : ℕ) else 0) =
            if x = j then columnCount (axisStep t) x else 0 := by
        by_cases hx : x = j <;> simp [hx]
      simp_rw [hinner]
      simp

/-! ### Finite certificate bounds -/

private abbrev Selection := Fin 4 → Fin 4

private def chosen (f : Selection) : Weight := fun r j => if j = f r then 1 else 0

private lemma chosen_stochastic (f : Selection) : rowStochastic (chosen f) := by
  exact ⟨fun r j => by simp [chosen, apply_ite], fun r => by simp [mass, chosen]⟩

private def paired (f g : Selection) : Weight := fun r j => (chosen f r j + chosen g r j) / 2

private lemma paired_stochastic (f g : Selection) : rowStochastic (paired f g) := by
  have hf := chosen_stochastic f
  have hg := chosen_stochastic g
  refine ⟨fun r j => div_nonneg (add_nonneg (hf.1 r j) (hg.1 r j)) (by norm_num), fun r => ?_⟩
  simp only [mass, paired]
  rw [← sum_div, sum_add_distrib]
  change (mass (chosen f) r + mass (chosen g) r) / 2 = 1
  rw [hf.2 r, hg.2 r]
  norm_num

private def onAxis (S : Fin 4 → Fin 3 → ℝ) (W : Weight) : Prop :=
  ∃ k : Fin 3, ∀ i : Fin 3, i ≠ k → score S W i = 0

private def normalL1 (S : Fin 4 → Fin 3 → ℝ) (W : Weight) : ℝ := ∑ k, |score S W k|

private def requiredRadius (c : Weight) (S : Fin 4 → Fin 3 → ℝ) (W : Weight) : ℝ :=
  if normalL1 S W = 0 then 0 else -linearCost c W / normalL1 S W

private def certificateRadius (c : Weight) (S : Fin 4 → Fin 3 → ℝ) :
    Option (Selection ⊕ (Selection × Selection)) → ℝ := by
  classical
  exact fun certificate =>
    match certificate with
    | none => 0
    | some (.inl f) => requiredRadius c S (chosen f)
    | some (.inr (f, g)) =>
      if onAxis S (paired f g) then requiredRadius c S (paired f g) else 0

/-- Zero and all single-selection and equal-pair certificates on a coordinate axis. -/
private noncomputable def leastRadius (c : Weight) (S : Fin 4 → Fin 3 → ℝ) : ℝ :=
  sSup (Set.range (certificateRadius c S))

private lemma certificate_le (c : Weight) (S : Fin 4 → Fin 3 → ℝ)
    (i : Option (Selection ⊕ (Selection × Selection))) :
    certificateRadius c S i ≤ leastRadius c S :=
  le_csSup (Set.finite_range (certificateRadius c S)).bddAbove (Set.mem_range_self i)

private lemma radius_le_iff (c : Weight) (S : Fin 4 → Fin 3 → ℝ) (W : Weight) (e : ℝ)
    (he : 0 ≤ e) (hz : normalL1 S W = 0 → 0 ≤ linearCost c W) :
    requiredRadius c S W ≤ e ↔ 0 ≤ dualCost c S e W := by
  change requiredRadius c S W ≤ e ↔ 0 ≤ linearCost c W + e * normalL1 S W
  by_cases h : normalL1 S W = 0
  · simpa [requiredRadius, h, he] using hz h
  · have hn : 0 < normalL1 S W := by
      have : 0 ≤ normalL1 S W := sum_nonneg fun k _ => abs_nonneg _
      exact lt_of_le_of_ne this (Ne.symm h)
    rw [requiredRadius, ite_eq_right h, div_le_iff₀ hn]
    constructor <;> intro hb <;> linarith

private def choicesNonnegative (c : Weight) (S : Fin 4 → Fin 3 → ℝ) (δ : Fin 3 → ℝ) : Prop :=
  ∀ f : Selection, 0 ≤ ∑ r, (c r (f r) + ∑ k, S (f r) k * δ k)

private lemma zero_effort_feasible (c : Weight) (S : Fin 4 → Fin 3 → ℝ)
    (hFeasible : ∃ δ, choicesNonnegative c S δ) (W : Weight) (hW : rowStochastic W)
    (h : normalL1 S W = 0) : 0 ≤ linearCost c W := by
  obtain ⟨δ, hδ⟩ := hFeasible
  let e := ∑ k : Fin 3, |δ k|
  have he : 0 ≤ e := sum_nonneg fun k _ => abs_nonneg _
  have hbox : ∀ k, |δ k| ≤ e := fun k =>
    single_le_sum (f := fun k => |δ k|) (fun k _ => abs_nonneg _) (mem_univ k)
  have hcost : 0 ≤ dualCost c S e W :=
    (box_row_choice_iff c S e he).mp ⟨δ, hbox, hδ⟩ W hW.1 hW.2
  change 0 ≤ linearCost c W + e * normalL1 S W at hcost
  simpa [h] using hcost

private def hasExtremeCertificates (S : Fin 4 → Fin 3 → ℝ) : Prop :=
  ∀ (σ : Fin 3 → ℝ) (W : Weight), W ∈ (orthant S σ).extremePoints ℝ →
    (∃ f, W = chosen f) ∨ (∃ f g, W = paired f g ∧ onAxis S W) ∨ normalL1 S W = 0

/-- The single and paired bounds are sufficient as soon as they cover the orthant extrema. -/
private theorem exists_correction_iff (c : Weight) (S : Fin 4 → Fin 3 → ℝ)
    (hFeasible : ∃ δ, choicesNonnegative c S δ) (hClass : hasExtremeCertificates S) (e : ℝ) :
    (∃ δ, (∀ k, |δ k| ≤ e) ∧ choicesNonnegative c S δ) ↔ leastRadius c S ≤ e := by
  classical
  constructor
  · rintro ⟨δ, hδ, hOK⟩
    have he : 0 ≤ e := (abs_nonneg _).trans (hδ 0)
    have hW (W : Weight) (hRow : rowStochastic W) :
        requiredRadius c S W ≤ e :=
      (radius_le_iff c S W e he (zero_effort_feasible c S hFeasible W hRow)).mpr
        ((box_row_choice_iff c S e he).mp ⟨δ, hδ, hOK⟩ W hRow.1 hRow.2)
    unfold leastRadius
    refine csSup_le ⟨_, Set.mem_range_self none⟩ ?_
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact he
    | some sub =>
      rcases sub with f | ⟨f, g⟩
      · exact hW (chosen f) (chosen_stochastic f)
      · by_cases h : onAxis S (paired f g)
        · simpa [certificateRadius, h] using hW (paired f g) (paired_stochastic f g)
        · simpa [certificateRadius, h] using he
  · intro hle
    have he : 0 ≤ e := (certificate_le c S none).trans hle
    exact (box_row_choice_iff c S e he).mpr fun W hn hm => by
      obtain ⟨σ, V, hV, hmin⟩ := exists_extreme_le c S e ⟨hn, hm⟩
      apply le_trans _ hmin
      apply (radius_le_iff c S V e he (zero_effort_feasible c S hFeasible V hV.1.1)).mp
      rcases hClass σ V hV with ⟨f, rfl⟩ | ⟨f, g, hfg, hAxis⟩ | hzero
      · exact (certificate_le c S (.some (.inl f))).trans hle
      · subst V
        simpa [certificateRadius, hAxis] using
          (certificate_le c S (.some (.inr (f, g)))).trans hle
      · simpa [requiredRadius, hzero] using he

/-! ### The Pauli sign tetrahedron on an axis -/

private def tetraSign (j : Fin 4) (k : Fin 3) : ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] j k

private def normal (W : Weight) (k : Fin 3) : ℝ :=
  ∑ i, ∑ j, W i j * tetraSign j k

private noncomputable def rowDiracAverage (f g : Fin 4 → Fin 4) (i j : Fin 4) : ℝ :=
  ((if f i = j then 1 else 0) + (if g i = j then 1 else 0)) / 2

private def axisColumnMap (k : Fin 3) (forward : Bool) (j : Fin 4) : Fin 4 :=
  (if forward then ![![0,1,2,3], ![0,2,1,3], ![0,3,1,2]]
    else ![![2,3,0,1], ![1,3,0,2], ![1,2,0,3]]) k j

private theorem axisColumnMap_bijective :
    ∀ (k : Fin 3) (forward : Bool), Function.Bijective (axisColumnMap k forward) := by
  decide

private noncomputable def axisColumns (k : Fin 3) (forward : Bool) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (axisColumnMap k forward) (axisColumnMap_bijective k forward)

private def orientation (forward : Bool) : ℝ := if forward then 1 else -1

private theorem sign_axisColumns (k : Fin 3) (forward : Bool) (j : Fin 4) :
    tetraSign (axisColumns k forward j) k = orientation forward * (axisSign j : ℝ) := by
  cases forward <;> fin_cases k <;> fin_cases j <;>
    norm_num [tetraSign, axisColumns, axisColumnMap, orientation, axisSign]

private theorem orientation_sq (forward : Bool) : orientation forward * orientation forward = 1 := by
  cases forward <;> norm_num [orientation]

private theorem normal_eq_col (W : Weight) (k : Fin 3) :
    normal W k = ∑ j, (∑ i, W i j) * tetraSign j k := by
  unfold normal
  rw [sum_comm]
  simp only [sum_mul]

private theorem tetra_column_inverse (c : Fin 4 → ℝ) (j : Fin 4) :
    4 * c j = (∑ a, c a) +
      ∑ k, (∑ a, c a * tetraSign a k) * tetraSign j k := by
  fin_cases j <;>
    simp [tetraSign, Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

private theorem axis_col_formula (W : Weight) (hrow : ∀ i, ∑ j, W i j = 1) (k : Fin 3)
    (hzero : ∀ l, l ≠ k → normal W l = 0) (j : Fin 4) :
    (∑ i, W i j) = 1 + tetraSign j k * normal W k / 4 := by
  have total : (∑ j, ∑ i, W i j) = 4 := by
    rw [sum_comm]
    simp [hrow]
  have h := tetra_column_inverse (fun j => ∑ i, W i j) j
  simp only [← normal_eq_col, total] at h
  have sparse : (∑ l, normal W l * tetraSign j l) = normal W k * tetraSign j k := by
    apply sum_eq_single k
    · intro l _ hl
      simp [hzero l hl]
    · simp
  rw [sparse] at h
  linarith

private theorem off_axis_normal_of_cols (W : Weight) (k : Fin 3) (u : ℝ)
    (hcol : ∀ j, (∑ i, W i j) = 1 + tetraSign j k * u)
    (l : Fin 3) (hl : l ≠ k) : normal W l = 0 := by
  rw [normal_eq_col]
  simp_rw [hcol]
  fin_cases k <;> fin_cases l <;> norm_num at hl <;>
    norm_num [tetraSign, Fin.sum_univ_four] <;> ring

/-- Weight matrices with an axis-aligned normal admit two supported selections
whose average preserves the two zero coordinates. -/
private theorem axis_supported_dirac_average (W : Weight) (k : Fin 3)
    (hnonneg : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, ∑ j, W i j = 1)
    (hzero : ∀ l, l ≠ k → normal W l = 0) :
    ∃ f g : Fin 4 → Fin 4,
      (∀ i, 0 < W i (f i) ∧ 0 < W i (g i)) ∧
      ∀ l, l ≠ k → normal (rowDiracAverage f g) l = 0 := by
  classical
  let forward : Bool := decide (0 ≤ normal W k)
  let e := axisColumns k forward
  let t := |normal W k| / 4
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) (by norm_num)
  have horient : orientation forward * normal W k = |normal W k| := by
    by_cases ht : 0 ≤ normal W k
    · simp [forward, orientation, ht, abs_of_nonneg]
    · simp [forward, orientation, ht, abs_of_nonpos (le_of_not_ge ht)]
  have cols (j : Fin 4) :
      (∑ i, W i (e j)) = 1 + (axisSign j : ℝ) * t := by
    have h := axis_col_formula W hrow k hzero (e j)
    rw [show tetraSign (e j) k = orientation forward * (axisSign j : ℝ) from
      sign_axisColumns k forward j] at h
    calc
      _ = 1 + (axisSign j : ℝ) * ((orientation forward * normal W k) / 4) := by
        rw [h]
        ring
      _ = _ := by rw [horient]
  have hminus : (axisSign 2 : ℝ) = -1 := by norm_num [axisSign]
  have ht1 : t ≤ 1 := by
    have hn : 0 ≤ ∑ i, W i (e 2) := sum_nonneg fun i _ => hnonneg i _
    rw [cols, hminus] at hn
    linarith
  obtain ⟨choose, hsupp, hcount⟩ := axis_supported_assignments
    (fun i j => W i (e j)) t ht0 ht1 (fun i j => hnonneg i _)
    (fun i => (Equiv.sum_comp e (W i)).trans (hrow i)) cols
  let f (i : Fin 4) := e (choose i 0)
  let g (i : Fin 4) := e (choose i 1)
  refine ⟨f, g, fun i => ⟨hsupp i 0, hsupp i 1⟩, ?_⟩
  let rounded := (axisStep t : ℝ) / 2
  have averagedCols (j : Fin 4) :
      (∑ i, rowDiracAverage f g i (e j)) = 1 + (axisSign j : ℝ) * rounded := by
    have hc : (∑ i, ∑ u : Fin 2, if choose i u = j then (1 : ℝ) else 0) =
        (columnCount (axisStep t) j : ℝ) := by
      exact_mod_cast (hcount j)
    have hcount' : (columnCount (axisStep t) j : ℝ) =
        2 + (axisSign j : ℝ) * (axisStep t : ℝ) := by
      unfold columnCount axisSign
      split_ifs <;> push_cast [Nat.cast_sub (axisStep_le_two t)] <;> ring
    simp only [rowDiracAverage, f, g, e.injective.eq_iff]
    simp only [Fin.sum_univ_two] at hc
    rw [← sum_div, hc, hcount']
    dsimp only [rounded]
    ring
  have originalCols (j : Fin 4) :
      (∑ i, rowDiracAverage f g i j) =
        1 + tetraSign j k * (orientation forward * rounded) := by
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [averagedCols, show tetraSign (e j) k = orientation forward * (axisSign j : ℝ) from
      sign_axisColumns k forward j]
    have ho := orientation_sq forward
    calc
      _ = 1 + (orientation forward * orientation forward) * ((axisSign j : ℝ) * rounded) := by
        rw [ho, one_mul]
      _ = _ := by ring
  intro l hl
  exact off_axis_normal_of_cols _ _ _ originalCols l hl

/-! ### Support with one active coordinate -/

/-- If the positive columns carry total mass two, they can be selected in exactly two rows. -/
private theorem exists_supported_choice_balanced (W : Fin 4 → Fin 4 → ℝ) (sign : Fin 4 → Bool)
    (hW : ∀ r j, 0 ≤ W r j) (hrow : ∀ r, ∑ j, W r j = 1)
    (hplus : (∑ r, ∑ j, if sign j then W r j else 0) = 2) :
    ∃ f : Fin 4 → Fin 4, (∀ r, 0 < W r (f r)) ∧
      ((Finset.univ.filter fun r => sign (f r)).card = 2) := by
  classical
  let mass (r : Fin 4) : ℝ := ∑ j, if sign j then W r j else 0
  have hnonneg (r : Fin 4) : 0 ≤ mass r := by
    exact sum_nonneg fun j _ => by split_ifs <;> simp [hW]
  have hbound (r : Fin 4) : mass r ≤ 1 := by
    rw [← hrow r]
    exact sum_le_sum fun j _ => by split_ifs <;> simp [hW]
  let forced := (univ : Finset (Fin 4)).filter fun r => mass r = 1
  let available := (univ : Finset (Fin 4)).filter fun r => 0 < mass r
  have hsubset : forced ⊆ available := by
    intro r hr
    have h : mass r = 1 := (mem_filter.mp hr).2
    simp [available, h]
  have hforced : forced.card ≤ 2 := by
    have hcard : (forced.card : ℝ) ≤ 2 := calc
      _ = ∑ r ∈ forced, mass r := by
        rw [show (∑ r ∈ forced, mass r) = ∑ _ ∈ forced, (1 : ℝ) from
          sum_congr rfl fun r hr => (mem_filter.mp hr).2]
        simp
      _ ≤ ∑ r, mass r := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => hnonneg r
      _ = 2 := hplus
    exact_mod_cast hcard
  have havailable : 2 ≤ available.card := by
    have hsum : (∑ r ∈ available, mass r) = ∑ r, mass r := by
      rw [show (∑ r ∈ available, mass r) = ∑ r, if 0 < mass r then mass r else 0 by
        simp only [available, sum_filter]]
      apply sum_congr rfl
      intro r _
      by_cases hr : 0 < mass r
      · simp [hr]
      · simp [le_antisymm (le_of_not_gt hr) (hnonneg r)]
    have hcard : (2 : ℝ) ≤ available.card := calc
      _ = ∑ r ∈ available, mass r := by rw [hsum, hplus]
      _ ≤ ∑ _ ∈ available, (1 : ℝ) := sum_le_sum fun r _ => hbound r
      _ = _ := by simp
    exact_mod_cast hcard
  obtain ⟨chosen, hforced_chosen, hchosen_available, hcard⟩ :=
    exists_subsuperset_card_eq hsubset hforced havailable
  have hchoose (r : Fin 4) : ∃ j, 0 < W r j ∧ ((sign j : Prop) ↔ r ∈ chosen) := by
    by_cases hr : r ∈ chosen
    · have hpositive : 0 < mass r := (mem_filter.mp (hchosen_available hr)).2
      obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg
        (fun j _ => by split_ifs <;> simp [hW])).mp hpositive
      by_cases hsign : sign j = true
      · exact ⟨j, by simpa [hsign] using hj, by simp [hsign, hr]⟩
      · simp [hsign] at hj
    · have hlt : mass r < 1 := lt_of_le_of_ne (hbound r) fun heq =>
        hr (hforced_chosen (mem_filter.mpr ⟨mem_univ _, heq⟩))
      have hsplit : mass r + (∑ j, if sign j then 0 else W r j) = 1 := by
        dsimp [mass]
        rw [← sum_add_distrib, ← hrow r]
        exact sum_congr rfl fun j _ => by split_ifs <;> simp
      have hpositive : 0 < ∑ j, if sign j then 0 else W r j := by linarith
      obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg
        (fun j _ => by split_ifs <;> simp [hW])).mp hpositive
      by_cases hsign : sign j = true
      · simp [hsign] at hj
      · exact ⟨j, by simpa [hsign] using hj, by simp [hsign, hr]⟩
  choose f hf hsign using hchoose
  refine ⟨f, hf, ?_⟩
  have heq : (univ.filter fun r => sign (f r)) = chosen := by
    ext r
    simpa only [mem_filter, mem_univ, true_and] using hsign r
  rw [heq, hcard]

/-! ### Classification of Pauli orthant extrema -/

private noncomputable def positiveSign (k : Fin 3) (j : Fin 4) : Bool :=
  decide (tetraSign j k = 1)

private lemma tetra_sign_expression (j : Fin 4) (k : Fin 3) :
    tetraSign j k = (if positiveSign k j then 2 else 0) - 1 := by
  fin_cases j <;> fin_cases k <;> norm_num [tetraSign, positiveSign]

private lemma normal_positive_mass (W : Weight) (hW : rowStochastic W) (k : Fin 3) :
    score tetraSign W k =
      2 * (∑ r, ∑ j, if positiveSign k j then W r j else 0) - 4 := by
  have entry (r j : Fin 4) : W r j * tetraSign j k =
      2 * (if positiveSign k j then W r j else 0) - W r j := by
    rw [tetra_sign_expression]
    split <;> ring
  have hrows (r : Fin 4) : (∑ j, W r j) = 1 := hW.2 r
  simp_rw [score, entry, sum_sub_distrib, ← mul_sum, hrows]
  norm_num

private lemma chosen_balanced_of_card (f : Selection) (k : Fin 3)
    (h : (univ.filter fun r => positiveSign k (f r)).card = 2) :
    score tetraSign (chosen f) k = 0 := by
  rw [normal_positive_mass _ (chosen_stochastic f)]
  have pick (r : Fin 4) : (∑ j, if positiveSign k j then chosen f r j else 0) =
      if positiveSign k (f r) then 1 else 0 := by
    rw [sum_eq_single (f r)]
    · simp [chosen]
    · intro j _ hj
      simp [chosen, hj]
    · simp
  simp_rw [pick, ← sum_filter]
  norm_num [h]

private lemma support_of_rows (W : Weight) (hW : rowStochastic W) :
    ∃ f : Selection, ∀ r, 0 < W r (f r) := by
  have choose_one (r : Fin 4) : ∃ j : Fin 4, 0 < W r j := by
    have hp : 0 < ∑ j, W r j := by
      change 0 < mass W r
      rw [hW.2 r]
      norm_num
    obtain ⟨j, -, hj⟩ := (sum_pos_iff_of_nonneg (fun j _ => hW.1 r j)).mp hp
    exact ⟨j, hj⟩
  choose f hf using choose_one
  exact ⟨f, hf⟩

private lemma chosen_supported (W : Weight) (f : Selection) (hf : ∀ r, 0 < W r (f r)) :
    ∀ r j, W r j = 0 → chosen f r j = 0 := by
  intro r j h
  have hj : j ≠ f r := by
    rintro rfl
    exact (hf r).ne' h
  simp [chosen, hj]

private lemma two_cover (a b : Fin 3) (hab : a ≠ b) :
    ∃ k : Fin 3, ∀ i, i ≠ k → i = a ∨ i = b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

/-- Every nonzero Pauli orthant extreme point is a single selection or an equal axis pair. -/
private theorem tetra_classified : hasExtremeCertificates tetraSign := by
  classical
  intro σ W hW
  have hRow : rowStochastic W := hW.1.1
  by_cases hAll : ∀ k, score tetraSign W k = 0
  · exact Or.inr (Or.inr (by simp [normalL1, hAll]))
  by_cases hAxis : onAxis tetraSign W
  · obtain ⟨k, hk⟩ := hAxis
    have hkn : score tetraSign W k ≠ 0 := by
      intro hk0
      apply hAll
      intro i
      by_cases hi : i = k
      · simpa only [hi] using hk0
      · exact hk i hi
    obtain ⟨f, g, hp, hz⟩ := axis_supported_dirac_average W k hRow.1 hRow.2 hk
    have hV : paired f g = rowDiracAverage f g := by
      ext r j
      simp [paired, chosen, rowDiracAverage, eq_comm]
    have hs (r j : Fin 4) (hr : W r j = 0) : paired f g r j = 0 := by
      simp [paired, chosen_supported W f (fun i => (hp i).1) r j hr,
        chosen_supported W g (fun i => (hp i).2) r j hr]
    have hactive (i : Fin 3) (hi : score tetraSign W i = 0) : score tetraSign (paired f g) i = 0 := by
      have hik : i ≠ k := by
        rintro rfl
        exact hkn hi
      rw [hV]
      exact hz i hik
    exact Or.inr (Or.inl ⟨f, g,
      (extreme_supported_eq tetraSign σ hW (paired_stochastic f g) hs hactive).symm,
      k, hk⟩)
  by_cases hSome : ∃ k, score tetraSign W k = 0
  · obtain ⟨k, hk⟩ := hSome
    have hunique (i : Fin 3) (hi : score tetraSign W i = 0) : i = k := by
      by_contra h
      obtain ⟨j, hj⟩ := two_cover i k h
      exact hAxis ⟨j, fun l hl => (hj l hl).elim (fun eq => eq ▸ hi) (fun eq => eq ▸ hk)⟩
    have hplus : (∑ r, ∑ j, if positiveSign k j then W r j else 0) = 2 := by
      linarith [normal_positive_mass W hRow k]
    obtain ⟨f, hf, hc⟩ := exists_supported_choice_balanced W (positiveSign k) hRow.1 hRow.2 hplus
    have hactive (i : Fin 3) (hi : score tetraSign W i = 0) : score tetraSign (chosen f) i = 0 := by
      rw [hunique i hi]
      exact chosen_balanced_of_card f k hc
    exact Or.inl ⟨f, (extreme_supported_eq tetraSign σ hW
      (chosen_stochastic f) (chosen_supported W f hf) hactive).symm⟩
  · obtain ⟨f, hf⟩ := support_of_rows W hRow
    exact Or.inl ⟨f, (extreme_supported_eq tetraSign σ hW
      (chosen_stochastic f) (chosen_supported W f hf) fun k hk => (hSome ⟨k, hk⟩).elim).symm⟩

/-! ### The signed Pauli calibration table -/

private def patternSign (j : Fin 4) (k : Fin 3) : ℤ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] j k

private def patternColumn (rev : Bool) (s j : Fin 4) : Fin 4 :=
  s ^^^ ((if rev then ![1, 2, 3, 0] else ![2, 0, 1, 3]) j)

private def indexedCell (rev : Bool) (s j : Fin 4) : PauliCell :=
  fixedCycleBlocks rev (s, patternColumn rev s j)

private theorem column_surj (rev : Bool) (s : Fin 4) :
    Function.Surjective (patternColumn rev s) := by
  cases rev <;> fin_cases s <;> decide

private theorem cell_sign (rev : Bool) (s j : Fin 4) (k : Fin 3) :
    productSign (observedCycle rev k) (indexedCell rev s j) = patternSign j k := by
  cases rev <;> fin_cases s <;> fin_cases j <;> fin_cases k <;> decide

private theorem block_floor_iff (rev : Bool) (B : PauliCell → ℝ) :
    (0 ≤ ∑ s, blockFloor (fixedCycleBlocks rev) B s) ↔
      ∀ f : Fin 4 → Fin 4, 0 ≤ ∑ s, B (indexedCell rev s (f s)) := by
  classical
  constructor
  · intro h f
    apply h.trans (sum_le_sum fun s _ => ?_)
    unfold blockFloor
    exact min'_le _ _ (mem_image_of_mem _ (mem_univ (patternColumn rev s (f s))))
  · intro h
    have hmin (s : Fin 4) : ∃ j, B (indexedCell rev s j) =
        blockFloor (fixedCycleBlocks rev) B s := by
      have hmin := min'_mem ((univ : Finset (Fin 4)).image
        (fun j => B (fixedCycleBlocks rev (s, j)))) (univ_nonempty.image _)
      obtain ⟨j, -, hj⟩ := mem_image.mp hmin
      obtain ⟨k, rfl⟩ := column_surj rev s j
      exact ⟨k, hj⟩
    choose f hf using hmin
    simpa only [hf] using h f

/-- The cell costs at the measured record, in units of one sixteenth. -/
private noncomputable def cellCost (rev : Bool) (p r q : StdSimplex ℝ (Fin 4))
    (g : Fin 3 → ℝ) (s j : Fin 4) : ℝ :=
  let ij := indexedCell rev s j
  16 * signedCycleTable rev p.weights r.weights q.weights g ij.1 ij.2

private theorem shifted_cost (rev : Bool) (p r q : StdSimplex ℝ (Fin 4))
    (g δ : Fin 3 → ℝ) (s j : Fin 4) :
    cellCost rev p r q (g + δ) s j =
      cellCost rev p r q g s j + ∑ k, (patternSign j k : ℝ) * δ k := by
  change 16 * signedCycleTable rev _ _ _ (g + δ) _ _ =
    16 * signedCycleTable rev _ _ _ g _ _ + _
  simp only [signedCycleTable, Pi.add_apply, Prod.eta, cell_sign, add_mul, sum_add_distrib]
  rw [show (∑ k, (patternSign j k : ℝ) * δ k) = ∑ k, δ k * (patternSign j k : ℝ) by
    exact sum_congr rfl (fun k _ => mul_comm _ _)]
  ring

private theorem record_iff_row_choices (rev : Bool) (p r q : StdSimplex ℝ (Fin 4))
    (g δ : Fin 3 → ℝ) :
    (∃ table, realizesCyclicRecord rev p.weights r.weights q.weights (g + δ) table) ↔
      ∀ f : Fin 4 → Fin 4,
        0 ≤ ∑ s, (cellCost rev p r q g s (f s) + ∑ k, (patternSign (f s) k : ℝ) * δ k) := by
  rw [(cyclic_record_compatibility rev p r q (g + δ)).1, block_floor_iff]
  apply forall_congr'
  intro f
  simp_rw [← shifted_cost, cellCost, ← mul_sum]
  exact (mul_nonneg_iff_of_pos_left (by norm_num : 0 < (16 : ℝ))).symm

/-! ### Sharp tolerance for the measured record -/

private lemma tetra_eq_pattern (j : Fin 4) (k : Fin 3) :
    (patternSign j k : ℝ) = tetraSign j k := by
  fin_cases j <;> fin_cases k <;> norm_num [patternSign, tetraSign]

private lemma realized_adjustment (rev : Bool) (p r q : StdSimplex ℝ (Fin 4))
    (g δ : Fin 3 → ℝ) :
    (∃ table, realizesCyclicRecord rev p.weights r.weights q.weights (g + δ) table) ↔
      choicesNonnegative (cellCost rev p r q g) tetraSign δ := by
  simpa only [choicesNonnegative, tetra_eq_pattern] using record_iff_row_choices rev p r q g δ

/-- The finite single-selection and equal-axis-pair threshold in the measured coordinates. -/
noncomputable def calibrationRadius (rev : Bool) (p r q : StdSimplex ℝ (Fin 4))
    (g : Fin 3 → ℝ) : ℝ :=
  leastRadius (cellCost rev p r q g) tetraSign

/-- For either orientation and any fixed feasible three laws, the selection threshold
is the attained least coordinatewise tolerance of an actual common nonnegative table. -/
theorem sharp_nonuniform_cyclic_tolerance (rev : Bool) (p r q : StdSimplex ℝ (Fin 4))
    (g : Fin 3 → ℝ)
    (hFeasible : ∃ h table, realizesCyclicRecord rev p.weights r.weights q.weights h table) :
    IsLeast {e : ℝ | ∃ h table, realizesCyclicRecord rev p.weights r.weights q.weights h table ∧
      ∀ k, |h k - g k| ≤ e} (calibrationRadius rev p r q g) := by
  have choicesFeasible : ∃ δ, choicesNonnegative (cellCost rev p r q g) tetraSign δ := by
    obtain ⟨h, table, hh⟩ := hFeasible
    refine ⟨h - g, (realized_adjustment rev p r q g (h - g)).mp ⟨table, ?_⟩⟩
    simpa only [add_sub_cancel] using hh
  have threshold (e : ℝ) :
      (∃ h table, realizesCyclicRecord rev p.weights r.weights q.weights h table ∧
        ∀ k, |h k - g k| ≤ e) ↔ calibrationRadius rev p r q g ≤ e := by
    rw [calibrationRadius,
      ← exists_correction_iff (cellCost rev p r q g) tetraSign choicesFeasible tetra_classified e]
    constructor
    · rintro ⟨h, table, ht, hbox⟩
      refine ⟨h - g, hbox, (realized_adjustment rev p r q g (h - g)).mp ⟨table, ?_⟩⟩
      simpa only [add_sub_cancel] using ht
    · rintro ⟨δ, hbox, hδ⟩
      obtain ⟨table, ht⟩ := (realized_adjustment rev p r q g δ).mpr hδ
      refine ⟨g + δ, table, ht, fun k => ?_⟩
      simpa only [Pi.add_apply, add_sub_cancel_left] using hbox k
  exact ⟨(threshold _).mpr le_rfl, fun e he => (threshold e).mp he⟩

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNonuniformTolerance
