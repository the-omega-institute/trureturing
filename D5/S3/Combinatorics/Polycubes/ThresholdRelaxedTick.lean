/- GID: D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdRelaxedTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Ring]
   utility: none
   digest: Two-change threshold covers preserve the floored tick for odd r ≥ 3 and k ≤ r + 4. -/

import D5.S3.Combinatorics.Polycubes.ThresholdPairOptima
import D5.S3.Combinatorics.Polycubes.ThresholdPairCarriers
import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
import D5.S3.Combinatorics.Polycubes.IntervalHeightDual
import Mathlib.Algebra.Order.Floor.Ring

/-! Two-change threshold covers preserve the floored tick for odd r ≥ 3 and k ≤ r + 4. -/

set_option autoImplicit false

open Finset
open D5.S3.Combinatorics.Polycubes.GroupedFillTick
open D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
open D5.S3.Combinatorics.Polycubes.IntervalHeightDual
open D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction

open D5.S3.Combinatorics.Polycubes.ThresholdPairCarriers D5.S3.Combinatorics.Polycubes.ThresholdPairOptima

namespace D5.S3.Combinatorics.Polycubes.ThresholdRelaxedTick

private theorem residue_best_within_one_unless_opposite_minima {I : Type*}
    (cost : I → ℤ) (p₁ p₂ : I → Bool) (best best₀ best₁ : ℤ)
    (hbest : IsLeast (Set.range cost) best)
    (h₀ : IsLeast (Set.range fun i => cost i - (if p₁ i then 1 else 0) -
      (if p₂ i then 1 else 0)) best₀)
    (h₁ : IsLeast (Set.range fun i => cost i - (if p₁ i then 0 else 1) -
      (if p₂ i then 0 else 1)) best₁)
    (hno : ¬ ((∃ i, cost i = best ∧ p₁ i = true ∧ p₂ i = true) ∧
      (∃ j, cost j = best ∧ p₁ j = false ∧ p₂ j = false))) :
    max best₀ best₁ ≤ best ∧ best ≤ max best₀ best₁ + 1 := by
  obtain ⟨i, hmin⟩ := hbest.1
  have min0 := h₀.2 ⟨i, rfl⟩
  have min1 := h₁.2 ⟨i, rfl⟩
  have upper : max best₀ best₁ ≤ best := by
    have r₀ : best₀ ≤ best := by
      change cost i = best at hmin
      change best₀ ≤ cost i - (if p₁ i then 1 else 0) - (if p₂ i then 1 else 0) at min0
      cases a : p₁ i <;> cases b : p₂ i <;> simp [a, b, hmin] at min0 min1 <;> omega
    have r₁ : best₁ ≤ best := by
      change cost i = best at hmin
      change best₁ ≤ cost i - (if p₁ i then 0 else 1) - (if p₂ i then 0 else 1) at min1
      cases a : p₁ i <;> cases b : p₂ i <;> simp [a, b, hmin] at min0 min1 <;> omega
    exact max_le r₀ r₁
  refine ⟨upper, ?_⟩
  by_contra! farther
  have low0 : best₀ ≤ best - 2 := by have h := le_max_left best₀ best₁; omega
  have low1 : best₁ ≤ best - 2 := by have h := le_max_right best₀ best₁; omega
  obtain ⟨j, jCost⟩ := h₀.1
  obtain ⟨l, lCost⟩ := h₁.1
  have jBound : best ≤ cost j := hbest.2 ⟨j, rfl⟩
  have lBound : best ≤ cost l := hbest.2 ⟨l, rfl⟩
  change cost j - (if p₁ j then 1 else 0) - (if p₂ j then 1 else 0) = best₀ at jCost
  change cost l - (if p₁ l then 0 else 1) - (if p₂ l then 0 else 1) = best₁ at lCost
  apply hno
  constructor
  · refine ⟨j, ?_⟩
    cases a : p₁ j <;> cases b : p₂ j <;> simp [a,b] at jCost ⊢ <;> omega
  · refine ⟨l, ?_⟩
    cases a : p₁ l <;> cases b : p₂ l <;> simp [a,b] at lCost ⊢ <;> omega

private theorem integer_tick_of_one_point_relaxation (base grid real : ℤ)
    (even : (base + grid) % 2 = 0) (order : grid ≤ real) (gap : real ≤ grid + 1) :
    (base + grid) / 2 = (base + real) / 2 := by omega


private theorem residue_floor_cost (a b c p : ℤ) (e : Bool) :
    2 * ((a - (if e then 1 else 0)) / 2 + (b - (if e then 1 else 0)) / 2 + c)
        + (2 * (if e then 1 else 0) + p) =
      (a + b + 2 * c + p) - (if a % 2 = (if e then 1 else 0) then 0 else 1)
        - (if b % 2 = (if e then 1 else 0) then 0 else 1) := by
  cases e <;> simp <;> split_ifs <;> omega


private def reflectedEndpoint (r : ℕ) (root row : Bool) : ℤ :=
  (if row then 1 else -1) * (if root then 1 else (r : ℤ))

private def uncovered (root a b : Bool) : Prop := a = root ∧ b = root
instance (root a b : Bool) : Decidable (uncovered root a b) := by
  unfold uncovered
  infer_instance

private theorem axis_pair_identity (r : ℕ) (odd : r % 2 = 1) (root a b : Bool) :
    (reflectedEndpoint r root a + reflectedEndpoint r root b) / 2 +
      (if uncovered root a b then 2 * ((r / 2 : ℕ) : ℤ) else 0) =
    (if a || b then 1 else 0) + (r : ℤ) * (if a && b then 1 else 0) - 1 := by
  cases root <;> cases a <;> cases b <;> simp [reflectedEndpoint, uncovered] <;> omega

private theorem half_sum_pair {G : Type*} [Fintype G] (f : G → ℤ)
    (even : ∀ g, f g % 2 = 0) :
    (∑ g, f g) / 2 = ∑ g, f g / 2 := by
  have h (g : G) : f g = 2 * (f g / 2) := by have := even g; omega
  have total := sum_congr (s₁ := (univ : Finset G)) rfl (fun g _ => h g)
  rw [← mul_sum] at total
  rw [show (∑ g, f g) = 2 * (∑ g, f g / 2) from total]
  omega

private theorem reflected_axis_pair_cost {k r : ℕ} (odd : r % 2 = 1)
    (R A C : Finset (Fin k)) :
    ((∑ x : Fin k, reflectedEndpoint r (decide (x ∈ R)) (decide (x ∈ A))) +
      (∑ x : Fin k, reflectedEndpoint r (decide (x ∈ R)) (decide (x ∈ C)))) / 2 +
      2 * (∑ x : Fin k, if uncovered (decide (x ∈ R)) (decide (x ∈ A)) (decide (x ∈ C))
        then ((r / 2 : ℕ) : ℤ) else 0) =
      ((A ∪ C).card : ℤ) + (r : ℤ) * (A ∩ C).card - k := by
  classical
  rw [← sum_add_distrib, half_sum_pair]
  · simp_rw [mul_sum]
    rw [← sum_add_distrib]
    have h (x : Fin k) := axis_pair_identity r odd (decide (x ∈ R))
      (decide (x ∈ A)) (decide (x ∈ C))
    have h' (x : Fin k) :
        (reflectedEndpoint r (decide (x ∈ R)) (decide (x ∈ A)) +
          reflectedEndpoint r (decide (x ∈ R)) (decide (x ∈ C))) / 2 +
          2 * (if uncovered (decide (x ∈ R)) (decide (x ∈ A)) (decide (x ∈ C))
            then ((r / 2 : ℕ) : ℤ) else 0) =
          (if (decide (x ∈ A) || decide (x ∈ C)) then 1 else 0) +
            (r : ℤ) * (if (decide (x ∈ A) && decide (x ∈ C)) then 1 else 0) - 1 := by
      rw [mul_ite, mul_zero]
      exact h x
    have sumEq := sum_congr (s₁ := (univ : Finset (Fin k))) rfl fun x _ => h' x
    rw [sumEq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, sum_boole, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hu : ({x | x ∈ A ∨ x ∈ C} : Finset (Fin k)) = A ∪ C := by ext x; simp
    have hi : ({x | x ∈ A ∧ x ∈ C} : Finset (Fin k)) = A ∩ C := by ext x; simp
    rw [hu, hi]
  · intro x
    cases decide (x ∈ R) <;> cases decide (x ∈ A) <;> cases decide (x ∈ C) <;>
      simp [reflectedEndpoint] <;> omega


private theorem grouped_sum_axis {k : ℕ} (M : Finset (Finset (Fin k)))
    (f : Finset (Finset (Fin k)) → ℤ) :
    (∑ g : ↥(groups M), ((axesAt M g.val).card : ℤ) * f g.val) =
      ∑ x : Fin k, f (mask M x) := by
  classical
  calc
    _ = ∑ g ∈ groups M, ((axesAt M g).card : ℤ) * f g := by
      rw [← sum_attach (groups M) (fun g => ((axesAt M g).card : ℤ) * f g)]
      rfl
    _ = ∑ g ∈ groups M, ∑ x ∈ axesAt M g, f (mask M x) := by
      apply sum_congr rfl
      intro g _
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro x hx
      rw [show mask M x = g from (mem_filter.mp hx).2]
    _ = _ := sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem _ (mem_univ x)) _

private theorem oriented_offset_axis {k m r : ℕ} (odd : r % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (i : Fin (m + 1)) :
    orientedOffset (groupMember rows) (rowOffset M r (fun j => (rows j).val))
      (groupCapacity r) i =
      ∑ x : Fin k, (if x ∈ (rows i).val then 1 else -1) *
        (if x ∈ (rows 0).val then 1 else (r : ℤ)) := by
  classical
  let f (g : Finset (Finset (Fin k))) : ℤ := (if (rows i).val ∈ g then 1 else -1) *
    (if (rows 0).val ∈ g then 1 else (r : ℤ))
  rw [← show (∑ x : Fin k, f (mask M x)) =
    ∑ x : Fin k, (if x ∈ (rows i).val then 1 else -1) *
      (if x ∈ (rows 0).val then 1 else (r : ℤ)) from by
        apply sum_congr rfl
        intro x _
        simp [f, mask, (rows i).property, (rows 0).property]]
  rw [← grouped_sum_axis]
  unfold orientedOffset rowOffset
  rw [← sum_attach (groups M) (fun W => rowSign (fun j => (rows j).val) W i * low M r W),
    mul_sum]
  change (∑ g : ↥(groups M), rowSign (fun j => (rows j).val) g.val i * low M r g.val) +
    (∑ g : ↥(groups M), 2 * (if groupMember rows 0 g then 0 else
      coeff (groupMember rows i g) * groupCapacity r g)) = _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  simp only [f, rowSign, low, groupCapacity, groupMember, coeff, odd, Nat.cast_one, mul_one,
    Nat.cast_mul, decide_eq_true_eq]
  by_cases h0 : (rows 0).val ∈ g.val <;> by_cases hi : (rows i).val ∈ g.val <;>
    simp [h0, hi] <;> nlinarith [show (r : ℤ) = 2 * ((r : ℤ) / 2) + 1 by omega]


private theorem uncovered_axis_sum {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (i j : Fin (m + 1)) :
    (∑ g : ↥(groups M), if opposedCol (groupMember rows) i g = 0 ∧
        opposedCol (groupMember rows) j g = 0 then groupCapacity r g else 0) =
    (∑ x : Fin k, if uncovered (decide (x ∈ (rows 0).val)) (decide (x ∈ (rows i).val))
        (decide (x ∈ (rows j).val)) then ((r / 2 : ℕ) : ℤ) else 0) := by
  classical
  let f (g : Finset (Finset (Fin k))) : ℤ :=
    if uncovered (decide ((rows 0).val ∈ g)) (decide ((rows i).val ∈ g)) (decide ((rows j).val ∈ g))
      then ((r / 2 : ℕ) : ℤ) else 0
  calc
    _ = ∑ g : ↥(groups M), ((axesAt M g.val).card : ℤ) * f g.val := by
      apply sum_congr rfl
      intro g _
      simp [opposedCol, groupMember, groupCapacity, f, uncovered, mul_ite]
    _ = ∑ x : Fin k, f (mask M x) := grouped_sum_axis M f
    _ = _ := by
      apply sum_congr rfl
      intro x _
      simp [f, mask, (rows 0).property, (rows i).property, (rows j).property]

private theorem grouped_odd_pair_cost {k m r : ℕ} (odd : r % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (i j : Fin (m + 1)) :
    let off := rowOffset M r (fun a => (rows a).val)
    let a := orientedOffset (groupMember rows) off (groupCapacity r)
    let B := opposedCol (groupMember rows)
    (a i + a j) / 2 +
      2 * (∑ g : ↥(groups M), if B i g = 0 ∧ B j g = 0 then groupCapacity r g else 0) =
      (((rows i).val ∪ (rows j).val).card : ℤ) +
        (r : ℤ) * ((rows i).val ∩ (rows j).val).card - k := by
  dsimp
  rw [oriented_offset_axis odd, oriented_offset_axis odd]
  have cost := reflected_axis_pair_cost odd (rows 0).val (rows i).val (rows j).val
  rw [← uncovered_axis_sum (r := r) M rows i j] at cost
  simpa only [reflectedEndpoint, decide_eq_true_eq, attach_eq_univ] using cost


private theorem oriented_row_parity_formula {k m r : ℕ} (odd : r % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (i : Fin (m + 1)) :
    ∃ z : ℤ, orientedOffset (groupMember rows) (rowOffset M r (fun j => (rows j).val))
      (groupCapacity r) i =
      -(∑ x : Fin k, if x ∈ (rows 0).val then 1 else (r : ℤ)) +
        2 * ((rows i).val.card : ℤ) + 4 * z := by
  classical
  rw [oriented_offset_axis odd]
  let d (x : Fin k) : ℤ := if x ∈ (rows 0).val then 1 else r
  let e (x : Fin k) : ℤ := if x ∈ (rows i).val then d x / 2 else 0
  refine ⟨∑ x, e x, ?_⟩
  have each (x : Fin k) :
      (if x ∈ (rows i).val then (1 : ℤ) else -1) * d x =
      -d x + 2 * (if x ∈ (rows i).val then 1 else 0) + 4 * e x := by
    have dOdd : d x % 2 = 1 := by
      unfold d
      split <;> omega
    by_cases hx : x ∈ (rows i).val
    · simp [e, hx]
      omega
    · simp [e, hx]
  change (∑ x, (if x ∈ (rows i).val then (1 : ℤ) else -1) * d x) = _
  simp_rw [each]
  rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, sum_boole]
  rw [filter_mem_eq_inter, univ_inter]

private theorem same_row_parity_iff {k m r : ℕ} (odd : r % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (i j : Fin (m + 1)) (p : ℤ) :
    let a := orientedOffset (groupMember rows) (rowOffset M r (fun z => (rows z).val))
      (groupCapacity r)
    ((a i - p) / 2) % 2 = ((a j - p) / 2) % 2 ↔
      (rows i).val.card % 2 = (rows j).val.card % 2 := by
  dsimp
  obtain ⟨a, ha⟩ := oriented_row_parity_formula odd M rows i
  obtain ⟨b, hb⟩ := oriented_row_parity_formula odd M rows j
  rw [ha, hb]
  omega


private def pairPrice {m : ℕ} {G : Type} [Fintype G]
    (B : Matrix (Fin (m + 1)) G ℤ) (d : Fin (m + 1) → ℝ) (c : G → ℝ)
    (pair : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  d pair.1 + d pair.2 + ∑ g, if B pair.1 g = 0 ∧ B pair.2 g = 0 then c g else 0

private theorem pair_price_bounds {m : ℕ} {G : Type} [Fintype G]
    (B : Matrix (Fin (m + 1)) G ℤ) (d : Fin (m + 1) → ℝ) (c : G → ℝ)
    (bits : ∀ i g, B i g = 0 ∨ B i g = 1)
    {t : ℝ} {y : G → ℝ} (hy : ∀ g, 0 ≤ y g ∧ y g ≤ c g)
    (ht : ∀ i, t + ∑ g, (B i g : ℝ) * y g ≤ d i)
    (p : Fin (m + 1) × Fin (m + 1)) :
    2 * t + ∑ g, y g ≤ pairPrice B d c p := by
  have point (g : G) : y g ≤ (B p.1 g : ℝ) * y g + (B p.2 g : ℝ) * y g +
      (if B p.1 g = 0 ∧ B p.2 g = 0 then c g else 0) := by
    obtain ⟨lower, upper⟩ := hy g
    rcases bits p.1 g with h | h <;> rcases bits p.2 g with h' | h' <;>
      simp [h, h'] <;> linarith
  have sumBounds := sum_le_sum (s := (univ : Finset G)) (fun g _ => point g)
  rw [sum_add_distrib, sum_add_distrib] at sumBounds
  have left := ht p.1
  have right := ht p.2
  unfold pairPrice
  linarith

private theorem scaled_height_pair {m : ℕ} {G : Type} [Fintype G]
    (B : Matrix (Fin (m + 1)) G ℤ) (d : Fin (m + 1) → ℝ) (c : G → ℝ) (shift : ℝ)
    (bits : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (pos : ∀ g, 0 ≤ c g) :
    ∃ p, IsLeast (Set.range fun pair => 2 * pairPrice B d c pair + shift) p ∧
      IsGreatest {s : ℝ | ∃ (t : ℝ) (y : G → ℝ),
        (∀ g, 0 ≤ y g ∧ y g ≤ c g) ∧
        (∀ i, t + ∑ g, (B i g : ℝ) * y g ≤ d i) ∧
        s = 4 * t + 2 * (∑ g, y g) + shift} p := by
  obtain ⟨t, y, i, j, hy, ht, eq, upper⟩ := height_pair_of_intervals B bits interval d c pos
  let price := 2 * pairPrice B d c (i,j) + shift
  have eq' : 2 * t + ∑ g, y g = pairPrice B d c (i,j) := eq
  refine ⟨price, ⟨⟨(i,j), rfl⟩, ?_⟩, ⟨⟨t, y, hy, ht, ?_⟩, ?_⟩⟩
  · rintro _ ⟨⟨a,b⟩, rfl⟩
    have h' : 2 * t + ∑ g, y g ≤ pairPrice B d c (a,b) := upper a b
    unfold price
    linarith
  · unfold price
    linarith
  · rintro _ ⟨s, z, hz, hs, rfl⟩
    have h := pair_price_bounds B d c bits hz hs (i,j)
    unfold price
    linarith


private theorem real_scores_height_box {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) :
    let off := rowOffset M r (fun j => (rows j).val)
    let cap := fun g : ↥(groups M) => groupCapacity r g
    let d := fun i => (orientedOffset (groupMember rows) off cap i : ℝ) / 4
    let B := opposedCol (groupMember rows)
    realScores M r rows = {s : ℝ | ∃ (t : ℝ) (y : ↥(groups M) → ℝ),
      (∀ g, 0 ≤ y g ∧ y g ≤ (cap g : ℝ)) ∧
      (∀ i, t + ∑ g, (B i g : ℝ) * y g ≤ d i) ∧
      s = 4 * t + 2 * (∑ g, y g)} := by
  intro off cap d B
  classical
  let member := groupMember rows
  let reflectReal := reflect member (fun g => (cap g : ℝ))
  have eval (y : ↥(groups M) → ℝ) (i : Fin (m + 1)) :
      orientedRow member off cap y i =
        4 * d i + 2 * (∑ g, y g) - 4 * ∑ g, (B i g : ℝ) * y g := by
    unfold orientedRow
    have col (g : ↥(groups M)) : (B i g : ℝ) = if member i g ≠ member 0 g then 1 else 0 := by
      change (opposedCol member i g : ℝ) = _
      unfold opposedCol
      split <;> norm_num
    simp only [col]
    change _ = 4 * ((orientedOffset member off cap i : ℝ) / 4) + _ - _
    ring
  ext s
  constructor
  · rintro ⟨x, hx, hs⟩
    let y := reflectReal x
    have yy : ∀ g, 0 ≤ y g ∧ y g ≤ (cap g : ℝ) :=
      reflect_bounds member (fun g => (cap g : ℝ)) x hx
    refine ⟨(s - 2 * ∑ g, y g) / 4, y, yy, ?_, by ring⟩
    intro i
    have row := hs i
    change s ≤ originalRows member off x i at row
    rw [← reflect_involutive member (fun g => (cap g : ℝ)) x] at row
    change s ≤ originalRows member off (reflectReal y) i at row
    rw [orient_exact member off cap y i, eval] at row
    linarith
  · rintro ⟨t, y, hy, ht, rfl⟩
    refine ⟨reflectReal y, reflect_bounds member (fun g => (cap g : ℝ)) y hy, ?_⟩
    intro i
    change _ ≤ originalRows member off (reflectReal y) i
    rw [orient_exact member off cap y i, eval]
    have row := ht i
    linarith


private def rawPairScore {k r m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) (pair : Fin (m + 1) × Fin (m + 1)) : ℤ :=
  (((rows pair.1).val ∪ (rows pair.2).val).card : ℤ) +
    (r : ℤ) * ((rows pair.1).val ∩ (rows pair.2).val).card - k

private theorem orientedOffset_mod {k m r : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) (i : Fin (m + 1)) :
    orientedOffset (groupMember rows) (rowOffset M r (fun j => (rows j).val))
      (groupCapacity r) i % 2 = rowOffset M r (fun j => (rows j).val) 0 % 2 := by
  have off := offsets_same_parity M r rows i
  unfold orientedOffset
  omega

private theorem raw_pair_price_eq {k r m : ℕ} (odd : r % 2 = 1)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M)
    (pair : Fin (m + 1) × Fin (m + 1)) :
    2 * pairPrice (opposedCol (groupMember rows))
      (fun i => (orientedOffset (groupMember rows) (rowOffset M r (fun j => (rows j).val))
        (groupCapacity r) i : ℝ) / 4) (fun g => (groupCapacity r g : ℝ)) pair =
      (rawPairScore (r := r) rows pair : ℝ) := by
  let a (i : Fin (m + 1)) := orientedOffset (groupMember rows)
    (rowOffset M r (fun j => (rows j).val)) (groupCapacity r) i
  let B := opposedCol (groupMember rows)
  let c : ℤ := ∑ g : ↥(groups M), if B pair.1 g = 0 ∧ B pair.2 g = 0 then groupCapacity r g else 0
  have raw : (a pair.1 + a pair.2) / 2 + 2 * c = rawPairScore (r := r) rows pair :=
    grouped_odd_pair_cost odd M rows pair.1 pair.2
  have even : (a pair.1 + a pair.2) % 2 = 0 := by
    have h₁ := orientedOffset_mod (r := r) rows pair.1
    have h₂ := orientedOffset_mod (r := r) rows pair.2
    change a pair.1 % 2 = _ at h₁
    change a pair.2 % 2 = _ at h₂
    omega
  have identity : 2 * rawPairScore (r := r) rows pair = a pair.1 + a pair.2 + 4 * c := by omega
  have hcast : 2 * (rawPairScore (r := r) rows pair : ℝ) =
      (a pair.1 : ℝ) + (a pair.2 : ℝ) + 4 * (c : ℝ) := by exact_mod_cast identity
  have castSum : (c : ℝ) = ∑ g : ↥(groups M),
      if B pair.1 g = 0 ∧ B pair.2 g = 0 then (groupCapacity r g : ℝ) else 0 := by
    unfold c
    push_cast
    apply sum_congr rfl
    intro g _
    split <;> norm_cast
  rw [castSum] at hcast
  unfold pairPrice
  change 2 * ((a pair.1 : ℝ) / 4 + (a pair.2 : ℝ) / 4 + _) = _
  linarith

private theorem isLeast_of_cast_pair {T : Type} (f : T → ℤ) {s : ℝ}
    (least : IsLeast (Set.range fun i => (f i : ℝ)) s) :
    ∃ z : ℤ, s = (z : ℝ) ∧ IsLeast (Set.range f) z := by
  obtain ⟨i, hi⟩ := least.1
  refine ⟨f i, hi.symm, ⟨⟨i, rfl⟩, ?_⟩⟩
  rintro _ ⟨j, rfl⟩
  have le := least.2 ⟨j, rfl⟩
  rw [← hi] at le
  change (f i : ℝ) ≤ (f j : ℝ) at le
  exact_mod_cast le

private theorem opposed_bits {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) :
    ∀ i g, opposedCol (groupMember rows) i g = 0 ∨ opposedCol (groupMember rows) i g = 1 :=
  fun i g => by unfold opposedCol; split <;> simp

/-- At odd radius the real grouped maximum is an integer attained by a least-cost row pair. -/
theorem continuous_grouped_max_is_least_raw_pair {k r m : ℕ} (odd : r % 2 = 1)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2) :
    ∃ s : ℤ, IsGreatest (realScores M r rows) (s : ℝ) ∧
      IsLeast (Set.range (rawPairScore (r := r) rows)) s := by
  let a i := orientedOffset (groupMember rows) (rowOffset M r (fun j => (rows j).val))
    (groupCapacity r) i
  obtain ⟨s, least, largest⟩ := scaled_height_pair (opposedCol (groupMember rows))
    (fun i => (a i : ℝ) / 4) (fun g => (groupCapacity r g : ℝ)) 0
    (opposed_bits rows) (opposedCol_interval _ bound) (by
      intro g
      unfold groupCapacity
      positivity)
  have funEq : (fun p => 2 * pairPrice (opposedCol (groupMember rows))
        (fun i => (a i : ℝ) / 4) (fun g => (groupCapacity r g : ℝ)) p + 0) =
      fun p => (rawPairScore (r := r) rows p : ℝ) := by
    funext p
    rw [add_zero]
    exact raw_pair_price_eq odd rows p
  rw [funEq] at least
  obtain ⟨z, rz, iz⟩ := isLeast_of_cast_pair _ least
  refine ⟨z, ?_, iz⟩
  rw [← rz, real_scores_height_box (r := r) M rows]
  simpa only [add_zero, a] using largest

private def rowResidueOdd {k r m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) (i : Fin (m + 1)) : Bool :=
  let off := rowOffset M r (fun j => (rows j).val)
  let a := orientedOffset (groupMember rows) off (groupCapacity r)
  decide (((a i - off 0 % 2) / 2) % 2 = 1)

private def residuePairScore {k r m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) (e : Bool) (p : Fin (m + 1) × Fin (m + 1)) : ℤ :=
  rawPairScore (r := r) rows p - (if rowResidueOdd (r := r) rows p.1 = e then 0 else 1) -
    (if rowResidueOdd (r := r) rows p.2 = e then 0 else 1)

private theorem residue_pair_price_eq {k r m : ℕ} (odd : r % 2 = 1)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (e : Bool)
    (pair : Fin (m + 1) × Fin (m + 1)) :
    let off := rowOffset M r (fun j => (rows j).val)
    let p := off 0 % 2
    let oa := orientedOffset (groupMember rows) off (groupCapacity r)
    let a := fun i => (oa i - p) / 2
    let ee : ℤ := if e then 1 else 0
    2 * pairPrice (opposedCol (groupMember rows)) (fun i => (((a i - ee) / 2 : ℤ) : ℝ))
      (fun g => (groupCapacity r g : ℝ)) pair + ((2 * ee + p : ℤ) : ℝ) =
      (residuePairScore (r := r) rows e pair : ℝ) := by
  intro off p oa a ee
  let B := opposedCol (groupMember rows)
  let c : ℤ := ∑ g : ↥(groups M), if B pair.1 g = 0 ∧ B pair.2 g = 0 then groupCapacity r g else 0
  have raw : (oa pair.1 + oa pair.2) / 2 + 2 * c = rawPairScore (r := r) rows pair :=
    grouped_odd_pair_cost odd M rows pair.1 pair.2
  have h₁ := orientedOffset_mod (r := r) rows pair.1
  have h₂ := orientedOffset_mod (r := r) rows pair.2
  change oa pair.1 % 2 = p at h₁
  change oa pair.2 % 2 = p at h₂
  have raw' : a pair.1 + a pair.2 + 2 * c + p = rawPairScore (r := r) rows pair := by
    dsimp [a]
    omega
  have castSum : (c : ℝ) = ∑ g : ↥(groups M),
      if B pair.1 g = 0 ∧ B pair.2 g = 0 then (groupCapacity r g : ℝ) else 0 := by
    unfold c
    push_cast
    apply sum_congr rfl
    intro g _
    split <;> norm_cast
  unfold pairPrice
  change 2 * ((((a pair.1 - ee) / 2 : ℤ) : ℝ) +
      (((a pair.2 - ee) / 2 : ℤ) : ℝ) + _) + _ = _
  rw [← castSum]
  push_cast [← Int.cast_add, ← Int.cast_mul]
  exact_mod_cast (show 2 * ((a pair.1 - ee) / 2 + (a pair.2 - ee) / 2 + c) + (2 * ee + p) =
      residuePairScore (r := r) rows e pair from by
    have h := residue_floor_cost (a pair.1) (a pair.2) c p e
    change 2 * ((a pair.1 - ee) / 2 + (a pair.2 - ee) / 2 + c) + (2 * ee + p) = _ at h
    rw [raw'] at h
    unfold residuePairScore rowResidueOdd
    have ma (i : Fin (m + 1)) : (a i % 2 = 0 ∨ a i % 2 = 1) := by omega
    rcases ma pair.1 with a0 | a1 <;> rcases ma pair.2 with b0 | b1 <;> cases e <;>
      simpa [show rowOffset M r (fun j => (rows j).val) 0 % 2 = p from rfl, ← show
        (fun i => (orientedOffset (groupMember rows) (rowOffset M r (fun j => (rows j).val))
          (groupCapacity r) i - p) / 2) = a from rfl, ee, *] using h)


private theorem grouped_residue_minimum {k m r : ℕ} (odd : r % 2 = 1)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (e : Bool) {s : ℤ} (maximum : IsGreatest (residueValues M r rows (if e then 1 else 0)) (s : ℝ)) :
    IsLeast (Set.range (residuePairScore (r := r) rows e)) s := by
  let off := rowOffset M r (fun j => (rows j).val)
  let p := off 0 % 2
  let a i := (orientedOffset (groupMember rows) off (groupCapacity r) i - p) / 2
  let ee : ℤ := if e then 1 else 0
  obtain ⟨z, least, largest⟩ := scaled_height_pair (opposedCol (groupMember rows))
    (fun i => (((a i - ee) / 2 : ℤ) : ℝ)) (fun g => (groupCapacity r g : ℝ))
    ((2 * ee + p : ℤ) : ℝ) (opposed_bits rows) (opposedCol_interval _ bound) (by
      intro g
      unfold groupCapacity
      positivity)
  have funEq : (fun j => 2 * pairPrice (opposedCol (groupMember rows))
        (fun i => (((a i - ee) / 2 : ℤ) : ℝ)) (fun g => (groupCapacity r g : ℝ)) j +
        ((2 * ee + p : ℤ) : ℝ)) =
      fun j => (residuePairScore (r := r) rows e j : ℝ) := by
    funext pair
    exact residue_pair_price_eq odd rows e pair
  rw [funEq] at least
  obtain ⟨z₀, hz, leastZ⟩ := isLeast_of_cast_pair _ least
  have largest' : IsGreatest (residueValues M r rows ee) z := largest
  have eq : z = (s : ℝ) := largest'.unique maximum
  have zz : z₀ = s := by exact_mod_cast hz.symm.trans eq
  exact zz ▸ leastZ

private theorem row_residue_eq_iff {k m r : ℕ} (odd : r % 2 = 1)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (i j : Fin (m + 1)) :
    rowResidueOdd (r := r) rows i = rowResidueOdd (r := r) rows j ↔
      (rows i).val.card % 2 = (rows j).val.card % 2 := by
  have eq := same_row_parity_iff odd M rows i j (rowOffset M r (fun z => (rows z).val) 0 % 2)
  dsimp only at eq
  rw [← eq]
  dsimp [rowResidueOdd]
  rw [decide_eq_decide]
  omega

/-- Each axis inherits the change bound of its occupied membership group. -/
theorem axis_changes_of_group_changes {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (x : Fin k) : (changes (fun i j => decide (j ∈ (rows i).val)) x).card ≤ 2 := by
  have mask_mem : mask M x ∈ groups M := mem_image_of_mem _ (mem_univ x)
  have h := bound ⟨mask M x,mask_mem⟩
  have bit (i : Fin (m + 1)) :
      groupMember rows i ⟨mask M x,mask_mem⟩ = decide (x ∈ (rows i).val) := by
    simp [ groupMember, mask, (rows i).property]
  simpa only [changes, bit] using h

private theorem threshold_grouped_gap_of_pair_exclusion {k m r : ℕ}
    (w : Fin k → ℕ) (q : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (odd : r % 2 = 1)
    (exclude : ∀ target,
      (∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T) →
      ¬ (∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D)) :
    ∃ grid real : ℤ, groupedBest M r rows = some grid ∧
      IsGreatest (realScores M r rows) (real : ℝ) ∧ grid ≤ real ∧ real ≤ grid + 1 := by
  classical
  obtain ⟨best, realBest, minRaw⟩ := continuous_grouped_max_is_least_raw_pair odd rows bound
  obtain ⟨s₀, s₁, max₀, max₁, grid, _⟩ := grouped_best_eq_residue_max M r rows onto bound
  have min₀ := grouped_residue_minimum odd rows bound false max₀
  have min₁ := grouped_residue_minimum odd rows bound true max₁
  let p₁ := fun p : Fin (m + 1) × Fin (m + 1) => rowResidueOdd (r := r) rows p.1
  let p₂ := fun p : Fin (m + 1) × Fin (m + 1) => rowResidueOdd (r := r) rows p.2
  have min₁' : IsLeast (Set.range fun p => rawPairScore (r := r) rows p -
      (if p₁ p then 0 else 1) - (if p₂ p then 0 else 1)) s₁ := by
    change IsLeast (Set.range fun p => residuePairScore (r := r) rows true p) s₁
    exact min₁
  have min₀' : IsLeast (Set.range fun p => rawPairScore (r := r) rows p -
      (if p₁ p then 1 else 0) - (if p₂ p then 1 else 0)) s₀ := by
    have eq : (fun p => residuePairScore (r := r) rows false p) =
        (fun p => rawPairScore (r := r) rows p - (if p₁ p then 1 else 0) -
          (if p₂ p then 1 else 0)) := by
      funext p
      unfold residuePairScore p₁ p₂
      cases rowResidueOdd (r := r) rows p.1 <;> cases rowResidueOdd (r := r) rows p.2 <;> rfl
    have expand : IsLeast (Set.range fun p => residuePairScore (r := r) rows false p) s₀ := min₀
    rw [eq] at expand
    exact expand
  have noBoth : ¬ ((∃ i, rawPairScore (r := r) rows i = best ∧ p₁ i = true ∧ p₂ i = true) ∧
      (∃ j, rawPairScore (r := r) rows j = best ∧ p₁ j = false ∧ p₂ j = false)) := by
    rintro ⟨⟨⟨a,c⟩, acCost, ha, hc⟩, ⟨⟨b,d⟩, bdCost, hb, hd⟩⟩
    let R i := (rows i).val
    have complete (S : Finset (Fin k)) : minimalWinner w q S ↔ ∃ i, R i = S := by
      rw [← threshold]
      constructor
      · intro hS
        obtain ⟨i, hi⟩ := onto ⟨S, hS⟩
        exact ⟨i, congrArg Subtype.val hi⟩
      · rintro ⟨i, rfl⟩
        exact (rows i).property
    have minRow (i : Fin (m + 1)) := (threshold _).mp (rows i).property
    let target := carrierCost r (R a) (R c)
    have bounded (i j : Fin (m + 1)) : target ≤ carrierCost r (R i) (R j) := by
      have h : best ≤ rawPairScore (r := r) rows (i,j) := minRaw.2 ⟨(i,j),rfl⟩
      rw [← acCost] at h
      simp [rawPairScore, R, target, carrierCost] at h ⊢
      exact_mod_cast (show ((R a ∪ R c).card : ℤ) + r * (R a ∩ R c).card ≤
        ((R i ∪ R j).card : ℤ) + r * (R i ∩ R j).card by omega)
    have minimum (S T : Finset (Fin k)) (hs : minimalWinner w q S)
        (ht : minimalWinner w q T) : target ≤ carrierCost r S T := by
      obtain ⟨i, rfl⟩ := (complete S).mp hs
      obtain ⟨j, rfl⟩ := (complete T).mp ht
      exact bounded i j
    have tied : carrierCost r (R b) (R d) = target := by
      have h := bdCost.trans acCost.symm
      simp [rawPairScore] at h
      unfold target carrierCost
      exact_mod_cast (show ((R b ∪ R d).card : ℤ) + r * (R b ∩ R d).card =
        ((R a ∪ R c).card : ℤ) + r * (R a ∩ R c).card by omega)
    have acParity := (row_residue_eq_iff (r := r) odd rows a c).mp (ha.trans hc.symm)
    have bdParity := (row_residue_eq_iff (r := r) odd rows b d).mp (hb.trans hd.symm)
    have abParity : (R a).card % 2 ≠ (R b).card % 2 := by
      intro eq
      have bad := (row_residue_eq_iff (r := r) odd rows a b).mpr eq
      change rowResidueOdd (r := r) rows a = true at ha
      change rowResidueOdd (r := r) rows b = false at hb
      simp [ha, hb] at bad
    exact exclude target minimum ⟨R a, R b, R c, R d,
      minRow a, minRow b, minRow c, minRow d, rfl, tied, acParity, bdParity, abParity⟩
  exact ⟨max s₀ s₁, best, grid, realBest, residue_best_within_one_unless_opposite_minima
    _ p₁ p₂ best s₀ s₁ minRaw min₀' min₁' noBoth⟩

/-- The relaxed score is at most one higher than the integer-grid score when the number of axes is at most radius plus four. -/
theorem large_odd_threshold_grouped_score_gap_at_most_one {k m r : ℕ}
    (w : Fin k → ℕ) (q : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (rge : 3 ≤ r) (odd : r % 2 = 1) (rlarge : k ≤ r + 4) :
    ∃ grid real : ℤ, groupedBest M r rows = some grid ∧
      IsGreatest (realScores M r rows) (real : ℝ) ∧ grid ≤ real ∧ real ≤ grid + 1 := by
  let R i := (rows i).val
  apply threshold_grouped_gap_of_pair_exclusion w q rows onto threshold bound odd
  intro target minimum existsOptima
  have complete (S : Finset (Fin k)) : minimalWinner w q S ↔ ∃ i, R i = S := by
    rw [← threshold]
    exact ⟨fun h => by
      obtain ⟨i, hi⟩ := onto ⟨S,h⟩
      exact ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, eq⟩ => eq ▸ (rows i).property⟩
  have lower := small_radius_for_opposite_parity_minimal_winner_pairs w q target R complete
    (axis_changes_of_group_changes rows bound) minimum existsOptima rge odd
  omega

private theorem row_offset_parity_card {k r m : ℕ} (odd : r % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → Finset (Fin k)) (i : Fin (m + 1)) :
    rowOffset M r rows i % 2 = (k : ℤ) % 2 := by
  classical
  unfold rowOffset
  have each (g : Finset (Finset (Fin k))) :
      ∃ z : ℤ, rowSign rows g i * low M r g = (axesAt M g).card + 2 * z := by
    unfold rowSign low
    rw [odd]
    simp only [Nat.cast_one, mul_one]
    split
    · exact ⟨0, by ring⟩
    · exact ⟨-(axesAt M g).card, by ring⟩
  choose z hz using each
  have total := sum_congr (s₁ := groups M) rfl (fun g _ => hz g)
  rw [sum_add_distrib, ← mul_sum] at total
  have ksum : ∑ W ∈ groups M, ((axesAt M W).card : ℤ) = (k : ℤ) := by
    exact_mod_cast sum_axesAt M
  rw [ksum] at total
  omega

private theorem grid_best_parity {k r m : ℕ} (odd : r % 2 = 1)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (grid : ℤ) (value : groupedBest M r rows = some grid) : grid % 2 = (k : ℤ) % 2 := by
  have attain : achieves (groupedBest M r rows) grid := ⟨grid, value, le_rfl⟩
  obtain ⟨y, reach, le⟩ := (grouped_scores_iff M r rows onto grid).mp
    ((groupedBest_correct M r rows onto grid).mp attain)
  have equal : ∃ i, grid = rowOffset M r (fun j => (rows j).val) i + 2 * y i := by
    by_contra! ne
    have larger (i : Fin (m + 1)) :
        grid + 1 ≤ rowOffset M r (fun j => (rows j).val) i + 2 * y i :=
      Int.add_one_le_iff.mpr (lt_of_le_of_ne (le i) (ne i))
    obtain ⟨n, nEq, nLe⟩ := (groupedBest_correct M r rows onto (grid + 1)).mpr
      ((grouped_scores_iff M r rows onto (grid + 1)).mpr ⟨y, reach, larger⟩)
    rw [value, Option.some.injEq] at nEq
    omega
  obtain ⟨i, eq⟩ := equal
  have p := row_offset_parity_card odd M (fun j => (rows j).val) i
  omega

private theorem grouped_tick_eq_of_gap {k m r : ℕ} (D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (odd : r % 2 = 1) {grid real : ℤ}
    (heq : groupedBest M r rows = some grid)
    (best : IsGreatest (realScores M r rows) (real : ℝ))
    (order : grid ≤ real) (gap : real ≤ grid + 1) :
    ∃ s : ℤ, IsGreatest (realScores M r rows) (s : ℝ) ∧
      rectangleTick D r M rows = some (((2 * (r + 1) * D - (k : ℤ) * r + s) / 2).toNat) := by
  have hParity := grid_best_parity odd M rows onto grid heq
  let base : ℤ := 2 * (r + 1) * D - (k : ℤ) * r
  have even : (base + grid) % 2 = 0 := by
    dsimp [base]
    have rz : (r : ℤ) % 2 = 1 := by omega
    have mul : ((k : ℤ) * r) % 2 = (k : ℤ) % 2 := by
      rw [Int.mul_emod, rz, mul_one, Int.emod_emod]
    change (2 * ((r : ℤ) + 1) * (D : ℤ) - (k : ℤ) * (r : ℤ) + grid) % 2 = 0
    rw [show 2 * ((r : ℤ) + 1) * (D : ℤ) = 2 * (((r : ℤ) + 1) * (D : ℤ)) by ring]
    omega
  refine ⟨real, best, ?_⟩
  have tick := integer_tick_of_one_point_relaxation base grid real even order gap
  unfold rectangleTick
  rw [heq]
  exact congrArg (fun z : ℤ => some z.toNat) tick

private theorem large_odd_threshold_grouped_tick_eq {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (rge : 3 ≤ r) (odd : r % 2 = 1) (rlarge : k ≤ r + 4) :
    ∃ s : ℤ, IsGreatest (realScores M r rows) (s : ℝ) ∧
      rectangleTick D r M rows = some (((2 * (r + 1) * D - (k : ℤ) * r + s) / 2).toNat) := by
  obtain ⟨grid, real, heq, best, order, gap⟩ :=
    large_odd_threshold_grouped_score_gap_at_most_one w q rows onto threshold bound rge odd rlarge
  exact grouped_tick_eq_of_gap D rows onto odd heq best order gap

private theorem grouped_tick_real_cast {k m r : ℕ} (D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M)
    (s : ℤ) (best : IsGreatest (realScores M r rows) (s : ℝ))
    (tick : rectangleTick D r M rows = some (((2 * (r + 1) * D - (k : ℤ) * r + s) / 2).toNat)) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  refine ⟨s, best, ?_⟩
  let n : ℤ := 2 * (r + 1) * D - (k : ℤ) * r + s
  have conversion : 2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + (s : ℝ) = (n : ℝ) := by
    unfold n
    push_cast
    rfl
  rw [conversion]
  rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num,
    Int.floor_div_cast_of_nonneg (by decide : (0 : ℤ) ≤ 2), Int.floor_intCast]
  exact tick

/-- At large odd radii, the real grouped score and integer-grid score give the same floored tick for threshold covers with a two-change order. -/
theorem large_odd_threshold_equal_floored_tick {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (rge : 3 ≤ r) (odd : r % 2 = 1) (rlarge : k ≤ r + 4) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  obtain ⟨s, best, tick⟩ :=
    large_odd_threshold_grouped_tick_eq w q D rows onto threshold bound rge odd rlarge
  exact grouped_tick_real_cast D rows s best tick

/-- Excluding optimal pairs from both parity classes suffices for the grouped
real maximum to give the same floored tick as the grid maximum. -/
theorem threshold_equal_floored_tick_of_pair_exclusion {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (odd : r % 2 = 1)
    (exclude : ∀ target,
      (∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T) →
      ¬ (∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D)) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  obtain ⟨grid, real, heq, best, order, gap⟩ :=
    threshold_grouped_gap_of_pair_exclusion w q rows onto threshold bound odd exclude
  obtain ⟨s, value, tick⟩ := grouped_tick_eq_of_gap D rows onto odd heq best order gap
  exact grouped_tick_real_cast D rows s value tick

namespace PairBounds
export D5.S3.Combinatorics.Polycubes.ThresholdRelaxedTick (pairPrice pair_price_bounds)
end PairBounds

end D5.S3.Combinatorics.Polycubes.ThresholdRelaxedTick
