/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Upper
   generality: G
   mirror-B: none(waiver:covered-by-j4-l4-exact-and-quantum-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar quartic moments and the sharp ambient radius bound for finite real lists. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The upper bound for real quartic Jung constants -/

namespace SimpleGraph.QuarticJung

open scoped BigOperators

private theorem weighted_product_sum {n : ℕ} (μ f g : Fin n → ℝ) :
    (∑ i, ∑ j, μ i * μ j * (f i * g j)) =
      (∑ i, μ i * f i) * (∑ j, μ j * g j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem scalar_pair_identity {n : ℕ} (μ a : Fin n → ℝ)
    (hμ : ∑ i, μ i = 1) (hcube : ∑ i, μ i * a i ^ 3 = 0) :
    (∑ i, ∑ j, μ i * μ j * (a i - a j) ^ 4) =
      2 * (∑ i, μ i * a i ^ 4) + 6 * (∑ i, μ i * a i ^ 2) ^ 2 := by
  calc
    _ = (∑ i, ∑ j, μ i * μ j * (a i ^ 4 * 1)) +
        (∑ i, ∑ j, μ i * μ j * (1 * a j ^ 4)) -
        4 * (∑ i, ∑ j, μ i * μ j * (a i ^ 3 * a j)) -
        4 * (∑ i, ∑ j, μ i * μ j * (a i * a j ^ 3)) +
        6 * (∑ i, ∑ j, μ i * μ j * (a i ^ 2 * a j ^ 2)) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [weighted_product_sum μ (fun i => a i ^ 4) (fun _ => 1),
        weighted_product_sum μ (fun _ => 1) (fun i => a i ^ 4),
        weighted_product_sum μ (fun i => a i ^ 3) a,
        weighted_product_sum μ a (fun i => a i ^ 3),
        weighted_product_sum μ (fun i => a i ^ 2) (fun i => a i ^ 2)]
      simp only [mul_one, hμ, hcube, zero_mul, mul_zero, sub_zero, one_mul]
      ring

private theorem scalar_gram {n : ℕ} (l : ℝ) (μ a : Fin n → ℝ) (hnonneg : ∀ i, 0 ≤ μ i)
    (hμ : ∑ i, μ i = 1) (hcube : ∑ i, μ i * a i ^ 3 = 0) :
    (1 + l) ^ 2 * (∑ i, μ i ^ 2 * a i ^ 4) ≤
      l ^ 2 / 2 * (∑ i, μ i * a i ^ 4) + (1 + l ^ 2 / 2) * (∑ i, μ i * a i ^ 2) ^ 2 := by
  -- The diagonal of the full Gram square accounts for the active squared weights.
  let gram (i j : Fin n) := μ i * μ j * (a i * a j + (l / 2) * (a i ^ 2 + a j ^ 2)) ^ 2
  have hdiag :
      (1 + l) ^ 2 * (∑ i, μ i ^ 2 * a i ^ 4) ≤ ∑ i, ∑ j, gram i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ = gram i i := by dsimp [gram]; ring
      _ ≤ ∑ j, gram i j :=
        Finset.single_le_sum (f := gram i) (fun j _ => by
          dsimp [gram]
          exact mul_nonneg (mul_nonneg (hnonneg i) (hnonneg j)) (sq_nonneg _))
          (Finset.mem_univ i)
  have hexpand :
      (∑ i, ∑ j, gram i j) =
        (l ^ 2 / 2) * (∑ i, μ i * a i ^ 4) +
        (1 + l ^ 2 / 2) * (∑ i, μ i * a i ^ 2) ^ 2 := by
    calc
      _ = (l ^ 2 / 4) * (∑ i, ∑ j, μ i * μ j * (a i ^ 4 * 1)) +
          (l ^ 2 / 4) * (∑ i, ∑ j, μ i * μ j * (1 * a j ^ 4)) +
          l * (∑ i, ∑ j, μ i * μ j * (a i ^ 3 * a j)) +
          l * (∑ i, ∑ j, μ i * μ j * (a i * a j ^ 3)) +
          (1 + l ^ 2 / 2) * (∑ i, ∑ j, μ i * μ j * (a i ^ 2 * a j ^ 2)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by dsimp [gram]; ring
      _ = _ := by
        rw [weighted_product_sum μ (fun i => a i ^ 4) (fun _ => 1),
          weighted_product_sum μ (fun _ => 1) (fun i => a i ^ 4),
          weighted_product_sum μ (fun i => a i ^ 3) a,
          weighted_product_sum μ a (fun i => a i ^ 3),
          weighted_product_sum μ (fun i => a i ^ 2) (fun i => a i ^ 2)]
        simp only [mul_one, hμ, hcube, zero_mul, mul_zero, add_zero, one_mul]
        ring
  exact hexpand ▸ hdiag

private theorem half_sum_of_symmetric {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, if i < j then f i j else 0) = (∑ i, ∑ j, f i j) / 2 := by
  have hsplit :
      (∑ i, ∑ j, f i j) = (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag]
    · simp [h, not_lt_of_gt h]
  have hswap :
      (∑ i, ∑ j, if j < i then f i j else 0) =
        (∑ i, ∑ j, if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]
  linarith

private noncomputable def pairSum {n d : ℕ} (μ : Fin n → ℝ) (A : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then μ i * μ j * quarticDistance (A i) (A j) else 0

private def secondMoment {n d : ℕ} (μ : Fin n → ℝ) (A : Fin n → Fin d → ℝ) : ℝ :=
  ∑ t, (∑ i, μ i * A i t ^ 2) ^ 2

private theorem active_fourth_sum {n d : ℕ} (μ w : Fin n → ℝ) (A : Fin n → Fin d → ℝ)
    {F : ℝ} (hnonneg : ∀ i, 0 ≤ μ i)
    (hF : ∀ i, 0 < μ i → ∑ t, A i t ^ 4 = F)
    (hw : ∀ i, μ i = 0 → w i = 0) :
    (∑ t, ∑ i, w i * A i t ^ 4) = (∑ i, w i) * F := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  rcases (hnonneg i).eq_or_lt with h | h
  · rw [hw i h.symm, zero_mul, zero_mul]
  · rw [hF i h]

private theorem pair_sum_identity {n d : ℕ} (μ : Fin n → ℝ) (A : Fin n → Fin d → ℝ)
    {F : ℝ} (hnonneg : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (hF : ∀ i, 0 < μ i → ∑ t, A i t ^ 4 = F)
    (hcube : ∀ t, ∑ i, μ i * A i t ^ 3 = 0) :
    pairSum μ A = F + 3 * secondMoment μ A := by
  have hs (i j : Fin n) : quarticDistance (A i) (A j) = quarticDistance (A j) (A i) := by
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [pairSum, half_sum_of_symmetric _ (fun i j => by rw [hs i j, mul_comm (μ i)])
    (fun i => by simp [quarticDistance])]
  have hcost :
      (∑ i, ∑ j, μ i * μ j * quarticDistance (A i) (A j)) =
        ∑ t, ∑ i, ∑ j, μ i * μ j * (A i t - A j t) ^ 4 := by
    unfold quarticDistance
    simp only [Finset.mul_sum]
    calc
      _ = ∑ i, ∑ t, ∑ j, μ i * μ j * (A i t - A j t) ^ 4 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hcost]
  have hterms :
      (∑ t, ∑ i, ∑ j, μ i * μ j * (A i t - A j t) ^ 4) =
        ∑ t, (2 * (∑ i, μ i * A i t ^ 4) + 6 * (∑ i, μ i * A i t ^ 2) ^ 2) :=
    Finset.sum_congr rfl fun t _ => scalar_pair_identity μ (fun i => A i t) hμ (hcube t)
  rw [hterms, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    active_fourth_sum μ μ A hnonneg hF (fun _ h => h), hμ, one_mul, secondMoment]
  ring

private theorem pair_sum_gram {n d : ℕ} (l : ℝ) (μ : Fin n → ℝ) (A : Fin n → Fin d → ℝ)
    {F : ℝ} (hnonneg : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (hF : ∀ i, 0 < μ i → ∑ t, A i t ^ 4 = F)
    (hcube : ∀ t, ∑ i, μ i * A i t ^ 3 = 0) :
    (2 - 2 * l ^ 2 + 6 * (1 + l) ^ 2 * (∑ i, μ i ^ 2)) * F ≤ (2 + l ^ 2) * pairSum μ A := by
  have hscalar := Finset.sum_le_sum (fun (t : Fin d) (_ : t ∈ Finset.univ) =>
    scalar_gram l μ (fun i => A i t) hnonneg hμ (hcube t))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    active_fourth_sum μ (fun i => μ i ^ 2) A hnonneg hF (fun i hi => by simp [hi]),
    active_fourth_sum μ μ A hnonneg hF (fun _ h => h), hμ, one_mul] at hscalar
  change _ ≤ _ + _ * secondMoment μ A at hscalar
  rw [pair_sum_identity μ A hnonneg hμ hF hcube]
  nlinarith only [hscalar]

private theorem pair_sum_le {n d : ℕ} (μ : Fin n → ℝ) (A : Fin n → Fin d → ℝ)
    {D : ℝ} (hnonneg : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (hD : ∀ i j, quarticDistance (A i) (A j) ≤ D) :
    pairSum μ A ≤ (1 - ∑ i, μ i ^ 2) / 2 * D := by
  have hfull :
      (∑ i, ∑ j, if i = j then (0 : ℝ) else μ i * μ j * D) =
        (1 - ∑ i, μ i ^ 2) * D := by
    calc
      _ = ∑ i, ∑ j, (μ i * μ j * D - if i = j then μ i ^ 2 * D else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst j
          simp [pow_two]
        · simp [h]
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have hmass : (∑ i, ∑ j, μ i * μ j * D) = D := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one, one_mul]
        rw [hmass, ← Finset.sum_mul]
        ring
  calc
    pairSum μ A ≤ ∑ i, ∑ j, if i < j then (if i = j then 0 else μ i * μ j * D) else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i < j
      · simp only [h, ite_true, ne_of_lt h, ite_false]
        exact mul_le_mul_of_nonneg_left (hD i j) (mul_nonneg (hnonneg i) (hnonneg j))
      · simp [h]
    _ = _ := by
      have hs (i j : Fin n) :
          (if i = j then 0 else μ i * μ j * D) = (if j = i then 0 else μ j * μ i * D) := by
        by_cases h : i = j
        · subst j
          simp
        · simp [h, Ne.symm h, mul_comm]
      rw [half_sum_of_symmetric _ hs (fun i => by simp), hfull]
      ring

/-- The scalar balance inequality on the cone generated by two-coordinate incidence vectors. -/
private theorem cone_inequality {n : ℕ} (p v : Fin n → ℝ) (q : ℝ)
    (hc : ∀ i, 0 ≤ 4 * q * p i - 2 * q ^ 2) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, 2 * v i ≤ ∑ j, v j) :
    (∑ i, (4 * q * p i - 2 * q ^ 2) * v i ^ 2) ≤ (∑ i, p i * v i) ^ 2 := by
  -- Each v i is at most half the mass. Bound one factor of each square
  -- by that common cap, then complete a square in the two resulting sums.
  let S := ∑ i, v i
  let T := ∑ i, (p i - q / 2) * v i
  have hterm (i : Fin n) :
      (4 * q * p i - 2 * q ^ 2) * v i ^ 2 ≤ 2 * q * S * ((p i - q / 2) * v i) := by
    have h := mul_le_mul_of_nonneg_left (hcap i)
      (div_nonneg (mul_nonneg (hc i) (hv i)) (by norm_num : (0 : ℝ) ≤ 2))
    dsimp [S]
    nlinarith only [h]
  have hT : (∑ i, p i * v i) = T + q / 2 * S := by
    simp only [T, S, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hT]
  calc
    _ ≤ ∑ i, 2 * q * S * ((p i - q / 2) * v i) := Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * q * S * T := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by nlinarith only [sq_nonneg (T - q / 2 * S)]

private theorem square_cap_of_balanced_cubes {n : ℕ} (b : Fin n → ℝ) (hcube : ∑ i, b i ^ 3 = 0) :
    ∀ i, 2 * b i ^ 2 ≤ ∑ j, b j ^ 2 := by
  intro i
  let S := (Finset.univ : Finset (Fin n)).erase i
  have hsplit (f : Fin n → ℝ) : (∑ j ∈ S, f j) + f i = ∑ j, f j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  by_contra! h
  have hsm : (∑ j ∈ S, b j ^ 2) < b i ^ 2 := by linarith [hsplit (fun j => b j ^ 2)]
  have hcubei : b i ^ 3 = -(∑ j ∈ S, b j ^ 3) := by linarith [hsplit (fun j => b j ^ 3)]
  have hi : 0 < |b i| := by
    have hnn := Finset.sum_nonneg (s := S) (f := fun j => b j ^ 2) (fun j _ => sq_nonneg (b j))
    rw [abs_pos]
    intro hzero
    simp [hzero] at hsm
    exact hsm.not_ge hnn
  have hj (j : Fin n) (hmem : j ∈ S) : |b j| ≤ |b i| := by
    have hh := (Finset.single_le_sum (s := S) (f := fun j => b j ^ 2)
      (fun k _ => sq_nonneg (b k)) hmem).trans hsm.le
    rw [← sq_abs (b j), ← sq_abs (b i)] at hh
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (abs_nonneg _) hh
  have hbound : |b i| ^ 3 ≤ |b i| * ∑ j ∈ S, b j ^ 2 := by
    calc
      _ = |∑ j ∈ S, b j ^ 3| := by rw [← abs_pow, hcubei, abs_neg]
      _ ≤ ∑ j ∈ S, |b j ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ S, |b i| * b j ^ 2 := by
        refine Finset.sum_le_sum fun j hmem => ?_
        rw [abs_pow, pow_succ, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hj j hmem) (sq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have habs := sq_abs (b i)
  have hstrict := mul_lt_mul_of_pos_left hsm hi
  nlinarith only [hbound, hstrict, congrArg (fun a : ℝ => |b i| * a) habs]

private theorem centered_weight_sum {n : ℕ} (μ : Fin n → ℝ) (hμ : ∑ i, μ i = 1)
    (hn : (n : ℝ) ≠ 0) :
    (∑ i, (μ i - 1 / (n : ℝ))) = 0 := by
  rw [Finset.sum_sub_distrib, hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div_cancel hn, sub_self]

private theorem variance_identity {n : ℕ} (μ : Fin n → ℝ) (hμ : ∑ i, μ i = 1)
    (hn : (n : ℝ) ≠ 0) :
    (∑ i, (μ i - 1 / (n : ℝ)) ^ 2) = (∑ i, μ i ^ 2) - 1 / (n : ℝ) := by
  calc
    _ = ∑ i, (μ i ^ 2 - (1 / (n : ℝ)) * μ i - (1 / (n : ℝ)) * (μ i - 1 / (n : ℝ))) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hμ, centered_weight_sum μ hμ hn,
        mul_one, mul_zero, sub_zero]

private theorem fourth_moment_of_weights {n : ℕ} (μ : Fin n → ℝ) (hμ : ∑ i, μ i = 1)
    (p : Fin n → ℝ) (q : ℝ) (hn : (n : ℝ) ≠ 0) (hp0 : ∀ i, 0 ≤ p i) (hq0 : 0 ≤ q) (hpcube : ∀ i, p i ^ 3 = μ i) (hqcube : q ^ 3 = 1 / (n : ℝ)) :
    (2 / (n : ℝ)) ≤ ∑ i, (4 * q * p i - 2 * q ^ 2) * p i ^ 4 := by
  have hdeficit (i : Fin n) : p i ^ 4 * (p i - q) ^ 2 ≤ (μ i - 1 / (n : ℝ)) ^ 2 := by
    have hfactor : p i ^ 2 ≤ p i ^ 2 + p i * q + q ^ 2 := by
      linarith [mul_nonneg (hp0 i) hq0, sq_nonneg q]
    have hsquare := pow_le_pow_left₀ (sq_nonneg (p i)) hfactor 2
    calc
      _ ≤ (p i ^ 2 + p i * q + q ^ 2) ^ 2 * (p i - q) ^ 2 :=
        mul_le_mul_of_nonneg_right (by convert hsquare using 1; ring) (sq_nonneg _)
      _ = _ := by rw [← hpcube i, ← hqcube]; ring
  have hcompare := Finset.sum_le_sum (fun (i : Fin n) (_ : i ∈ Finset.univ) => hdeficit i)
  rw [variance_identity μ hμ hn] at hcompare
  have htotal :
      (∑ i, (4 * q * p i - 2 * q ^ 2) * p i ^ 4) =
        2 * (∑ i, μ i ^ 2) - 2 * (∑ i, p i ^ 4 * (p i - q) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← hpcube i]; ring
  rw [htotal, show (2 / (n : ℝ)) = 2 * (1 / (n : ℝ)) by ring]
  linarith only [hcompare]

private theorem second_moment_bound {n d : ℕ} (μ : Fin n → ℝ) (A : Fin n → Fin d → ℝ)
    {F : ℝ} (hn : 0 < (n : ℝ)) (hμ : ∑ i, μ i = 1) (hpos : ∀ i, 1 / (8 * (n : ℝ)) < μ i)
    (hF : ∀ i, ∑ t, A i t ^ 4 = F) (hF0 : 0 ≤ F)
    (hcube : ∀ t, ∑ i, μ i * A i t ^ 3 = 0) :
    (2 / (n : ℝ)) * F ≤ secondMoment μ A := by
  let p : Fin n → ℝ := fun i => μ i ^ (1 / 3 : ℝ)
  let q : ℝ := (1 / (n : ℝ) : ℝ) ^ (1 / 3 : ℝ)
  have hmpos (i : Fin n) : 0 < μ i := (by positivity : 0 < 1 / (8 * (n : ℝ))).trans (hpos i)
  have hm0 (i : Fin n) : 0 ≤ μ i := (hmpos i).le
  have hp0 (i : Fin n) : 0 ≤ p i := Real.rpow_nonneg (hm0 i) _
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have rpow_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hpcube (i : Fin n) : p i ^ 3 = μ i := rpow_cube (hm0 i)
  have hqcube : q ^ 3 = 1 / (n : ℝ) := rpow_cube (by positivity)
  have hpq (i : Fin n) : q / 2 < p i := by
    have hq' : (q / 2) ^ 3 = (1 / (8 * (n : ℝ)) : ℝ) := by
      rw [div_pow, hqcube]
      ring
    by_contra! h
    have hc := pow_le_pow_left₀ (hp0 i) h 3
    rw [hpcube, hq'] at hc
    exact (not_le_of_gt (hpos i)) hc
  have hcpos (i : Fin n) : 0 < 4 * q * p i - 2 * q ^ 2 := by
    have h := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hqpos) (sub_pos.mpr (hpq i))
    nlinarith only [h]
  have hcoordinate (t : Fin d) :
      (∑ i, ((4 * q * p i - 2 * q ^ 2) * p i ^ 4) * A i t ^ 4) ≤
        (∑ i, μ i * A i t ^ 2) ^ 2 := by
    let b : Fin n → ℝ := fun i => p i * A i t
    have hb : ∑ i, b i ^ 3 = 0 := by
      simp only [b, mul_pow, hpcube, hcube]
    have hc := cone_inequality p (fun i => b i ^ 2) q (fun i => (hcpos i).le)
      (fun i => sq_nonneg (b i))
      (square_cap_of_balanced_cubes b hb)
    have hleft (i : Fin n) : (b i ^ 2) ^ 2 = p i ^ 4 * A i t ^ 4 := by dsimp [b]; ring
    have hright (i : Fin n) : p i * b i ^ 2 = μ i * A i t ^ 2 := by
      dsimp [b]
      rw [← hpcube]
      ring
    simpa only [hleft, hright, ← mul_assoc] using hc
  have htotal := Finset.sum_le_sum (fun (t : Fin d) (_ : t ∈ Finset.univ) => hcoordinate t)
  rw [active_fourth_sum μ (fun i => (4 * q * p i - 2 * q ^ 2) * p i ^ 4) A hm0
    (fun i _ => hF i) (fun i h => False.elim ((hmpos i).ne' h))] at htotal
  have hweights := fourth_moment_of_weights μ hμ p q hn.ne' hp0 hqpos.le hpcube hqcube
  exact (mul_le_mul_of_nonneg_right hweights hF0).trans htotal

private noncomputable def quarticCutoff (m : ℝ) : ℝ :=
  1 / m + m / (m - 1) * (7 / (8 * m)) ^ 2

private noncomputable def quarticCoefficient (m : ℝ) : ℝ :=
  (m - 1) / (2 * (m + 6))

private def gramCoefficient (l P : ℝ) : ℝ :=
  2 - 2 * l ^ 2 + 6 * (1 + l) ^ 2 * P

private theorem weight_floor {n : ℕ} (μ : Fin n → ℝ) (hμ : ∑ i, μ i = 1)
    (hn : 1 < (n : ℝ)) (hP : (∑ i, μ i ^ 2) < quarticCutoff n) (i : Fin n) :
    1 / (8 * (n : ℝ)) < μ i := by
  let m : ℝ := n
  let a (j : Fin n) := μ j - 1 / m
  let S := (Finset.univ : Finset (Fin n)).erase i
  have hm : 0 < m := zero_lt_one.trans hn
  have hm₁ : 0 < m - 1 := sub_pos.mpr hn
  have hcard : (S.card : ℝ) = m - 1 := by
    have hNat : 1 ≤ n := by exact_mod_cast hn.le
    unfold S m
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hNat, Nat.cast_one]
  have hsum : (∑ j ∈ S, a j) = -a i := by
    have h := Finset.sum_erase_add (f := a) Finset.univ (Finset.mem_univ i)
    change (∑ j ∈ S, a j) + a i = ∑ j, a j at h
    have ha : (∑ j, a j) = 0 := centered_weight_sum μ hμ hm.ne'
    linarith only [h, ha]
  have hvariance : (∑ j ∈ S, a j ^ 2) = (∑ j, μ j ^ 2) - 1 / m - a i ^ 2 := by
    have h := Finset.sum_erase_add (f := fun j => a j ^ 2) Finset.univ (Finset.mem_univ i)
    change (∑ j ∈ S, a j ^ 2) + a i ^ 2 = ∑ j, a j ^ 2 at h
    have ha : (∑ j, a j ^ 2) = (∑ j, μ j ^ 2) - 1 / m := variance_identity μ hμ hm.ne'
    linarith only [h, ha]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := a)
  rw [hsum, hcard, hvariance, neg_sq] at hcs
  have hbound : a i ^ 2 ≤ (m - 1) / m * ((∑ j, μ j ^ 2) - 1 / m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith only [hcs]
  have hcancel : (m - 1) / m * (quarticCutoff m - 1 / m) = (7 / (8 * m)) ^ 2 := by
    have hcut : quarticCutoff m - 1 / m = m / (m - 1) * (7 / (8 * m)) ^ 2 := by
      unfold quarticCutoff
      ring
    rw [hcut]
    field_simp [hm.ne', hm₁.ne']
  have hsquare : a i ^ 2 < (7 / (8 * m)) ^ 2 := by
    rw [← hcancel]
    exact hbound.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_right hP _) (div_pos hm₁ hm))
  have hdev := (abs_lt_of_sq_lt_sq' hsquare (by positivity)).1
  change -(7 / (8 * m)) < μ i - 1 / m at hdev
  have heq : 1 / m - 7 / (8 * m) = 1 / (8 * m) := by ring
  linarith only [hdev, heq]

private theorem real_l4_upper_of_gram_comparison {n d : ℕ} [NeZero n]
    (X : Fin n → Fin d → ℝ) {D l : ℝ} (hn : 1 < (n : ℝ)) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hnum : (2 + l ^ 2) * ((1 - quarticCutoff n) / 2) ≤
      gramCoefficient l (quarticCutoff n) * quarticCoefficient n)
    (hD : ∀ i j, quarticDistance (X i) (X j) ≤ D) :
    ∃ z, ∀ i, quarticDistance (X i) z ≤ quarticCoefficient n * D := by
  obtain ⟨z, F, μ, hnonneg, hμ, hz, hactive, hcube⟩ := exists_quartic_center_weights_fin X
  let m : ℝ := n
  let A : Fin n → Fin d → ℝ := fun i t => X i t - z t
  let P := ∑ i, μ i ^ 2
  have hm : 0 < m := zero_lt_one.trans hn
  have hF : ∀ i, 0 < μ i → ∑ t, A i t ^ 4 = F := hactive
  have hD0 : 0 ≤ D := by simpa [quarticDistance] using hD 0 0
  have htranslated (i j : Fin n) : quarticDistance (A i) (A j) ≤ D := by
    have hcost : quarticDistance (A i) (A j) = quarticDistance (X i) (X j) :=
      Finset.sum_congr rfl fun t _ => by dsimp [A]; ring
    rw [hcost]
    exact hD i j
  refine ⟨z, fun i => (hz i).trans ?_⟩
  by_contra! hbad
  have hf0 : 0 ≤ quarticCoefficient m :=
    div_nonneg (sub_nonneg.mpr hn.le) (by positivity)
  have hF0 : 0 ≤ F := (mul_nonneg hf0 hD0).trans hbad.le
  have hcap : 0 < quarticCutoff m := by
    unfold quarticCutoff
    have hm₁ : 0 < m - 1 := sub_pos.mpr hn
    positivity
  have hgram0 : 0 < gramCoefficient l (quarticCutoff m) := by
    have hs := pow_le_pow_left₀ hl0 hl1 2
    have hbase : 0 ≤ 2 - 2 * l ^ 2 := by nlinarith only [hs]
    have htail : 0 < 6 * (1 + l) ^ 2 * quarticCutoff m := by positivity
    exact add_pos_of_nonneg_of_pos hbase htail
  have hlower : gramCoefficient l P * F ≤ (2 + l ^ 2) * pairSum μ A :=
    pair_sum_gram l μ A hnonneg hμ hF hcube
  have hupper : pairSum μ A ≤ (1 - P) / 2 * D :=
    pair_sum_le μ A hnonneg hμ htranslated
  have hP : P < quarticCutoff m := by
    by_contra! hlarge
    have hincrease : gramCoefficient l (quarticCutoff m) ≤ gramCoefficient l P := by
      unfold gramCoefficient
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlarge (by positivity))
    have hdecrease : (1 - P) / 2 ≤ (1 - quarticCutoff m) / 2 := by linarith only [hlarge]
    have hcontr : gramCoefficient l (quarticCutoff m) * F ≤
        gramCoefficient l (quarticCutoff m) * (quarticCoefficient m * D) := by
      calc
        _ ≤ gramCoefficient l P * F := mul_le_mul_of_nonneg_right hincrease hF0
        _ ≤ (2 + l ^ 2) * pairSum μ A := hlower
        _ ≤ (2 + l ^ 2) * ((1 - P) / 2 * D) :=
          mul_le_mul_of_nonneg_left hupper (by positivity)
        _ = ((2 + l ^ 2) * ((1 - P) / 2)) * D := by ring
        _ ≤ ((2 + l ^ 2) * ((1 - quarticCutoff m) / 2)) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecrease (by positivity)) hD0
        _ ≤ (gramCoefficient l (quarticCutoff m) * quarticCoefficient m) * D :=
          mul_le_mul_of_nonneg_right hnum hD0
        _ = _ := by ring
    exact hbad.not_ge (le_of_mul_le_mul_left hcontr hgram0)
  have hP0 : 1 / m ≤ P := by
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => (μ i - 1 / m) ^ 2) (fun i _ => sq_nonneg _)
    rw [variance_identity μ hμ hm.ne'] at h
    exact sub_nonneg.mp h
  have hpos (i : Fin n) : 1 / (8 * m) < μ i := weight_floor μ hμ hn hP i
  have hmoment := second_moment_bound μ A hm hμ hpos
    (fun i => hF i ((by positivity : 0 < 1 / (8 * m)).trans (hpos i))) hF0 hcube
  have hsum := pair_sum_identity μ A hnonneg hμ hF hcube
  have hmoment' : (2 / m) * F ≤ secondMoment μ A := hmoment
  have hscale : (1 - 1 / m) / 2 * D = (1 + 6 / m) * (quarticCoefficient m * D) := by
    unfold quarticCoefficient
    have hm6 : 0 < m + 6 := by positivity
    field_simp [hm.ne', hm6.ne']
    <;> ring
  have hbound : (1 + 6 / m) * F ≤ (1 + 6 / m) * (quarticCoefficient m * D) := by
    calc
      _ = F + 3 * ((2 / m) * F) := by ring
      _ ≤ F + 3 * secondMoment μ A :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmoment' (by norm_num))
      _ = pairSum μ A := hsum.symm
      _ ≤ (1 - P) / 2 * D := hupper
      _ ≤ (1 - 1 / m) / 2 * D :=
        mul_le_mul_of_nonneg_right (by linarith only [hP0]) hD0
      _ = _ := hscale
  exact hbad.not_ge (le_of_mul_le_mul_left hbound (by positivity : 0 < 1 + 6 / m))

private theorem quartic_four_comparison :
    (2 + (3 / 5 : ℝ) ^ 2) * ((1 - quarticCutoff 4) / 2) <
      gramCoefficient (3 / 5) (quarticCutoff 4) * quarticCoefficient 4 := by
  norm_num [quarticCutoff, quarticCoefficient, gramCoefficient]

private theorem quartic_five_comparison :
    (2 + (107 / 200 : ℝ) ^ 2) * ((1 - quarticCutoff 5) / 2) <
      gramCoefficient (107 / 200) (quarticCutoff 5) * quarticCoefficient 5 := by
  norm_num [quarticCutoff, quarticCoefficient, gramCoefficient]

/-- Pairwise fourth-power distance bounded by D gives an ambient fourth-power radius at most
3D/20, uniformly over the coordinate dimension. -/
theorem real_l4_upper_of_pairwise {d : ℕ} (X : Fin 4 → Fin d → ℝ) {D : ℝ}
    (hD : ∀ i j, quarticDistance (X i) (X j) ≤ D) :
    ∃ z, ∀ i, quarticDistance (X i) z ≤ (3 / 20 : ℝ) * D := by
  have h := real_l4_upper_of_gram_comparison X (l := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) quartic_four_comparison.le hD
  norm_num [quarticCoefficient] at h
  exact h

/-- A five-site list of pairwise fourth-power distances at most D has
an ambient fourth-power radius at most 2D/11. -/
theorem real_l4_five_upper_of_pairwise {d : ℕ} (X : Fin 5 → Fin d → ℝ) {D : ℝ}
    (hD : ∀ i j, quarticDistance (X i) (X j) ≤ D) :
    ∃ z, ∀ i, quarticDistance (X i) z ≤ (2 / 11 : ℝ) * D := by
  have h := real_l4_upper_of_gram_comparison X (l := 107 / 200)
    (by norm_num) (by norm_num) (by norm_num) quartic_five_comparison.le hD
  norm_num [quarticCoefficient] at h
  exact h

end SimpleGraph.QuarticJung
