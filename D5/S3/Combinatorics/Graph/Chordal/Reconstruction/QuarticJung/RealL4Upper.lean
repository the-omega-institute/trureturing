/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Upper
   generality: G
   mirror-B: none(waiver:covered-by-j4-l4-exact-and-quantum-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar quartic moments and the sharp ambient radius bound for four real sites. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The upper bound for the four-point real quartic Jung constant -/

namespace SimpleGraph.QuarticJung

open scoped BigOperators

private theorem weighted_product_sum (μ f g : Fin 4 → ℝ) :
    (∑ i, ∑ j, μ i * μ j * (f i * g j)) =
      (∑ i, μ i * f i) * (∑ j, μ j * g j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem scalar_pair_identity (μ a : Fin 4 → ℝ)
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

private theorem scalar_gram (μ a : Fin 4 → ℝ) (hnonneg : ∀ i, 0 ≤ μ i)
    (hμ : ∑ i, μ i = 1) (hcube : ∑ i, μ i * a i ^ 3 = 0) :
    (128 / 59 : ℝ) * (∑ i, μ i ^ 2 * a i ^ 4) -
        (9 / 59 : ℝ) * (∑ i, μ i * a i ^ 4) ≤ (∑ i, μ i * a i ^ 2) ^ 2 := by
  -- The diagonal of the full Gram square accounts for the active squared weights.
  let gram (i j : Fin 4) := μ i * μ j * (a i * a j + (3 / 10 : ℝ) * (a i ^ 2 + a j ^ 2)) ^ 2
  have hdiag :
      (64 / 25 : ℝ) * (∑ i, μ i ^ 2 * a i ^ 4) ≤ ∑ i, ∑ j, gram i j := by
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
        (9 / 50 : ℝ) * (∑ i, μ i * a i ^ 4) +
        (59 / 50 : ℝ) * (∑ i, μ i * a i ^ 2) ^ 2 := by
    calc
      _ = (9 / 100 : ℝ) * (∑ i, ∑ j, μ i * μ j * (a i ^ 4 * 1)) +
          (9 / 100 : ℝ) * (∑ i, ∑ j, μ i * μ j * (1 * a j ^ 4)) +
          (3 / 5 : ℝ) * (∑ i, ∑ j, μ i * μ j * (a i ^ 3 * a j)) +
          (3 / 5 : ℝ) * (∑ i, ∑ j, μ i * μ j * (a i * a j ^ 3)) +
          (59 / 50 : ℝ) * (∑ i, ∑ j, μ i * μ j * (a i ^ 2 * a j ^ 2)) := by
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
  rw [hexpand] at hdiag
  linarith

private theorem half_sum_of_symmetric (f : Fin 4 → Fin 4 → ℝ)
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

private noncomputable def pairSum {d : ℕ} (μ : Fin 4 → ℝ) (A : Fin 4 → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then μ i * μ j * quarticDistance (A i) (A j) else 0

private def secondMoment {d : ℕ} (μ : Fin 4 → ℝ) (A : Fin 4 → Fin d → ℝ) : ℝ :=
  ∑ t, (∑ i, μ i * A i t ^ 2) ^ 2

private theorem active_fourth_sum {d : ℕ} (μ w : Fin 4 → ℝ) (A : Fin 4 → Fin d → ℝ)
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

private theorem pair_sum_identity {d : ℕ} (μ : Fin 4 → ℝ) (A : Fin 4 → Fin d → ℝ)
    {F : ℝ} (hnonneg : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (hF : ∀ i, 0 < μ i → ∑ t, A i t ^ 4 = F)
    (hcube : ∀ t, ∑ i, μ i * A i t ^ 3 = 0) :
    pairSum μ A = F + 3 * secondMoment μ A := by
  have hs (i j : Fin 4) : quarticDistance (A i) (A j) = quarticDistance (A j) (A i) := by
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

private theorem pair_sum_gram {d : ℕ} (μ : Fin 4 → ℝ) (A : Fin 4 → Fin d → ℝ)
    {F : ℝ} (hnonneg : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (hF : ∀ i, 0 < μ i → ∑ t, A i t ^ 4 = F)
    (hcube : ∀ t, ∑ i, μ i * A i t ^ 3 = 0) :
    (32 / 59 + 384 / 59 * (∑ i, μ i ^ 2)) * F ≤ pairSum μ A := by
  have hscalar := Finset.sum_le_sum (fun (t : Fin d) (_ : t ∈ Finset.univ) =>
    scalar_gram μ (fun i => A i t) hnonneg hμ (hcube t))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    active_fourth_sum μ (fun i => μ i ^ 2) A hnonneg hF (fun i hi => by simp [hi]),
    active_fourth_sum μ μ A hnonneg hF (fun _ h => h), hμ, one_mul] at hscalar
  rw [pair_sum_identity μ A hnonneg hμ hF hcube]
  unfold secondMoment
  linarith

private theorem pair_sum_le {d : ℕ} (μ : Fin 4 → ℝ) (A : Fin 4 → Fin d → ℝ)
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
      have hs (i j : Fin 4) :
          (if i = j then 0 else μ i * μ j * D) = (if j = i then 0 else μ j * μ i * D) := by
        by_cases h : i = j
        · subst j
          simp
        · simp [h, Ne.symm h, mul_comm]
      rw [half_sum_of_symmetric _ hs (fun i => by simp), hfull]
      ring

/-- The scalar balance inequality on the cone generated by two-coordinate incidence vectors. -/
private theorem cone_inequality (p v : Fin 4 → ℝ) (q : ℝ)
    (hc : ∀ i, 0 ≤ 4 * q * p i - 2 * q ^ 2) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, 2 * v i ≤ ∑ j, v j) :
    (∑ i, (4 * q * p i - 2 * q ^ 2) * v i ^ 2) ≤ (∑ i, p i * v i) ^ 2 := by
  -- Each v i is at most half the mass. Bound one factor of each square
  -- by that common cap, then complete a square in the two resulting sums.
  let S := ∑ i, v i
  let T := ∑ i, (p i - q / 2) * v i
  have hterm (i : Fin 4) :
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

private theorem square_cap_of_balanced_cubes (b : Fin 4 → ℝ) (hcube : ∑ i, b i ^ 3 = 0) :
    ∀ i, 2 * b i ^ 2 ≤ ∑ j, b j ^ 2 := by
  intro i
  let S := (Finset.univ : Finset (Fin 4)).erase i
  have hsplit (f : Fin 4 → ℝ) : (∑ j ∈ S, f j) + f i = ∑ j, f j :=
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
  have hj (j : Fin 4) (hmem : j ∈ S) : |b j| ≤ |b i| := by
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

private theorem variance_identity (μ : Fin 4 → ℝ) (hμ : ∑ i, μ i = 1) :
    (∑ i, (μ i - 1 / 4) ^ 2) = (∑ i, μ i ^ 2) - 1 / 4 := by
  simp only [Fin.sum_univ_four] at hμ ⊢
  nlinarith

private theorem fourth_moment_of_weights (μ : Fin 4 → ℝ) (hμ : ∑ i, μ i = 1)
    (p : Fin 4 → ℝ) (q : ℝ) (hp0 : ∀ i, 0 ≤ p i) (hq0 : 0 ≤ q) (hpcube : ∀ i, p i ^ 3 = μ i) (hqcube : q ^ 3 = 1 / 4) :
    (1 / 2 : ℝ) ≤ ∑ i, (4 * q * p i - 2 * q ^ 2) * p i ^ 4 := by
  have hdeficit (i : Fin 4) : p i ^ 4 * (p i - q) ^ 2 ≤ (μ i - 1 / 4) ^ 2 := by
    have hfactor : p i ^ 2 ≤ p i ^ 2 + p i * q + q ^ 2 := by
      linarith [mul_nonneg (hp0 i) hq0, sq_nonneg q]
    have hsquare := pow_le_pow_left₀ (sq_nonneg (p i)) hfactor 2
    calc
      _ ≤ (p i ^ 2 + p i * q + q ^ 2) ^ 2 * (p i - q) ^ 2 :=
        mul_le_mul_of_nonneg_right (by convert hsquare using 1; ring) (sq_nonneg _)
      _ = _ := by rw [← hpcube i, ← hqcube]; ring
  have hcompare := Finset.sum_le_sum (fun (i : Fin 4) (_ : i ∈ Finset.univ) => hdeficit i)
  rw [variance_identity μ hμ] at hcompare
  have htotal :
      (∑ i, (4 * q * p i - 2 * q ^ 2) * p i ^ 4) =
        2 * (∑ i, μ i ^ 2) - 2 * (∑ i, p i ^ 4 * (p i - q) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← hpcube i]; ring
  rw [htotal]
  linarith

private theorem second_moment_bound {d : ℕ} (μ : Fin 4 → ℝ) (A : Fin 4 → Fin d → ℝ)
    {F : ℝ} (hμ : ∑ i, μ i = 1) (hpos : ∀ i, 1 / 32 < μ i)
    (hF : ∀ i, ∑ t, A i t ^ 4 = F) (hF0 : 0 ≤ F)
    (hcube : ∀ t, ∑ i, μ i * A i t ^ 3 = 0) :
    F / 2 ≤ secondMoment μ A := by
  let p : Fin 4 → ℝ := fun i => μ i ^ (1 / 3 : ℝ)
  let q : ℝ := (1 / 4 : ℝ) ^ (1 / 3 : ℝ)
  have hm0 (i : Fin 4) : 0 ≤ μ i := by linarith [hpos i]
  have hp0 (i : Fin 4) : 0 ≤ p i := Real.rpow_nonneg (hm0 i) _
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have rpow_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hpcube (i : Fin 4) : p i ^ 3 = μ i := rpow_cube (hm0 i)
  have hqcube : q ^ 3 = 1 / 4 := rpow_cube (by norm_num)
  have hpq (i : Fin 4) : q / 2 < p i := by
    have hq' : (q / 2) ^ 3 = (1 / 32 : ℝ) := by nlinarith only [hqcube]
    by_contra! h
    have hc := pow_le_pow_left₀ (hp0 i) h 3
    rw [hpcube, hq'] at hc
    exact (not_le_of_gt (hpos i)) hc
  have hcpos (i : Fin 4) : 0 < 4 * q * p i - 2 * q ^ 2 := by
    have h := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hqpos) (sub_pos.mpr (hpq i))
    nlinarith only [h]
  have hcoordinate (t : Fin d) :
      (∑ i, ((4 * q * p i - 2 * q ^ 2) * p i ^ 4) * A i t ^ 4) ≤
        (∑ i, μ i * A i t ^ 2) ^ 2 := by
    let b : Fin 4 → ℝ := fun i => p i * A i t
    have hb : ∑ i, b i ^ 3 = 0 := by
      simp only [b, mul_pow, hpcube, hcube]
    have hc := cone_inequality p (fun i => b i ^ 2) q (fun i => (hcpos i).le)
      (fun i => sq_nonneg (b i))
      (square_cap_of_balanced_cubes b hb)
    have hleft (i : Fin 4) : (b i ^ 2) ^ 2 = p i ^ 4 * A i t ^ 4 := by dsimp [b]; ring
    have hright (i : Fin 4) : p i * b i ^ 2 = μ i * A i t ^ 2 := by
      dsimp [b]
      rw [← hpcube]
      ring
    simpa only [hleft, hright, ← mul_assoc] using hc
  have htotal := Finset.sum_le_sum (fun (t : Fin d) (_ : t ∈ Finset.univ) => hcoordinate t)
  rw [active_fourth_sum μ (fun i => (4 * q * p i - 2 * q ^ 2) * p i ^ 4) A hm0
    (fun i _ => hF i) (fun i h => by linarith [hpos i])] at htotal
  have hweights := fourth_moment_of_weights μ hμ p q hp0 hqpos.le hpcube hqcube
  exact (by simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hweights hF0 :
    F / 2 ≤ (∑ i, (4 * q * p i - 2 * q ^ 2) * p i ^ 4) * F).trans htotal

/-- Pairwise fourth-power distance bounded by D gives an ambient fourth-power radius at most
3D/20, uniformly over the coordinate dimension. -/
theorem real_l4_upper_of_pairwise {d : ℕ} (X : Fin 4 → Fin d → ℝ) {D : ℝ}
    (hD : ∀ i j, quarticDistance (X i) (X j) ≤ D) :
    ∃ z, ∀ i, quarticDistance (X i) z ≤ (3 / 20 : ℝ) * D := by
  obtain ⟨z, F, μ, hnonneg, hμ, hz, hactive, hcube⟩ := exists_quartic_center_weights X
  let A : Fin 4 → Fin d → ℝ := fun i t => X i t - z t
  have hF : ∀ i, 0 < μ i → ∑ t, A i t ^ 4 = F := hactive
  have hD0 : 0 ≤ D := by simpa [quarticDistance] using hD 0 0
  have htranslated (i j : Fin 4) : quarticDistance (A i) (A j) ≤ D := by
    have hcost : quarticDistance (A i) (A j) = quarticDistance (X i) (X j) :=
      Finset.sum_congr rfl fun t _ => by dsimp [A]; ring
    rw [hcost]
    exact hD i j
  refine ⟨z, fun i => (hz i).trans ?_⟩
  by_contra! hbad
  have hF0 : 0 ≤ F := (mul_nonneg (by norm_num) hD0).trans hbad.le
  let P := ∑ i, μ i ^ 2
  have hlower : (32 / 59 + 384 / 59 * P) * F ≤ pairSum μ A :=
    pair_sum_gram μ A hnonneg hμ hF hcube
  have hupper : pairSum μ A ≤ (1 - P) / 2 * D :=
    pair_sum_le μ A hnonneg hμ htranslated
  have hP : P < 29 / 100 := by
    by_contra! hlarge
    have hstep₁ : (32 / 59 + 384 / 59 * (29 / 100 : ℝ)) * F ≤ (32 / 59 + 384 / 59 * P) * F :=
      mul_le_mul_of_nonneg_right (by linarith) hF0
    have hstep₂ : (1 - P) / 2 * D ≤ ((1 - 29 / 100) / 2 : ℝ) * D :=
      mul_le_mul_of_nonneg_right (by linarith) hD0
    have hstep₃ := mul_lt_mul_of_pos_left hbad (by norm_num :
      0 < (32 / 59 + 384 / 59 * (29 / 100 : ℝ)))
    have hstep₄ : ((1 - 29 / 100) / 2 : ℝ) * D ≤
        (32 / 59 + 384 / 59 * (29 / 100 : ℝ)) * ((3 / 20) * D) := by
      nlinarith only [hD0]
    exact (not_lt_of_ge (hstep₁.trans (hlower.trans (hupper.trans (hstep₂.trans hstep₄))))) hstep₃
  have hP0 : (1 / 4 : ℝ) ≤ P := by
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 4)))
      (f := fun i => (μ i - 1 / 4) ^ 2) (fun i _ => sq_nonneg _)
    rw [variance_identity μ hμ] at h
    linarith
  have hpos (i : Fin 4) : (1 / 32 : ℝ) < μ i := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (f := fun j => (μ j - 1 / 4) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [variance_identity μ hμ] at h
    by_contra! hi
    have hproduct := mul_nonneg (show 0 ≤ 1 / 32 - μ i by linarith)
      (show 0 ≤ 1 / 2 - 1 / 32 - μ i by linarith)
    nlinarith only [h, hP, hproduct]
  have hmoment := second_moment_bound μ A hμ hpos
    (fun i => hF i (by linarith [hpos i])) hF0 hcube
  have hsum := pair_sum_identity μ A hnonneg hμ hF hcube
  have hdiam : (1 - P) / 2 * D ≤ (3 / 8 : ℝ) * D :=
    mul_le_mul_of_nonneg_right (by linarith) hD0
  linarith

end SimpleGraph.QuarticJung
