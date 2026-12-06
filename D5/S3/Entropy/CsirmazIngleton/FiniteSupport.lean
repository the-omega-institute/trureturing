/- GID: D5/S3/Entropy/CsirmazIngleton/FiniteSupport
   generality: G
   mirror-B: D5/B/S3/Entropy/CsirmazIngleton/FiniteSupport
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: Entropy conditioning and Pascal summation for the Ingleton recurrence. -/

/-
The conditioned-block row uses a two-child minimum recurrence and a Pascal cancellation.
proof_shape: content for the recurrence and conditional product factorization.
escape_witness: minimum_recurrence, pascal_affine_coefficients, cmi_productReadout_eq_zero.
Direct frozen dependencies include the Shannon conditional-information defect, its equality
criterion on active fibers, and invariance of Shannon entropy under injective extension.
utility:none rationale: the public recurrence and finite-law identities are symbolic
results over arbitrary finite types. Their live consumers are FiniteLaw's indexed-copy
proof, while `finiteProfile_empty` is used by JournalEquationFour's closure step;
no bounded enumeration, checker, numeric reduction, or certified instance is delivered.
-/

import D5.S3.Entropy.Forgetting.CompletionEntropyMinimality
import D5.S3.Entropy.Relabeling.InjectiveInvariance
import D5.S3.Entropy.Submodularity.MarkovDataProcessing
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Entropy.CsirmazIngleton

open Finset
open scoped BigOperators

private noncomputable def diagonal (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * f p.1 p.2

private theorem diagonal_succ (n : ℕ) (f : ℕ → ℕ → ℝ) :
    diagonal (n + 1) f = diagonal n (fun i j => f (i + 1) j + f i (j + 1)) := by
  let fromLeft (p : ℕ × ℕ) : ℝ :=
    if p.1 = 0 then 0 else (n.choose (p.1 - 1) : ℝ) * f p.1 p.2
  let fromBelow (p : ℕ × ℕ) : ℝ := (n.choose p.1 : ℝ) * f p.1 p.2
  have leftSum : (∑ p ∈ antidiagonal (n + 1), fromLeft p) =
      diagonal n (fun i j => f (i + 1) j) := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [fromLeft, diagonal]
  have belowSum : (∑ p ∈ antidiagonal (n + 1), fromBelow p) =
      diagonal n (fun i j => f i (j + 1)) := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp [fromBelow, diagonal]
  calc
    diagonal (n + 1) f =
        ∑ p ∈ antidiagonal (n + 1), (fromLeft p + fromBelow p) := by
      unfold diagonal
      apply sum_congr rfl
      intro p _
      rcases p with ⟨i, j⟩
      cases i with
      | zero => simp [fromLeft, fromBelow]
      | succ i =>
        simp [fromLeft, fromBelow, Nat.choose_succ_succ, Nat.cast_add, add_mul]
    _ = diagonal n (fun i j => f (i + 1) j + f i (j + 1)) := by
      rw [sum_add_distrib, leftSum, belowSum]
      unfold diagonal
      simp only [mul_add, sum_add_distrib]

/-- Weight the child increments by Pascal's triangle and retain the root and last diagonal. -/
private theorem pascal_boundary_le (k : ℕ) (R cost : ℕ → ℕ → ℝ)
    (step : ∀ i j, i + j < k → R (i + 1) j + R i (j + 1) - R i j ≤ cost i j) :
    (∑ p ∈ antidiagonal k, (k.choose p.1 : ℝ) * R p.1 p.2) - R 0 0 ≤
      ∑ n ∈ range k, ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * cost p.1 p.2 := by
  change diagonal k R - R 0 0 ≤ ∑ n ∈ range k, diagonal n cost
  induction k with
  | zero => simp [diagonal]
  | succ k ih =>
    have prev := ih fun i j h => step i j (Nat.lt_succ_of_lt h)
    have layer : diagonal (k + 1) R - diagonal k R ≤ diagonal k cost := by
      rw [diagonal_succ]
      unfold diagonal
      rw [← sum_sub_distrib]
      exact sum_le_sum fun p hp => by
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply step
        rw [HasAntidiagonal.mem_antidiagonal.mp hp]
        exact Nat.lt_succ_self k
    rw [sum_range_succ]
    linarith only [prev, layer]

private theorem twice_first_moment (n : ℕ) :
    2 * (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (i : ℝ)) = (n : ℝ) * 2 ^ n := by
  have h : 2 * (∑ i ∈ range (n + 1), i * n.choose i) = n * 2 ^ n := by
    rw [Nat.sum_range_mul_choose]
    cases n with
    | zero => simp
    | succ n => simp [pow_succ]; ring
  have weighted : (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (i : ℝ)) =
      ∑ i ∈ range (n + 1), (i : ℝ) * (n.choose i : ℝ) :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [weighted]
  exact_mod_cast h

private theorem diagonal_affine (n : ℕ) (T A B : ℝ) :
    diagonal n (fun i j => T + (2 * (i : ℝ) + 3) * A + (2 * (j : ℝ) + 1) * B) =
      2 ^ n * (T + ((n : ℝ) + 3) * A + ((n : ℝ) + 1) * B) := by
  have row : (∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ)) = 2 ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact_mod_cast Nat.sum_range_choose n
  have first : 2 * (∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * (p.1 : ℝ)) =
      (n : ℝ) * 2 ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact twice_first_moment n
  have both : (∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * (p.1 : ℝ)) +
      (∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * (p.2 : ℝ)) = (n : ℝ) * 2 ^ n := by
    rw [← sum_add_distrib, ← row, mul_comm (n : ℝ), sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [← mul_add, ← Nat.cast_add, HasAntidiagonal.mem_antidiagonal.mp hp]
  have second : 2 * (∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * (p.2 : ℝ)) =
      (n : ℝ) * 2 ^ n := by linarith only [first, both]
  calc
    _ = ∑ p ∈ antidiagonal n,
        ((n.choose p.1 : ℝ) * T +
          (2 * ((n.choose p.1 : ℝ) * (p.1 : ℝ)) + (n.choose p.1 : ℝ) * 3) * A +
          (2 * ((n.choose p.1 : ℝ) * (p.2 : ℝ)) + (n.choose p.1 : ℝ)) * B) := by
      unfold diagonal
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, ← mul_sum, row, first, second]
      ring

/-- The exact three coefficients obtained by summing the affine costs on all prior diagonals. -/
private theorem pascal_affine_coefficients (k : ℕ) (T A B : ℝ) :
    (∑ n ∈ range k, ∑ p ∈ antidiagonal n,
      (n.choose p.1 : ℝ) *
        (T + (2 * (p.1 : ℝ) + 3) * A + (2 * (p.2 : ℝ) + 1) * B)) =
      (2 ^ k - 1) * T + (((k : ℝ) + 1) * 2 ^ k - 1) * A +
        (((k : ℝ) - 1) * 2 ^ k + 1) * B := by
  change (∑ n ∈ range k,
      diagonal n (fun i j => T + (2 * (i : ℝ) + 3) * A + (2 * (j : ℝ) + 1) * B)) = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, diagonal_affine, pow_succ, Nat.cast_succ]
    ring

/-- Csirmaz, §6 equation (4), with the printed substitution `S = T + B`.
The recurrence is needed only below degree `k`, and nonnegativity only on degree `k`. -/
private theorem journal_four_of_recurrence (k : ℕ) (T A B U : ℝ) (R : ℕ → ℕ → ℝ)
    (hB : 0 ≤ B) (root : R 0 0 ≤ U)
    (boundary : ∀ i j, i + j = k → 0 ≤ R i j)
    (step : ∀ i j, i + j < k →
      R (i + 1) j + R i (j + 1) - R i j ≤
        T + (2 * (i : ℝ) + 3) * A + (2 * (j : ℝ) + 1) * B) :
    0 ≤ (2 ^ k - 1) * (T + B) + (((k : ℝ) + 1) * 2 ^ k - 1) * A +
      ((k : ℝ) - 1) * (2 ^ k - 1) * B + U := by
  have h := pascal_boundary_le k R _ step
  rw [pascal_affine_coefficients] at h
  have last : 0 ≤ ∑ p ∈ antidiagonal k, (k.choose p.1 : ℝ) * R p.1 p.2 :=
    sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (boundary _ _ (HasAntidiagonal.mem_antidiagonal.mp hp))
  have growth : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self
  have slack := mul_nonneg (sub_nonneg.mpr growth) hB
  linarith only [h, last, root, slack]

end D5.S3.Entropy.CsirmazIngleton

namespace D5.S3.Entropy.CsirmazIngleton

variable {ι : Type*} [DecidableEq ι]

abbrev Profile (ι : Type*) := Finset ι → ℝ

/-- Conditional mutual information in entropy coordinates for three blocks of labels. -/
noncomputable def cmi (H : Profile ι) (X Y W : Finset ι) : ℝ :=
  H (X ∪ W) + H (Y ∪ W) - H W - H (X ∪ Y ∪ W)

def Shannon (H : Profile ι) : Prop :=
  ∀ X Y W, 0 ≤ cmi H X Y W

noncomputable def defect (H : Profile ι) (X Y Z W : Finset ι) : ℝ :=
  cmi H X Z (Y ∪ W) + cmi H Y Z (X ∪ W)

noncomputable def remainder (H : Profile ι) (X Y P Q W : Finset ι) : ℝ :=
  cmi H X Y (P ∪ W) + cmi H X Y (Q ∪ W) + cmi H P Q W

noncomputable def ingleton (H : Profile ι) (X Y P Q W : Finset ι) : ℝ :=
  remainder H X Y P Q W - cmi H X Y W

noncomputable def minimum (H : Profile ι) (X Y C D W : Finset ι) : ℝ :=
  min (cmi H X Y W) (remainder H X Y C D W)

variable (H : Profile ι)

theorem cmi_comm (X Y W : Finset ι) : cmi H X Y W = cmi H Y X W := by
  simp only [cmi, Finset.union_comm X Y, add_comm]

theorem cmi_chain (X P Q W : Finset ι) :
    cmi H X (P ∪ Q) W = cmi H X P W + cmi H X Q (P ∪ W) := by
  simp only [cmi, Finset.union_comm, Finset.union_left_comm]
  ring

/-- Equation (5), the change in conditional information when adding a block to the context. -/
private theorem conditioning_update (X Y Z W : Finset ι) :
    cmi H X Y (Z ∪ W) - cmi H X Y W =
      defect H X Y Z W - cmi H (X ∪ Y) Z W := by
  simp only [cmi, defect, Finset.union_comm, Finset.union_left_comm]
  ring

/-- Equation (6), including the three subtracted terms, under block conditional independence. -/
private theorem ingleton_update (h : Shannon H) (X Y Z P Q W : Finset ι)
    (indep : cmi H Z (P ∪ Q) (X ∪ Y ∪ W) = 0) :
    ingleton H X Y P Q (Z ∪ W) - ingleton H X Y P Q W =
      defect H X Y Z W -
        (cmi H Z P (X ∪ W) + cmi H Z P (Y ∪ W)) -
        (cmi H Z Q (X ∪ W) + cmi H Z Q (Y ∪ W)) -
        cmi H Z (X ∪ Y) (P ∪ Q ∪ W) := by
  have hp : cmi H Z P (X ∪ Y ∪ W) = 0 := by
    have hchain := cmi_chain H Z P Q (X ∪ Y ∪ W)
    linarith only [hchain, indep, h Z P (X ∪ Y ∪ W), h Z Q (P ∪ (X ∪ Y ∪ W))]
  have hq : cmi H Z Q (X ∪ Y ∪ W) = 0 := by
    have hchain := cmi_chain H Z Q P (X ∪ Y ∪ W)
    rw [Finset.union_comm Q P, indep] at hchain
    linarith only [hchain, h Z Q (X ∪ Y ∪ W), h Z P (Q ∪ (X ∪ Y ∪ W))]
  simp only [ingleton, remainder, defect, cmi,
    Finset.union_comm, Finset.union_left_comm] at hp hq indep ⊢
  linear_combination hp + hq + indep

private theorem ingleton_update_le (h : Shannon H) (X Y Z P Q W : Finset ι)
    (indep : cmi H Z (P ∪ Q) (X ∪ Y ∪ W) = 0) :
    ingleton H X Y P Q (Z ∪ W) - ingleton H X Y P Q W ≤ defect H X Y Z W := by
  rw [ingleton_update H h X Y Z P Q W indep]
  linarith only [h Z P (X ∪ W), h Z P (Y ∪ W), h Z Q (X ∪ W), h Z Q (Y ∪ W),
    h Z (X ∪ Y) (P ∪ Q ∪ W)]

/-- The full change in defect upon adjoining W to the conditioning. -/
private theorem defect_conditioning (X Y Z W : Finset ι) :
    defect H X Y Z W = defect H X Y Z ∅ - cmi H Z W X - cmi H Z W Y +
      2 * cmi H Z W (X ∪ Y) := by
  simp only [defect, cmi, Finset.union_comm, Finset.union_left_comm,
    Finset.union_empty]
  ring

/-- The defect of an independent concatenation is at most the sum of its defects. -/
theorem defect_union_le (h : Shannon H) (X Y P Q : Finset ι)
    (indep : cmi H P Q (X ∪ Y) = 0) :
    defect H X Y (P ∪ Q) ∅ ≤ defect H X Y P ∅ + defect H X Y Q ∅ := by
  have hx := h P Q X
  have hy := h P Q Y
  simp only [defect, cmi, Finset.union_comm, Finset.union_left_comm,
    Finset.union_empty] at hx hy indep ⊢
  linarith only [hx, hy, indep]

/-- Rewrite the two conditioned Ingleton scores in the branch where the minimum is J. -/
private theorem two_ingleton_identity (X Y A B C D W : Finset ι) :
    ingleton H X Y A B W + ingleton H X Y C D W =
      remainder H X Y C D W + defect H X Y A W + defect H X Y B W -
        cmi H (X ∪ Y) A W - cmi H (X ∪ Y) B W + cmi H A B W := by
  unfold ingleton remainder
  linarith only [conditioning_update H X Y A W, conditioning_update H X Y B W]

private theorem minimum_nonneg (h : Shannon H) (X Y C D W : Finset ι) :
    0 ≤ minimum H X Y C D W := by
  exact le_min (h X Y W) (add_nonneg (add_nonneg (h X Y (C ∪ W)) (h X Y (D ∪ W))) (h C D W))

/-- Equation (7) for any entropy profile with nonnegative conditional information. -/
private theorem minimum_recurrence (h : Shannon H) (X Y A B C D W : Finset ι)
    (ha : cmi H A (C ∪ D) (X ∪ Y ∪ W) = 0)
    (hb : cmi H B (C ∪ D) (X ∪ Y ∪ W) = 0) :
    minimum H X Y C D (A ∪ W) + minimum H X Y C D (B ∪ W) -
        minimum H X Y C D W ≤
      ingleton H X Y A B W + ingleton H X Y C D W +
        defect H X Y A W + defect H X Y B W := by
  unfold minimum
  by_cases hmin : cmi H X Y W ≤ remainder H X Y C D W
  · rw [min_eq_left hmin]
    have ha_min := min_le_left (cmi H X Y (A ∪ W)) (remainder H X Y C D (A ∪ W))
    have hb_min := min_le_left (cmi H X Y (B ∪ W)) (remainder H X Y C D (B ∪ W))
    have hda := add_nonneg (h X A (Y ∪ W)) (h Y A (X ∪ W))
    have hdb := add_nonneg (h X B (Y ∪ W)) (h Y B (X ∪ W))
    unfold ingleton defect
    unfold remainder at hmin ha_min hb_min ⊢
    linarith only [hmin, ha_min, hb_min, hda, hdb, h A B W]
  · rw [min_eq_right (le_of_not_ge hmin)]
    have ha_min := min_le_right (cmi H X Y (A ∪ W)) (remainder H X Y C D (A ∪ W))
    have hb_min := min_le_right (cmi H X Y (B ∪ W)) (remainder H X Y C D (B ∪ W))
    have ha_update := ingleton_update_le H h X Y A C D W ha
    have hb_update := ingleton_update_le H h X Y B C D W hb
    unfold ingleton at ha_update hb_update
    linarith only [ha_min, hb_min, ha_update, hb_update, conditioning_update H X Y A W,
      conditioning_update H X Y B W, two_ingleton_identity H X Y A B C D W, h A B W]

/-- Equation (7) bounded by the unconditioned scores and defects, before estimating the copy block. -/
private theorem minimum_recurrence_le_unconditioned (h : Shannon H) (X Y A B C D W : Finset ι)
    (ha : cmi H A (C ∪ D) (X ∪ Y ∪ W) = 0)
    (hb : cmi H B (C ∪ D) (X ∪ Y ∪ W) = 0)
    (hab : cmi H W (A ∪ B) (X ∪ Y) = 0)
    (hcd : cmi H W (C ∪ D) (X ∪ Y) = 0) :
    minimum H X Y C D (A ∪ W) + minimum H X Y C D (B ∪ W) -
        minimum H X Y C D W ≤
      ingleton H X Y A B ∅ + ingleton H X Y C D ∅ +
        defect H X Y A ∅ + defect H X Y B ∅ + 2 * defect H X Y W ∅ := by
  have hWA : cmi H A W (X ∪ Y) = 0 := by
    rw [cmi_comm H A W]
    linarith only [cmi_chain H W A B (X ∪ Y), hab, h W A (X ∪ Y), h W B (A ∪ (X ∪ Y))]
  have hWB : cmi H B W (X ∪ Y) = 0 := by
    rw [cmi_comm H B W]
    have ht := cmi_chain H W B A (X ∪ Y)
    rw [Finset.union_comm B A] at ht
    linarith only [ht, hab, h W B (X ∪ Y), h W A (B ∪ (X ∪ Y))]
  have hab_update := ingleton_update_le H h X Y W A B ∅ (by simpa using hab)
  have hcd_update := ingleton_update_le H h X Y W C D ∅ (by simpa using hcd)
  simp only [Finset.union_empty] at hab_update hcd_update
  linarith only [minimum_recurrence H h X Y A B C D W ha hb, hab_update, hcd_update,
    defect_conditioning H X Y A W, defect_conditioning H X Y B W, hWA, hWB,
    h A W X, h A W Y, h B W X, h B W Y]

/-- The journal row for a Shannon profile with an indexed family of conditioning blocks.
The root, child transport, copy defect bound and independence hypotheses are separate. -/
theorem journal_four_of_conditioning_blocks (h : Shannon H) (k : ℕ)
    (X Y A B C D : Finset ι) (W : ℕ → ℕ → Finset ι)
    (root : cmi H X Y (W 0 0) = cmi H X Y A)
    (copies : ∀ i j, i + j < k →
      cmi H A (C ∪ D) (X ∪ Y ∪ W i j) = 0 ∧
      cmi H B (C ∪ D) (X ∪ Y ∪ W i j) = 0 ∧
      cmi H (W i j) (A ∪ B) (X ∪ Y) = 0 ∧
      cmi H (W i j) (C ∪ D) (X ∪ Y) = 0 ∧
      minimum H X Y C D (W (i + 1) j) = minimum H X Y C D (A ∪ W i j) ∧
      minimum H X Y C D (W i (j + 1)) = minimum H X Y C D (B ∪ W i j) ∧
      defect H X Y (W i j) ∅ ≤ ((i : ℝ) + 1) * defect H X Y A ∅ +
        (j : ℝ) * defect H X Y B ∅) :
    0 ≤ (2 ^ k - 1) * (ingleton H X Y A B ∅ + ingleton H X Y C D ∅ + defect H X Y B ∅) +
      (((k : ℝ) + 1) * 2 ^ k - 1) * defect H X Y A ∅ +
      ((k : ℝ) - 1) * (2 ^ k - 1) * defect H X Y B ∅ + cmi H X Y A := by
  apply journal_four_of_recurrence k _ _ _ _ (fun i j => minimum H X Y C D (W i j))
  · exact add_nonneg (h X B (Y ∪ ∅)) (h Y B (X ∪ ∅))
  · exact (min_le_left _ _).trans_eq root
  · intro i j _
    exact minimum_nonneg H h X Y C D (W i j)
  · intro i j hij
    obtain ⟨ha, hb, hab, hcd, hleft, hright, hdefect⟩ := copies i j hij
    rw [hleft, hright]
    linarith only [minimum_recurrence_le_unconditioned H h X Y A B C D (W i j) ha hb hab hcd,
      hdefect]

end D5.S3.Entropy.CsirmazIngleton

namespace D5.S3.Entropy.CsirmazIngleton

open D5.S3.Divergence.ChainRule (marginal conditional)
open D5.S3.Entropy.MaxEntropy (shannonEntropy)
open D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)
open D5.S3.Entropy.Forgetting.CompletionEntropyMinimality
  (pushforward_is_law marginal_eq_pushforward_fst)
open D5.S3.Entropy.Relabeling.InjectiveInvariance (shannonEntropy_extend_injective)
open D5.S3.Entropy.Submodularity.StrongSubadditivity (xyProjection xzProjection)
open D5.S3.Entropy.Submodularity.ConditionalMutualInformation
open D5.S3.Entropy.Submodularity.MarkovDataProcessing
  (conditional_mutual_information_eq_zero_iff_conditional_product)

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)]

/-- The exact repository Shannon entropy of the pushforward along a coordinate restriction. -/
noncomputable def finiteProfile (p : Ω → ℝ) (f : Ω → ∀ i, α i) : Profile ι :=
  fun S => shannonEntropy (pushforward (fun ω => S.restrict (f ω)) p)

private def blockReadout (f : Ω → ∀ i, α i) (X Y W : Finset ι) (ω : Ω) :
    ((i : W) → α i) × (((i : X) → α i) × ((i : Y) → α i)) :=
  (W.restrict (f ω), (X.restrict (f ω), Y.restrict (f ω)))

/-- The joint law of the three projected blocks, in D5's conditioning-first order. -/
private noncomputable def blockLaw (p : Ω → ℝ) (f : Ω → ∀ i, α i) (X Y W : Finset ι) :
    ((i : W) → α i) × (((i : X) → α i) × ((i : Y) → α i)) → ℝ :=
  pushforward (blockReadout f X Y W) p

private theorem blockLaw_is_law (p : Ω → ℝ) (f : Ω → ∀ i, α i)
    (hp : (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1) (X Y W : Finset ι) :
    (∀ z, 0 ≤ blockLaw p f X Y W z) ∧ ∑ z, blockLaw p f X Y W z = 1 :=
  pushforward_is_law p (blockReadout f X Y W) hp

/-- Compose deterministic pushforwards by summing over the intermediate fibers. -/
theorem pushforward_comp {X Y Z : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (f : X → Y) (g : Y → Z) :
    pushforward g (pushforward f p) = pushforward (g ∘ f) p := by
  classical
  funext target
  have h := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset X)
    (Finset.univ.filter (fun y => g y = target)) f p
  simpa [pushforward, Function.comp_apply, Finset.sum_filter, Finset.mem_filter] using h

private theorem pushforward_eq_extend {A B : Type*} [Fintype A]
    (g : A → B) (hg : Function.Injective g) (p : A → ℝ) :
    pushforward g p = Function.extend g p (fun _ => 0) := by
  classical
  funext b
  by_cases h : ∃ a, g a = b
  · obtain ⟨a, rfl⟩ := h
    rw [hg.extend_apply]
    simp [pushforward, hg.eq_iff]
  · rw [Function.extend_apply' _ _ _ h]
    exact Finset.sum_eq_zero (fun a _ => ite_eq_right (fun ha => h ⟨a, ha⟩))

private theorem entropy_of_injective_comp {A B : Type*} [Fintype A] [Fintype B]
    (p : Ω → ℝ) (f : Ω → A) (g : A → B) (hg : Function.Injective g) :
    shannonEntropy (pushforward (g ∘ f) p) = shannonEntropy (pushforward f p) := by
  rw [← pushforward_comp p f g, pushforward_eq_extend g hg]
  exact shannonEntropy_extend_injective hg _

private def split (X Y : Finset ι) (v : (i : (X ∪ Y : Finset ι)) → α i) :
    ((i : X) → α i) × ((i : Y) → α i) :=
  (Finset.restrict₂ Finset.subset_union_left v, Finset.restrict₂ Finset.subset_union_right v)

omit [∀ i, Fintype (α i)] in
private theorem split_injective (X Y : Finset ι) :
    Function.Injective (split (α := α) X Y) := by
  intro u v h
  funext i
  rcases Finset.mem_union.mp i.2 with hx | hy
  · exact congrFun (congrArg Prod.fst h) ⟨i.1, hx⟩
  · exact congrFun (congrArg Prod.snd h) ⟨i.1, hy⟩

private def splitTriple (X Y W : Finset ι) (v : (i : (X ∪ Y ∪ W : Finset ι)) → α i) :
    ((i : W) → α i) × (((i : X) → α i) × ((i : Y) → α i)) :=
  let vw := split (X ∪ Y) W v
  (vw.2, split X Y vw.1)

omit [∀ i, Fintype (α i)] in
private theorem splitTriple_injective (X Y W : Finset ι) :
    Function.Injective (splitTriple (α := α) X Y W) := by
  intro u v h
  apply split_injective (X ∪ Y) W
  exact Prod.ext (split_injective X Y (congrArg Prod.snd h)) (congrArg Prod.fst h)

private theorem xy_pushforward {A B C : Type*} [Fintype C]
    (p : Ω → ℝ) (f : Ω → A × (B × C)) :
    xyProjection (pushforward f p) =
      pushforward (fun ω => ((f ω).1, (f ω).2.1)) p := by
  classical
  funext ab
  simp only [xyProjection, pushforward, Prod.ext_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : (f ω).1 = ab.1 <;> by_cases hb : (f ω).2.1 = ab.2 <;> simp [ha, hb]

private theorem xz_pushforward {A B C : Type*} [Fintype B]
    (p : Ω → ℝ) (f : Ω → A × (B × C)) :
    xzProjection (pushforward f p) =
      pushforward (fun ω => ((f ω).1, (f ω).2.2)) p := by
  classical
  funext ac
  simp only [xzProjection, pushforward, Prod.ext_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : (f ω).1 = ac.1 <;> by_cases hc : (f ω).2.2 = ac.2 <;> simp [ha, hc]

set_option maxHeartbeats 800000 in
/-- Entropy-coordinate CMI agrees with D5 CMI for every three blocks of a finite law. -/
private theorem cmi_finiteProfile (p : Ω → ℝ) (f : Ω → ∀ i, α i)
    (hp : (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1) (X Y W : Finset ι) :
    cmi (finiteProfile p f) X Y W = conditionalMutualInformation (blockLaw p f X Y W) := by
  classical
  let r := blockLaw p f X Y W
  have hr : (∀ z, 0 ≤ r z) ∧ ∑ z, r z = 1 := blockLaw_is_law p f hp X Y W
  have hX : shannonEntropy (xyProjection r) = finiteProfile p f (X ∪ W) := by
    unfold r blockLaw
    rw [xy_pushforward]
    exact entropy_of_injective_comp p (fun ω => (X ∪ W).restrict (f ω))
      (Prod.swap ∘ split (α := α) X W)
      (Prod.swap_injective.comp (split_injective X W))
  have hY : shannonEntropy (xzProjection r) = finiteProfile p f (Y ∪ W) := by
    unfold r blockLaw
    rw [xz_pushforward]
    exact entropy_of_injective_comp p (fun ω => (Y ∪ W).restrict (f ω))
      (Prod.swap ∘ split (α := α) Y W)
      (Prod.swap_injective.comp (split_injective Y W))
  have hW : shannonEntropy (marginal r) = finiteProfile p f W := by
    unfold r blockLaw finiteProfile
    rw [marginal_eq_pushforward_fst, pushforward_comp]
    rfl
  have hXYW : shannonEntropy r = finiteProfile p f (X ∪ Y ∪ W) :=
    entropy_of_injective_comp p (fun ω => (X ∪ Y ∪ W).restrict (f ω))
      (splitTriple (α := α) X Y W) (splitTriple_injective X Y W)
  change cmi (finiteProfile p f) X Y W = conditionalMutualInformation r
  rw [conditional_mutual_information_eq_entropy_defect r hr.1, hX, hY, hW, hXYW]
  unfold cmi
  ring

/-- Empty conditioning is the constant readout, with zero Shannon entropy. -/
theorem finiteProfile_empty (p : Ω → ℝ) (f : Ω → ∀ i, α i)
    (hp : (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1) : finiteProfile p f ∅ = 0 := by
  let _ : Unique ((i : (∅ : Finset ι)) → α i) :=
    { default := fun i => False.elim (Finset.notMem_empty i.1 i.2)
      uniq := fun _ => funext fun i => False.elim (Finset.notMem_empty i.1 i.2) }
  have hmass := (pushforward_is_law p (fun ω => (∅ : Finset ι).restrict (f ω)) hp).2
  simp only [Fintype.sum_unique] at hmass
  simp [finiteProfile, shannonEntropy, hmass]

/-- The finite Shannon inequality supplies all CMI nonnegativity inputs to the profile proof. -/
theorem finiteProfile_shannon (p : Ω → ℝ) (f : Ω → ∀ i, α i)
    (hp : (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1) : Shannon (finiteProfile p f) := by
  intro X Y W
  rw [cmi_finiteProfile p f hp]
  exact conditional_mutual_information_nonneg _ (blockLaw_is_law p f hp X Y W)

/-- Exact interpretation of profile CMI zero on all active conditioning fibers. -/
private theorem cmi_finiteProfile_eq_zero_iff (p : Ω → ℝ) (f : Ω → ∀ i, α i)
    (hp : (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1) (X Y W : Finset ι) :
    let r := blockLaw p f X Y W
    cmi (finiteProfile p f) X Y W = 0 ↔
      ∀ w, marginal r w ≠ 0 →
        conditional r w = fun q =>
          marginal (conditional r w) q.1 *
            marginal (fun s => conditional r w (s.2, s.1)) q.2 := by
  dsimp only
  rw [cmi_finiteProfile p f hp]
  exact conditional_mutual_information_eq_zero_iff_conditional_product _ (blockLaw_is_law p f hp X Y W)

end D5.S3.Entropy.CsirmazIngleton

namespace D5.S3.Entropy.CsirmazIngleton

open D5.S3.Divergence.ChainRule (marginal conditional)
open D5.S3.Entropy.MaxEntropy (shannonEntropy)
open D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)
open D5.S3.Entropy.Forgetting.CompletionEntropyMinimality
  (pushforward_is_law marginal_eq_pushforward_fst)
open D5.S3.Entropy.Relabeling.InjectiveInvariance (shannonEntropy_extend_injective)

noncomputable section
open scoped Classical

variable {Ω M K V ι : Type*} [Fintype Ω] [Fintype M] [Fintype K] [DecidableEq K] [Fintype V]

private def eventMass (p : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ s, if P s then p s else 0

private theorem eventMass_congr (p : Ω → ℝ) {P Q : Ω → Prop} (h : ∀ s, P s ↔ Q s) :
    eventMass p P = eventMass p Q := by
  simp only [eventMass, funext fun s => propext (h s)]

def productLaw (m : M → ℝ) (q : M → K → V → ℝ) : M × (K → V) → ℝ :=
  fun s => m s.1 * ∏ t, q s.1 t (s.2 t)

private theorem eventMass_productLaw (m : M → ℝ) (q : M → K → V → ℝ)
    (P : M → Prop) (Q : M → K → V → Prop) :
    eventMass (productLaw m q) (fun s => P s.1 ∧ ∀ t, Q s.1 t (s.2 t)) =
      ∑ b, if P b then m b * ∏ t, eventMass (q b t) (Q b t) else 0 := by
  rw [eventMass, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : P b
  · simp only [hb, true_and, ite_true, productLaw, eventMass]
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : ∀ t, Q b t (z t)
    · simp [hz]
    · rw [ite_eq_right hz]
      rw [not_forall] at hz
      obtain ⟨t, ht⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht), mul_zero]
  · simp [hb]

theorem productLaw_is_law (m : M → ℝ) (q : M → K → V → ℝ)
    (hm : (∀ b, 0 ≤ m b) ∧ ∑ b, m b = 1)
    (hq : ∀ b t v, 0 ≤ q b t v)
    (ht : ∀ b, m b ≠ 0 → ∀ t, ∑ v, q b t v = 1) :
    (∀ s, 0 ≤ productLaw m q s) ∧ ∑ s, productLaw m q s = 1 := by
  refine ⟨fun s => mul_nonneg (hm.1 s.1) (Finset.prod_nonneg fun t _ => hq s.1 t _), ?_⟩
  rw [← hm.2]
  calc
    ∑ s, productLaw m q s = eventMass (productLaw m q) (fun s => True ∧ ∀ _ : K, True) := by
      simp [eventMass]
    _ = _ := by
      rw [eventMass_productLaw m q (fun _ => True) (fun _ _ _ => True)]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : m b = 0
      · simp [hb]
      · simp [eventMass, ht b hb]

private theorem eventMass_fixed_base (m : M → ℝ) (q : M → K → V → ℝ)
    (P : M → Prop) (Q : M → K → V → Prop) (b : M)
    (hb : ∀ a, P a ↔ a = b) :
    eventMass (productLaw m q) (fun s => P s.1 ∧ ∀ t, Q s.1 t (s.2 t)) =
      m b * ∏ t, eventMass (q b t) (Q b t) := by
  rw [eventMass_productLaw m q P Q]
  simp [hb]

theorem pushforward_productLaw_pair (m : M → ℝ) (q : M → K → V → ℝ)
    (ht : ∀ b, m b ≠ 0 → ∀ t, ∑ v, q b t v = 1) (t : K) (b : M) (v : V) :
    pushforward (fun s : M × (K → V) => (s.1, s.2 t)) (productLaw m q) (b, v) =
      m b * q b t v := by
  change eventMass (productLaw m q) (fun s => (s.1, s.2 t) = (b, v)) = _
  rw [eventMass_congr _ (Q := fun s => s.1 = b ∧ ∀ u, u = t → s.2 u = v)
    (fun s => by simp [Prod.ext_iff])]
  rw [eventMass_fixed_base m q (fun a => a = b) (fun _ u x => u = t → x = v) b (fun _ => Iff.rfl)]
  by_cases hb : m b = 0
  · simp [hb]
  · congr 1
    calc
      (∏ u : K, eventMass (q b u) (fun x => u = t → x = v)) =
          ∏ u : K, if u = t then q b u v else 1 := by
        apply Finset.prod_congr rfl
        intro u _
        by_cases h : u = t <;> simp [eventMass, h, ht b hb u]
      _ = q b t v := by simp

theorem pushforward_congr_of_preserving {T F : Type*} [Fintype T] (p : T → ℝ)
    (e : T ≃ T) (he : ∀ s, p (e s) = p s) (f : T → F) :
    pushforward (f ∘ e) p = pushforward f p := by
  funext v
  unfold pushforward
  calc
    (∑ s, if (f ∘ e) s = v then p s else 0) =
        ∑ s, if f (e s) = v then p (e s) else 0 := by simp only [Function.comp_apply, he]
    _ = _ := e.sum_comp (fun s => if f s = v then p s else 0)

theorem entropy_pushforward_injective {T A B : Type*} [Fintype T] [Fintype A] [Fintype B]
    (p : T → ℝ) (f : T → A) (g : A → B) (hg : Function.Injective g) :
    shannonEntropy (pushforward (g ∘ f) p) = shannonEntropy (pushforward f p) := by
  rw [← pushforward_comp]
  have extend_eq (r : A → ℝ) : pushforward g r = Function.extend g r (fun _ => 0) := by
    funext b
    by_cases h : ∃ a, g a = b
    · obtain ⟨a, rfl⟩ := h
      rw [hg.extend_apply]
      simp [pushforward, hg.eq_iff]
    · rw [Function.extend_apply' _ _ _ h]
      exact Finset.sum_eq_zero (fun a _ => ite_eq_right (fun ha => h ⟨a, ha⟩))
  rw [extend_eq, shannonEntropy_extend_injective hg]

end

end D5.S3.Entropy.CsirmazIngleton

namespace D5.S3.Entropy.CsirmazIngleton

open D5.S3.Divergence.ChainRule (marginal conditional)
open D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)

noncomputable section
open scoped Classical

theorem finiteProfile_image {Ω ι κ V : Type*} [Fintype Ω] [Fintype V]
    [DecidableEq ι] [DecidableEq κ]
    (p : Ω → ℝ) (f : Ω → κ → V) (g : ι → κ) (S : Finset ι) :
    finiteProfile p f (S.image g) = finiteProfile p (fun s i => f s (g i)) S := by
  let pull (v : ↥(S.image g) → V) (i : S) :=
    v ⟨g i, Finset.mem_image.mpr ⟨i, i.2, rfl⟩⟩
  have hinj : Function.Injective pull := by
    intro u v huv
    funext j
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp j.2
    have h := congrFun huv ⟨i, hi⟩
    change u ⟨g i, _⟩ = v ⟨g i, _⟩ at h
    rwa [show (⟨g i, _⟩ : ↥(S.image g)) = j from Subtype.ext hij] at h
  exact (entropy_pushforward_injective p (fun s => (S.image g).restrict (f s)) pull hinj).symm

variable {ι K V : Type*} [Fintype K] [DecidableEq K] [Fintype V]

/-- An observable reads one component of the base pair or of one factor pair. -/
def readPair (side : Bool) (v : V × V) : V := if side then v.2 else v.1

def productReadout (owner : ι → Option K) (side : ι → Bool)
    (s : (V × V) × (K → V × V)) (l : ι) : V :=
  readPair (side l) (match owner l with | none => s.1 | some t => s.2 t)

private def baseMatches (owner : ι → Option K) (side : ι → Bool)
    (S : Finset ι) (v : S → V) (b : V × V) : Prop :=
  ∀ l : S, owner l = none → readPair (side l) b = v l

private def factorMatches (owner : ι → Option K) (side : ι → Bool)
    (S : Finset ι) (v : S → V) (t : K) (z : V × V) : Prop :=
  ∀ l : S, owner l = some t → readPair (side l) z = v l

omit [Fintype K] [DecidableEq K] [Fintype V] in
private theorem restrict_eq_iff (owner : ι → Option K) (side : ι → Bool)
    (S : Finset ι) (v : S → V) (s : (V × V) × (K → V × V)) :
    S.restrict (productReadout owner side s) = v ↔
      baseMatches owner side S v s.1 ∧
      ∀ t, factorMatches owner side S v t (s.2 t) := by
  constructor
  · intro h
    refine ⟨fun l hl => ?_, fun t l hl => ?_⟩
    · simpa [Finset.restrict, productReadout, hl] using congrFun h l
    · simpa [Finset.restrict, productReadout, hl] using congrFun h l
  · rintro ⟨hbase, hfactor⟩
    funext l
    cases h : owner l with
    | none => simpa [Finset.restrict, productReadout, h] using hbase l h
    | some t => simpa [Finset.restrict, productReadout, h] using hfactor t l h

private theorem conditional_product_of_separable {M A B : Type*}
    [Fintype A] [Fintype B] (r : M × (A × B) → ℝ)
    (m : M → ℝ) (L : M → A → ℝ) (R : M → B → ℝ)
    (hr : ∀ w a b, r (w, (a, b)) = m w * (L w a * R w b)) :
    ∀ w, marginal r w ≠ 0 →
      conditional r w = fun q =>
        marginal (conditional r w) q.1 *
          marginal (fun s => conditional r w (s.2, s.1)) q.2 := by
  intro w hw
  have marginal_eq : marginal r w = m w * ((∑ a, L w a) * (∑ b, R w b)) := by
    simp only [marginal, Fintype.sum_prod_type, hr, ← Finset.mul_sum,
      ← Finset.sum_mul]
  funext q
  obtain ⟨a, b⟩ := q
  change r (w, (a, b)) / marginal r w =
    (∑ b', r (w, (a, b')) / marginal r w) *
    (∑ a', r (w, (a', b)) / marginal r w)
  simp only [hr, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp [hw]
  rw [marginal_eq]
  ring

variable [DecidableEq ι]

/-- Disjoint groups of factors are conditionally independent given the full base. -/
theorem cmi_productReadout_eq_zero
    (m : V × V → ℝ) (q : V × V → K → V × V → ℝ)
    (hp : (∀ s, 0 ≤ productLaw m q s) ∧ ∑ s, productLaw m q s = 1)
    (ht : ∀ b, m b ≠ 0 → ∀ t, ∑ z, q b t z = 1)
    (owner : ι → Option K) (side : ι → Bool) (X Y W : Finset ι)
    (hX : ∀ l ∈ X, owner l ≠ none) (hY : ∀ l ∈ Y, owner l ≠ none)
    (hW : ∀ l ∈ W, owner l = none) (decode : (W → V) → V × V)
    (hbase : ∀ w b, baseMatches owner side W w b ↔ b = decode w)
    (hdisj : ∀ a ∈ X, ∀ b ∈ Y, owner a ≠ owner b) :
    cmi (finiteProfile (productLaw m q) (productReadout owner side)) X Y W = 0 := by
  apply (cmi_finiteProfile_eq_zero_iff _ _ hp X Y W).2
  let L (w : W → V) (x : X → V) :=
    ∏ t, eventMass (q (decode w) t) (factorMatches owner side X x t)
  let R (w : W → V) (y : Y → V) :=
    ∏ t, eventMass (q (decode w) t) (factorMatches owner side Y y t)
  apply conditional_product_of_separable _ (m ∘ decode) L R
  intro w x y
  change eventMass (productLaw m q) (fun s =>
      (W.restrict (productReadout owner side s),
        (X.restrict (productReadout owner side s), Y.restrict (productReadout owner side s))) =
          (w, (x, y))) = _
  let Q (_ : V × V) (t : K) (z : V × V) :=
    factorMatches owner side X x t z ∧ factorMatches owner side Y y t z
  rw [eventMass_congr _ (Q := fun s => baseMatches owner side W w s.1 ∧
    ∀ t, Q s.1 t (s.2 t)) (fun s => ?_)]
  · rw [eventMass_fixed_base m q (baseMatches owner side W w) Q (decode w) (hbase w)]
    by_cases hm : m (decode w) = 0
    · simp [hm, Function.comp_apply]
    · change _ = m (decode w) * (L w x * R w y)
      congr 1
      unfold L R
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t _
      have noFactor (S : Finset ι) (v : S → V)
          (h : ∀ l ∈ S, owner l ≠ some t) :
          ∀ z, factorMatches owner side S v t z := fun _ l hl => (h l l.2 hl).elim
      by_cases h : ∃ l ∈ X, owner l = some t
      · obtain ⟨l, hl, hlt⟩ := h
        have hy := noFactor Y y fun u hu hut => hdisj l hl u hu (hlt.trans hut.symm)
        simp [Q, eventMass, hy, ht _ hm]
      · have hx := noFactor X x fun l hl hlt => h ⟨l, hl, hlt⟩
        simp [Q, eventMass, hx, ht _ hm]
  · simp only [Prod.ext_iff, restrict_eq_iff, Q]
    have hx : baseMatches owner side X x s.1 := fun l hl => (hX l l.2 hl).elim
    have hy : baseMatches owner side Y y s.1 := fun l hl => (hY l l.2 hl).elim
    have hw (t) : factorMatches owner side W w t (s.2 t) := by
      intro l hl
      rw [hW l l.2] at hl
      contradiction
    simp [hx, hy, hw, forall_and]

end

end D5.S3.Entropy.CsirmazIngleton
