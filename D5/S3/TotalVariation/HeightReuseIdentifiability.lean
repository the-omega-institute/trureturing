/- GID: D5/S3/TotalVariation/HeightReuseIdentifiability
   generality: G
   mirror-B: D5/B/S3/TotalVariation/HeightReuseIdentifiability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite latent-state mask experiment identifies all mask weights exactly when every subset has nonzero averaged product of reuse-minus-refresh contrasts. -/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

noncomputable section
open Finset
namespace D5.S3.TotalVariation.HeightReuseIdentifiability
variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]

/-- Conditional agreement moments, with refresh response x and reuse response y. -/
def momentMatrix (w : Z → ℝ) (x y : I → Z → ℝ) :
    Matrix (Finset I) (Finset I) ℝ := fun S M =>
  ∑ z, w z * ∏ i ∈ S, if i ∈ M then y i z else x i z

private def coefficient (w : Z → ℝ) (x y : I → Z → ℝ) :
    Matrix (Finset I) (Finset I) ℝ := fun S T =>
  if T ⊆ S then ∑ z, w z * ((∏ i ∈ T, (y i z - x i z)) * ∏ i ∈ S \ T, x i z) else 0

private def inclusion : Matrix (Finset I) (Finset I) ℝ := fun T M => if T ⊆ M then 1 else 0

omit [Fintype I] in
private theorem conditional_expansion (S M : Finset I) (x y : I → ℝ) :
    (∏ i ∈ S, if i∈M then y i else x i) =
      ∑ T ∈ S.powerset, if T ⊆ M then
        (∏ i ∈ T, (y i-x i)) * ∏ i ∈ S \ T, x i else 0 := by
  classical
  have entry (i : I) : (if i∈M then y i else x i) = (if i∈M then y i-x i else 0)+x i := by
    by_cases h : i∈M <;> simp [h]
  simp_rw [entry]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro T _
  rw [Finset.prod_ite_zero]
  change (if T ⊆ M then _ else _) * _ = _
  split_ifs <;> simp_all

private theorem decomposition (w : Z → ℝ) (x y : I → Z → ℝ) :
    momentMatrix w x y = coefficient w x y * inclusion := by
  classical
  ext S M
  simp only [momentMatrix, Matrix.mul_apply, coefficient, inclusion, mul_ite, mul_one, mul_zero]
  simp_rw [conditional_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ T ∈ S.powerset, _) = _
  have powers : S.powerset = Finset.univ.filter (fun T => T ⊆ S) := by ext T; simp
  rw [powers, Finset.sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases h : T ⊆ S <;> by_cases k : T ⊆ M <;> simp [h,k]

private theorem det_subset (A : Matrix (Finset I) (Finset I) ℝ)
    (support : ∀ S T, ¬ T ⊆ S → A S T = 0) :
    A.det = ∏ S, A S S := by
  classical
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have moved : ∃ T, ¬ T ⊆ σ T := by
      by_contra! all
      apply hσ
      apply Equiv.ext
      intro T
      have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun T _ => Finset.card_le_card (all T))).mp (σ.bijective.sum_comp Finset.card).symm T (Finset.mem_univ T)
      exact (Finset.eq_of_subset_of_card_le (all T) eq.ge).symm
    obtain ⟨T,hT⟩ := moved
    rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ T) (support _ _ hT), mul_zero]
  · simp

/-- Determinant of the conditional-mask Walsh matrix in common subset coordinates. -/
theorem mask_moment_determinant (w : Z → ℝ) (x y : I → Z → ℝ) :
    (momentMatrix w x y).det = ∏ S : Finset I, ∑ z, w z * ∏ i ∈ S, (y i z - x i z) := by
  classical
  rw [decomposition, Matrix.det_mul]
  have hc := det_subset (coefficient w x y) (fun _ _ h => by simp [coefficient,h])
  have hz := det_subset (inclusion (I := I)).transpose (fun _ _ h => by simp [inclusion,h])
  rw [Matrix.det_transpose] at hz
  simp [hc,hz,coefficient,inclusion]

private theorem signed_identifiability (w : Z → ℝ) (x y : I → Z → ℝ) :
    Function.Injective (momentMatrix w x y).mulVec ↔
      ∀ S : Finset I, (∑ z, w z * ∏ i ∈ S, (y i z - x i z)) ≠ 0 := by
  classical
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    mask_moment_determinant, Finset.prod_ne_zero_iff]
  simp

private theorem simplex_separates {J : Type*} [Fintype J] [Nonempty J] (A : Matrix J J ℝ)
    (r : J) (mass : ∀ j, A r j = 1) :
    Set.InjOn A.mulVec ({f : J → ℝ | (∀ j, 0 ≤ f j) ∧ ∑ j, f j = 1}) ↔ Function.Injective A.mulVec := by
  classical
  refine ⟨?_, fun hi => hi.injOn⟩
  intro h p q hpq
  have totals : (∑ i, p i) = ∑ i, q i := by
    simpa [Matrix.mulVec, dotProduct, mass] using congrFun hpq r
  let offset (i : J) := 1 + |p i| + |q i|
  have ppos (i : J) : 0 < p i + offset i := by
    dsimp [offset]
    linarith [neg_abs_le (p i), abs_nonneg (q i)]
  have qpos (i : J) : 0 < q i + offset i := by
    dsimp [offset]
    linarith [neg_abs_le (q i), abs_nonneg (p i)]
  let t := ∑ i, (p i + offset i)
  have tpos : 0 < t := Finset.sum_pos (fun i _ => ppos i) Finset.univ_nonempty
  have qt : (∑ i, (q i + offset i)) = t := by simp [t, Finset.sum_add_distrib, totals]
  have normalize (v : J → ℝ) (hv : ∀ i, 0 < v i + offset i)
      (vt : (∑ i, (v i + offset i)) = t) : t⁻¹ • (v+offset) ∈ {f : J → ℝ | (∀ j, 0 ≤ f j) ∧ ∑ j, f j = 1} := by
    constructor
    · intro i
      change 0 ≤ t⁻¹ * (v i + offset i)
      exact mul_nonneg (inv_pos.mpr tpos).le (hv i).le
    · change (∑ i, t⁻¹ * (v i + offset i)) = 1
      rw [← Finset.mul_sum,vt,inv_mul_cancel₀ tpos.ne']
  have he := h (normalize p ppos rfl) (normalize q qpos qt) (by
    simp only [Matrix.mulVec_smul,Matrix.mulVec_add,hpq])
  funext i
  have eq := congrFun he i
  change t⁻¹ * (p i+offset i) = t⁻¹ * (q i+offset i) at eq
  exact add_right_cancel (mul_left_cancel₀ (inv_ne_zero tpos.ne') eq)

/-- For weights of total mass one, every mask probability law is uniquely determined by its
observed moments exactly when every subset contrast survives latent-state averaging. -/
theorem mask_moment_identifiability (w : Z → ℝ) (x y : I → Z → ℝ) (hw : ∑ z, w z = 1) :
    Set.InjOn (momentMatrix w x y).mulVec ({p : Finset I → ℝ | (∀ T, 0 ≤ p T) ∧ ∑ T, p T = 1}) ↔
      ∀ S : Finset I, (∑ z, w z * ∏ i ∈ S, (y i z - x i z)) ≠ 0 := by
  rw [simplex_separates _ ∅ (fun T => by simp [momentMatrix,hw])]
  exact signed_identifiability w x y
end D5.S3.TotalVariation.HeightReuseIdentifiability
