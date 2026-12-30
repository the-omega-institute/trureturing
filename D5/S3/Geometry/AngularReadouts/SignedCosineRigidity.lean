/- GID: D5/S3/Geometry/AngularReadouts/SignedCosineRigidity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedCosineRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic tests and dependent rigidity for a common squared cosine on signed sums. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.AngularReadouts.SignedCosineRigidity

set_option autoImplicit false
open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Squared cosine, interpreted at nonzero arguments in the signed-sum statement. -/
noncomputable def squaredCosine (q y : E) : ℝ :=
  ⟪q, y⟫ ^ 2 / (‖q‖ ^ 2 * ‖y‖ ^ 2)

/-- The signed sum with precisely the chosen indices negated. -/
def signedSum (x : I → E) (s : Finset I) : E :=
  ∑ i, (if i ∈ s then (-1 : ℝ) else 1) • x i

/-- The bilinear deviation from a prescribed squared cosine. -/
noncomputable def deviation (q : E) (c : ℝ) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y => ⟪q, x⟫ * ⟪q, y⟫ - c * ‖q‖ ^ 2 * ⟪x, y⟫)
    (by intros; simp only [inner_add_right, inner_add_left]; ring)
    (by intros; simp only [real_inner_smul_right, real_inner_smul_left, smul_eq_mul]; ring)
    (by intros; simp only [inner_add_right]; ring)
    (by intros; simp only [real_inner_smul_right, smul_eq_mul]; ring)

private theorem deviation_apply (q : E) (c : ℝ) (y z : E) :
    deviation q c y z = ⟪q, y⟫ * ⟪q, z⟫ - c * ‖q‖ ^ 2 * ⟪y, z⟫ := rfl

private theorem deviation_symm (q : E) (c : ℝ) (y z : E) :
    deviation q c y z = deviation q c z y := by
  simp only [deviation_apply]
  rw [real_inner_comm y z]
  ring

private theorem angle_iff (q y : E) (hq : q ≠ 0) (hy : y ≠ 0) (c : ℝ) :
    squaredCosine q y = c ↔ deviation q c y y = 0 := by
  have h : ‖q‖ ^ 2 * ‖y‖ ^ 2 ≠ 0 := by positivity
  rw [squaredCosine, div_eq_iff h, deviation_apply, real_inner_self_eq_norm_sq, sub_eq_zero]
  ring_nf

private theorem angle_zero_extended (q : E) (hq : q ≠ 0) (c : ℝ) (y : E)
    (h : y ≠ 0 → squaredCosine q y = c) : deviation q c y y = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  · exact (angle_iff q y hq hy c).mp (h hy)

private theorem sign_empty (x : I → E) : signedSum x ∅ = ∑ i, x i := by
  simp [signedSum]

private theorem sign_one (x : I → E) (i : I) :
    signedSum x {i} = (∑ t, x t) - (2 : ℝ) • x i := by
  have hs (t : I) : (if t ∈ ({i} : Finset I) then (-1 : ℝ) else 1) • x t =
      x t - if t = i then (2 : ℝ) • x t else 0 := by
    by_cases h : t = i
    · simp only [h, Finset.mem_singleton_self, ite_true, neg_one_smul]
      module
    · simp [h]
  unfold signedSum
  simp_rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sign_two (x : I → E) (i j : I) (hij : i ≠ j) :
    signedSum x {i, j} = (∑ t, x t) - (2 : ℝ) • x i - (2 : ℝ) • x j := by
  have hs (t : I) : (if t ∈ ({i, j} : Finset I) then (-1 : ℝ) else 1) • x t =
      x t - (if t = i then (2 : ℝ) • x t else 0) - (if t = j then (2 : ℝ) • x t else 0) := by
    rcases eq_or_ne t i with rfl | hi
    · simp only [Finset.mem_insert_self, ite_true, neg_one_smul, hij, ite_false, sub_zero]
      module
    · rcases eq_or_ne t j with rfl | hj
      · simp only [Finset.mem_insert, hi, Finset.mem_singleton_self, false_or, ite_true,
          neg_one_smul, ite_false, sub_zero]
        module
      · simp [hi, hj]
  unfold signedSum
  simp_rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem mixed_difference (B : LinearMap.BilinForm ℝ E) (hs : ∀ y z, B y z = B z y)
    (v a b : E) :
    B (v-a-b) (v-a-b) - B (v-a) (v-a) - B (v-b) (v-b) + B v v = 2 * B a b := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [hs b a]
  ring

private theorem signed_diagonal (B : LinearMap.BilinForm ℝ E) (x : I → E)
    (off : ∀ i j, i ≠ j → B (x i) (x j) = 0) (s : Finset I) :
    B (signedSum x s) (signedSum x s) = ∑ i, B (x i) (x i) := by
  unfold signedSum
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · split <;> ring
  · intro j _ hj
    rw [off j i hj, mul_zero, mul_zero]
  · simp

private theorem all_of_diagonal (x : I → E) (q : E) (hq : q ≠ 0) (c : ℝ)
    (h : (∀ i j, i ≠ j → deviation q c (x i) (x j) = 0) ∧ ∑ i, deviation q c (x i) (x i) = 0) :
    ∀ s : Finset I, signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c := by
  intro s hs
  apply (angle_iff q _ hq hs c).mpr
  rw [signed_diagonal _ x h.1, h.2]

private theorem diagonal_of_short (x : I → E) (q : E) (hq : q ≠ 0) (c : ℝ)
    (h : ∀ s : Finset I, s.card ≤ 2 → signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c) :
    (∀ i j, i ≠ j → deviation q c (x i) (x j) = 0) ∧ ∑ i, deviation q c (x i) (x i) = 0 := by
  let v := ∑ i, x i
  let B := deviation q c
  have hz (s : Finset I) (hs : s.card ≤ 2) : B (signedSum x s) (signedSum x s) = 0 :=
    angle_zero_extended q hq c _ (h s hs)
  have base : B v v = 0 := by simpa only [sign_empty] using hz ∅ (by simp)
  have one (i : I) : B (v - (2 : ℝ) • x i) (v - (2 : ℝ) • x i) = 0 := by
    simpa only [sign_one] using hz {i} (by simp)
  have off : ∀ i j, i ≠ j → B (x i) (x j) = 0 := by
    intro i j hn
    have two := hz {i, j} ((Finset.card_pair hn).le)
    rw [sign_two x i j hn] at two
    have hdiff := mixed_difference B (deviation_symm q c) v ((2 : ℝ) • x i) ((2 : ℝ) • x j)
    rw [two, one i, one j, base] at hdiff
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] at hdiff
    linarith
  exact ⟨off, (signed_diagonal B x off ∅).symm.trans (hz ∅ (by simp))⟩

/-- The full common-angle test, the test on sets of at most two negations, and the
bilinear conditions are equivalent, even if some signed sums vanish. -/
theorem signed_cosine_iff (x : I → E) (q : E) (hq : q ≠ 0) (c : ℝ) :
    ((∀ s : Finset I, signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c) ↔
      ∀ s : Finset I, s.card ≤ 2 → signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c) ∧
    ((∀ s : Finset I, signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c) ↔
      (∀ i j, i ≠ j → deviation q c (x i) (x j) = 0) ∧ ∑ i, deviation q c (x i) (x i) = 0) :=
  ⟨⟨fun h s _ => h s, fun h => all_of_diagonal x q hq c (diagonal_of_short x q hq c h)⟩,
    ⟨fun h => diagonal_of_short x q hq c (fun s _ => h s), all_of_diagonal x q hq c⟩⟩


/-- All nonzero signed sums have one and the same squared cosine with the reference. -/
def CommonAngle (x : I → E) (q : E) : Prop :=
  ∃ c, ∀ s : Finset I, signedSum x s ≠ 0 → squaredCosine q (signedSum x s) = c

/-- Every vector of the family is a multiple of one nonzero vector. -/
def OnOneLine (x : I → E) : Prop :=
  ∃ u : E, u ≠ 0 ∧ ∀ i, ∃ a : ℝ, x i = a • u

omit [DecidableEq I] in
private theorem diagonal_null_of_dependence (B : LinearMap.BilinForm ℝ E) (x : I → E)
    (off : ∀ i j, i ≠ j → B (x i) (x j) = 0) (dep : ¬ LinearIndependent ℝ x) :
    ∃ i, B (x i) (x i) = 0 := by
  obtain ⟨a, equality, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have h := congrArg (B (x i)) equality
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
  rw [Finset.sum_eq_single i] at h
  · exact ⟨i, (mul_eq_zero.mp h).resolve_left hi⟩
  · intro j _ hj
    rw [off _ _ (Ne.symm hj), mul_zero]
  · simp

omit [DecidableEq I] in
private theorem orthogonal_of_zero (x : I → E) (q : E)
    (h : ∑ i, deviation q 0 (x i) (x i) = 0) : ∀ i, ⟪q, x i⟫ = 0 := by
  simp only [deviation_apply, zero_mul, zero_mul, sub_zero] at h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun i => ⟪q, x i⟫ * ⟪q, x i⟫)
    (fun i _ => mul_self_nonneg _)).mp h
  intro i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ _))

omit [DecidableEq I] in
private theorem along_null_line (x : I → E) (q : E) (hq : q ≠ 0) (c : ℝ) (hc : c ≠ 0)
    (i : I) (hi : x i ≠ 0) (null : deviation q c (x i) (x i) = 0)
    (cross : ∀ j, deviation q c (x i) (x j) = 0)
    (diag : ∑ j, deviation q c (x j) (x j) = 0) : OnOneLine x := by
  let u := x i
  let B := deviation q c
  have uNull : B u u = 0 := null
  have qpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have upos : 0 < ‖u‖ := norm_pos_iff.mpr hi
  have square : ⟪q, u⟫ ^ 2 = c * ‖q‖ ^ 2 * ‖u‖ ^ 2 := by
    unfold B at uNull
    rw [deviation_apply, real_inner_self_eq_norm_sq, sub_eq_zero] at uNull
    rw [pow_two ⟪q, u⟫, uNull]
  have den : 0 < ‖q‖ ^ 2 * ‖u‖ ^ 2 := by positivity
  have cnonneg : 0 ≤ c := by
    have eq : ⟪q, u⟫ ^ 2 = c * (‖q‖ ^ 2 * ‖u‖ ^ 2) := by rw [square, mul_assoc]
    exact nonneg_of_mul_nonneg_left (eq ▸ sq_nonneg _) den
  have cpos : 0 < c := lt_of_le_of_ne cnonneg (Ne.symm hc)
  have lam : 0 < c * ‖q‖ ^ 2 := by positivity
  have ell : ⟪q, u⟫ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at square
    have pos : 0 < c * ‖q‖ ^ 2 * ‖u‖ ^ 2 := by positivity
    exact pos.ne' square.symm
  let scale (j : I) := ⟪q, x j⟫ / ⟪q, u⟫
  let orth (j : I) := x j - scale j • u
  have shifted (j : I) : B (x j) (x j) = -(c * ‖q‖ ^ 2 * ‖orth j‖ ^ 2) := by
    have same : B (orth j) (orth j) = B (x j) (x j) := by
      have h₁ : B u (x j) = 0 := cross j
      have h₂ : B (x j) u = 0 := (deviation_symm q c _ _).trans h₁
      simp only [orth, map_sub, LinearMap.sub_apply, LinearMap.map_smul, LinearMap.smul_apply,
        h₁, h₂, uNull, smul_zero, sub_zero]
    have out : ⟪q, orth j⟫ = 0 := by
      simp only [orth, inner_sub_right, real_inner_smul_right, scale, div_mul_cancel₀ _ ell,
        sub_self]
    rw [← same]
    dsimp only [B]
    rw [deviation_apply, out, real_inner_self_eq_norm_sq, zero_mul, zero_sub]
  have allzero : ∀ j ∈ Finset.univ, B (x j) (x j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos
      (fun j _ => by rw [shifted]; exact neg_nonpos.mpr (by positivity))).mp diag
  refine ⟨u, hi, fun j => ⟨scale j, ?_⟩⟩
  have hs := allzero j (Finset.mem_univ _)
  rw [shifted, neg_eq_zero] at hs
  have h := (mul_eq_zero.mp hs).resolve_left lam.ne'
  have hz : orth j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  exact sub_eq_zero.mp hz

private theorem line_common (x : I → E) (q : E) (hq : q ≠ 0) (h : OnOneLine x) :
    CommonAngle x q := by
  obtain ⟨u, hu, coeff⟩ := h
  let c := squaredCosine q u
  have hu' := (angle_iff q u hq hu c).mp rfl
  have off (i j : I) : deviation q c (x i) (x j) = 0 := by
    obtain ⟨a, ha⟩ := coeff i
    obtain ⟨b, hb⟩ := coeff j
    rw [ha, hb]
    simp only [LinearMap.map_smul, LinearMap.smul_apply, hu', smul_zero]
  refine ⟨c, all_of_diagonal x q hq c ⟨fun i j _ => off i j, ?_⟩⟩
  exact Finset.sum_eq_zero (fun i _ => off i i)

private theorem orthogonal_common (x : I → E) (q : E) (hq : q ≠ 0)
    (h : ∀ i, ⟪q, x i⟫ = 0) : CommonAngle x q := by
  have hB (i j : I) : deviation q 0 (x i) (x j) = 0 := by
    simp [deviation_apply, h i]
  exact ⟨0, all_of_diagonal x q hq 0 ⟨fun i j _ => hB i j,
    Finset.sum_eq_zero (fun i _ => hB i i)⟩⟩

/-- A dependent family of nonzero vectors has a common signed-sum squared cosine
precisely in the collinear or entirely orthogonal cases. -/
theorem dependent_common_iff (x : I → E) (hx : ∀ i, x i ≠ 0) (q : E) (hq : q ≠ 0)
    (dep : ¬ LinearIndependent ℝ x) :
    CommonAngle x q ↔ OnOneLine x ∨ ∀ i, ⟪q, x i⟫ = 0 := by
  constructor
  · rintro ⟨c, same⟩
    obtain ⟨off, diag⟩ := (signed_cosine_iff x q hq c).2.mp same
    by_cases hc : c = 0
    · subst c
      exact Or.inr (orthogonal_of_zero x q diag)
    · obtain ⟨i, hi⟩ := diagonal_null_of_dependence _ x off dep
      have cross (j : I) : deviation q c (x i) (x j) = 0 := by
        rcases eq_or_ne i j with rfl | h
        · exact hi
        · exact off _ _ h
      exact Or.inl (along_null_line x q hq c hc i (hx i) hi cross diag)
  · rintro (line | orth)
    · exact line_common x q hq line
    · exact orthogonal_common x q hq orth

end D5.S3.Geometry.AngularReadouts.SignedCosineRigidity
