/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The regular octagon norm, its facet functionals and the signed rotation frame. -/
import OmegaBuild.Commands
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

compile_only_with_mathlib

/-! # The regular octagon plane -/

namespace OctagonReconstruction

/-- The real coordinate plane equipped with the regular octagon norm. -/
def OctagonPlane := ℝ × ℝ

namespace OctagonPlane

instance : AddCommGroup OctagonPlane := inferInstanceAs (AddCommGroup (ℝ × ℝ))

instance : Module ℝ OctagonPlane := inferInstanceAs (Module ℝ (ℝ × ℝ))

def mk (x y : ℝ) : OctagonPlane := (x, y)
def x (v : OctagonPlane) : ℝ := (show ℝ × ℝ from v).1
def y (v : OctagonPlane) : ℝ := (show ℝ × ℝ from v).2

@[ext] theorem ext {u v : OctagonPlane} (hx : u.x = v.x) (hy : u.y = v.y) : u = v :=
  Prod.ext hx hy

@[simp] theorem x_mk (a b : ℝ) : (mk a b).x = a := rfl
@[simp] theorem y_mk (a b : ℝ) : (mk a b).y = b := rfl
@[simp] theorem x_zero : (0 : OctagonPlane).x = 0 := rfl
@[simp] theorem y_zero : (0 : OctagonPlane).y = 0 := rfl
@[simp] theorem x_add (u v : OctagonPlane) : (u + v).x = u.x + v.x := rfl
@[simp] theorem y_add (u v : OctagonPlane) : (u + v).y = u.y + v.y := rfl
@[simp] theorem x_sub (u v : OctagonPlane) : (u - v).x = u.x - v.x := rfl
@[simp] theorem y_sub (u v : OctagonPlane) : (u - v).y = u.y - v.y := rfl
@[simp] theorem x_neg (v : OctagonPlane) : (-v).x = -v.x := rfl
@[simp] theorem y_neg (v : OctagonPlane) : (-v).y = -v.y := rfl
@[simp] theorem x_smul (a : ℝ) (v : OctagonPlane) : (a • v).x = a * v.x := rfl
@[simp] theorem y_smul (a : ℝ) (v : OctagonPlane) : (a • v).y = a * v.y := rfl

end OctagonPlane

open OctagonPlane (mk)

noncomputable def q : ℝ := Real.sqrt 2 / 2
noncomputable def lambda : ℝ := (1 + Real.sqrt 2) / 2

theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem q_sq : q ^ 2 = 1 / 2 := by unfold q; nlinarith only [sqrt_two_sq]
theorem q_nonneg : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
theorem q_le_one : q ≤ 1 := by nlinarith only [q_nonneg, q_sq]
theorem lambda_pos : 0 < lambda := by unfold lambda; positivity

/-- Signed facet normals in counterclockwise order. -/
noncomputable def normal (j : Fin 8) : OctagonPlane :=
  ![mk 1 0, mk q q, mk 0 1, mk (-q) q, mk (-1) 0,
    mk (-q) (-q), mk 0 (-1), mk q (-q)] j

noncomputable def normal4 (j : Fin 4) : OctagonPlane := normal ⟨j, by omega⟩

def dot (u v : OctagonPlane) : ℝ := u.x * v.x + u.y * v.y

@[simp] theorem dot_zero (v : OctagonPlane) : dot v 0 = 0 := by simp [dot]
@[simp] theorem dot_add (u v w : OctagonPlane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, mul_add]; ring
@[simp] theorem dot_sub (u v w : OctagonPlane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, mul_sub]; ring
@[simp] theorem dot_neg (u v : OctagonPlane) : dot u (-v) = -dot u v := by simp [dot]; ring
@[simp] theorem dot_smul (a : ℝ) (u v : OctagonPlane) : dot u (a • v) = a * dot u v := by
  simp [dot]; ring
@[simp] theorem neg_dot (u v : OctagonPlane) : dot (-u) v = -dot u v := by simp [dot]; ring

private noncomputable def gauge (v : OctagonPlane) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 => |dot (normal4 j) v|)

private theorem gauge_le_iff {v : OctagonPlane} {r : ℝ} :
    gauge v ≤ r ↔ ∀ j : Fin 4, |dot (normal4 j) v| ≤ r := by
  simp [gauge, Finset.sup'_le_iff]

private theorem abs_dot_le_gauge (j : Fin 4) (v : OctagonPlane) :
    |dot (normal4 j) v| ≤ gauge v := (gauge_le_iff (v := v)).mp le_rfl j

private noncomputable def octagonNorm : AddGroupNorm OctagonPlane where
  toFun := gauge
  map_zero' := le_antisymm (gauge_le_iff.mpr (by simp)) (by
    simpa using abs_dot_le_gauge 0 0)
  add_le' u v := gauge_le_iff.mpr fun j => by
    rw [dot_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_dot_le_gauge j u) (abs_dot_le_gauge j v))
  neg' v := by simp [gauge]
  eq_zero_of_map_eq_zero' v hv := by
    apply OctagonPlane.ext
    · have h := abs_dot_le_gauge 0 v
      rw [hv] at h
      simpa [normal4, normal, dot, abs_nonpos_iff] using h
    · have h := abs_dot_le_gauge 2 v
      rw [hv] at h
      simpa [normal4, normal, dot, abs_nonpos_iff] using h

noncomputable instance : NormedAddCommGroup OctagonPlane := octagonNorm.toNormedAddCommGroup

/-- The octagon norm is the largest absolute value among the four unsigned facets. -/
theorem norm_le_iff {v : OctagonPlane} {r : ℝ} :
    ‖v‖ ≤ r ↔ ∀ j : Fin 4, |dot (normal4 j) v| ≤ r := gauge_le_iff

theorem abs_dot_le_norm (j : Fin 4) (v : OctagonPlane) :
    |dot (normal4 j) v| ≤ ‖v‖ := abs_dot_le_gauge j v

noncomputable instance : NormedSpace ℝ OctagonPlane where
  norm_smul_le a v := norm_le_iff.mpr fun j => by
    rw [dot_smul, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_dot_le_norm j v) (abs_nonneg _)

theorem normal_opposite (j : Fin 8) : normal (j + 4) = -normal j := by
  fin_cases j <;> apply OctagonPlane.ext <;>
    norm_num [normal, Fin.add_def]

theorem norm_le_iff_signed {v : OctagonPlane} {r : ℝ} :
    ‖v‖ ≤ r ↔ ∀ j : Fin 8, dot (normal j) v ≤ r := by
  rw [norm_le_iff]
  constructor
  · intro h j
    fin_cases j
    · exact (le_abs_self _).trans (h 0)
    · exact (le_abs_self _).trans (h 1)
    · exact (le_abs_self _).trans (h 2)
    · exact (le_abs_self _).trans (h 3)
    · change dot (normal ((0 : Fin 8) + 4)) v ≤ r
      rw [normal_opposite, neg_dot]
      exact (neg_le_abs _).trans (h 0)
    · change dot (normal ((1 : Fin 8) + 4)) v ≤ r
      rw [normal_opposite, neg_dot]
      exact (neg_le_abs _).trans (h 1)
    · change dot (normal ((2 : Fin 8) + 4)) v ≤ r
      rw [normal_opposite, neg_dot]
      exact (neg_le_abs _).trans (h 2)
    · change dot (normal ((3 : Fin 8) + 4)) v ≤ r
      rw [normal_opposite, neg_dot]
      exact (neg_le_abs _).trans (h 3)
  · intro h j
    let k : Fin 8 := ⟨j, by omega⟩
    change |dot (normal k) v| ≤ r
    apply abs_le.mpr
    have hop := h (k + 4)
    rw [normal_opposite, neg_dot] at hop
    exact ⟨neg_le.mp hop, h k⟩

theorem dot_normal_self (j : Fin 8) : dot (normal j) (normal j) = 1 := by
  fin_cases j <;> norm_num [normal, dot] <;> nlinarith only [q_sq]

/-- Rotation through a multiple of forty-five degrees. -/
noncomputable def rotate (j : Fin 8) (v : OctagonPlane) : OctagonPlane :=
  mk ((normal j).x * v.x - (normal j).y * v.y)
    ((normal j).y * v.x + (normal j).x * v.y)

theorem rotate_add (j : Fin 8) (u v : OctagonPlane) :
    rotate j (u + v) = rotate j u + rotate j v := by
  apply OctagonPlane.ext <;> simp [rotate] <;> ring

theorem rotate_sub (j : Fin 8) (u v : OctagonPlane) :
    rotate j (u - v) = rotate j u - rotate j v := by
  apply OctagonPlane.ext <;> simp [rotate] <;> ring

theorem rotate_smul (j : Fin 8) (c : ℝ) (v : OctagonPlane) :
    rotate j (c • v) = c • rotate j v := by
  apply OctagonPlane.ext <;> simp [rotate] <;> ring

theorem rotate_neg (j : Fin 8) (v : OctagonPlane) :
    rotate j (-v) = -rotate j v := by
  apply OctagonPlane.ext <;> simp [rotate] <;> ring

@[simp] theorem rotate_zero_angle (v : OctagonPlane) : rotate 0 v = v := by
  apply OctagonPlane.ext <;> norm_num [rotate, normal]

theorem rotate_normal (j k : Fin 8) : rotate j (normal k) = normal (j + k) := by
  fin_cases j <;> fin_cases k <;> apply OctagonPlane.ext <;>
    norm_num [rotate, normal, Fin.add_def] <;> nlinarith only [q_sq]

theorem rotate_rotate (j k : Fin 8) (v : OctagonPlane) :
    rotate j (rotate k v) = rotate (j + k) v := by
  have hx := congrArg OctagonPlane.x (rotate_normal j k)
  have hy := congrArg OctagonPlane.y (rotate_normal j k)
  simp only [rotate, OctagonPlane.x_mk, OctagonPlane.y_mk] at hx hy
  apply OctagonPlane.ext <;> simp only [rotate, OctagonPlane.x_mk, OctagonPlane.y_mk] <;>
    rw [← hx, ← hy] <;> ring

theorem dot_rotate (j : Fin 8) (u v : OctagonPlane) :
    dot (rotate j u) (rotate j v) = dot u v := by
  have h := dot_normal_self j
  unfold dot at h ⊢
  simp only [rotate, OctagonPlane.x_mk, OctagonPlane.y_mk]
  linear_combination (u.x * v.x + u.y * v.y) * h

theorem norm_rotate (j : Fin 8) (v : OctagonPlane) : ‖rotate j v‖ = ‖v‖ := by
  have h (k : Fin 8) : dot (normal k) (rotate j v) = dot (normal (k - j)) v := by
    have he := dot_rotate j (normal (k - j)) v
    rwa [rotate_normal, add_comm j _, sub_add_cancel] at he
  apply le_antisymm
  · exact norm_le_iff_signed.mpr fun k => h k ▸ norm_le_iff_signed.mp le_rfl (k - j)
  · apply norm_le_iff_signed.mpr
    intro k
    have hk := (norm_le_iff_signed (v := rotate j v)).mp le_rfl (k + j)
    rwa [h, add_sub_cancel_right] at hk

/-- Evaluation along a signed unit normal as a bounded linear functional. -/
noncomputable def signedFacet (j : Fin 8) : OctagonPlane →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := dot (normal j)
      map_add' := dot_add _
      map_smul' := fun a v => dot_smul a _ v }
    1
    (fun v => by
      change ‖dot (normal j) v‖ ≤ 1 * ‖v‖
      rw [one_mul, Real.norm_eq_abs, abs_le]
      have h := (norm_le_iff_signed (v := v)).mp le_rfl (j + 4)
      rw [normal_opposite, neg_dot] at h
      exact ⟨neg_le.mp h, norm_le_iff_signed.mp le_rfl j⟩)

noncomputable def facet (j : Fin 4) : OctagonPlane →L[ℝ] ℝ := signedFacet ⟨j, by omega⟩

@[simp] theorem signedFacet_apply (j : Fin 8) (v : OctagonPlane) :
    signedFacet j v = dot (normal j) v := rfl

@[simp] theorem facet_apply (j : Fin 4) (v : OctagonPlane) :
    facet j v = dot (normal4 j) v := rfl

theorem norm_normal (j : Fin 8) : ‖normal j‖ = 1 := by
  have h := norm_rotate j (normal 0)
  rw [rotate_normal, add_zero] at h
  rw [h]
  apply le_antisymm
  · apply norm_le_iff.mpr
    intro k
    fin_cases k <;> norm_num [normal4, normal, dot, abs_of_nonneg q_nonneg,
      abs_of_nonpos (neg_nonpos.mpr q_nonneg), q_le_one]
  · have h₀ := (norm_le_iff_signed (v := normal 0)).mp le_rfl 0
    rwa [dot_normal_self] at h₀

theorem norm_signedFacet (j : Fin 8) : ‖signedFacet j‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [signedFacet_apply, Real.norm_eq_abs, one_mul, abs_le]
    have h := (norm_le_iff_signed (v := v)).mp le_rfl (j + 4)
    rw [normal_opposite, neg_dot] at h
    exact ⟨neg_le.mp h, norm_le_iff_signed.mp le_rfl j⟩
  · have h := (signedFacet j).le_opNorm (normal j)
    simpa [norm_normal, dot_normal_self] using h

theorem signedFacet_split (k : Fin 8) :
    signedFacet k = signedFacet (k + 2) + Real.sqrt 2 • signedFacet (k - 1) := by
  ext v
  fin_cases k <;> simp only [signedFacet_apply, add_apply,
    smul_apply, smul_eq_mul, Fin.add_def, Fin.sub_def] <;>
    norm_num [normal, dot, q] <;> ring_nf <;> norm_num [sqrt_two_sq] <;> ring

/-- Synthesis by the four unsigned normals, with the reciprocal frame bound. -/
noncomputable def synthesize (r : Fin 4 → ℝ) : OctagonPlane :=
  (1 / 2 : ℝ) • ∑ j, r j • normal4 j

theorem synthesize_facets (v : OctagonPlane) : synthesize (fun j => facet j v) = v := by
  apply OctagonPlane.ext <;>
    simp only [synthesize, Fin.sum_univ_four, facet_apply, dot, normal4, normal,
      OctagonPlane.x_add, OctagonPlane.y_add, OctagonPlane.x_smul, OctagonPlane.y_smul]
  all_goals
    norm_num
    first
    | linear_combination v.x * q_sq
    | linear_combination v.y * q_sq

theorem norm_synthesize_le {r : Fin 4 → ℝ} (hr : ∀ j, |r j| ≤ 1) :
    ‖synthesize r‖ ≤ lambda := by
  have hb (j : Fin 4) : -1 ≤ r j ∧ r j ≤ 1 := abs_le.mp (hr j)
  apply norm_le_iff.mpr
  intro k
  apply abs_le.mpr
  have hm (j : Fin 4) : -q ≤ q * r j ∧ q * r j ≤ q := by
    constructor
    · have h := mul_le_mul_of_nonneg_left (hb j).1 q_nonneg
      linarith
    · have h := mul_le_mul_of_nonneg_left (hb j).2 q_nonneg
      linarith
  have hl : lambda = 1 / 2 + q := by unfold lambda q; ring
  rw [hl]
  fin_cases k <;>
    simp [synthesize, Fin.sum_univ_four, dot, normal4, normal] <;>
    constructor <;> nlinarith only [q_sq, (hm 0).1, (hm 0).2, (hm 1).1, (hm 1).2,
      (hm 2).1, (hm 2).2, (hm 3).1, (hm 3).2, (hb 0).1, (hb 0).2,
      (hb 1).1, (hb 1).2, (hb 2).1, (hb 2).2, (hb 3).1, (hb 3).2]

end OctagonReconstruction
