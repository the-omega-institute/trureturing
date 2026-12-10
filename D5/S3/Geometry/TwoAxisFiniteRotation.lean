/- GID: D5/S3/Geometry/TwoAxisFiniteRotation
   generality: G
   mirror-B: D5/B/S3/Geometry/TwoAxisFiniteRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional, mathlib/module/Mathlib.Analysis.Normed.Module.Connected]
   utility: none
   digest: Exact finite words in two axis circles and transport along moving axes. -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact algebraic generation of rotations and fixed-output moving-axis transport. -/

noncomputable section

open Set Metric Module InnerProductGeometry
open scoped InnerProductSpace

namespace D5.S3.Geometry.TwoAxisFiniteRotation

/-- The original three dimensional Euclidean vector carrier. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Actual orthogonal linear maps, with composition as multiplication. -/
abbrev Orthogonal := Space ≃ₗᵢ[ℝ] Space

/-- Orientation is measured on the original real linear map. -/
def determinant (R : Orthogonal) : ℝ := LinearMap.det R.toLinearMap

private theorem determinant_one : determinant (1 : Orthogonal) = 1 := by
  change LinearMap.det (1 : Space →ₗ[ℝ] Space) = 1
  simp

private theorem determinant_mul (R S : Orthogonal) :
    determinant (R * S) = determinant R * determinant S := by
  change LinearMap.det (R.toLinearMap * S.toLinearMap) = _
  exact map_mul _ _ _

private theorem determinant_inv_one {R : Orthogonal} (h : determinant R = 1) :
    determinant R⁻¹ = 1 := by
  have hm := determinant_mul R R⁻¹
  simpa only [mul_inv_cancel, determinant_one, h, one_mul] using hm.symm

/-- The full circle about an axis: every determinant-one isometry fixing that vector.
No particular angle, dense subset, or closure of angles is selected. -/
def axisCircle (a : Space) : Subgroup Orthogonal where
  carrier := {R | determinant R = 1 ∧ R a = a}
  one_mem' := ⟨determinant_one, rfl⟩
  mul_mem' := by
    rintro R S ⟨hR, hRa⟩ ⟨hS, hSa⟩
    exact ⟨by rw [determinant_mul, hR, hS]; norm_num, by simp [hRa, hSa]⟩
  inv_mem' := by
    rintro R ⟨hR, hRa⟩
    refine ⟨determinant_inv_one hR, ?_⟩
    apply R.injective
    simpa using hRa.symm

/-- An explicit finite word, with a letter in either of the two full axis circles. -/
def IsAxisWord (a b : Space) (l : List Orthogonal) : Prop :=
  ∀ R ∈ l, R ∈ axisCircle a ∨ R ∈ axisCircle b

/-- Algebraic finite-word membership. This definition uses no topological closure. -/
def wordGroup (a b : Space) : Subgroup Orthogonal where
  carrier := {R | ∃ l : List Orthogonal, IsAxisWord a b l ∧ l.prod = R}
  one_mem' := ⟨[], by simp [IsAxisWord], rfl⟩
  mul_mem' := by
    rintro R S ⟨l, hl, rfl⟩ ⟨k, hk, rfl⟩
    refine ⟨l ++ k, ?_, List.prod_append⟩
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact hl T hT
    · exact hk T hT
  inv_mem' := by
    rintro R ⟨l, hl, rfl⟩
    refine ⟨(l.map (fun T => T⁻¹)).reverse, ?_, (List.prod_inv_reverse l).symm⟩
    intro T hT
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hT)
    exact (hl S hS).elim (fun h => Or.inl ((axisCircle a).inv_mem h))
      (fun h => Or.inr ((axisCircle b).inv_mem h))

private theorem circle_le_word_left (a b : Space) : axisCircle a ≤ wordGroup a b := by
  intro R hR
  refine ⟨[R], ?_, by simp⟩
  intro S hS
  have hSR : S = R := List.mem_singleton.mp hS
  subst S
  exact Or.inl hR

private theorem circle_le_word_right (a b : Space) : axisCircle b ≤ wordGroup a b := by
  intro R hR
  refine ⟨[R], ?_, by simp⟩
  intro S hS
  have hSR : S = R := List.mem_singleton.mp hS
  subst S
  exact Or.inr hR

private theorem word_determinant {a b : Space} {l : List Orthogonal}
    (hl : IsAxisWord a b l) : determinant l.prod = 1 := by
  revert hl
  induction l with
  | nil => intro hl; exact determinant_one
  | cons R l ih =>
    intro hl
    have hR : determinant R = 1 :=
      (hl R (by simp)).elim (fun h => h.1) (fun h => h.1)
    have hl' : IsAxisWord a b l := fun S hS => hl S (by simp [hS])
    rw [List.prod_cons, determinant_mul, hR, ih hl', one_mul]

private theorem determinant_plane_reflection {n : Space} (hn : n ≠ 0) :
    determinant (ℝ ∙ n)ᗮ.reflection = -1 := by
  rw [determinant, Submodule.det_reflection, (ℝ ∙ n).orthogonal_orthogonal,
    finrank_span_singleton hn]
  norm_num

theorem unit_perpendicular_pair (a b : Space) :
    ∃ n : Space, ‖n‖ = 1 ∧ ⟪a, n⟫_ℝ = 0 ∧ ⟪b, n⟫_ℝ = 0 := by
  classical
  let P : Submodule ℝ Space := Submodule.span ℝ (↑({a, b} : Finset Space) : Set Space)
  have hdim : finrank ℝ P ≤ 2 := by
    exact
      (finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset Space)).trans
        Finset.card_le_two
  have hne : Pᗮ ≠ ⊥ := by
    intro h
    have hd := P.finrank_add_finrank_orthogonal
    rw [h, finrank_bot] at hd
    have hV : finrank ℝ Space = 3 := by simp [Space]
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hav : ⟪a, v⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hv
  have hbv : ⟪b, v⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.mpr hv0]
  · simp [real_inner_smul_right, hav]
  · simp [real_inner_smul_right, hbv]

/-- Equal latitude circles are orbits of the full axis circle. The determinant
correction fixes both the axis and the source vector. -/
theorem equal_latitude (a u v : Space) (huv : ‖u‖ = ‖v‖)
    (hinner : ⟪a, u⟫_ℝ = ⟪a, v⟫_ℝ) :
    ∃ R : Orthogonal, R ∈ axisCircle a ∧ R u = v := by
  by_cases h : u = v
  · exact ⟨1, (axisCircle a).one_mem, by simpa using h⟩
  obtain ⟨n, hn, han, hun⟩ := unit_perpendicular_pair a u
  have hn0 : n ≠ 0 := by intro hz; simpa [hz] using hn
  let T : Orthogonal := (ℝ ∙ (u - v))ᗮ.reflection
  let S : Orthogonal := (ℝ ∙ n)ᗮ.reflection
  have hTa : T a = a := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hinner, sub_self]
  have hSa : S a = a := by
    apply Submodule.reflection_mem_subspace_eq_self
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr han
  have hSu : S u = u := by
    apply Submodule.reflection_mem_subspace_eq_self
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hun
  refine ⟨T * S, ⟨?_, ?_⟩, ?_⟩
  · rw [determinant_mul, determinant_plane_reflection (sub_ne_zero.mpr h),
      determinant_plane_reflection hn0]
    norm_num
  · change T (S a) = a
    rw [hSa, hTa]
  · change T (S u) = v
    rw [hSu]
    exact Submodule.reflection_sub huv

private theorem unit_inner_self {a : Space} (ha : ‖a‖ = 1) : ⟪a, a⟫_ℝ = 1 := by
  exact inner_self_eq_one_of_norm_eq_one ha

/-- A prescribed latitude near the first pole intersects the latitude of that
pole about the second axis. The third coordinate is constructed in the original
space, rather than obtained as a limit of rotations. -/
private theorem intersect_latitudes_sharp {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) (t : ℝ)
    (ht0 : 2 * ⟪a, b⟫_ℝ ^ 2 - 1 ≤ t) (ht1 : t ≤ 1) :
    ∃ u : Space, ‖u‖ = 1 ∧ ⟪b, u⟫_ℝ = ⟪b, a⟫_ℝ ∧ ⟪a, u⟫_ℝ = t := by
  let d := ⟪a, b⟫_ℝ
  let q := 1 - d ^ 2
  have hq : 0 < q := sub_pos.mpr hab
  have hdq : d ^ 2 + q = 1 := by dsimp [q]; ring
  let c := (t - d ^ 2) / q
  have hcl : -1 ≤ c := by
    apply (le_div_iff₀ hq).2
    dsimp [q, d]
    linarith
  have hc1 : c ≤ 1 := (div_le_one hq).mpr (by dsimp [q]; linarith)
  have hc2 : c ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ c + 1) (by linarith : 0 ≤ 1 - c)]
  have hcq : 0 ≤ q * (1 - c ^ 2) := mul_nonneg hq.le (sub_nonneg.mpr hc2)
  let z := Real.sqrt (q * (1 - c ^ 2))
  have hz : z ^ 2 = q * (1 - c ^ 2) := Real.sq_sqrt hcq
  obtain ⟨n, hn, han, hbn⟩ := unit_perpendicular_pair a b
  let e := a - d • b
  have he : ⟪e, e⟫_ℝ = q := by
    dsimp [e, q, d]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      unit_inner_self ha, unit_inner_self hb, real_inner_comm b a]
    ring
  have hbe : ⟪b, e⟫_ℝ = 0 := by
    simp [e, d, inner_sub_right, real_inner_smul_right, hb, real_inner_comm b a]
  have hae : ⟪a, e⟫_ℝ = q := by
    simp [e, q, d, inner_sub_right, real_inner_smul_right, ha, pow_two]
  have hen : ⟪e, n⟫_ℝ = 0 := by
    simp [e, inner_sub_left, real_inner_smul_left, han, hbn]
  have heb : ⟪e, b⟫_ℝ = 0 := (real_inner_comm b e).trans hbe
  have hnb : ⟪n, b⟫_ℝ = 0 := (real_inner_comm b n).trans hbn
  have hne : ⟪n, e⟫_ℝ = 0 := (real_inner_comm e n).trans hen
  have hct : c * q = t - d ^ 2 := div_mul_cancel₀ _ (ne_of_gt hq)
  refine ⟨d • b + c • e + z • n, ?_, ?_, ?_⟩
  · have hi : ⟪d • b + c • e + z • n, d • b + c • e + z • n⟫_ℝ = 1 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        unit_inner_self hb, unit_inner_self hn, hbe, hbn, hen, heb, hnb, hne,
        mul_zero, add_zero, zero_add, mul_one]
      rw [he]
      nlinarith [hz, hdq]
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (d • b + c • e + z • n)]
  · simp [inner_add_right, real_inner_smul_right, hb, hbe, hbn, d,
      real_inner_comm b a]
  · simp only [inner_add_right, real_inner_smul_right, hae, han, mul_zero, add_zero]
    change d * d + c * q = t
    nlinarith [hct]

private theorem intersect_latitudes {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) (t : ℝ)
    (ht0 : ⟪a, b⟫_ℝ ^ 2 ≤ t) (ht1 : t ≤ 1) :
    ∃ u : Space, ‖u‖ = 1 ∧ ⟪b, u⟫_ℝ = ⟪b, a⟫_ℝ ∧ ⟪a, u⟫_ℝ = t :=
  intersect_latitudes_sharp ha hb hab t (by linarith) ht1

private theorem latitude_factors {a b y : Space} (ha : ‖a‖ = 1) (hy : ‖y‖ = 1)
    (h : ∃ u : Space, ‖u‖ = 1 ∧ ⟪b, u⟫_ℝ = ⟪b, a⟫_ℝ ∧
      ⟪a, u⟫_ℝ = ⟪a, y⟫_ℝ) :
    ∃ T S : Orthogonal, T ∈ axisCircle a ∧ S ∈ axisCircle b ∧ T (S a) = y := by
  obtain ⟨u, hu, hbu, hau⟩ := h
  obtain ⟨S, hS, hSu⟩ := equal_latitude b a u (ha.trans hu.symm) hbu.symm
  obtain ⟨T, hT, hTy⟩ := equal_latitude a u y (hu.trans hy.symm) hau
  exact ⟨T, S, hT, hS, by rw [hSu, hTy]⟩

private theorem cap_reachable {a b y : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) (hy : ‖y‖ = 1)
    (hcap : ⟪a, b⟫_ℝ ^ 2 ≤ ⟪a, y⟫_ℝ) :
    ∃ R : Orthogonal, R ∈ wordGroup a b ∧ R a = y := by
  have htop : ⟪a, y⟫_ℝ ≤ 1 := by
    simpa [ha, hy] using real_inner_le_norm a y
  obtain ⟨T, S, hT, hS, h⟩ :=
    latitude_factors ha hy (intersect_latitudes ha hb hab _ hcap htop)
  exact ⟨T * S, (wordGroup a b).mul_mem (circle_le_word_left a b hT)
    (circle_le_word_right a b hS), h⟩

private theorem unit_angle {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y = Real.arccos ⟪x, y⟫_ℝ := by
  simp [angle, hx, hy]

private theorem angle_fixed {a : Space} {S : Orthogonal} (hS : S a = a) (x : Space) :
    angle a (S x) = angle a x := by
  have h := S.toLinearIsometry.angle_map a x
  change angle (S a) (S x) = angle a x at h
  rwa [hS] at h

private theorem second_axis_step {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {S : Orthogonal} (hS : S ∈ axisCircle b) :
    angle a (S a) ≤ 2 * Real.arccos |⟪a, b⟫_ℝ| := by
  have bound (c : Space) (hc : ‖c‖ = 1) (hfix : S c = c) :
      angle a (S a) ≤ 2 * Real.arccos ⟪a, c⟫_ℝ := by
    have h := angle_le_angle_add_angle a c (S a)
    rw [angle_fixed hfix a, angle_comm c a, unit_angle ha hc] at h
    linarith
  by_cases h : 0 ≤ ⟪a, b⟫_ℝ
  · rw [abs_of_nonneg h]
    exact bound b hb hS.2
  · rw [abs_of_neg (lt_of_not_ge h)]
    simpa only [inner_neg_right] using bound (-b) (by simpa using hb)
      (by rw [map_neg, hS.2])

private theorem cap_angle_iff {a b y : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hy : ‖y‖ = 1) :
    2 * ⟪a, b⟫_ℝ ^ 2 - 1 ≤ ⟪a, y⟫_ℝ ↔
      angle a y ≤ 2 * Real.arccos |⟪a, b⟫_ℝ| := by
  let δ := Real.arccos |⟪a, b⟫_ℝ|
  have hδ₀ : 0 ≤ 2 * δ := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  have hδ₁ : 2 * δ ≤ Real.pi := by
    linarith [Real.arccos_le_pi_div_two.mpr (abs_nonneg ⟪a, b⟫_ℝ)]
  have hab : |⟪a, b⟫_ℝ| ≤ 1 := by
    simpa [ha, hb] using abs_real_inner_le_norm a b
  have hcos : Real.cos (2 * δ) = 2 * ⟪a, b⟫_ℝ ^ 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith [abs_nonneg ⟪a, b⟫_ℝ]) hab, sq_abs]
  rw [← hcos, inner_eq_cos_angle_of_norm_eq_one ha hy]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨hδ₀, hδ₁⟩
    ⟨angle_nonneg a y, angle_le_pi a y⟩

/-- A proper rotation belongs to the product of the first, second and first
axis circles exactly when its first-axis displacement is inside the sharp cap. -/
theorem aba_iff {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) (R : Orthogonal) (hR : determinant R = 1) :
    (∃ T S U : Orthogonal, T ∈ axisCircle a ∧ S ∈ axisCircle b ∧ U ∈ axisCircle a ∧
      T * S * U = R) ↔ 2 * ⟪a, b⟫_ℝ ^ 2 - 1 ≤ ⟪a, R a⟫_ℝ := by
  have hy : ‖R a‖ = 1 := by simpa using ha
  constructor
  · rintro ⟨T, S, U, hT, hS, hU, rfl⟩
    apply (cap_angle_iff ha hb (by simpa using ha)).2
    change angle a (T (S (U a))) ≤ _
    rw [hU.2, angle_fixed hT.2]
    exact second_axis_step ha hb hS
  · intro h
    have htop : ⟪a, R a⟫_ℝ ≤ 1 := by simpa [ha, hy] using real_inner_le_norm a (R a)
    obtain ⟨T, S, hT, hS, he⟩ :=
      latitude_factors ha hy (intersect_latitudes_sharp ha hb hab _ h htop)
    let U := (T * S)⁻¹ * R
    have hU : U ∈ axisCircle a := by
      refine ⟨?_, ?_⟩
      · have hd : determinant (T * S) = 1 := by rw [determinant_mul, hT.1, hS.1, mul_one]
        simp only [U, determinant_mul, determinant_inv_one hd, hR, one_mul]
      · change (T * S)⁻¹ (R a) = a
        rw [← he]
        exact (T * S).symm_apply_apply a
    exact ⟨T, S, U, hT, hS, hU, mul_inv_cancel_left (T * S) R⟩

/-- Each letter is assigned to the first circle by `false` or the second by `true`. -/
def IsLabeledAxisWord (a b : Space) (w : List (Bool × Orthogonal)) : Prop :=
  ∀ g ∈ w, g.2 ∈ axisCircle (if g.1 then b else a)

private theorem labeled_word_angle_le {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (w : List (Bool × Orthogonal)) (hw : IsLabeledAxisWord a b w) :
    angle a ((w.map Prod.snd).prod a) ≤
      (w.countP Prod.fst : ℝ) * (2 * Real.arccos |⟪a, b⟫_ℝ|) := by
  induction w with
  | nil =>
    simp [angle_self (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
  | cons g w ih =>
    have hg := hw g (by simp)
    have ht := ih (fun h hh => hw h (List.mem_cons_of_mem g hh))
    let x := (w.map Prod.snd).prod a
    change angle a (g.2 x) ≤ _
    change angle a x ≤ _ at ht
    cases hlabel : g.1
    · have hfix : g.2 ∈ axisCircle a := by simpa [hlabel] using hg
      simpa [List.countP_cons, hlabel, angle_fixed hfix.2] using ht
    · have hfix : g.2 ∈ axisCircle b := by simpa [hlabel] using hg
      have hstep := angle_le_angle_add_angle a (g.2 a) (g.2 x)
      have hmap := g.2.toLinearIsometry.angle_map a x
      change angle (g.2 a) (g.2 x) = angle a x at hmap
      rw [hmap] at hstep
      simp only [List.countP_cons, hlabel, ite_true, Nat.cast_add, Nat.cast_one, add_mul]
      linarith [second_axis_step ha hb hfix]

private theorem meridian (a : Space) (ha : ‖a‖ = 1) :
    ∃ p : ℝ → Space, ∃ c : Space,
      (∀ t, ‖p t‖ = 1) ∧ (∀ t, ⟪c, p t⟫_ℝ = ⟪c, a⟫_ℝ) ∧
      (∀ t ∈ Icc 0 Real.pi, angle a (p t) = t) ∧
      ∀ s t, s ≤ t → t - s ≤ Real.pi → angle (p s) (p t) = t - s := by
  obtain ⟨v, hv, hav, _⟩ := unit_perpendicular_pair a a
  obtain ⟨c, _, hac, hvc⟩ := unit_perpendicular_pair a v
  let p (t : ℝ) : Space := Real.cos t • a + Real.sin t • v
  have hpa : p 0 = a := by simp [p]
  have hva : ⟪v, a⟫_ℝ = 0 := (real_inner_comm a v).trans hav
  have hinner (s t : ℝ) : ⟪p s, p t⟫_ℝ = Real.cos (t - s) := by
    simp only [p, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      unit_inner_self ha, unit_inner_self hv, hav, hva, mul_zero, add_zero, mul_one, Real.cos_sub]
    ring
  have hp (t : ℝ) : ‖p t‖ = 1 := by
    have h := hinner t t
    rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
    nlinarith [norm_nonneg (p t)]
  have hpangle (s t : ℝ) (hst : s ≤ t) (hπ : t - s ≤ Real.pi) :
      angle (p s) (p t) = t - s := by
    rw [unit_angle (hp s) (hp t), hinner, Real.arccos_cos (sub_nonneg.mpr hst) hπ]
  refine ⟨p, c, hp, ?_, ?_, hpangle⟩
  · intro t
    have hca : ⟪c, a⟫_ℝ = 0 := (real_inner_comm a c).trans hac
    have hcv : ⟪c, v⟫_ℝ = 0 := (real_inner_comm v c).trans hvc
    simp [p, inner_add_right, real_inner_smul_right, hca, hcv]
  · intro t ht
    simpa only [hpa, sub_zero] using hpangle 0 t ht.1 (by simpa using ht.2)

private theorem labeled_word_attains {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) (n : ℕ) (R : Orthogonal) (hR : determinant R = 1)
    (hbudget : angle a (R a) ≤ (n : ℝ) * (2 * Real.arccos |⟪a, b⟫_ℝ|)) :
    ∃ (w : List (Bool × Orthogonal)) (U : Orthogonal),
      IsLabeledAxisWord a b w ∧ U ∈ axisCircle a ∧ w.countP Prod.fst = n ∧
      w.length = 2 * n ∧ (w.map Prod.snd).prod * U = R := by
  let D := 2 * Real.arccos |⟪a, b⟫_ℝ|
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  obtain ⟨p, c, hp, hpc, hpa, hang⟩ := meridian a ha
  induction n generalizing R with
  | zero =>
    have hz : angle a (R a) = 0 :=
      le_antisymm (by simpa using hbudget) (angle_nonneg _ _)
    obtain ⟨_, t, ht, hta⟩ := angle_eq_zero_iff.mp hz
    have hn : ‖R a‖ = 1 := by simpa using ha
    rw [hta, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ha, mul_one] at hn
    refine ⟨[], R, ?_, ⟨hR, ?_⟩, by simp, by simp, by simp⟩
    · simp [IsLabeledAxisWord]
    · simp [hta, hn]
  | succ n ih =>
    let t := angle a (R a)
    let s := min t ((n : ℝ) * D)
    have ht : t ∈ Icc 0 Real.pi := ⟨angle_nonneg .., angle_le_pi ..⟩
    have hs : s ∈ Icc 0 Real.pi :=
      ⟨le_min ht.1 (mul_nonneg (Nat.cast_nonneg n) hD), (min_le_left ..).trans ht.2⟩
    have hst : s ≤ t := min_le_left ..
    have hshort : t - s ≤ D := by
      change t ≤ (↑(n + 1) : ℝ) * D at hbudget
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hbudget
      change t - min t ((n : ℝ) * D) ≤ D
      rcases le_total t ((n : ℝ) * D) with h | h
      · simpa [min_eq_left h] using hD
      · rw [min_eq_right h]
        linarith
    have hRa : ‖R a‖ = 1 := by simpa using ha
    obtain ⟨T, hT, hTt⟩ := equal_latitude a (p t) (R a) ((hp t).trans hRa.symm)
      (by rw [inner_eq_cos_angle_of_norm_eq_one ha (hp t),
        inner_eq_cos_angle_of_norm_eq_one ha hRa, hpa t ht])
    obtain ⟨M, hM, hMs⟩ := equal_latitude c a (p s) (ha.trans (hp s).symm) (hpc s).symm
    let P := T * M
    have hP : determinant P = 1 := by
      rw [show P = T * M by rfl, determinant_mul, hT.1, hM.1, mul_one]
    have hPs : P a = T (p s) := by
      change T (M a) = _
      rw [hMs]
    have hPstep : angle a (P a) ≤ (n : ℝ) * D := by
      rw [hPs, angle_fixed hT.2, hpa s hs]
      exact min_le_right ..
    obtain ⟨w, U, hw, hU, hc, hl, hprod⟩ := ih P hP hPstep
    let Q := P⁻¹ * R
    have hQ : determinant Q = 1 := by
      rw [show Q = P⁻¹ * R by rfl, determinant_mul, determinant_inv_one hP, hR, mul_one]
    have hQa : ‖Q a‖ = 1 := by simpa using ha
    have hQstep : angle a (Q a) ≤ D := by
      have he : P (Q a) = R a := P.apply_symm_apply (R a)
      have hm := P.toLinearIsometry.angle_map a (Q a)
      change angle (P a) (P (Q a)) = angle a (Q a) at hm
      rw [← hm, he, hPs, ← hTt]
      have hTm := T.toLinearIsometry.angle_map (p s) (p t)
      change angle (T (p s)) (T (p t)) = angle (p s) (p t) at hTm
      rw [hTm, hang s t hst (by linarith [ht.2, hs.1])]
      exact hshort
    obtain ⟨V, B, A, hV, hB, hA, hQprod⟩ :=
      (aba_iff ha hb hab Q hQ).2 ((cap_angle_iff ha hb hQa).2 hQstep)
    refine ⟨w ++ [(false, U * V), (true, B)], A, ?_, hA, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hw g hg
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact (axisCircle a).mul_mem hU hV
        · obtain rfl := List.mem_singleton.mp hg
          exact hB
    · simp [List.countP_append, hc]
    · simp [hl, Nat.mul_succ]
    · simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
      calc
        _ = ((w.map Prod.snd).prod * U) * (V * B * A) := by simp only [mul_assoc]
        _ = R := by rw [hprod, hQprod]; exact mul_inv_cancel_left P R

/-- The exact second-axis count and an attaining word with one more first-axis letter. -/
theorem second_axis_count {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) (R : Orthogonal) (hR : determinant R = 1) :
    let n := ⌈Real.arccos ⟪a, R a⟫_ℝ / (2 * Real.arccos |⟪a, b⟫_ℝ|)⌉₊
    (∃ w : List (Bool × Orthogonal), IsLabeledAxisWord a b w ∧
      (w.map Prod.snd).prod = R ∧ w.countP Prod.fst = n ∧ w.length = 2 * n + 1) ∧
    ∀ w : List (Bool × Orthogonal), IsLabeledAxisWord a b w →
      (w.map Prod.snd).prod = R → n ≤ w.countP Prod.fst := by
  let D := 2 * Real.arccos |⟪a, b⟫_ℝ|
  have hD : 0 < D := by
    apply mul_pos (by norm_num) (Real.arccos_pos.mpr ?_)
    nlinarith [sq_abs ⟪a, b⟫_ℝ, abs_nonneg ⟪a, b⟫_ℝ]
  have hRa : ‖R a‖ = 1 := by simpa using ha
  change let n := ⌈Real.arccos ⟪a, R a⟫_ℝ / D⌉₊; _
  rw [← unit_angle ha hRa]
  let n := ⌈angle a (R a) / D⌉₊
  have hbudget : angle a (R a) ≤ (n : ℝ) * D :=
    (div_le_iff₀ hD).mp (Nat.le_ceil _)
  constructor
  · obtain ⟨w, U, hw, hU, hc, hl, hprod⟩ := labeled_word_attains ha hb hab n R hR hbudget
    refine ⟨w ++ [(false, U)], ?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hw g hg
      · obtain rfl := List.mem_singleton.mp hg
        exact hU
    · simpa using hprod
    · simpa [List.countP_append] using hc
    · simpa using hl
  · intro w hw hprod
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hD).mpr
    simpa only [hprod] using labeled_word_angle_le ha hb w hw

private theorem nearby_reachable {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) :
    ∃ δ > 0, ∀ y : Space, ‖y‖ = 1 → dist a y < δ →
      ∃ R : Orthogonal, R ∈ wordGroup a b ∧ R a = y := by
  let δ := 1 - ⟪a, b⟫_ℝ ^ 2
  have hδ : 0 < δ := sub_pos.mpr hab
  have hδeq : δ + ⟪a, b⟫_ℝ ^ 2 = 1 := by dsimp [δ]; ring
  refine ⟨δ, hδ, ?_⟩
  intro y hy hnear
  apply cap_reachable ha hb hab hy
  have hdist : dist a y ^ 2 = 2 - 2 * ⟪a, y⟫_ℝ := by
    simp [dist_eq_norm, norm_sub_sq_real, ha, hy]
    ring
  have hsquare := mul_self_lt_mul_self (dist_nonneg (x := a) (y := y)) hnear
  have hδ1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg ⟪a, b⟫_ℝ]
  have hδsq : δ ^ 2 ≤ δ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hδ1 hδ.le
  nlinarith [hδeq]

private theorem sphere_orbit {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) (y : Space) (hy : ‖y‖ = 1) :
    ∃ R : Orthogonal, R ∈ wordGroup a b ∧ R a = y := by
  obtain ⟨δ, hδ, hnear⟩ := nearby_reachable ha hb hab
  let Sphere := ↥(Metric.sphere (0 : Space) 1)
  have hnorm (v : Sphere) : ‖(v : Space)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using v.property
  let U : Set Sphere := {v | ∃ R : Orthogonal, R ∈ wordGroup a b ∧ R a = (v : Space)}
  have hlocal (v z : Sphere) (hv : v ∈ U) (hz : dist v z < δ) : z ∈ U := by
    obtain ⟨R, hR, hRv⟩ := hv
    have hd : dist a (R⁻¹ (z : Space)) = dist (v : Space) (z : Space) := by
      rw [← hRv]
      simpa using (R.isometry.dist_eq a (R⁻¹ (z : Space))).symm
    obtain ⟨S, hS, hSx⟩ := hnear (R⁻¹ (z : Space))
      (by simpa using hnorm z) (by rw [hd]; exact hz)
    refine ⟨R * S, (wordGroup a b).mul_mem hR hS, ?_⟩
    change R (S a) = (z : Space)
    rw [hSx]
    simp
  have hopen : IsOpen U := Metric.isOpen_iff.mpr fun v hv =>
    ⟨δ, hδ, fun z hz => hlocal v z hv (by simpa [dist_comm] using hz)⟩
  have hcompl : IsOpen Uᶜ := by
    apply Metric.isOpen_iff.mpr
    intro v hv
    refine ⟨δ, hδ, ?_⟩
    intro z hz hzu
    exact hv (hlocal z v hzu (by simpa using hz))
  have hrank : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank]
    norm_num [Space]
  letI : PreconnectedSpace Sphere := isPreconnected_iff_preconnectedSpace.mp
    (_root_.isPreconnected_sphere hrank (0 : Space) 1)
  have hU : U = Set.univ := (show IsClopen U from ⟨isOpen_compl_iff.mp hcompl, hopen⟩).eq_univ
    ⟨⟨a, by simpa only [Metric.mem_sphere, dist_zero_right] using ha⟩,
      1, (wordGroup a b).one_mem, rfl⟩
  change (⟨y, by simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩ : Sphere) ∈ U
  rw [hU]
  exact Set.mem_univ _

private theorem unit_axes_generate {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℝ ^ 2 < 1) (R : Orthogonal) (hR : determinant R = 1) :
    R ∈ wordGroup a b := by
  obtain ⟨S, hS, hSa⟩ := sphere_orbit ha hb hab (R a) (by simpa using ha)
  have hSdet : determinant S = 1 := by
    obtain ⟨l, hl, rfl⟩ := hS
    exact word_determinant hl
  have hfix : S⁻¹ * R ∈ axisCircle a := by
    refine ⟨?_, ?_⟩
    · rw [determinant_mul, determinant_inv_one hSdet, hR]
      norm_num
    · change S⁻¹ (R a) = a
      rw [← hSa]
      simp
  have hmem := (wordGroup a b).mul_mem hS (circle_le_word_left a b hfix)
  simpa only [mul_inv_cancel_left] using hmem

private theorem axisCircle_smul {a : Space} {c : ℝ} (hc : c ≠ 0) :
    axisCircle (c • a) = axisCircle a := by
  ext R
  change (determinant R = 1 ∧ R (c • a) = c • a) ↔
    (determinant R = 1 ∧ R a = a)
  simp only [map_smul, smul_right_inj hc]

/-- Every original determinant-one orthogonal map is an exact finite word in
the full circles about two arbitrary nonparallel axes. Nonparallelism is given
by the strictly positive Gram determinant; neither axis is normalized in the result. -/
theorem two_axis_finite_word (a b : Space)
    (hab : ⟪a, b⟫_ℝ ^ 2 < ‖a‖ ^ 2 * ‖b‖ ^ 2)
    (R : Orthogonal) (hR : determinant R = 1) :
    ∃ l : List Orthogonal, IsAxisWord a b l ∧ l.prod = R := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at hab
  have hb0 : b ≠ 0 := by intro h; simp [h] at hab
  have ha : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  have hb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb0
  let a' := ‖a‖⁻¹ • a
  let b' := ‖b‖⁻¹ • b
  have ha' : ‖a'‖ = 1 := by simp [a', norm_smul, ha]
  have hb' : ‖b'‖ = 1 := by simp [b', norm_smul, hb]
  have hab' : ⟪a', b'⟫_ℝ ^ 2 < 1 := by
    have hp : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
    have hd : (⟪a', b'⟫_ℝ ^ 2) * (‖a‖ ^ 2 * ‖b‖ ^ 2) = ⟪a, b⟫_ℝ ^ 2 := by
      dsimp [a', b']
      simp only [real_inner_smul_left, real_inner_smul_right]
      field_simp [ha, hb] <;> ring
    nlinarith [hd]
  obtain ⟨l, hl, he⟩ := unit_axes_generate ha' hb' hab' R hR
  refine ⟨l, ?_, he⟩
  intro S hS
  have hca : axisCircle a' = axisCircle a := axisCircle_smul (inv_ne_zero ha)
  have hcb : axisCircle b' = axisCircle b := axisCircle_smul (inv_ne_zero hb)
  simpa only [hca, hcb] using hl S hS

/-- Simultaneous rotation of the original two vector inputs. Scalar coordinates
may be fixed parameters of the function evaluated on these pairs. -/
def rotatePair (R : Orthogonal) (p : Space × Space) : Space × Space :=
  (R p.1, R p.2)

private theorem rotatePair_mul (R S : Orthogonal) (p : Space × Space) :
    rotatePair (R * S) p = rotatePair R (rotatePair S p) := rfl

/-- Fixed-output transport under moving axes. At the actual input `rotatePair O p`,
the available circles fix `O a` and `O b`. No action is applied to the output of
`F`. In particular this applies to a scalar/vector residual without assuming
any regularity of that residual or of the original total relation.

The local hypothesis is required only along the rotation orbit of this one
original pair. A right letter `g` is implemented there by the left rotation
`O * g * O⁻¹`, which fixes the corresponding current axis. -/
theorem moving_axis_invariance {Y : Type*} (F : (Space × Space) → Y)
    (p : Space × Space) (a b : Space)
    (hab : ⟪a, b⟫_ℝ ^ 2 < ‖a‖ ^ 2 * ‖b‖ ^ 2)
    (hlocal : ∀ (O : Orthogonal), determinant O = 1 →
      ∀ (T : Orthogonal),
        (T ∈ axisCircle (O a) ∨ T ∈ axisCircle (O b)) →
        F (rotatePair T (rotatePair O p)) = F (rotatePair O p))
    (R : Orthogonal) (hR : determinant R = 1) :
    F (rotatePair R p) = F p := by
  have hright (O g : Orthogonal) (hO : determinant O = 1)
      (hg : g ∈ axisCircle a ∨ g ∈ axisCircle b) :
      F (rotatePair (O * g) p) = F (rotatePair O p) := by
    have hgdet : determinant g = 1 := hg.elim (fun h => h.1) (fun h => h.1)
    have hdet : determinant (O * g * O⁻¹) = 1 := by
      rw [determinant_mul, determinant_mul, hO, hgdet, determinant_inv_one hO]
      norm_num
    have hfix (c : Space) (hc : g c = c) : (O * g * O⁻¹) (O c) = O c := by
      change O (g (O⁻¹ (O c))) = O c
      simp [hc]
    have hcircle : O * g * O⁻¹ ∈ axisCircle (O a) ∨
        O * g * O⁻¹ ∈ axisCircle (O b) :=
      hg.elim (fun h => Or.inl ⟨hdet, hfix a h.2⟩)
        (fun h => Or.inr ⟨hdet, hfix b h.2⟩)
    have h := hlocal O hO (O * g * O⁻¹) hcircle
    rw [← rotatePair_mul] at h
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
  have hword : ∀ (l : List Orthogonal), IsAxisWord a b l →
      ∀ (O : Orthogonal), determinant O = 1 →
        F (rotatePair (O * l.prod) p) = F (rotatePair O p) := by
    intro l
    induction l with
    | nil => intro hl O hO; simp
    | cons g l ih =>
      intro hl O hO
      have hg : g ∈ axisCircle a ∨ g ∈ axisCircle b := hl g (by simp)
      have hl' : IsAxisWord a b l := fun S hS => hl S (by simp [hS])
      have hOg : determinant (O * g) = 1 := by
        rw [determinant_mul, hO, hg.elim (fun h => h.1) (fun h => h.1), one_mul]
      calc
        F (rotatePair (O * (g :: l).prod) p) =
            F (rotatePair ((O * g) * l.prod) p) := by rw [List.prod_cons, mul_assoc]
        _ = F (rotatePair (O * g) p) := ih hl' (O * g) hOg
        _ = F (rotatePair O p) := hright O g hO hg
  obtain ⟨l, hl, he⟩ := two_axis_finite_word a b hab R hR
  have h := hword l hl 1 determinant_one
  simpa [he, rotatePair] using h

end D5.S3.Geometry.TwoAxisFiniteRotation
