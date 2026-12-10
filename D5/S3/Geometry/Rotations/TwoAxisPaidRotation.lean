/- GID: D5/S3/Geometry/Rotations/TwoAxisPaidRotation
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/TwoAxisPaidRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality]
   utility: none
   digest: Sharp one-block reachability and exact labeled second-axis costs. -/

import D5.S3.Geometry.Rotations.AxisWordLatitude
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact second-axis budgets via prescribed alternating latitude bands. -/

noncomputable section

open Set InnerProductGeometry
open scoped InnerProductSpace

namespace D5.S3.Geometry.Rotations.TwoAxisPaidRotation

open D5.S3.Geometry.TwoAxisFiniteRotation
open D5.S3.Geometry.Rotations.AxisWordLatitude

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


private def alternatingAxes (a b : Space) : ℕ → List Space
  | 0 => [a]
  | n + 1 => a :: b :: alternatingAxes a b n

private theorem alternating_links (a b x : Space) (n : ℕ) :
    links x (alternatingAxes a b n) =
      angle x a :: List.replicate (2 * n) (angle a b) := by
  induction n generalizing x with
  | zero => simp [alternatingAxes, links]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    simp [alternatingAxes, links, ih b, angle_comm b a, List.replicate_succ]

private theorem alternating_last (a b : Space) (n : ℕ) :
    (alternatingAxes a b n).getLastD a = a := by
  induction n with
  | zero => simp [alternatingAxes]
  | succ n ih =>
    cases n <;> simp_all [alternatingAxes]

private theorem alternating_unit {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (n : ℕ) : ∀ c ∈ alternatingAxes a b n, ‖c‖ = 1 := by
  induction n with
  | zero => simpa [alternatingAxes] using ha
  | succ n ih =>
    simp only [alternatingAxes, List.mem_cons]
    rintro c (rfl | rfl | hc)
    · exact ha
    · exact hb
    · exact ih c hc

private theorem repeated_max (d : ℝ) (n : ℕ) :
    (List.replicate n d).foldl max d = d := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem alternating_folded {d : ℝ} (hd : 0 ≤ d) (hπ : d ≤ Real.pi / 2)
    (n : ℕ) :
    foldedBand (0 :: List.replicate (2 * n) d) = (0, min Real.pi (2 * n * d)) := by
  have hshort : min d (Real.pi - d) = d := min_eq_left (by linarith)
  have hzero : min 0 (Real.pi - 0) = 0 := min_eq_left (by linarith [Real.pi_pos])
  have hcount : (0 :: List.replicate (2 * n) d).countP
      (fun s => decide (Real.pi / 2 < s)) = 0 := by
    simp [hπ, not_lt_of_ge (by positivity : 0 ≤ Real.pi / 2)]
  simp only [foldedBand, hcount, List.map_cons, List.map_replicate, hzero, hshort,
    List.sum_cons, List.sum_replicate, zero_add, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    List.foldl_cons, max_self, Nat.not_odd_zero, ite_false]
  cases n with
  | zero => simp [Real.pi_pos.le]
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.replicate_succ,
      List.foldl_cons, max_eq_right hd, repeated_max]
    congr 1
    rw [max_eq_left]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd]

private theorem acute_axis {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ c : Space, ‖c‖ = 1 ∧ axisCircle c = axisCircle b ∧
      angle a c = Real.arccos |⟪a, b⟫_ℝ| := by
  by_cases h : 0 ≤ ⟪a, b⟫_ℝ
  · exact ⟨b, hb, rfl, by rw [unit_angle ha hb, abs_of_nonneg h]⟩
  · refine ⟨-b, by simpa using hb, ?_, ?_⟩
    · ext R
      change (determinant R = 1 ∧ R (-b) = -b) ↔
        (determinant R = 1 ∧ R b = b)
      simp
    · rw [unit_angle ha (by simpa using hb), inner_neg_right, abs_of_neg (lt_of_not_ge h)]

private theorem alternating_reachable {a b y : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hy : ‖y‖ = 1) (hd : angle a b ≤ Real.pi / 2) (n : ℕ) :
    Reachable (alternatingAxes a b n) a y ↔ angle a y ≤ (n : ℝ) * (2 * angle a b) := by
  have h := prescribed_axis_word (alternatingAxes a b n) a ha (alternating_unit ha hb n)
  have hband := h.1
  have haa : angle a a = 0 := angle_self (by intro he; simp [he] at ha)
  rw [alternating_links, haa, alternating_folded (angle_nonneg a b) hd n] at hband
  have hr := h.2.1 y hy
  rw [alternating_last, alternating_links, haa, hband] at hr
  rw [hr, mem_Icc, le_min_iff]
  constructor
  · rintro ⟨_, _, ht⟩
    linarith
  · intro ht
    exact ⟨angle_nonneg a y, angle_le_pi a y, by linarith⟩

private theorem determinant_mul (R S : Orthogonal) :
    determinant (R * S) = determinant R * determinant S := by
  change LinearMap.det (R.toLinearMap * S.toLinearMap) = _
  exact map_mul _ _ _

private theorem residual_mem {a : Space} {P R : Orthogonal}
    (hP : determinant P = 1) (hR : determinant R = 1) (he : P a = R a) :
    P⁻¹ * R ∈ axisCircle a := by
  refine ⟨?_, ?_⟩
  · have h := determinant_mul P (P⁻¹ * R)
    rw [mul_inv_cancel_left, hR, hP, one_mul] at h
    exact h.symm
  · change P⁻¹ (R a) = a
    rw [← he]
    exact P.symm_apply_apply a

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
    obtain ⟨c, hc, hcircle, hangle⟩ := acute_axis ha hb
    have hd : angle a c ≤ Real.pi / 2 := by
      rw [hangle]
      exact Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
    have hr := (alternating_reachable ha hc hy hd 1).2 (by
      simpa [hangle] using (cap_angle_iff ha hb hy).1 h)
    change Reachable [a, c, a] a (R a) at hr
    obtain ⟨A, hA, S, hS, T, hT, he⟩ := hr
    change R a = T (S (A a)) at he
    rw [hA.2] at he
    have hSb : S ∈ axisCircle b := hcircle ▸ hS
    have hP : determinant (T * S) = 1 := by rw [determinant_mul, hT.1, hSb.1, mul_one]
    exact ⟨T, S, (T * S)⁻¹ * R, hT, hSb, residual_mem hP hR he.symm,
      mul_inv_cancel_left (T * S) R⟩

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


private theorem alternating_product {a c x y : Space} (n : ℕ)
    (h : Reachable (alternatingAxes a c n) x y) :
    ∃ (w : List (Bool × Orthogonal)) (U : Orthogonal),
      IsLabeledAxisWord a c w ∧ U ∈ axisCircle a ∧ w.countP Prod.fst = n ∧
      w.length = 2 * n ∧ (((w.map Prod.snd).prod * U) x = y) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨A, hA, he⟩ := h
    exact ⟨[], A, by simp [IsLabeledAxisWord], hA, by simp, by simp, by simpa using he.symm⟩
  | succ n ih =>
    obtain ⟨A, hA, B, hB, htail⟩ := h
    obtain ⟨w, U, hw, hU, hc, hl, hp⟩ := ih htail
    refine ⟨w ++ [(false, U), (true, B)], A, ?_, hA, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hw g hg
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact hU
        · obtain rfl := List.mem_singleton.mp hg
          exact hB
    · simp [List.countP_append, hc]
    · simp [hl, Nat.mul_succ]
    · simpa [mul_assoc] using hp

private theorem labeled_product_det {a b : Space} (w : List (Bool × Orthogonal))
    (hw : IsLabeledAxisWord a b w) : determinant (w.map Prod.snd).prod = 1 := by
  induction w with
  | nil => change LinearMap.det (1 : Space →ₗ[ℝ] Space) = 1; simp
  | cons g w ih =>
    have hg := hw g (by simp)
    have hgdet : determinant g.2 = 1 := hg.1
    rw [List.map_cons, List.prod_cons, determinant_mul, hgdet,
      ih (fun g hg => hw g (List.mem_cons_of_mem _ hg)), one_mul]

private theorem labeled_word_attains {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (n : ℕ) (R : Orthogonal) (hR : determinant R = 1)
    (hbudget : angle a (R a) ≤ (n : ℝ) * (2 * Real.arccos |⟪a, b⟫_ℝ|)) :
    ∃ (w : List (Bool × Orthogonal)) (U : Orthogonal),
      IsLabeledAxisWord a b w ∧ U ∈ axisCircle a ∧ w.countP Prod.fst = n ∧
      w.length = 2 * n ∧ (w.map Prod.snd).prod * U = R := by
  obtain ⟨c, hc, hcircle, hangle⟩ := acute_axis ha hb
  have hd : angle a c ≤ Real.pi / 2 := by
    rw [hangle]
    exact Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  have hr := (alternating_reachable ha hc (by simpa using ha : ‖R a‖ = 1) hd n).2
    (by simpa [hangle] using hbudget)
  obtain ⟨w, A, hw, hA, hcount, hl, he⟩ := alternating_product n hr
  have hw' : IsLabeledAxisWord a b w := by
    intro g hg
    have hm := hw g hg
    cases hlabel : g.1 <;> simpa [hlabel, hcircle] using hm
  let P := (w.map Prod.snd).prod * A
  have hP : determinant P = 1 := by
    rw [show P = _ by rfl, determinant_mul, labeled_product_det w hw', hA.1, one_mul]
  let V := P⁻¹ * R
  have hV : V ∈ axisCircle a := residual_mem hP hR he
  refine ⟨w, A * V, hw', (axisCircle a).mul_mem hA hV, hcount, hl, ?_⟩
  rw [← mul_assoc]
  exact mul_inv_cancel_left P R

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
  · obtain ⟨w, U, hw, hU, hc, hl, hprod⟩ := labeled_word_attains ha hb n R hR hbudget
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

end D5.S3.Geometry.Rotations.TwoAxisPaidRotation
