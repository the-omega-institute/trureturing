/- GID: D5/S3/Geometry/UnitQuaternions/ProjectiveArc/PositiveWeightComparison
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ProjectiveArc/PositiveWeightComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted projective angle comparison and competitors for the pinned five-face action. -/

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Omega original.

Weighted projective angle comparison and competitors for the pinned five-face action.
-/

set_option autoImplicit false

open InnerProductGeometry
open scoped RealInnerProductSpace

namespace PositiveWeightComparison

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The angle between the sign classes of two unit lifts. -/
def projectiveAngle (x y : V) : ℝ := Real.arccos |⟪x, y⟫|

theorem projectiveAngle_neg_left (x y : V) : projectiveAngle (-x) y = projectiveAngle x y := by
  simp [projectiveAngle, inner_neg_left]

theorem projectiveAngle_neg_right (x y : V) : projectiveAngle x (-y) = projectiveAngle x y := by
  simp [projectiveAngle, inner_neg_right]

theorem projectiveAngle_comm (x y : V) : projectiveAngle x y = projectiveAngle y x := by
  rw [projectiveAngle, projectiveAngle, real_inner_comm x y]

private theorem projectiveAngle_nonneg (x y : V) : 0 ≤ projectiveAngle x y :=
  Real.arccos_nonneg _

private theorem projectiveAngle_le_half_pi (x y : V) : projectiveAngle x y ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (abs_nonneg _)

private theorem projectiveAngle_le_angle {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    projectiveAngle x y ≤ angle x y := by
  simpa [projectiveAngle, angle, hx, hy] using Real.arccos_le_arccos (le_abs_self ⟪x, y⟫)

private theorem choose_short_lift (x : V) {y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ x' : V, ‖x'‖ = 1 ∧ (∀ z : V, projectiveAngle x' z = projectiveAngle x z) ∧
      angle x' y = projectiveAngle x y := by
  by_cases h : 0 ≤ ⟪x, y⟫
  · exact ⟨x, hx, fun _ => rfl, by simp [projectiveAngle, angle, hx, hy, abs_of_nonneg h]⟩
  · refine ⟨-x, by simpa using hx, projectiveAngle_neg_left x, ?_⟩
    simp [projectiveAngle, angle, hx, hy, abs_of_neg (lt_of_not_ge h), inner_neg_left]

theorem projectiveAngle_triangle {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    projectiveAngle x z ≤ projectiveAngle x y + projectiveAngle y z := by
  obtain ⟨x', hx', hsx, hxy⟩ := choose_short_lift x hx hy
  obtain ⟨z', hz', hsz, hzy⟩ := choose_short_lift z hz hy
  calc
    projectiveAngle x z = projectiveAngle x' z' := by
      rw [hsx, projectiveAngle_comm x z', hsz, projectiveAngle_comm z x]
    _ ≤ angle x' z' := projectiveAngle_le_angle hx' hz'
    _ ≤ angle x' y + angle y z' := angle_le_angle_add_angle x' y z'
    _ = _ := by rw [hxy, angle_comm y z', hzy, projectiveAngle_comm z y]

/-- The unweighted squared-overlap defect written as a function of projective angle. -/
def defect (s : ℝ) : ℝ := Real.sin s ^ 2

theorem defect_projectiveAngle {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    defect (projectiveAngle x y) = 1 - ⟪x, y⟫ ^ 2 := by
  have hinner : |⟪x, y⟫| ≤ 1 := by simpa [hx, hy] using abs_real_inner_le_norm x y
  rw [defect, Real.sin_sq, projectiveAngle,
    Real.cos_arccos (by linarith [abs_nonneg ⟪x, y⟫]) hinner, sq_abs]

private theorem defect_strictMono : StrictMonoOn defect (Set.Icc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hp := Real.pi_pos
  have hsin := Real.strictMonoOn_sin
    (show x ∈ Set.Icc (- (Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hx.1], hx.2⟩)
    (show y ∈ Set.Icc (- (Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hy.1], hy.2⟩) hxy
  have hsinx := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
  exact pow_lt_pow_left₀ hsin hsinx (by decide)

private theorem split_le {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hL : 0 ≤ L) (hsum : L ≤ x + y) :
    ∃ x' y' : ℝ, 0 ≤ x' ∧ 0 ≤ y' ∧ x' ≤ x ∧ y' ≤ y ∧ x' + y' = L := by
  refine ⟨min x L, L - min x L, le_min hx hL, sub_nonneg.mpr (min_le_right _ _),
    min_le_left _ _, ?_, by ring⟩
  rcases le_total x L with h | h
  · rw [min_eq_left h]
    linarith
  · simpa [min_eq_right h] using hy

private theorem weighted_split_compare {x y x' y' l r : ℝ}
    (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hxx : x' ≤ x) (hyy : y' ≤ y)
    (hx : x ≤ Real.pi / 2) (hy : y ≤ Real.pi / 2) (hl : 0 < l) (hr : 0 < r) :
    l * defect x' + r * defect y' ≤ l * defect x + r * defect y ∧
      (x' + y' < x + y → l * defect x' + r * defect y' < l * defect x + r * defect y) := by
  have hxm : x ∈ Set.Icc 0 (Real.pi / 2) := ⟨hx'.trans hxx, hx⟩
  have hym : y ∈ Set.Icc 0 (Real.pi / 2) := ⟨hy'.trans hyy, hy⟩
  have hxm' : x' ∈ Set.Icc 0 (Real.pi / 2) := ⟨hx', hxx.trans hx⟩
  have hym' : y' ∈ Set.Icc 0 (Real.pi / 2) := ⟨hy', hyy.trans hy⟩
  have hl' := mul_le_mul_of_nonneg_left (defect_strictMono.monotoneOn hxm' hxm hxx) hl.le
  have hr' := mul_le_mul_of_nonneg_left (defect_strictMono.monotoneOn hym' hym hyy) hr.le
  refine ⟨add_le_add hl' hr', fun hsum => ?_⟩
  rcases lt_or_eq_of_le hxx with hlt | heq
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (defect_strictMono hxm' hxm hlt) hl) hr'
  · have hlt : y' < y := by linarith
    exact add_lt_add_of_le_of_lt hl' (mul_lt_mul_of_pos_left (defect_strictMono hym' hym hlt) hr)

/-- At fixed middle separation, strict slack in the pin triangle forces strict excess
    outer-face cost over an ordered split of the same pin separation. -/
theorem outer_face_comparison {A v w B : V} (hA : ‖A‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hB : ‖B‖ = 1) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hd : projectiveAngle v w ≤ projectiveAngle A B) :
    let x := projectiveAngle A v
    let d := projectiveAngle v w
    let y := projectiveAngle w B
    let δ := projectiveAngle A B
    ∃ x' y' : ℝ, 0 ≤ x' ∧ 0 ≤ y' ∧ x' + d + y' = δ ∧
      l * defect x' + r * defect y' ≤ l * defect x + r * defect y ∧
      (δ < x + d + y → l * defect x' + r * defect y' < l * defect x + r * defect y) := by
  dsimp only
  have h₁ := projectiveAngle_triangle hA hv hB
  have h₂ := projectiveAngle_triangle hv hw hB
  obtain ⟨x', y', hx', hy', hxx, hyy, hsum⟩ := split_le
    (projectiveAngle_nonneg A v) (projectiveAngle_nonneg w B)
    (sub_nonneg.mpr hd) (by linarith)
  obtain ⟨hle, hlt⟩ := weighted_split_compare hx' hy' hxx hyy
    (projectiveAngle_le_half_pi A v) (projectiveAngle_le_half_pi w B) hl hr
  exact ⟨x', y', hx', hy', by linarith, hle, fun h => hlt (by linarith)⟩


/-- Unit-circle parametrization in the pin plane. -/
def pinArc (e f : V) (s : ℝ) : V := Real.cos s • e + Real.sin s • f

private theorem inner_pinArc {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (s t : ℝ) :
    ⟪pinArc e f s, pinArc e f t⟫ = Real.cos (t - s) := by
  have hfe : ⟪f, e⟫ = 0 := by simpa only [real_inner_comm e f] using hef
  simp only [pinArc, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he, hf, hef, hfe, Real.cos_sub]
  ring

theorem norm_pinArc {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (s : ℝ) : ‖pinArc e f s‖ = 1 := by
  have h := inner_pinArc he hf hef s s
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  nlinarith [norm_nonneg (pinArc e f s)]

theorem projectiveAngle_pinArc {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) {s t : ℝ} (hst : s ≤ t) (hhalf : t - s ≤ Real.pi / 2) :
    projectiveAngle (pinArc e f s) (pinArc e f t) = t - s := by
  have hn := sub_nonneg.mpr hst
  have hp : t - s ≤ Real.pi := by linarith [Real.pi_pos]
  rw [projectiveAngle, inner_pinArc he hf hef,
    abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf⟩),
    Real.arccos_cos hn hp]

/-- The #3432 face order is f01, f02, f12, f13, f24. -/
def action (a b η l r : ℝ) (A B u v w : V) : ℝ :=
  (a * defect (projectiveAngle v u) + b * defect (projectiveAngle u w)) +
  η * defect (projectiveAngle v w) +
  (l * defect (projectiveAngle A v) + r * defect (projectiveAngle w B))

/-- Every triple has an ordered pin-arc competitor. The middle separation is
    preserved up to the pin separation and clamped there otherwise. -/
theorem action_pinArc_comparison {e f u v w : V}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {δ a b η l r : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ Real.pi / 2)
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η) (hl : 0 < l) (hr : 0 < r) :
    let q := pinArc e f
    let A := q 0
    let B := q δ
    let d := projectiveAngle v w
    ∃ tv tu tw : ℝ, 0 ≤ tv ∧ tv ≤ tu ∧ tu ≤ tw ∧ tw ≤ δ ∧
      tw - tv = min d δ ∧
      action a b η l r A B (q tu) (q tv) (q tw) ≤ action a b η l r A B u v w ∧
      ((δ < d ∨
        δ < projectiveAngle A v + d + projectiveAngle w B ∨
        d < projectiveAngle v u + projectiveAngle u w) →
        action a b η l r A B (q tu) (q tv) (q tw) < action a b η l r A B u v w) := by
  let q := pinArc e f
  let A := q 0
  let B := q δ
  let d := projectiveAngle v w
  let L := min d δ
  let x := projectiveAngle A v
  let y := projectiveAngle w B
  let s := projectiveAngle v u
  let t := projectiveAngle u w
  have hdist {p p' : ℝ} (h₀ : 0 ≤ p) (horder : p ≤ p') (hδ' : p' ≤ δ) :
      projectiveAngle (q p) (q p') = p' - p :=
    projectiveAngle_pinArc he hf hef horder (by linarith)
  have hAB : projectiveAngle A B = δ := by
    simpa [A, B] using hdist le_rfl hδ₀ le_rfl
  have hchain : δ ≤ x + d + y := by
    have h₁ := projectiveAngle_triangle (norm_pinArc he hf hef 0) hv (norm_pinArc he hf hef δ)
    have h₂ := projectiveAngle_triangle hv hw (norm_pinArc he hf hef δ)
    change projectiveAngle A B ≤ x + projectiveAngle v B at h₁
    change projectiveAngle v B ≤ d + y at h₂
    linarith
  have hL₀ : 0 ≤ L := le_min (projectiveAngle_nonneg v w) hδ₀
  have hLd : L ≤ d := min_le_left _ _
  have hLδ : L ≤ δ := min_le_right _ _
  have houter : δ - L ≤ x + y := by
    rcases le_total d δ with hd | hd
    · have hL : L = d := min_eq_left hd
      linarith
    · have hL : L = δ := min_eq_right hd
      linarith [projectiveAngle_nonneg A v, projectiveAngle_nonneg w B]
  obtain ⟨x', y', hx', hy', hxx, hyy, hxy⟩ := split_le
    (projectiveAngle_nonneg A v) (projectiveAngle_nonneg w B) (sub_nonneg.mpr hLδ) houter
  obtain ⟨s', t', hs', ht', hss, htt, hst⟩ := split_le
    (projectiveAngle_nonneg v u) (projectiveAngle_nonneg u w) hL₀
    (hLd.trans (projectiveAngle_triangle hv hu hw))
  obtain ⟨hle₁, hlt₁⟩ := weighted_split_compare hs' ht' hss htt
    (projectiveAngle_le_half_pi v u) (projectiveAngle_le_half_pi u w) ha hb
  obtain ⟨hle₂, hlt₂⟩ := weighted_split_compare hx' hy' hxx hyy
    (projectiveAngle_le_half_pi A v) (projectiveAngle_le_half_pi w B) hl hr
  have hcouple := mul_le_mul_of_nonneg_left (defect_strictMono.monotoneOn
    (show L ∈ Set.Icc 0 (Real.pi / 2) from ⟨hL₀, hLδ.trans hδ⟩)
    (show d ∈ Set.Icc 0 (Real.pi / 2) from
      ⟨projectiveAngle_nonneg v w, projectiveAngle_le_half_pi v w⟩) hLd) hη
  have htvtu : x' ≤ x' + s' := by linarith
  have htutw : x' + s' ≤ x' + L := by linarith
  have htwδ : x' + L ≤ δ := by linarith
  have hrewrite : action a b η l r A B (q (x' + s')) (q x') (q (x' + L)) =
      (a * defect s' + b * defect t') + η * defect L + (l * defect x' + r * defect y') := by
    change action a b η l r (q 0) (q δ) _ _ _ = _
    rw [action, hdist hx' htvtu (htutw.trans htwδ),
      hdist (hx'.trans htvtu) htutw htwδ, hdist hx' (htvtu.trans htutw) htwδ,
      hdist le_rfl hx' ((htvtu.trans htutw).trans htwδ),
      hdist (hx'.trans (htvtu.trans htutw)) htwδ le_rfl]
    rw [show x' + s' - x' = s' by ring, show x' + L - (x' + s') = t' by linarith,
      show x' + L - x' = L by ring, sub_zero, show δ - (x' + L) = y' by linarith]
  refine ⟨x', x' + s', x' + L, hx', htvtu, htutw, htwδ, by ring, ?_, ?_⟩
  · change action a b η l r A B _ _ _ ≤ _
    rw [hrewrite]
    exact add_le_add (add_le_add hle₁ hcouple) hle₂
  · change _ → action a b η l r A B _ _ _ < _
    rw [hrewrite]
    intro h
    rcases lt_or_ge δ d with hlarge | hsmall
    · have hL : L = δ := min_eq_right hlarge.le
      have htri : d ≤ s + t := projectiveAngle_triangle hv hu hw
      exact add_lt_add_of_lt_of_le
        (add_lt_add_of_lt_of_le (hlt₁ (by linarith)) hcouple) hle₂
    · have hL : L = d := min_eq_left hsmall
      rcases h with hbad | houterslack | hinnerslack
      · exact (not_lt_of_ge hsmall hbad).elim
      · exact add_lt_add_of_le_of_lt (add_le_add hle₁ hcouple) (hlt₂ (by linarith))
      · exact add_lt_add_of_lt_of_le
          (add_lt_add_of_lt_of_le (hlt₁ (by linarith)) hcouple) hle₂


/-- The two short lifts in #3432 are the endpoints of a pin arc of length
    `arccos (7/25)` in the plane of the orthonormal directions `I, J`. -/
theorem pins3432_on_arc {I J : V} (hI : ‖I‖ = 1) (hJ : ‖J‖ = 1) (hIJ : ⟪I, J⟫ = 0) :
    let δ := Real.arccos (7 / 25)
    let A := (3 / 5 : ℝ) • I + (4 / 5 : ℝ) • J
    let B := (-3 / 5 : ℝ) • I + (4 / 5 : ℝ) • J
    let f := (-4 / 5 : ℝ) • I + (3 / 5 : ℝ) • J
    0 < δ ∧ δ < Real.pi / 2 ∧ ‖A‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪A, f⟫ = 0 ∧
      pinArc A f 0 = A ∧ pinArc A f δ = B := by
  dsimp only
  have hJI : ⟪J, I⟫ = 0 := by simpa only [real_inner_comm I J] using hIJ
  have hInner (a b c d : ℝ) : ⟪a • I + b • J, c • I + d • J⟫ = a * c + b * d := by
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hI, hJ, hIJ, hJI, mul_comm]
  have hcos : Real.cos (Real.arccos (7 / 25)) = 7 / 25 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin (Real.arccos (7 / 25)) = 24 / 25 := by
    rw [Real.sin_arccos, ← Real.sqrt_sq (show (0 : ℝ) ≤ 24 / 25 by norm_num)]
    congr 1
    norm_num
  have hA := hInner (3 / 5) (4 / 5) (3 / 5) (4 / 5)
  have hf := hInner (-4 / 5) (3 / 5) (-4 / 5) (3 / 5)
  rw [real_inner_self_eq_norm_sq] at hA hf
  refine ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi_div_two.mpr (by norm_num),
    ?_, ?_, ?_, by simp [pinArc], ?_⟩
  · nlinarith [norm_nonneg ((3 / 5 : ℝ) • I + (4 / 5 : ℝ) • J)]
  · nlinarith [norm_nonneg ((-4 / 5 : ℝ) • I + (3 / 5 : ℝ) • J)]
  · rw [hInner]
    norm_num
  · rw [pinArc, hcos, hsin]
    simp only [smul_add, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    norm_num

end
end PositiveWeightComparison
