/- GID: D5/S3/QuantumBounds/AnisotropicCHSHRotation
   generality: I
   mirror-B: D5/B/S3/QuantumBounds/AnisotropicCHSHRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact projective CHSH rotation probability for fixed planar Alice settings. -/

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.QuantumBounds.AnisotropicCHSHRotation

open Real Set Function MeasureTheory

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev ProjectiveAngle := AddCircle π

local instance : Fact (0 < π) := ⟨pi_pos⟩

/-- The squared Euclidean length of a planar pair. -/
def lengthSq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

private def det (p q : Plane) : ℝ := p.1 * q.2 - p.2 * q.1

/-- The pair Tᵀ e(γ) for a tensor with rows rowZ and rowX, in (Z, X) order. -/
def transformedDirection (rowZ rowX : Plane) (γ : ℝ) : Plane :=
  (rowZ.1 * cos γ + rowX.1 * sin γ, rowZ.2 * cos γ + rowX.2 * sin γ)

/-- The correlator with Bob pointing at angle θ. -/
def correlator (p : Plane) (θ : ℝ) : ℝ := p.1 * cos θ + p.2 * sin θ

/-- The two single-minus scores whose negated correlator is in the row for q. -/
def score (p q : Plane) (β θ ε : ℝ) : ℝ :=
  correlator p θ + correlator p (θ + β) +
    ε * (correlator q θ - correlator q (θ + β))

/-- The maximum magnitude among the four single-minus CHSH scores. -/
def maxScore (p q : Plane) (β θ : ℝ) : ℝ :=
  max (max |score p q β θ 1| |score p q β θ (-1)|)
    (max |score q p β θ 1| |score q p β θ (-1)|)

/-- Strict violation on the projective circle, expressed using a real representative. -/
def violationSet (p q : Plane) (β : ℝ) : Set ProjectiveAngle :=
  (fun θ : ℝ => (θ : ProjectiveAngle)) '' {θ | 2 < maxScore p q β θ}

/-- The larger squared quarter-amplitude in the pair with the p row summed.
Interchanging p and q gives the amplitude for the other pair. -/
def amplitudeSq (p q : Plane) (β : ℝ) : ℝ :=
  cos (β / 2) ^ 2 * lengthSq p + sin (β / 2) ^ 2 * lengthSq q +
    |sin β| * |det p q|

/-- The half-width, with zero width at the threshold and below. -/
def halfWidth (z : ℝ) : ℝ :=
  if 1 < z then arccos (1 / sqrt z) else 0

private def dominantSign (p q : Plane) (β : ℝ) : ℝ :=
  if 0 ≤ sin β * det p q then -1 else 1

private def coefficients (p q : Plane) (β ε : ℝ) : Plane :=
  (cos (β / 2) * p.1 - ε * sin (β / 2) * q.2,
    cos (β / 2) * p.2 + ε * sin (β / 2) * q.1)

private def phase (v : Plane) : ℝ := Complex.arg ⟨v.1, v.2⟩

/-- The strict arc belonging to the larger member of the p-row score pair.
A radius of zero gives the empty set. -/
def arc (p q : Plane) (β : ℝ) : Set ProjectiveAngle :=
  Metric.ball ((phase (coefficients p q β (dominantSign p q β)) - β / 2 : ℝ) :
    ProjectiveAngle) (halfWidth (amplitudeSq p q β))

private theorem score_eq (p q : Plane) (β θ ε : ℝ) :
    score p q β θ ε = 2 * correlator (coefficients p q β ε) (θ + β / 2) := by
  let t := θ + β / 2
  have h₀ : θ = t - β / 2 := by dsimp [t]; ring
  have h₁ : θ + β = t + β / 2 := by dsimp [t]; ring
  change correlator p θ + correlator p (θ + β) +
    ε * (correlator q θ - correlator q (θ + β)) = 2 * correlator (coefficients p q β ε) t
  rw [h₁, h₀]
  simp only [correlator, coefficients, cos_add, cos_sub, sin_add, sin_sub]
  ring

private theorem lengthSq_coefficients (p q : Plane) (β ε : ℝ) (hε : ε ^ 2 = 1) :
    lengthSq (coefficients p q β ε) =
      cos (β / 2) ^ 2 * lengthSq p + sin (β / 2) ^ 2 * lengthSq q -
        ε * (sin β * det p q) := by
  have hs := sin_two_mul (β / 2)
  rw [show 2 * (β / 2) = β by ring] at hs
  simp only [lengthSq, coefficients, det, hs]
  ring_nf
  rw [hε]
  ring

private theorem dominantSign_cases (p q : Plane) (β : ℝ) :
    dominantSign p q β = 1 ∨ dominantSign p q β = -1 := by
  unfold dominantSign
  split <;> simp

private theorem lengthSq_dominant (p q : Plane) (β : ℝ) :
    lengthSq (coefficients p q β (dominantSign p q β)) = amplitudeSq p q β := by
  rw [lengthSq_coefficients _ _ _ _ (by rcases dominantSign_cases p q β with h | h <;> simp [h])]
  rw [amplitudeSq, ← abs_mul]
  unfold dominantSign
  split_ifs with h
  · rw [abs_of_nonneg h]
    ring
  · rw [abs_of_neg (lt_of_not_ge h)]
    ring

private theorem lengthSq_smaller {p q : Plane} (hp : lengthSq p ≤ 1)
    (hq : lengthSq q ≤ 1) (β : ℝ) :
    lengthSq (coefficients p q β (-dominantSign p q β)) ≤ 1 := by
  rw [lengthSq_coefficients _ _ _ _ (by rcases dominantSign_cases p q β with h | h <;> simp [h])]
  have hc := mul_le_mul_of_nonneg_left hp (sq_nonneg (cos (β / 2)))
  have hs := mul_le_mul_of_nonneg_left hq (sq_nonneg (sin (β / 2)))
  have hsum := sin_sq_add_cos_sq (β / 2)
  unfold dominantSign
  split_ifs with h
  · simp only [neg_neg, one_mul]
    linarith
  · simp only [neg_mul, one_mul]
    linarith [le_of_not_ge h]

private theorem correlator_bound {v : Plane} (hv : lengthSq v ≤ 1) (θ : ℝ) :
    |correlator v θ| ≤ 1 := by
  have h : correlator v θ ^ 2 + (v.1 * sin θ - v.2 * cos θ) ^ 2 = lengthSq v := by
    unfold correlator lengthSq
    linear_combination (v.1 ^ 2 + v.2 ^ 2) * sin_sq_add_cos_sq θ
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  linarith [sq_nonneg (v.1 * sin θ - v.2 * cos θ)]

private theorem scores_exclusive {a b u v ε η : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1) :
    ¬ (2 < |a + b + ε * (u - v)| ∧ 2 < |u + v + η * (a - b)|) := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  let A := a + b + ε * (u - v)
  let B := u + v + η * (a - b)
  have hsum : -4 ≤ A + B ∧ A + B ≤ 4 := by
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
      dsimp [A, B] <;> constructor <;> linarith
  have hdiff : -4 ≤ A - B ∧ A - B ≤ 4 := by
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
      dsimp [A, B] <;> constructor <;> linarith
  intro h
  change 2 < |A| ∧ 2 < |B| at h
  rcases lt_abs.mp h.1 with hA | hA <;> rcases lt_abs.mp h.2 with hB | hB
  · linarith [hsum.2]
  · linarith [hdiff.2]
  · linarith [hdiff.1]
  · linarith [hsum.1]

private theorem maxScore_violation_iff {p q : Plane} (hp : lengthSq p ≤ 1)
    (hq : lengthSq q ≤ 1) (β θ : ℝ) :
    2 < maxScore p q β θ ↔
      2 < |score p q β θ (dominantSign p q β)| ∨
      2 < |score q p β θ (dominantSign q p β)| := by
  have smaller {x y : Plane} (hx : lengthSq x ≤ 1) (hy : lengthSq y ≤ 1) :
      |score x y β θ (-dominantSign x y β)| ≤ 2 := by
    rw [score_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [correlator_bound (lengthSq_smaller hx hy β) (θ + β / 2)]
  have pair (x y : Plane) (hx : lengthSq x ≤ 1) (hy : lengthSq y ≤ 1) :
      2 < max |score x y β θ 1| |score x y β θ (-1)| ↔
        2 < |score x y β θ (dominantSign x y β)| := by
    have h := smaller hx hy
    rw [lt_max_iff]
    rcases dominantSign_cases x y β with hsign | hsign
    · rw [hsign] at h ⊢
      simp [not_lt_of_ge h]
    · rw [hsign, neg_neg] at h
      rw [hsign]
      simp [not_lt_of_ge h]
  rw [maxScore, lt_max_iff, pair p q hp hq, pair q p hq hp]

private theorem correlator_phase (v : Plane) (θ : ℝ) :
    correlator v θ = sqrt (lengthSq v) * cos (θ - phase v) := by
  let z : ℂ := ⟨v.1, v.2⟩
  have hz : ‖z‖ = sqrt (lengthSq v) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    unfold lengthSq
    dsimp [z]
    ring_nf
  have hx := Complex.norm_mul_cos_arg z
  have hy := Complex.norm_mul_sin_arg z
  change ‖z‖ * cos (phase v) = v.1 at hx
  change ‖z‖ * sin (phase v) = v.2 at hy
  rw [← hz, correlator, ← hx, ← hy, cos_sub]
  ring

private theorem abs_cos_projective (x : ℝ) :
    |cos x| = cos ‖(x : ProjectiveAngle)‖ := by
  have hperiod : Periodic (fun t : ℝ => |cos t|) π := by
    intro t
    simp [cos_add_pi]
  let k := round (π⁻¹ * x)
  have hrepr : |cos (x - (k : ℝ) * π)| = |cos x| := by
    simpa [sub_eq_add_neg, zsmul_eq_mul] using (hperiod.zsmul (-k)) x
  rw [AddCircle.norm_eq]
  change |cos x| = cos |x - (k : ℝ) * π|
  rw [← hrepr, cos_abs]
  have hnorm := AddCircle.norm_le_half_period π (x := (x : ProjectiveAngle)) pi_ne_zero
  rw [AddCircle.norm_eq, abs_of_pos pi_pos] at hnorm
  exact abs_of_nonneg (cos_nonneg_of_mem_Icc (abs_le.mp hnorm))

private theorem halfWidth_pos {z : ℝ} (hz : 1 < z) : 0 < halfWidth z := by
  have hr : 1 < sqrt z := (lt_sqrt (by norm_num)).2 (by simpa using hz)
  rw [halfWidth, ite_eq_left hz]
  exact arccos_pos.2 ((div_lt_one (by linarith)).2 hr)

private theorem halfWidth_lt_half_period (z : ℝ) : halfWidth z < π / 2 := by
  by_cases hz : 1 < z
  · rw [halfWidth, ite_eq_left hz, arccos_lt_pi_div_two]
    positivity
  · rw [halfWidth, ite_eq_right hz]
    positivity

private theorem mem_arc_iff (p q : Plane) (β θ : ℝ) :
    (θ : ProjectiveAngle) ∈ arc p q β ↔ 2 < |score p q β θ (dominantSign p q β)| := by
  let v := coefficients p q β (dominantSign p q β)
  let x := θ + β / 2 - phase v
  let z := amplitudeSq p q β
  have hh : lengthSq v = z := lengthSq_dominant p q β
  have hdist : dist (θ : ProjectiveAngle) ((phase v - β / 2 : ℝ) : ProjectiveAngle) =
      ‖(x : ProjectiveAngle)‖ := by
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    congr 2
    dsimp [x]
    ring
  change dist (θ : ProjectiveAngle) ((phase v - β / 2 : ℝ) : ProjectiveAngle) < halfWidth z ↔ _
  rw [hdist, score_eq, correlator_phase, hh, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sqrt_nonneg z)]
  change ‖(x : ProjectiveAngle)‖ < halfWidth z ↔ 2 < 2 * (sqrt z * |cos x|)
  by_cases hz : 1 < z
  · have hr : 1 < sqrt z := (lt_sqrt (by norm_num)).2 (by simpa using hz)
    have ht : 1 / sqrt z ∈ Icc (-1 : ℝ) 1 :=
      ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity),
        (div_le_one (by linarith)).2 hr.le⟩
    have hcos : cos (halfWidth z) = 1 / sqrt z := by
      rw [halfWidth, ite_eq_left hz, cos_arccos ht.1 ht.2]
    have hnorm := AddCircle.norm_le_half_period π (x := (x : ProjectiveAngle)) pi_ne_zero
    rw [abs_of_pos pi_pos] at hnorm
    have harg : ‖(x : ProjectiveAngle)‖ ∈ Icc (0 : ℝ) π :=
      ⟨norm_nonneg _, by linarith [pi_pos]⟩
    have hwidth : halfWidth z ∈ Icc (0 : ℝ) π :=
      ⟨(halfWidth_pos hz).le, by linarith [halfWidth_lt_half_period z, pi_pos]⟩
    have hlt : ‖(x : ProjectiveAngle)‖ < halfWidth z ↔
        cos (halfWidth z) < cos ‖(x : ProjectiveAngle)‖ := by
      constructor
      · exact strictAntiOn_cos harg hwidth
      · intro h
        by_contra! hn
        exact h.not_ge (cos_le_cos_of_nonneg_of_le_pi hwidth.1 harg.2 hn)
    rw [abs_cos_projective, hlt, hcos, div_lt_iff₀ (by linarith : 0 < sqrt z)]
    constructor <;> intro h <;> linarith only [h, mul_comm (cos ‖(x : ProjectiveAngle)‖) (sqrt z)]
  · rw [halfWidth, ite_eq_right hz]
    have hr : sqrt z ≤ 1 := (sqrt_le_iff).2 ⟨zero_le_one, by simpa using le_of_not_gt hz⟩
    have hm := mul_le_mul_of_nonneg_left (abs_cos_le_one x) (sqrt_nonneg z)
    exact iff_of_false (not_lt_of_ge (norm_nonneg _)) (by linarith)

private theorem volume_arc (p q : Plane) (β : ℝ) :
    volume (arc p q β) = ENNReal.ofReal (2 * halfWidth (amplitudeSq p q β)) := by
  unfold arc
  rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
    min_eq_right (by linarith [halfWidth_lt_half_period (amplitudeSq p q β)])]

private theorem arc_nonempty_iff (p q : Plane) (β : ℝ) :
    (arc p q β).Nonempty ↔ 1 < amplitudeSq p q β := by
  unfold arc
  rw [Metric.nonempty_ball]
  by_cases h : 1 < amplitudeSq p q β
  · exact iff_of_true (halfWidth_pos h) h
  · simp [halfWidth, h]

/-- For fixed transformed Alice settings and uniform projective Bob rotation, the
strict violation set is the union of two disjoint open arcs. Each arc is nonempty
exactly when its squared quarter-amplitude exceeds one. -/
theorem rotation_law {p q : Plane} (β : ℝ) (hp : lengthSq p ≤ 1) (hq : lengthSq q ≤ 1) :
    let event := violationSet p q β
    event = arc p q β ∪ arc q p β ∧
    Disjoint (arc p q β) (arc q p β) ∧
    ((arc p q β).Nonempty ↔ 1 < amplitudeSq p q β) ∧
    ((arc q p β).Nonempty ↔ 1 < amplitudeSq q p β) ∧
    (volume event).toReal / π =
      2 / π * (halfWidth (amplitudeSq p q β) + halfWidth (amplitudeSq q p β)) ∧
    (∀ θ : ℝ, (θ : ProjectiveAngle) ∈ event ↔ 2 < maxScore p q β θ) := by
  dsimp only
  have hset : violationSet p q β = arc p q β ∪ arc q p β := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ((maxScore_violation_iff hp hq β θ).mp hθ).imp
        (mem_arc_iff p q β θ).mpr (mem_arc_iff q p β θ).mpr
    · intro hx
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨θ, (maxScore_violation_iff hp hq β θ).mpr
        (hx.imp (mem_arc_iff p q β θ).mp (mem_arc_iff q p β θ).mp), rfl⟩
  have hd : Disjoint (arc p q β) (arc q p β) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact scores_exclusive (correlator_bound hp θ) (correlator_bound hp (θ + β))
      (correlator_bound hq θ) (correlator_bound hq (θ + β))
      (dominantSign_cases p q β) (dominantSign_cases q p β)
      ⟨(mem_arc_iff p q β θ).mp hx, (mem_arc_iff q p β θ).mp hy⟩
  refine ⟨hset, hd, arc_nonempty_iff p q β, arc_nonempty_iff q p β, ?_, ?_⟩
  · have hn (z : ℝ) : 0 ≤ halfWidth z := by
      unfold halfWidth
      split <;> simp [arccos_nonneg]
    rw [hset, measure_union hd Metric.isOpen_ball.measurableSet, volume_arc, volume_arc,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two (hn _)) (mul_nonneg zero_le_two (hn _)),
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg zero_le_two (hn _)) (mul_nonneg zero_le_two (hn _)))]
    ring
  · intro θ
    rw [hset, mem_union, mem_arc_iff, mem_arc_iff, maxScore_violation_iff hp hq]

/-- Orthogonal openings for both parties give a common squared quarter-amplitude
independent of Alice's absolute orientation. The rows of the planar tensor are
in (Z, X) order. The singular-value form uses the Frobenius and determinant identities. -/
theorem orthogonal_openings (γ : ℝ) (tensor : Plane × Plane) :
    let p := transformedDirection tensor.1 tensor.2 γ
    let q := transformedDirection tensor.1 tensor.2 (γ + π / 2)
    let u := amplitudeSq p q (π / 2)
    let v := amplitudeSq q p (π / 2)
    let frobeniusSq := lengthSq tensor.1 + lengthSq tensor.2
    let absDet := |tensor.1.1 * tensor.2.2 - tensor.1.2 * tensor.2.1|
    u = frobeniusSq / 2 + absDet ∧ v = frobeniusSq / 2 + absDet ∧
    (∀ s₁ s₂ : ℝ, frobeniusSq = s₁ ^ 2 + s₂ ^ 2 → absDet = s₁ * s₂ →
      u = (s₁ + s₂) ^ 2 / 2 ∧ v = (s₁ + s₂) ^ 2 / 2) := by
  dsimp only
  let p := transformedDirection tensor.1 tensor.2 γ
  let q := transformedDirection tensor.1 tensor.2 (γ + π / 2)
  have hlength : lengthSq p + lengthSq q = lengthSq tensor.1 + lengthSq tensor.2 := by
    simp only [p, q, lengthSq, transformedDirection, cos_add_pi_div_two, sin_add_pi_div_two]
    linear_combination (tensor.1.1 ^ 2 + tensor.1.2 ^ 2 + (tensor.2.1 ^ 2 + tensor.2.2 ^ 2)) *
      sin_sq_add_cos_sq γ
  have hdet : det p q = det tensor.1 tensor.2 := by
    simp only [p, q, det, transformedDirection, cos_add_pi_div_two, sin_add_pi_div_two]
    linear_combination (tensor.1.1 * tensor.2.2 - tensor.1.2 * tensor.2.1) *
      sin_sq_add_cos_sq γ
  have hswap : det q p = -det p q := by unfold det; ring
  have htrig : cos (π / 4) ^ 2 = 1 / 2 ∧ sin (π / 4) ^ 2 = 1 / 2 := by
    rw [cos_pi_div_four, sin_pi_div_four]
    have hs := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    constructor <;> nlinarith only [hs]
  change amplitudeSq p q (π / 2) = _ ∧ amplitudeSq q p (π / 2) = _ ∧ _
  have hu : amplitudeSq p q (π / 2) =
      (lengthSq tensor.1 + lengthSq tensor.2) / 2 + |det tensor.1 tensor.2| := by
    simp only [amplitudeSq, show (π / 2) / 2 = π / 4 by ring, htrig.1, htrig.2,
      sin_pi_div_two, abs_one, one_mul, hdet]
    linarith only [hlength]
  have hv : amplitudeSq q p (π / 2) = amplitudeSq p q (π / 2) := by
    simp only [amplitudeSq, show (π / 2) / 2 = π / 4 by ring, htrig.1, htrig.2, hswap, abs_neg]
    ring
  refine ⟨hu, hv.trans hu, ?_⟩
  intro s₁ s₂ hsum hprod
  rw [hv, hu, hsum]
  change |det tensor.1 tensor.2| = s₁ * s₂ at hprod
  rw [hprod]
  constructor <;> ring

/-- The transformed direction for the example tensor diag(1, 1/2). -/
def exampleDirection (γ : ℝ) : Plane :=
  transformedDirection (1, 0) (0, 1 / 2) γ

/-- The ordered squared quarter-amplitudes with both openings equal to π/3. -/
def exampleAmplitudes (γ : ℝ) : Plane :=
  let p := exampleDirection γ
  let q := exampleDirection (γ + π / 3)
  (amplitudeSq p q (π / 3), amplitudeSq q p (π / 3))

private theorem example_lengthSq (γ : ℝ) : lengthSq (exampleDirection γ) ≤ 1 := by
  simp only [exampleDirection, transformedDirection, one_mul, zero_mul, zero_add, add_zero, lengthSq]
  nlinarith [sin_sq_add_cos_sq γ, sq_nonneg (sin γ)]

private theorem example_amplitudes_formula (γ : ℝ) :
    exampleAmplitudes γ =
      (3 / 4 * lengthSq (exampleDirection γ) +
        1 / 4 * lengthSq (exampleDirection (γ + π / 3)) + 3 / 8,
       3 / 4 * lengthSq (exampleDirection (γ + π / 3)) +
        1 / 4 * lengthSq (exampleDirection γ) + 3 / 8) := by
  have hdet : det (exampleDirection γ) (exampleDirection (γ + π / 3)) = sin (π / 3) / 2 := by
    simp only [det, exampleDirection, transformedDirection, one_mul, zero_mul, zero_add,
      add_zero, sin_add, cos_add]
    linear_combination (sin (π / 3) / 2) * sin_sq_add_cos_sq γ
  have hdet' : det (exampleDirection (γ + π / 3)) (exampleDirection γ) = -(sin (π / 3) / 2) := by
    rw [← hdet]
    unfold det
    ring
  have hs : 0 ≤ sin (π / 3) := by rw [sin_pi_div_three]; positivity
  have hadd : |sin (π / 3)| * |sin (π / 3) / 2| = 3 / 8 := by
    rw [abs_of_nonneg hs, abs_of_nonneg (by positivity)]
    nlinarith [sq_sin_pi_div_three]
  simp only [exampleAmplitudes, amplitudeSq, hdet, hdet', abs_neg, hadd,
    show (π / 3) / 2 = π / 6 by ring, sq_cos_pi_div_six, sin_pi_div_six]
  norm_num

/-- For diag(1, 1/2) with both openings π/3, the two squared quarter-amplitudes
and the strict arc law hold for every absolute orientation of Alice's pair. -/
theorem diagonal_pi_div_three (γ : ℝ) :
    let amplitudes := exampleAmplitudes γ
    let p := exampleDirection γ
    let q := exampleDirection (γ + π / 3)
    let β := π / 3
    let u := 3 / 4 * lengthSq p + 1 / 4 * lengthSq q + 3 / 8
    let v := 3 / 4 * lengthSq q + 1 / 4 * lengthSq p + 3 / 8
    amplitudes = (u, v) ∧
    violationSet p q β = arc p q β ∪ arc q p β ∧
    Disjoint (arc p q β) (arc q p β) ∧
    ((arc p q β).Nonempty ↔ 1 < u) ∧
    ((arc q p β).Nonempty ↔ 1 < v) ∧
    (volume (violationSet p q β)).toReal / π = 2 / π * (halfWidth u + halfWidth v) ∧
    (∀ θ : ℝ, (θ : ProjectiveAngle) ∈ violationSet p q β ↔ 2 < maxScore p q β θ) := by
  dsimp only
  have hpair := example_amplitudes_formula γ
  have hU := congrArg Prod.fst hpair
  have hV := congrArg Prod.snd hpair
  change amplitudeSq _ _ _ = _ at hU
  change amplitudeSq _ _ _ = _ at hV
  obtain ⟨hset, hd, hu, hv, hvol, hmem⟩ :=
    rotation_law (π / 3) (example_lengthSq γ) (example_lengthSq (γ + π / 3))
  rw [hU] at hu hvol
  rw [hV] at hv hvol
  exact ⟨hpair, hset, hd, hu, hv, hvol, hmem⟩

example :
    exampleAmplitudes (-(π / 6)) = (19 / 16, 19 / 16) ∧
    exampleAmplitudes 0 = (79 / 64, 61 / 64) ∧
    exampleAmplitudes (π / 3) = (13 / 16, 13 / 16) := by
  have hz : lengthSq (exampleDirection (π / 6)) = 13 / 16 := by
    simp only [exampleDirection, transformedDirection, one_mul, zero_mul, zero_add,
      add_zero, lengthSq, sq_cos_pi_div_six, sin_pi_div_six]
    norm_num
  have hmid : lengthSq (exampleDirection (π / 3)) = 7 / 16 := by
    simp only [exampleDirection, transformedDirection, one_mul, zero_mul, zero_add,
      add_zero, lengthSq, cos_pi_div_three, mul_pow, sq_sin_pi_div_three]
    norm_num
  have hx : lengthSq (exampleDirection (π / 3 + π / 3)) = 7 / 16 := by
    rw [show π / 3 + π / 3 = π - π / 3 by ring]
    simpa [exampleDirection, transformedDirection, lengthSq, cos_pi_sub, sin_pi_sub] using hmid
  have hneg : lengthSq (exampleDirection (-(π / 6))) = 13 / 16 := by
    simpa [exampleDirection, transformedDirection, lengthSq, cos_neg, sin_neg] using hz
  refine ⟨?_, ?_, ?_⟩
  · rw [(diagonal_pi_div_three (-(π / 6))).1,
      show -(π / 6) + π / 3 = π / 6 by ring, hz, hneg]
    norm_num
  · have hzero : lengthSq (exampleDirection 0) = 1 := by
      norm_num [exampleDirection, transformedDirection, lengthSq]
    rw [(diagonal_pi_div_three 0).1, zero_add, hzero, hmid]
    norm_num
  · rw [(diagonal_pi_div_three (π / 3)).1, hmid, hx]
    norm_num

end

end D5.S3.QuantumBounds.AnisotropicCHSHRotation
