/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First contact and the clipped CHSH volume in the Bell tetrahedron. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.TetrahedronTail

/-! First clipping of the CHSH sublevel solid under normalized tetrahedral volume. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory Filter
open scoped ENNReal Topology Function

/-- The intersection of the three pairwise cylinders in correlation space. -/
def cylinderSolid (b : ℝ) : Set Triple :=
  {p | scoreSq p.1 p.2.1 p.2.2 ≤ b ^ 2}

/-- The cumulative law of half the optimized spin CHSH score. -/
noncomputable def volumeCDF (b : ℝ) : ℝ := 1 - volumeTail b

/-- The volume of the sublevel solid outside the physical tetrahedron, normalized by its volume. -/
noncomputable def clippingLoss (b : ℝ) : ℝ :=
  volume.real (cylinderSolid b \ tetrahedron) / volume.real tetrahedron

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := by positivity

private theorem one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

private theorem cutoff_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ cutoff b :=
  div_nonneg hb sqrt_two_pos.le

private theorem cutoff_le {b : ℝ} (hb : 0 ≤ b) : cutoff b ≤ b := by
  unfold cutoff
  exact (div_le_iff₀ sqrt_two_pos).2 (le_mul_of_one_le_right hb one_lt_sqrt_two.le)

private theorem cutoff_contact (b : ℝ) :
    1 / 3 ≤ cutoff b ↔ Real.sqrt 2 / 3 ≤ b := by
  rw [cutoff, le_div_iff₀ sqrt_two_pos]
  ring_nf

private theorem solid_mem (b x y z : ℝ) :
    (x, y, z) ∈ cylinderSolid b ↔
      x ^ 2 + y ^ 2 ≤ b ^ 2 ∧ x ^ 2 + z ^ 2 ≤ b ^ 2 ∧ y ^ 2 + z ^ 2 ≤ b ^ 2 := by
  simp [cylinderSolid, scoreSq]

private theorem solid_measurable (b : ℝ) : MeasurableSet (cylinderSolid b) :=
  measurableSet_le (show Measurable (fun p : Triple => scoreSq p.1 p.2.1 p.2.2) by
    unfold scoreSq
    fun_prop) measurable_const

private theorem pair_bound {b x y : ℝ} (hb : 0 ≤ b) (h : x ^ 2 + y ^ 2 ≤ b ^ 2) :
    x + y ≤ 2 * cutoff b := by
  by_contra! hlt
  have hc := cutoff_nonneg hb
  have hs := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * cutoff b) (by linarith : 0 ≤ x+y)).2 hlt
  nlinarith [cutoff_sq b, sq_nonneg (x-y)]

/-- First contact of the pairwise cylinder solid with the four physical faces. -/
theorem cylinderSolid_subset_tetrahedron_iff {b : ℝ} (hb : 0 ≤ b) :
    cylinderSolid b ⊆ tetrahedron ↔ b ≤ Real.sqrt 2 / 3 := by
  constructor
  · intro h
    have hdiag : (cutoff b, cutoff b, cutoff b) ∈ cylinderSolid b := by
      rw [solid_mem]
      have hs := cutoff_sq b
      exact ⟨by linarith, by linarith, by linarith⟩
    have hf := (physical_iff _ _ _).mp (h hdiag)
    unfold cutoff at hf
    have hle : b / Real.sqrt 2 ≤ 1 / 3 := by linarith [hf.2.2.2]
    have he := (div_le_iff₀ sqrt_two_pos).1 hle
    linarith
  · intro h
    have hc : cutoff b ≤ 1/3 := (div_le_iff₀ sqrt_two_pos).2 (by linarith)
    rintro ⟨x, y, z⟩ hp
    obtain ⟨hxy, hxz, hyz⟩ := (solid_mem ..).1 hp
    change physical x y z
    rw [physical_iff]
    have hpair (a d : ℝ) (had : a ^ 2 + d ^ 2 ≤ b ^ 2) := pair_bound hb had
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [hpair (-x) y (by simpa), hpair (-x) (-z) (by simpa), hpair y (-z) (by simpa)]
    · linarith [hpair x (-y) (by simpa), hpair x (-z) (by simpa), hpair (-y) (-z) (by simpa)]
    · linarith [hpair (-x) (-y) (by simpa), hpair (-x) z (by simpa), hpair (-y) z (by simpa)]
    · linarith [hpair x y hxy, hpair x z hxz, hpair y z hyz]

private def cube (c : ℝ) : Set Triple :=
  Icc (-c) c ×ˢ (Icc (-c) c ×ˢ Icc (-c) c)

private theorem cube_mem (c x y z : ℝ) :
    (x, y, z) ∈ cube c ↔ |x| ≤ c ∧ |y| ≤ c ∧ |z| ≤ c := by
  simp [cube, abs_le]
  tauto

private theorem solid_coord {b x y z : ℝ} (hb : 0 ≤ b) (h : (x, y, z) ∈ cylinderSolid b) :
    |x| ≤ b ∧ |y| ≤ b ∧ |z| ≤ b := by
  obtain ⟨hxy, hxz, hyz⟩ := (solid_mem ..).1 h
  have aux (t : ℝ) (ht : t^2 ≤ b^2) : |t| ≤ b :=
    (sq_le_sq₀ (abs_nonneg t) hb).1 (by simpa only [sq_abs] using ht)
  exact ⟨aux x (by nlinarith), aux y (by nlinarith), aux z (by nlinarith)⟩

private theorem cube_subset (b : ℝ) : cube (cutoff b) ⊆ cylinderSolid b := by
  rintro ⟨x, y, z⟩ h
  rw [cube_mem] at h
  have hs (t : ℝ) (ht : |t| ≤ cutoff b) : t^2 ≤ cutoff b ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg t) ((abs_nonneg t).trans ht)).2 ht
  rw [solid_mem]
  exact ⟨by linarith [hs x h.1, hs y h.2.1, cutoff_sq b],
    by linarith [hs x h.1, hs z h.2.2, cutoff_sq b],
    by linarith [hs y h.2.1, hs z h.2.2, cutoff_sq b]⟩

private theorem only_one_large {b x y : ℝ} (hb : 0 ≤ b) (hxy : x ^ 2 + y ^ 2 ≤ b ^ 2)
    (hx : cutoff b < |x|) : |y| ≤ cutoff b := by
  by_contra! hy
  have hxs := (sq_lt_sq₀ (cutoff_nonneg hb) (abs_nonneg x)).2 hx
  have hys := (sq_lt_sq₀ (cutoff_nonneg hb) (abs_nonneg y)).2 hy
  rw [sq_abs] at hxs hys
  linarith [cutoff_sq b]

private theorem arc_sq {b x : ℝ} (hx : |x| ≤ b) : arc b x ^ 2 = b^2 - x^2 := by
  unfold arc
  exact Real.sq_sqrt (by nlinarith [abs_nonneg x, sq_abs x])

private theorem arm_section {b x : ℝ} (hb : 0 ≤ b) (hx : x ∈ Ioc (cutoff b) b)
    (y z : ℝ) :
    (x, y, z) ∈ cylinderSolid b ↔ |y| ≤ arc b x ∧ |z| ≤ arc b x := by
  have hx0 : 0 ≤ x := (cutoff_nonneg hb).trans hx.1.le
  have hr := arc_sq (b := b) (x := x) (by simpa only [abs_of_nonneg hx0] using hx.2)
  have hs (t : ℝ) : |t| ≤ arc b x ↔ t^2 ≤ arc b x ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg t)
      (show 0 ≤ arc b x from Real.sqrt_nonneg _)).symm
  rw [hs, hs, solid_mem]
  have hxs := (sq_lt_sq₀ (cutoff_nonneg hb) hx0).2 hx.1
  constructor
  · rintro ⟨h₁, h₂, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith, by linarith [cutoff_sq b]⟩

private def arm (b : ℝ) : Set Triple := {p ∈ cylinderSolid b | cutoff b < p.1}

private def armMap (i : Fin 6) (p : Triple) : Triple :=
  ![p, swapXY p, swapXY (swapYZ p), flipX p, flipX (swapXY p), flipX (swapXY (swapYZ p))] i

private theorem preserving_armMap (i : Fin 6) : MeasurePreserving (armMap i) := by
  fin_cases i
  · exact MeasurePreserving.id volume
  · exact preserving_swapXY
  · exact preserving_swapXY.comp preserving_swapYZ
  · exact preserving_flipX
  · exact preserving_flipX.comp preserving_swapXY
  · exact preserving_flipX.comp (preserving_swapXY.comp preserving_swapYZ)

private theorem solid_armMap (b : ℝ) (i : Fin 6) (p : Triple) :
    armMap i p ∈ cylinderSolid b ↔ p ∈ cylinderSolid b := by
  rcases p with ⟨x, y, z⟩
  fin_cases i <;> simp [armMap, swapXY, swapYZ, flipX, solid_mem, add_comm] <;> tauto

private def armPiece (b : ℝ) (i : Fin 6) : Set Triple := armMap i ⁻¹' arm b

private theorem mem_armPiece (b x y z : ℝ) (i : Fin 6) :
    (x, y, z) ∈ armPiece b i ↔ (x, y, z) ∈ cylinderSolid b ∧
      cutoff b < ![x, y, z,-x,-y,-z] i := by
  change (armMap i (x, y, z) ∈ cylinderSolid b ∧ cutoff b < (armMap i (x, y, z)).1) ↔ _
  rw [solid_armMap]
  fin_cases i <;> rfl

private theorem arm_measurable (b : ℝ) : MeasurableSet (arm b) :=
  (solid_measurable b).inter (measurableSet_lt measurable_const measurable_fst)

private theorem armPiece_measurable (b : ℝ) (i : Fin 6) : MeasurableSet (armPiece b i) :=
  (arm_measurable b).preimage (preserving_armMap i).measurable

private theorem solid_partition (b : ℝ) :
    cylinderSolid b = cube (cutoff b) ∪ ⋃ i, armPiece b i := by
  ext ⟨x, y, z⟩
  simp only [mem_union, cube_mem, mem_iUnion, mem_armPiece, Fin.exists_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.isValue,
    Fin.exists_fin_zero, or_false, abs_le, and_assoc]
  have hcube := @cube_subset b (x, y, z)
  rw [cube_mem, abs_le, abs_le, abs_le] at hcube
  constructor
  · intro hs
    by_contra! hn
    rcases hn with ⟨hc, hx, hy, hz, hx', hy', hz'⟩
    have hnz := hc (by linarith [hx' hs]) (hx hs) (by linarith [hy' hs])
      (hy hs) (by linarith [hz' hs])
    exact hnz.not_ge (hz hs)
  · intro h
    rcases h with h | h
    · exact hcube (by tauto)
    · tauto

private theorem cube_disjoint_arms (b : ℝ) :
    Disjoint (cube (cutoff b)) (⋃ i, armPiece b i) := by
  rw [Set.disjoint_iUnion_right]
  intro i
  refine Set.disjoint_left.2 ?_
  rintro ⟨x, y, z⟩ hc ha
  rw [cube_mem] at hc
  rw [mem_armPiece] at ha
  obtain ⟨hx, hy, hz⟩ := hc
  rw [abs_le] at hx hy hz
  fin_cases i <;> simp at ha <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, ha.2]

private theorem arms_disjoint {b : ℝ} (hb : 0 ≤ b) :
    Pairwise (Disjoint on armPiece b) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro ⟨x, y, z⟩ hi hj
  rw [mem_armPiece] at hi hj
  obtain ⟨hxy, hxz, hyz⟩ := (solid_mem ..).1 hi.1
  have hc := cutoff_nonneg hb
  have large (t : ℝ) (ht : cutoff b < t) : cutoff b < |t| :=
    ht.trans_le (le_abs_self _)
  have smallXY (ht : cutoff b < |x|) : |y| ≤ cutoff b := only_one_large hb hxy ht
  have smallXZ (ht : cutoff b < |x|) : |z| ≤ cutoff b := only_one_large hb hxz ht
  have smallYZ (ht : cutoff b < |y|) : |z| ≤ cutoff b := only_one_large hb hyz ht
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals norm_num at hi hj
  all_goals
    have hi' := large _ hi.2
    have hj' := large _ hj.2
    try simp only [abs_neg] at hi' hj'
    first | exact (smallXY hi').not_gt hj' | exact (smallXY hj').not_gt hi'
          | exact (smallXZ hi').not_gt hj' | exact (smallXZ hj').not_gt hi'
          | exact (smallYZ hi').not_gt hj' | exact (smallYZ hj').not_gt hi'
          | linarith [hi.2, hj.2]

private theorem volume_by_sections (S : Set Triple) (hS : MeasurableSet S)
    {a d : ℝ} (had : a ≤ d) (f : ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ x ∈ Ioc a d, 0 ≤ f x)
    (hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Ioc a d).indicator (fun y => ENNReal.ofReal (f y)) x) :
    volume S = ENNReal.ofReal (∫ x in a..d, f x) := by
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) S = _
  rw [Measure.prod_apply hS]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le had]
  · exact hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_mem measurableSet_Ioc).mono hn

private theorem volume_square {r : ℝ} (hr : 0 ≤ r) :
    volume (Icc (-r) r ×ˢ Icc (-r) r) = ENNReal.ofReal (4*r^2) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ r - -r)]
  congr 1
  ring

private theorem volume_arm {b : ℝ} (hb : 0 ≤ b) :
    volume (arm b) = ENNReal.ofReal (∫ x in cutoff b..b, 4*(b^2-x^2)) := by
  apply volume_by_sections _ (arm_measurable b) (cutoff_le hb) _ (by fun_prop)
  · intro x hx
    have ha := arc_sq (b := b) (x := x)
      (by simpa [abs_of_nonneg ((cutoff_nonneg hb).trans hx.1.le)] using hx.2)
    nlinarith [sq_nonneg (arc b x)]
  · intro x
    by_cases hx : x ∈ Ioc (cutoff b) b
    · rw [indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' arm b = Icc (-arc b x) (arc b x) ×ˢ Icc (-arc b x) (arc b x) := by
        ext ⟨y, z⟩
        change ((x, y, z) ∈ cylinderSolid b ∧ cutoff b < x) ↔ _
        simp only [arm_section hb hx, hx.1, and_true, mem_prod, mem_Icc, ← abs_le]
      rw [he, volume_square (show 0 ≤ arc b x from Real.sqrt_nonneg _),
        arc_sq (x := x) (by simpa [abs_of_nonneg ((cutoff_nonneg hb).trans hx.1.le)] using hx.2)]
    · rw [indicator_of_notMem hx]
      suffices Prod.mk x ⁻¹' arm b = ∅ by rw [this, measure_empty]
      apply eq_empty_iff_forall_notMem.2
      rintro ⟨y, z⟩ hp
      change (x, y, z) ∈ cylinderSolid b ∧ cutoff b < x at hp
      exact hx ⟨hp.2, (le_abs_self x).trans (solid_coord hb hp.1).1⟩

private theorem integral_arm (b : ℝ) :
    (∫ x in cutoff b..b, 4*(b^2-x^2)) =
      4 * (b^2*(b-cutoff b) - (b^3-cutoff b^3)/3) := by
  have hp : IntervalIntegrable (fun x : ℝ => x^2) volume (cutoff b) b := by
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const hp,
    intervalIntegral.integral_const, integral_pow]
  simp [smul_eq_mul]
  ring

private theorem volume_solid {b : ℝ} (hb : 0 ≤ b) :
    volume (cylinderSolid b) = ENNReal.ofReal (8*(2-Real.sqrt 2)*b^3) := by
  have hc := cutoff_nonneg hb
  have hcube : volume (cube (cutoff b)) = ENNReal.ofReal (8*cutoff b^3) := by
    change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) _ = _
    rw [cube, Measure.prod_prod, Real.volume_Icc, volume_square hc,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ cutoff b - -cutoff b)]
    congr 1
    ring
  rw [solid_partition,
    measure_union (cube_disjoint_arms b) (MeasurableSet.iUnion (armPiece_measurable b)),
    measure_iUnion (arms_disjoint hb) (armPiece_measurable b), hcube]
  simp_rw [armPiece, fun i =>
    (preserving_armMap i).measure_preimage (arm_measurable b).nullMeasurableSet]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    volume_arm hb, ← ENNReal.ofReal_natCast 6, Nat.cast_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg
      (cutoff_le hb) (fun x hx => by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hb (hc.trans hx.1))])))]
  congr 1
  rw [integral_arm]
  have he : b = cutoff b * Real.sqrt 2 := (div_mul_cancel₀ b sqrt_two_pos.ne').symm
  have hlin : 2*cutoff b = Real.sqrt 2 * b := by
    linear_combination -(Real.sqrt 2) * he - cutoff b * sqrt_two_sq
  linear_combination 16 * cutoff b * cutoff_sq b - 8 * b^2 * hlin

private theorem volume_tetrahedron_real : volume.real tetrahedron = 8/3 := by
  rw [Measure.real, volume_tetrahedron, ENNReal.toReal_ofReal (by norm_num)]

/-- The cumulative law equals the uncut cylinder volume minus the normalized exterior loss. -/
theorem volumeCDF_eq_uncut_sub_loss {b : ℝ} (hb : 0 ≤ b) :
    volumeCDF b = 3*(2-Real.sqrt 2)*b^3 - clippingLoss b := by
  have ht : volume tetrahedron ≠ ∞ := by simp [volume_tetrahedron]
  have hs : volume (cylinderSolid b) ≠ ∞ := (volume_solid hb).trans_ne ENNReal.ofReal_ne_top
  have htail : tetrahedron \ cylinderSolid b = strictTail b := by
    ext p
    simp [strictTail, cylinderSolid, not_le]
  have h₁ := measureReal_inter_add_sdiff (μ := (volume : Measure Triple)) (s := tetrahedron)
    (solid_measurable b) ht
  have h₂ := measureReal_inter_add_sdiff (μ := (volume : Measure Triple)) (s := cylinderSolid b)
    tetrahedron_measurable hs
  rw [htail, inter_comm] at h₁
  rw [volume_tetrahedron_real] at h₁
  have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
  have hv : volume.real (cylinderSolid b) = 8*(2-Real.sqrt 2)*b^3 := by
    rw [Measure.real, volume_solid hb, ENNReal.toReal_ofReal (by positivity)]
  rw [hv] at h₂
  unfold volumeCDF volumeTail clippingLoss
  rw [volume_tetrahedron_real]
  linarith

/-- For a nonnegative radius, the cumulative law equals the uncut cubic exactly through contact. -/
theorem volumeCDF_through_contact {b : ℝ} (hb : 0 ≤ b) :
    volumeCDF b = 3*(2-Real.sqrt 2)*b^3 ↔ b ≤ Real.sqrt 2 / 3 := by
  constructor
  · intro he
    by_contra! hab
    have hc : (1/3 : ℝ) < cutoff b := (lt_div_iff₀ sqrt_two_pos).2 (by linarith)
    obtain ⟨r, hr₁, hr₂⟩ := exists_between hc
    let U : Set Triple := {p | scoreSq p.1 p.2.1 p.2.2 < b^2 ∧ 1 < p.1 + p.2.1 + p.2.2}
    have hscore : Continuous (fun p : Triple => scoreSq p.1 p.2.1 p.2.2) := by
      unfold scoreSq
      fun_prop
    have hsum : Continuous (fun p : Triple => p.1 + p.2.1 + p.2.2) := by fun_prop
    have hU : IsOpen U :=
      (isOpen_lt hscore continuous_const).inter (isOpen_lt continuous_const hsum)
    have hpU : (r, r, r) ∈ U := by
      have hp := mul_pos (sub_pos.mpr hr₂) (show 0 < cutoff b + r by linarith)
      have hs : r^2 + r^2 < b^2 := by nlinarith [cutoff_sq b]
      simp [U, scoreSq, hs, show (1 : ℝ) < r+r+r by linarith]
    have hsub : U ⊆ cylinderSolid b \ tetrahedron := by
      rintro ⟨x, y, z⟩ ⟨hs, hf⟩
      exact ⟨hs.le, fun ht => by
        have hface := ((physical_iff x y z).1 ht).2.2.2
        linarith⟩
    have hpos : 0 < volume (cylinderSolid b \ tetrahedron) :=
      Measure.measure_pos_of_nonempty_interior _ ⟨(r, r, r), interior_maximal hsub hU hpU⟩
    have hfin : volume (cylinderSolid b \ tetrahedron) ≠ ∞ :=
      ne_of_lt ((measure_mono sdiff_subset).trans_lt (by
        rw [volume_solid hb]
        exact ENNReal.ofReal_lt_top))
    have hD : 0 < clippingLoss b := by
      rw [clippingLoss, volume_tetrahedron_real]
      exact div_pos (ENNReal.toReal_pos hpos.ne' hfin) (by norm_num)
    linarith [volumeCDF_eq_uncut_sub_loss hb]
  · intro hc
    rw [volumeCDF_eq_uncut_sub_loss hb, clippingLoss,
      sdiff_eq_empty.mpr ((cylinderSolid_subset_tetrahedron_iff hb).2 hc)]
    simp

private def face : Set Triple := {p | 1 < p.1 + p.2.1 + p.2.2}

private theorem face_measurable : MeasurableSet face :=
  measurableSet_lt measurable_const (by fun_prop)

private def cap (b : ℝ) (i : Fin 4) : Set Triple :=
  cylinderSolid b ∩ flip i ⁻¹' face

private theorem cap_measurable (b : ℝ) (i : Fin 4) : MeasurableSet (cap b i) :=
  (solid_measurable b).inter (face_measurable.preimage (preserving_flip i).measurable)

private theorem solid_flip (b : ℝ) (i : Fin 4) (p : Triple) :
    flip i p ∈ cylinderSolid b ↔ p ∈ cylinderSolid b := by
  rcases p with ⟨x, y, z⟩
  fin_cases i <;> simp [flip, flipX, flipY, solid_mem]

private theorem exterior_eq_caps (b : ℝ) :
    cylinderSolid b \ tetrahedron = ⋃ i, cap b i := by
  ext ⟨x, y, z⟩
  change ((x, y, z) ∈ cylinderSolid b ∧ ¬ physical x y z) ↔ (x, y, z) ∈ ⋃ i, cap b i
  simp only [physical_iff, mem_iUnion, cap, mem_inter_iff, mem_preimage, face,
    mem_ofPred_eq, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  simp only [flip, flipX, flipY, Matrix.cons_val_zero, Matrix.cons_val_succ,
    neg_neg]
  constructor
  · rintro ⟨hs, hf⟩
    by_contra! hn
    exact hf ⟨by linarith [hn.2.1 hs], by linarith [hn.2.2.1 hs],
      by linarith [hn.2.2.2 hs], by linarith [hn.1 hs]⟩
  · rintro (⟨hs, h⟩ | ⟨hs, h⟩ | ⟨hs, h⟩ | ⟨hs, h⟩) <;>
      exact ⟨hs, fun hf => by linarith [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]⟩

private theorem caps_disjoint {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Pairwise (Disjoint on cap b) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro ⟨x, y, z⟩ hi hj
  change (x, y, z) ∈ cylinderSolid b ∧ _ at hi hj
  obtain ⟨hx, hy, hz⟩ := solid_coord hb hi.1
  rw [abs_le] at hx hy hz
  fin_cases i <;> fin_cases j <;> simp [face, flip, flipX, flipY] at hij hi hj
  all_goals linarith [hi.2, hj.2, hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

private theorem volume_exterior {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    volume (cylinderSolid b \ tetrahedron) = 4 * volume (cylinderSolid b ∩ face) := by
  rw [exterior_eq_caps, measure_iUnion (caps_disjoint hb hb') (cap_measurable b)]
  have he (i : Fin 4) : cap b i = flip i ⁻¹' (cylinderSolid b ∩ face) := by
    ext p
    simp [cap, solid_flip]
  simp_rw [he, fun i => (preserving_flip i).measure_preimage
    ((solid_measurable b).inter face_measurable).nullMeasurableSet]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem negative_arm_misses {b x y z : ℝ} (hb : 0 ≤ b) (hc : cutoff b ≤ 1)
    (hs : (x, y, z) ∈ cylinderSolid b) (hx : cutoff b < -x) :
    x + y + z ≤ 1 := by
  obtain ⟨hxy, hxz, _⟩ := (solid_mem ..).1 hs
  have hx' : cutoff b < |x| := hx.trans_le (neg_le_abs _)
  linarith [(le_abs_self y).trans (only_one_large hb hxy hx'),
    (le_abs_self z).trans (only_one_large hb hxz hx')]

private theorem volume_face_partition {b : ℝ} (hb : 0 ≤ b) (hc : cutoff b ≤ 1) :
    volume (cylinderSolid b ∩ face) =
      volume (cube (cutoff b) ∩ face) + 3 * volume (arm b ∩ face) := by
  rw [solid_partition, union_inter_distrib_right, iUnion_inter,
    measure_union, measure_iUnion]
  · have he (i : Fin 6) :
        volume (armPiece b i ∩ face) = if i.val < 3 then volume (arm b ∩ face) else 0 := by
      have hpos (i : Fin 6) (hi : i.val < 3) :
          armPiece b i ∩ face = armMap i ⁻¹' (arm b ∩ face) := by
        ext ⟨x, y, z⟩
        simp only [armPiece, mem_inter_iff, mem_preimage]
        suffices ((x, y, z) ∈ face ↔ armMap i (x, y, z) ∈ face) by tauto
        fin_cases i <;> norm_num at hi
        · rfl
        · change 1 < x+y+z ↔ 1 < y+x+z
          rw [add_comm y x]
        · change 1 < x+y+z ↔ 1 < z+x+y
          constructor <;> intro h <;> linarith
      have hneg (i : Fin 6) (hi : ¬i.val < 3) : armPiece b i ∩ face = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        rintro ⟨x, y, z⟩ ⟨hs, hf⟩
        rw [mem_armPiece] at hs
        change 1 < x+y+z at hf
        obtain ⟨hxy, hxz, hyz⟩ := (solid_mem ..).1 hs.1
        fin_cases i <;> norm_num at hi
        · exact (negative_arm_misses hb hc hs.1 hs.2).not_gt hf
        · have hm := negative_arm_misses hb hc ((solid_mem b y x z).2
            ⟨by linarith, hyz, hxz⟩) hs.2
          linarith
        · have hm := negative_arm_misses hb hc ((solid_mem b z x y).2
            ⟨by linarith, by linarith, hxy⟩) hs.2
          linarith
      split_ifs with hi
      · rw [hpos i hi, (preserving_armMap i).measure_preimage
          ((arm_measurable b).inter face_measurable).nullMeasurableSet]
      · rw [hneg i hi, measure_empty]
    simp_rw [he]
    rw [tsum_fintype, Fin.sum_univ_six]
    norm_num
    rw [← two_mul, ← add_one_mul]
    norm_num
  · intro i j hij
    exact (arms_disjoint hb hij).mono inter_subset_left inter_subset_left
  · exact fun i => (armPiece_measurable b i).inter face_measurable
  · apply (cube_disjoint_arms b).mono inter_subset_left
    rw [← iUnion_inter]
    exact inter_subset_left
  · exact MeasurableSet.iUnion (fun i => (armPiece_measurable b i).inter face_measurable)

private def squareCap (r k : ℝ) : Set (ℝ × ℝ) :=
  (Icc (-r) r ×ˢ Icc (-r) r) ∩ {p | k < p.1 + p.2}

private theorem integral_affine (a d : ℝ) :
    (∫ y in a..d, y-a) = (d-a)^2/2 := by
  rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => y) a, integral_id]
  simp

private theorem volume_squareCap {r k : ℝ} (hk : 0 ≤ k) (hr : k ≤ 2 * r) :
    volume (squareCap r k) = ENNReal.ofReal ((2*r-k)^2/2) := by
  have hm : MeasurableSet (squareCap r k) :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_const (by fun_prop))
  change ((volume : Measure ℝ).prod volume) _ = _
  rw [Measure.prod_apply hm]
  have hsec (y : ℝ) : volume (Prod.mk y ⁻¹' squareCap r k) =
      (Ioc (k-r) r).indicator (fun t => ENNReal.ofReal (t-(k-r))) y := by
    by_cases hy : y ∈ Ioc (k-r) r
    · have he : Prod.mk y ⁻¹' squareCap r k = Ioc (k-y) r := by
        ext z
        change ((-r ≤ y ∧ y ≤ r) ∧ (-r ≤ z ∧ z ≤ r)) ∧ k < y+z ↔ k-y < z ∧ z ≤ r
        have hy' : k-r < y := hy.1
        have hy'' : y ≤ r := hy.2
        constructor
        · intro h
          exact ⟨by linarith [h.2], h.1.2.2⟩
        · intro h
          exact ⟨⟨⟨by linarith, hy''⟩, ⟨by linarith [h.1], h.2⟩⟩, by linarith [h.1]⟩
      rw [he, indicator_of_mem hy, Real.volume_Ioc]
      congr 1
      ring
    · rw [indicator_of_notMem hy]
      suffices Prod.mk y ⁻¹' squareCap r k = ∅ by rw [this, measure_empty]
      apply eq_empty_iff_forall_notMem.2
      intro z h
      change ((-r ≤ y ∧ y ≤ r) ∧ (-r ≤ z ∧ z ≤ r)) ∧ k < y+z at h
      exact hy ⟨by linarith [h.1.2.2, h.2], h.1.1.2⟩
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le (show k-r ≤ r by linarith), integral_affine]
  · congr 1
    ring
  · exact (show Continuous (fun t : ℝ => t-(k-r)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => sub_nonneg.mpr ht.1.le

private theorem integral_shifted_square (a d : ℝ) :
    (∫ x in a..d, (x-a)^2) = (d-a)^3/3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2) a, integral_pow]
  norm_num

private theorem volume_cube_cap {c : ℝ} (hc : 1 / 3 ≤ c) (hc' : c ≤ 1) :
    volume (cube c ∩ face) = ENNReal.ofReal ((3*c-1)^3/6) := by
  have hm : MeasurableSet (cube c ∩ face) :=
    (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).inter face_measurable
  have hv : volume (cube c ∩ face) = ENNReal.ofReal (∫ x in (1-2*c)..c, (x-(1-2*c))^2/2) := by
    apply volume_by_sections _ hm (by linarith) _ (by fun_prop) (fun x _ => by positivity)
    intro x
    by_cases hx : x ∈ Ioc (1-2*c) c
    · have hx' : 1-2*c < x := hx.1
      have hx'' : x ≤ c := hx.2
      have he : Prod.mk x ⁻¹' (cube c ∩ face) = squareCap c (1-x) := by
        ext ⟨y, z⟩
        change ((-c ≤ x ∧ x ≤ c) ∧ _) ∧ 1 < x+y+z ↔ _ ∧ 1-x < y+z
        simp only [show -c ≤ x from by linarith, hx'', true_and]
        constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩
      rw [he, indicator_of_mem hx, volume_squareCap (by linarith : 0 ≤ 1-x)
        (by linarith : 1-x ≤ 2*c)]
      congr 1
      ring
    · rw [indicator_of_notMem hx]
      suffices Prod.mk x ⁻¹' (cube c ∩ face) = ∅ by rw [this, measure_empty]
      apply eq_empty_iff_forall_notMem.2
      rintro ⟨y, z⟩ h
      change ((-c ≤ x ∧ x ≤ c) ∧ (-c ≤ y ∧ y ≤ c) ∧ (-c ≤ z ∧ z ≤ c)) ∧ 1 < x+y+z at h
      exact hx ⟨by linarith [h.1.2.1.2, h.1.2.2.2, h.2], h.1.1.2⟩
  rw [hv, intervalIntegral.integral_div, integral_shifted_square]
  congr 1
  ring

private noncomputable def capEndpoint (b : ℝ) : ℝ :=
  (1 + 2*Real.sqrt (5*b^2-1))/5

private noncomputable def capHeight (b x : ℝ) : ℝ := arc b x - (1-x)/2

private theorem endpoint_iff {b x : ℝ} (hb : 0 ≤ 5 * b ^ 2 - 1) (hx : 1 / 5 ≤ x) :
    x ≤ capEndpoint b ↔ (1-x)^2 ≤ 4*(b^2-x^2) := by
  have hr : (2*Real.sqrt (5*b^2-1))^2 = 4*(5*b^2-1) := by
    rw [mul_pow, Real.sq_sqrt hb]
    norm_num
  have he : x ≤ capEndpoint b ↔ 5*x-1 ≤ 2*Real.sqrt (5*b^2-1) := by
    unfold capEndpoint
    constructor <;> intro h <;> linarith
  rw [he, ← sq_le_sq₀ (show 0 ≤ 5*x-1 by linarith) (by positivity), hr]
  constructor <;> intro h <;> nlinarith only [h]

private theorem endpoint_bounds {b : ℝ} (hc : 1 / 3 ≤ cutoff b) (hb : b ≤ 1) :
    cutoff b ≤ capEndpoint b ∧ capEndpoint b ≤ b := by
  have hb₀ : 0 ≤ b := (cutoff_contact b).1 hc |>.trans' (by positivity)
  have hcb := cutoff_le hb₀
  have hc₁ : cutoff b ≤ 1 := hcb.trans hb
  have hc₂ := cutoff_sq b
  have hc₃ : 0 ≤ 5*b^2-1 := by nlinarith [sq_nonneg (cutoff b-1/3)]
  have h₁ := (endpoint_iff hc₃ (by linarith : 1/5 ≤ cutoff b)).2 (by
    nlinarith [mul_nonneg (show 0 ≤ 3*cutoff b-1 by linarith)
      (show 0 ≤ cutoff b+1 by linarith)])
  refine ⟨h₁, le_of_not_gt fun h => ?_⟩
  have hsq := (sq_lt_sq₀ (show 0 ≤ 5*b-1 by linarith)
    (show 0 ≤ 2*Real.sqrt (5*b^2-1) by positivity)).2
    (show 5*b-1 < 2*Real.sqrt (5*b^2-1) by unfold capEndpoint at h; linarith)
  have hr := Real.sq_sqrt hc₃
  nlinarith only [hsq, hr, sq_nonneg (1-b)]

private theorem height_nonneg_iff {b x : ℝ} (hc : 1 / 3 ≤ cutoff b) (hb : b ≤ 1)
    (hx : x ∈ Icc (cutoff b) b) :
    0 ≤ capHeight b x ↔ x ≤ capEndpoint b := by
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  have hr := arc_sq (b := b) (x := x) (by simpa only [abs_of_nonneg hx₀] using hx.2)
  have hc₃ : 0 ≤ 5*b^2-1 := by nlinarith [cutoff_sq b, sq_nonneg (cutoff b-1/3)]
  rw [endpoint_iff hc₃ (by linarith [hx.1] : 1/5 ≤ x)]
  unfold capHeight
  have h : 0 ≤ arc b x := Real.sqrt_nonneg _
  rw [sub_nonneg, ← sq_le_sq₀ (show 0 ≤ (1-x)/2 by linarith [hx.2]) h, hr]
  constructor <;> intro hh <;> linarith [hh]

private theorem volume_arm_cap {b : ℝ} (hc : 1 / 3 ≤ cutoff b) (hb : b ≤ 1) :
    volume (arm b ∩ face) =
      ENNReal.ofReal (2 * ∫ x in cutoff b..capEndpoint b, capHeight b x^2) := by
  have hb₀ : 0 ≤ b := le_trans (by positivity) ((cutoff_contact b).1 hc)
  obtain ⟨hcu, hub⟩ := endpoint_bounds hc hb
  rw [← intervalIntegral.integral_const_mul]
  apply volume_by_sections _ ((arm_measurable b).inter face_measurable) hcu _
    (by unfold capHeight arc; fun_prop) (fun x _ => by positivity)
  intro x
  by_cases hx : x ∈ Ioc (cutoff b) (capEndpoint b)
  · have hxb : x ∈ Ioc (cutoff b) b := ⟨hx.1, hx.2.trans hub⟩
    have he : Prod.mk x ⁻¹' (arm b ∩ face) = squareCap (arc b x) (1-x) := by
      ext ⟨y, z⟩
      change (((x, y, z) ∈ cylinderSolid b ∧ cutoff b < x) ∧ 1 < x+y+z) ↔
        ((-arc b x ≤ y ∧ y ≤ arc b x) ∧ (-arc b x ≤ z ∧ z ≤ arc b x)) ∧ 1-x < y+z
      simp only [arm_section hb₀ hxb, abs_le, hx.1, and_true]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩
    have hh := (height_nonneg_iff hc hb (Ioc_subset_Icc_self hxb)).2 hx.2
    unfold capHeight at hh
    rw [he, indicator_of_mem hx, volume_squareCap (by linarith [hxb.2] : 0 ≤ 1-x)
      (by linarith : 1-x ≤ 2*arc b x)]
    congr 1
    unfold capHeight
    ring
  · rw [indicator_of_notMem hx]
    suffices Prod.mk x ⁻¹' (arm b ∩ face) = ∅ by rw [this, measure_empty]
    apply eq_empty_iff_forall_notMem.2
    rintro ⟨y, z⟩ hp
    change ((x, y, z) ∈ cylinderSolid b ∧ cutoff b < x) ∧ 1 < x+y+z at hp
    have hxb : x ∈ Ioc (cutoff b) b := ⟨hp.1.2,
      (le_abs_self x).trans (solid_coord hb₀ hp.1.1).1⟩
    have hs := (arm_section hb₀ hxb y z).1 hp.1.1
    exact hx ⟨hxb.1, (height_nonneg_iff hc hb (Ioc_subset_Icc_self hxb)).1 (by
      unfold capHeight
      linarith [hp.2, (le_abs_self y).trans hs.1, (le_abs_self z).trans hs.2])⟩

private theorem first_integral (c : ℝ) :
    9 * (∫ x in (1/3:ℝ)..c, (x-(1-x)/2)^2) = (3*c-1)^3/4 := by
  have he (x : ℝ) : (x-(1-x)/2)^2 = (9/4:ℝ)*(x-1/3)^2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_shifted_square]
  ring

/-- The normalized exterior volume on the full interval with disjoint strict face caps. -/
theorem clippingLoss_exact {b : ℝ} (hc : Real.sqrt 2 / 3 ≤ b) (hb : b ≤ 1) :
    clippingLoss b =
      9 * (∫ x in (1/3:ℝ)..cutoff b, (x-(1-x)/2)^2) +
      9 * (∫ x in cutoff b..(1+2*Real.sqrt (5*b^2-1))/5, (arc b x-(1-x)/2)^2) := by
  have hb₀ : 0 ≤ b := le_trans (by positivity) hc
  have hc₀ := (cutoff_contact b).2 hc
  have hc₁ := (cutoff_le hb₀).trans hb
  have hn : 0 ≤ ∫ x in cutoff b..capEndpoint b, capHeight b x^2 :=
    intervalIntegral.integral_nonneg (endpoint_bounds hc₀ hb).1 (fun x _ => sq_nonneg _)
  rw [clippingLoss, volume_tetrahedron_real, Measure.real, volume_exterior hb₀ hb,
    volume_face_partition hb₀ hc₁, volume_cube_cap hc₀ hc₁, volume_arm_cap hc₀ hb,
    ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (pow_nonneg (by linarith : 0 ≤ 3*cutoff b-1) 3) (by norm_num))]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn), first_integral]
  norm_num
  change _ = (3*cutoff b-1)^3/4 + 9 * (∫ x in cutoff b..capEndpoint b, capHeight b x^2)
  ring

private theorem integral_wedge_sq (a d : ℝ) :
    (∫ x in a..d, (d-x)^2/4) = (d-a)^3/12 := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) d, integral_pow]
  norm_num
  ring

private theorem capHeight_bounds {b x : ℝ} (hc : 1 / 3 ≤ cutoff b)
    (hx : x ∈ Icc (cutoff b) b) :
    capHeight b x ≤ (4*cutoff b-1-x)/2 ∧
      (x-cutoff b ≤ 1/12 →
        (4*cutoff b-1-x)/2 - 8*(x-cutoff b)^2 ≤ capHeight b x) := by
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  have hs := arc_sq (b := b) (x := x) (by simpa only [abs_of_nonneg hx₀] using hx.2)
  have ha : 0 ≤ arc b x := Real.sqrt_nonneg _
  have hbx : b ≤ 2*cutoff b := by
    have hr : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
    have he : b = cutoff b * Real.sqrt 2 := (div_mul_cancel₀ b sqrt_two_pos.ne').symm
    nlinarith [mul_nonneg (show 0 ≤ cutoff b by linarith) (sub_nonneg.mpr hr)]
  have hs' : (2*cutoff b-x)^2-arc b x^2 = 2*(x-cutoff b)^2 := by
    linear_combination -hs + 2*cutoff_sq b
  have hl : arc b x ≤ 2*cutoff b-x :=
    (sq_le_sq₀ ha (by linarith [hx.2])).1 (by linarith [sq_nonneg (x-cutoff b)])
  unfold capHeight
  refine ⟨by linarith, fun hh => ?_⟩
  have hd : 1/4 ≤ 2*cutoff b-x+arc b x := by linarith
  have hp := mul_nonneg (show 0 ≤ 2*cutoff b-x-arc b x by linarith)
    (show 0 ≤ 2*cutoff b-x+arc b x-1/4 by linarith)
  nlinarith only [hp, hs']

private theorem clippingLoss_bounds {b : ℝ} (hb : Real.sqrt 2 / 3 ≤ b) (hb' : b ≤ 1)
    (hδ : 3 * cutoff b - 1 ≤ 1 / 32) (hnear : 4 * cutoff b - 1 ≤ b) :
    let δ := 3*cutoff b-1
    δ^3/4 + 3*(δ-16*δ^2)^3/4 ≤ clippingLoss b ∧ clippingLoss b ≤ δ^3 := by
  let c := cutoff b
  let δ := 3*c-1
  let d := c+δ
  let v := c+(δ-16*δ^2)
  have hc : 1 / 3 ≤ c := (cutoff_contact b).2 hb
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ' : δ ≤ 1/32 := hδ
  have hcv : c ≤ v := by
    dsimp [v]
    nlinarith [mul_nonneg hδ₀ (show 0 ≤ 1-16*δ by linarith)]
  have hvb : v ≤ b := by
    dsimp [v, d, δ] at *
    linarith [sq_nonneg (3*c-1)]
  obtain ⟨hcu, hub⟩ := endpoint_bounds hc hb'
  have hv (x : ℝ) (hx : x ∈ Icc c v) : (v-x)/2 ≤ capHeight b x := by
    have hh₀ : 0 ≤ x-c := by linarith [hx.1]
    have hh : x-c ≤ δ := by
      have h := hx.2
      change x ≤ c+(δ-16*δ^2) at h
      linarith [sq_nonneg δ]
    have hlow := (capHeight_bounds hc ⟨hx.1, hx.2.trans hvb⟩).2 (by linarith)
    have hsq := (sq_le_sq₀ hh₀ hδ₀).2 hh
    change (4*c-1-x)/2-8*(x-c)^2 ≤ capHeight b x at hlow
    dsimp [v, δ] at *
    linarith
  have hvu : v ≤ capEndpoint b := (height_nonneg_iff hc hb' ⟨hcv, hvb⟩).1 (by
    have := hv v ⟨hcv, le_rfl⟩
    linarith)
  have hud : capEndpoint b ≤ d := by
    have hm := (capHeight_bounds hc ⟨hcu, hub⟩).1
    have hh := (height_nonneg_iff hc hb' ⟨hcu, hub⟩).2 le_rfl
    change capHeight b (capEndpoint b) ≤ (4*c-1-capEndpoint b)/2 at hm
    dsimp [d, δ]
    linarith
  have hcont : Continuous (fun x => capHeight b x^2) := by unfold capHeight arc; fun_prop
  have hl : (δ-16*δ^2)^3/12 ≤ ∫ x in c..capEndpoint b, capHeight b x^2 := by
    calc
      _ = ∫ x in c..v, (v-x)^2/4 := by rw [integral_wedge_sq]; dsimp [v]; ring
      _ ≤ ∫ x in c..v, capHeight b x^2 := by
        apply intervalIntegral.integral_mono_on hcv
          ((show Continuous fun x : ℝ => (v-x)^2/4 by fun_prop).intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _)
        intro x hx
        have hs := (sq_le_sq₀ (show 0 ≤ (v-x)/2 by linarith [hx.2])
          (le_trans (by linarith [hx.2]) (hv x hx))).2 (hv x hx)
        nlinarith only [hs]
      _ ≤ _ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable c v) (hcont.intervalIntegrable v (capEndpoint b))]
        have hn := intervalIntegral.integral_nonneg (μ := volume) hvu
          (fun x _ => sq_nonneg (capHeight b x))
        linarith
  have hh : (∫ x in c..capEndpoint b, capHeight b x^2) ≤ δ^3/12 := by
    have hw : Continuous (fun x : ℝ => (d-x)^2/4) := by fun_prop
    calc
      _ ≤ ∫ x in c..capEndpoint b, (d-x)^2/4 := by
        apply intervalIntegral.integral_mono_on hcu (hcont.intervalIntegrable _ _)
          (hw.intervalIntegrable _ _)
        intro x hx
        have h₀ := (height_nonneg_iff hc hb' ⟨hx.1, hx.2.trans hub⟩).2 hx.2
        have h₁ := (capHeight_bounds hc ⟨hx.1, hx.2.trans hub⟩).1
        change capHeight b x ≤ (4*c-1-x)/2 at h₁
        have hu : capHeight b x ≤ (d-x)/2 := by dsimp [d, δ]; linarith
        have hs := (sq_le_sq₀ h₀ (h₀.trans hu)).2 hu
        nlinarith only [hs]
      _ ≤ ∫ x in c..d, (d-x)^2/4 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hw.intervalIntegrable c (capEndpoint b)) (hw.intervalIntegrable (capEndpoint b) d)]
        linarith [intervalIntegral.integral_nonneg (μ := volume) hud
          (fun x _ => (by positivity : 0 ≤ (d-x)^2/4))]
      _ = _ := by rw [integral_wedge_sq]; dsimp [d]; ring
  rw [clippingLoss_exact hb hb', first_integral]
  change δ^3/4 + 3*(δ-16*δ^2)^3/4 ≤ δ^3/4 + 9 * (∫ x in c..capEndpoint b, capHeight b x^2) ∧
    δ^3/4 + 9 * (∫ x in c..capEndpoint b, capHeight b x^2) ≤ δ^3
  exact ⟨by linarith, by linarith⟩

/-- The exterior loss has cubic right-hand asymptotic coefficient one at first contact. -/
theorem clippingLoss_cubic_limit :
    Tendsto (fun b => clippingLoss b / (3*cutoff b-1)^3) (𝓝[>] (Real.sqrt 2 / 3)) (𝓝 1) := by
  let a := Real.sqrt 2 / 3
  let δ := fun b => 3*cutoff b-1
  have ha : cutoff a = 1/3 := by dsimp [a, cutoff]; field_simp
  have ha₁ : a < 1 := by
    have hr : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
    dsimp [a]
    linarith
  have ha₂ : 4*cutoff a-1 < a := by
    rw [ha]
    dsimp [a]
    linarith [one_lt_sqrt_two]
  have hcont : Continuous δ := by dsimp [δ, cutoff]; fun_prop
  have hδa : δ a = 0 := by dsimp [δ]; rw [ha]; norm_num
  let lo := fun b => 1/4 + 3*(1-16*δ b)^3/4
  have hloa : lo a = 1 := by dsimp [lo]; rw [hδa]; norm_num
  have hlo : Continuous lo := by dsimp [lo]; fun_prop
  have hlim : Tendsto lo (𝓝[>] a) (𝓝 1) := hloa ▸ hlo.continuousAt.continuousWithinAt
  have hclose : ∀ᶠ b in 𝓝 a, δ b < 1/32 ∧ 4*cutoff b-1 < b ∧ b < 1 := by
    have h₁ := hcont.continuousAt.eventually_lt (g := fun _ => 1/32) continuousAt_const
      (show δ a < 1/32 by rw [hδa]; norm_num)
    have h₂ : Continuous fun b : ℝ => 4*cutoff b-1 := by unfold cutoff; fun_prop
    exact h₁.and ((h₂.continuousAt.eventually_lt continuous_id.continuousAt ha₂).and
      (Iio_mem_nhds ha₁))
  have hev := (hclose.filter_mono (nhdsWithin_le_nhds (s := Ioi a))).and
    (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] a, b ∈ Ioi a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [hev] with b ⟨⟨hδ, hnear, hb⟩, ha⟩
    have hab : a < b := ha
    have hp : 0 < δ b := by
      have he : 1/3 < cutoff b := (lt_div_iff₀ sqrt_two_pos).2 (by dsimp [a] at hab; linarith)
      dsimp [δ]
      linarith
    have h := clippingLoss_bounds hab.le hb.le hδ.le hnear.le
  · apply (le_div_iff₀ (pow_pos hp 3)).2
    have he : lo b*(δ b)^3 = (δ b)^3/4+3*(δ b-16*(δ b)^2)^3/4 := by dsimp [lo]; ring
    rw [he]
    exact h.1
  · exact (div_le_iff₀ (pow_pos hp 3)).2 (by simpa only [one_mul] using h.2)

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
