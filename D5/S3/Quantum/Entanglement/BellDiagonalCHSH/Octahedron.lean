/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact CHSH distribution and sharp cubic endpoint in the separable Bell octahedron. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping

/-! The CHSH score law under uniform three-dimensional volume on the separable cell. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory Filter
open scoped ENNReal Topology Function

/-- The separable Bell-diagonal correlation octahedron. -/
def octahedron : Set Triple := {p | |p.1| + |p.2.1| + |p.2.2| ≤ 1}

private theorem measurable_octahedron : MeasurableSet octahedron :=
  measurableSet_le (by fun_prop) measurable_const

private def reflect (p : Triple) : Triple := (-p.1, -p.2.1, -p.2.2)

private theorem preserving_reflect : MeasurePreserving reflect :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ)))

private theorem octahedron_eq_tetrahedra :
    octahedron = tetrahedron ∩ reflect ⁻¹' tetrahedron := by
  ext ⟨x, y, z⟩
  simp only [octahedron, tetrahedron, mem_inter_iff, mem_preimage, mem_ofPred_eq,
    reflect, physical_iff]
  constructor
  · intro h
    have ax := le_abs_self x
    have ay := le_abs_self y
    have az := le_abs_self z
    have nx := neg_le_abs x
    have ny := neg_le_abs y
    have nz := neg_le_abs z
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩⟩
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 z with hz | hz <;>
      simp only [abs_of_nonneg, abs_of_nonpos, *] <;> linarith

private theorem abs_add_eq_max (x y : ℝ) :
    |x| + |y| = max |x+y| |x-y| := by
  apply le_antisymm
  · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · calc
        |x| + |y| = |x+y| := by rw [abs_of_nonneg hx, abs_of_nonneg hy,
          abs_of_nonneg (add_nonneg hx hy)]
        _ ≤ _ := le_max_left ..
    · calc
        |x| + |y| = |x-y| := by rw [abs_of_nonneg hx, abs_of_nonpos hy,
          abs_of_nonneg (sub_nonneg.mpr (hy.trans hx)), sub_eq_add_neg]
        _ ≤ _ := le_max_right ..
    · calc
        |x| + |y| = |x-y| := by rw [abs_of_nonpos hx, abs_of_nonneg hy,
          abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; ring
        _ ≤ _ := le_max_right ..
    · calc
        |x| + |y| = |x+y| := by rw [abs_of_nonpos hx, abs_of_nonpos hy,
          abs_of_nonpos (add_nonpos hx hy)]; ring
        _ ≤ _ := le_max_left ..
  · exact max_le (abs_add_le ..) (by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y))

private theorem volume_diamond {r : ℝ} (hr : 0 ≤ r) :
    volume {p : ℝ × ℝ | |p.1| + |p.2| ≤ r} = ENNReal.ofReal (2*r^2) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have he : rotate ''
      {p : ℝ × ℝ | |p.1| + |p.2| ≤ r} =
      Icc (-cutoff r) (cutoff r) ×ˢ Icc (-cutoff r) (cutoff r) := by
    have hm (p : ℝ × ℝ) : rotate p ∈
        Icc (-cutoff r) (cutoff r) ×ˢ Icc (-cutoff r) (cutoff r) ↔
        |p.1| + |p.2| ≤ r := by
      simp only [mem_prod, mem_Icc]
      rw [← abs_le, ← abs_le]
      simp only [rotate, cutoff, abs_div, abs_of_pos hs,
        div_le_div_iff_of_pos_right hs, ← max_le_iff, ← abs_add_eq_max]
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (hm q).2 hq
    · intro hp
      exact ⟨rotate p, (hm _).1 (by simpa only [rotate_involutive p] using hp),
        rotate_involutive p⟩
  rw [← volume_rotate, he, volume_square (by unfold cutoff; positivity), cutoff_sq]
  congr 1
  ring

private def axialCap (s : ℝ) : Set Triple := {p ∈ octahedron | s < p.1}

private theorem measurable_axialCap (s : ℝ) : MeasurableSet (axialCap s) :=
  measurable_octahedron.inter (measurableSet_lt measurable_const measurable_fst)

private theorem diamond_section (x : ℝ) :
    Prod.mk x ⁻¹' octahedron = {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1 - |x|} := by
  ext p
  change (|x| + |p.1| + |p.2| ≤ 1) ↔ _
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private theorem integral_axial (s : ℝ) :
    (∫ x in s..1, 2 * (1-x)^2) = (2/3) * (1-s)^3 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2) 1, integral_pow]
  norm_num
  ring

private theorem volume_axialCap {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    volume (axialCap s) = ENNReal.ofReal ((2/3) * (1-s)^3) := by
  rw [volume_by_sections (axialCap s) (measurable_axialCap s) hs'
    (fun x => 2 * (1-x)^2) (by fun_prop) (fun _ _ => by positivity), integral_axial]
  intro x
  by_cases hx : x ∈ Ioc s (1 : ℝ)
  · rw [indicator_of_mem hx]
    have hcap : Prod.mk x ⁻¹' axialCap s = Prod.mk x ⁻¹' octahedron := by
      ext p
      exact and_iff_left hx.1
    rw [hcap, diamond_section, abs_of_nonneg (hs.trans hx.1.le), volume_diamond (by linarith [hx.2])]
  · rw [indicator_of_notMem hx]
    have hcap : Prod.mk x ⁻¹' axialCap s = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro p h
      obtain ⟨hp,hx'⟩ := h
      apply hx
      exact ⟨hx', (le_abs_self x).trans (by
        change |x| + |p.1| + |p.2| ≤ 1 at hp
        linarith [abs_nonneg p.1, abs_nonneg p.2])⟩
    rw [hcap, measure_empty]

/-- Three-dimensional product Lebesgue volume of the separable cell. -/
theorem volume_octahedron : volume octahedron = ENNReal.ofReal (4/3 : ℝ) := by
  let middle : Set Triple := {0} ×ˢ (univ : Set (ℝ × ℝ))
  have hm : volume middle = 0 := by
    change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) ({0} ×ˢ univ) = 0
    rw [Measure.prod_prod]
    simp
  have ha : Disjoint (axialCap 0) (reflect ⁻¹' axialCap 0) := by
    refine Set.disjoint_left.2 ?_
    intro p hp hq
    have h₁ : 0 < p.1 := hp.2
    have h₂ : 0 < -p.1 := hq.2
    linarith
  have he : octahedron = ((axialCap 0 ∪ reflect ⁻¹' axialCap 0) ∪ (octahedron ∩ middle)) := by
    ext p
    simp only [mem_union, mem_inter_iff, axialCap, mem_ofPred_eq, mem_preimage, octahedron,
      reflect, abs_neg, middle, mem_prod, mem_singleton_iff, mem_univ, and_true]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hp, by linarith⟩)
      · exact Or.inr ⟨hp,h⟩
      · exact Or.inl (Or.inl ⟨hp,h⟩)
    · rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
  have hz : volume (octahedron ∩ middle) = 0 :=
    measure_mono_null inter_subset_right hm
  have hu : volume ((axialCap 0 ∪ reflect ⁻¹' axialCap 0) ∪ (octahedron ∩ middle)) =
      volume (axialCap 0 ∪ reflect ⁻¹' axialCap 0) := by
    apply le_antisymm _ (measure_mono subset_union_left)
    simpa only [hz, add_zero] using
      (measure_union_le (μ := (volume : Measure Triple)) (axialCap 0 ∪ reflect ⁻¹' axialCap 0) (octahedron ∩ middle))
  rw [he, hu, measure_union ha
    ((measurable_axialCap 0).preimage preserving_reflect.measurable),
    preserving_reflect.measure_preimage (measurable_axialCap 0).nullMeasurableSet,
    volume_axialCap le_rfl zero_le_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

private theorem volume_octahedron_real : volume.real octahedron = 4/3 := by
  rw [Measure.real, volume_octahedron, ENNReal.toReal_ofReal (by norm_num)]

private theorem octahedron_finite : volume octahedron ≠ ∞ :=
  volume_octahedron.trans_ne ENNReal.ofReal_ne_top

/-- The normalized volume of points whose half-CHSH score is at most the real threshold. -/
noncomputable def octahedronCDF (b : ℝ) : ℝ :=
  volume.real {p ∈ octahedron | Real.sqrt (scoreSq p.1 p.2.1 p.2.2) ≤ b} /
    volume.real octahedron

private theorem cdf_cell {b : ℝ} (hb : 0 ≤ b) :
    octahedronCDF b = volume.real (octahedron ∩ cylinderSolid b) / (4/3) := by
  rw [octahedronCDF, volume_octahedron_real]
  congr 2
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, cylinderSolid]
  rw [Real.sqrt_le_iff, and_iff_right hb]

private theorem cdf_at_boundaries (b : ℝ) :
    (b ≤ 0 → octahedronCDF b = 0) ∧ (1 ≤ b → octahedronCDF b = 1) := by
  constructor
  · intro hb
    rcases hb.lt_or_eq with hb | rfl
    · have he : {p ∈ octahedron | Real.sqrt (scoreSq p.1 p.2.1 p.2.2) ≤ b} = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro p hp
        exact hb.not_ge ((Real.sqrt_nonneg _).trans hp.2)
      simp [octahedronCDF, he]
    · rw [cdf_cell le_rfl]
      have hvol : volume (cylinderSolid 0) = 0 := by rw [volume_solid le_rfl]; norm_num
      simp [Measure.real, measure_mono_null inter_subset_right hvol]
  · intro hb
    rw [cdf_cell (zero_le_one.trans hb)]
    have hsub : octahedron ⊆ cylinderSolid b := by
      rintro ⟨x,y,z⟩ hp
      change |x| + |y| + |z| ≤ 1 at hp
      apply (solid_mem ..).2
      have bound (a c : ℝ) (h : |a| + |c| ≤ 1) : a^2 + c^2 ≤ b^2 := by
        have hs := (sq_le_sq₀ (add_nonneg (abs_nonneg a) (abs_nonneg c))
          (zero_le_one.trans hb)).2 (h.trans hb)
        nlinarith [sq_abs a, sq_abs c, mul_nonneg (abs_nonneg a) (abs_nonneg c)]
      exact ⟨bound x y (by linarith [abs_nonneg z]), bound x z (by linarith [abs_nonneg y]),
        bound y z (by linarith [abs_nonneg x])⟩
    rw [inter_eq_left.2 hsub, volume_octahedron_real]
    norm_num

/-- The exact vanishing and saturation thresholds of the cumulative law. -/
theorem octahedronCDF_outside (b : ℝ) :
    let G := octahedronCDF b
    (G = 0 ↔ b ≤ 0) ∧ (G = 1 ↔ 1 ≤ b) := by
  let magnitude := fun p : Triple => |p.1| + |p.2.1| + |p.2.2|
  let score := fun p : Triple => Real.sqrt (scoreSq p.1 p.2.1 p.2.2)
  let sublevel := {p ∈ octahedron | score p ≤ b}
  have hmagnitude : Continuous magnitude := by dsimp [magnitude]; fun_prop
  have hscore : Continuous score := by dsimp [score, scoreSq]; fun_prop
  have hsublevel : MeasurableSet sublevel :=
    measurable_octahedron.inter (measurableSet_le hscore.measurable measurable_const)
  have hsubset : sublevel ⊆ octahedron := fun _ hp => hp.1
  have hinterior : {p | magnitude p < 1} ⊆ octahedron :=
    fun p (hp : magnitude p < 1) => hp.le
  change (octahedronCDF b = 0 ↔ b ≤ 0) ∧ (octahedronCDF b = 1 ↔ 1 ≤ b)
  refine ⟨⟨?_, (cdf_at_boundaries b).1⟩, ⟨?_, (cdf_at_boundaries b).2⟩⟩
  · intro hzero
    by_contra! hb
    let origin : Triple := (0, 0, 0)
    have hm : {p | magnitude p < 1} ∈ 𝓝 origin :=
      (isOpen_lt hmagnitude continuous_const).mem_nhds (by norm_num [magnitude, origin])
    have hs : {p | score p < b} ∈ 𝓝 origin :=
      (isOpen_lt hscore continuous_const).mem_nhds (by simpa [score, scoreSq, origin] using hb)
    have hn : sublevel ∈ 𝓝 origin :=
      mem_of_superset (inter_mem hm hs) fun _ hp => ⟨hinterior hp.1, hp.2.le⟩
    have hpos : 0 < volume.real sublevel := ENNReal.toReal_pos
      (Measure.measure_pos_of_mem_nhds volume hn).ne'
      (measure_lt_top_of_subset hsubset octahedron_finite).ne
    change volume.real sublevel / volume.real octahedron = 0 at hzero
    rw [volume_octahedron_real] at hzero
    exact (div_pos hpos (by norm_num : (0 : ℝ) < 4/3)).ne' hzero
  · intro hone
    by_contra! hb
    let a : ℝ := (max b 0 + 1) / 2
    let axial : Triple := (a, 0, 0)
    have hmax : max b 0 < 1 := max_lt hb zero_lt_one
    have ha : 0 ≤ a := by dsimp [a]; linarith [le_max_right b 0]
    have hb' : b < a := by dsimp [a]; linarith [le_max_left b 0]
    have ha' : a < 1 := by dsimp [a]; linarith
    have hm : {p | magnitude p < 1} ∈ 𝓝 axial :=
      (isOpen_lt hmagnitude continuous_const).mem_nhds
        (by simpa [magnitude, axial, abs_of_nonneg ha] using ha')
    have hs : {p | b < score p} ∈ 𝓝 axial :=
      (isOpen_lt continuous_const hscore).mem_nhds
        (by simpa [score, scoreSq, axial, sq_nonneg a, Real.sqrt_sq ha] using hb')
    have hn : octahedron \ sublevel ∈ 𝓝 axial :=
      mem_of_superset (inter_mem hm hs) fun _ hp => ⟨hinterior hp.1, fun h => hp.2.not_ge h.2⟩
    have hpos : 0 < volume.real (octahedron \ sublevel) := ENNReal.toReal_pos
      (Measure.measure_pos_of_mem_nhds volume hn).ne'
      (measure_lt_top_of_subset sdiff_subset octahedron_finite).ne
    rw [measureReal_sdiff hsubset hsublevel octahedron_finite] at hpos
    change volume.real sublevel / volume.real octahedron = 1 at hone
    rw [volume_octahedron_real] at hpos hone
    linarith [(div_eq_iff (by norm_num : (4/3 : ℝ) ≠ 0)).mp hone]

/-- The intersection of the two strict cylinder caps adjacent across the z-plane. -/
def adjacentIntersection (b : ℝ) : Set Triple :=
  {p ∈ cylinderSolid b | 1 + |p.2.2| < p.1 + p.2.1}

/-- Ordinary three-dimensional volume of one adjacent cap intersection. -/
noncomputable def adjacentVolume (b : ℝ) : ℝ := volume.real (adjacentIntersection b)

private theorem measurable_adjacent (b : ℝ) : MeasurableSet (adjacentIntersection b) :=
  (solid_measurable b).inter (measurableSet_lt
    (show Measurable (fun p : Triple => 1 + |p.2.2|) by fun_prop)
    (show Measurable (fun p : Triple => p.1 + p.2.1) by fun_prop))

private noncomputable def rotateXY : Triple → Triple :=
  (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ Triple) ∘
    Prod.map rotate id ∘ (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ Triple).symm

private theorem preserving_rotateXY : MeasurePreserving rotateXY := by
  have hrot : MeasurePreserving rotate := by
    have hm : Measurable rotate := by unfold rotate; fun_prop
    refine ⟨hm, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm hs, ← volume_rotate (rotate ⁻¹' s)]
    congr 1
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      exact ⟨rotate p, by simpa only [mem_preimage, rotate_involutive p], rotate_involutive p⟩
  have ha := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)
  exact ha.comp ((hrot.prod (MeasurePreserving.id (volume : Measure ℝ))).comp
    (ha.symm MeasurableEquiv.prodAssoc))

private theorem rotateXY_apply (x y z : ℝ) :
    rotateXY (x,y,z) = ((rotate (x,y)).1, (rotate (x,y)).2, z) := rfl

private def overlapChart (b : ℝ) : Set Triple :=
  {p | p.1 ∈ Ioc (cutoff 1) b ∧ |p.2.1| ≤ arc b p.1 ∧ |p.2.2| < Real.sqrt 2 * p.1 - 1}

private theorem measurable_overlapChart (b : ℝ) : MeasurableSet (overlapChart b) :=
  (measurableSet_Ioc.preimage measurable_fst).inter
    ((measurableSet_le (show Measurable (fun p : Triple => |p.2.1|) by fun_prop)
      (show Measurable (fun p : Triple => arc b p.1) by unfold arc; fun_prop)).inter
      (measurableSet_lt (show Measurable (fun p : Triple => |p.2.2|) by fun_prop)
        (show Measurable (fun p : Triple => Real.sqrt 2 * p.1 - 1) by fun_prop)))

private theorem adjacent_eq_chart {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    adjacentIntersection b = rotateXY ⁻¹' overlapChart b := by
  ext ⟨x,y,z⟩
  let u := (rotate (x,y)).1
  let v := (rotate (x,y)).2
  have hs : 0 < Real.sqrt 2 := by positivity
  have hu : Real.sqrt 2 * u = x+y := by dsimp [u, rotate]; field_simp
  have hr : u^2+v^2 = x^2+y^2 := rotate_score (x,y)
  have hβ : 0 < cutoff 1 := by unfold cutoff; positivity
  change ((x,y,z) ∈ cylinderSolid b ∧ 1 + |z| < x+y) ↔
    rotateXY (x,y,z) ∈ overlapChart b
  rw [rotateXY_apply]
  change (_ ∧ _) ↔ (cutoff 1 < u ∧ u ≤ b) ∧ |v| ≤ arc b u ∧
    |z| < Real.sqrt 2 * u - 1
  have hc : cutoff 1 < u ↔ 1 < Real.sqrt 2 * u := by
    rw [cutoff, div_lt_iff₀ hs, mul_comm]
  constructor
  · rintro ⟨hcyl,hface⟩
    have hul := hc.2 (by rw [hu]; linarith [abs_nonneg z])
    have hd := ((solid_mem ..).1 hcyl).1
    have hrad : u^2+v^2 ≤ b^2 := hr.trans_le hd
    have hub := (sq_le_sq₀ (hβ.le.trans hul.le) hb).1 (by nlinarith [sq_nonneg v])
    refine ⟨⟨hul,hub⟩, ?_, by linarith⟩
    apply (sq_le_sq₀ (abs_nonneg v) (Real.sqrt_nonneg (b^2-u^2))).1
    rw [sq_abs, Real.sq_sqrt (by nlinarith [sq_nonneg v])]
    linarith
  · rintro ⟨⟨hul,hub⟩,hv',hz⟩
    have hun := hβ.le.trans hul.le
    have hu2 : u^2 ≤ b^2 := (sq_le_sq₀ hun hb).2 hub
    have hv2 := (sq_le_sq₀ (abs_nonneg v) (Real.sqrt_nonneg (b^2-u^2))).2 hv'
    rw [sq_abs, Real.sq_sqrt (sub_nonneg.mpr hu2)] at hv2
    have hxy : x^2+y^2 ≤ b^2 := by linarith
    have hx : x ≤ 1 :=
      ((sq_le_sq₀ (abs_nonneg x) hb).1 (by rw [sq_abs]; nlinarith [sq_nonneg y])).trans hb'
        |>.trans' (le_abs_self x)
    have hy : y ≤ 1 :=
      ((sq_le_sq₀ (abs_nonneg y) hb).1 (by rw [sq_abs]; nlinarith [sq_nonneg x])).trans hb'
        |>.trans' (le_abs_self y)
    have hzx : |z| ≤ x := by linarith
    have hzy : |z| ≤ y := by linarith
    have hz2 (a : ℝ) (ha : |z| ≤ a) : z^2 ≤ a^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z) ((abs_nonneg z).trans ha)).2 ha
    exact ⟨(solid_mem ..).2 ⟨hxy, by linarith [hz2 y hzy],
      by linarith [hz2 x hzx]⟩, by linarith⟩

private noncomputable def overlapHeight (b u : ℝ) : ℝ := 4 * ((Real.sqrt 2 * u - 1) * arc b u)

private theorem volume_overlapChart {b : ℝ} (hb : cutoff 1 ≤ b) :
    volume (overlapChart b) = ENNReal.ofReal (∫ u in cutoff 1..b, overlapHeight b u) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hh (u : ℝ) (hu : u ∈ Ioc (cutoff 1) b) : 0 ≤ Real.sqrt 2 * u - 1 := by
    have h := (div_lt_iff₀ hs).1 hu.1
    nlinarith
  apply volume_by_sections _ (measurable_overlapChart b) hb (overlapHeight b)
    (by unfold overlapHeight arc; fun_prop)
    (fun u hu => mul_nonneg (by norm_num) (mul_nonneg (hh u hu) (Real.sqrt_nonneg _)))
  intro u
  by_cases hu : u ∈ Ioc (cutoff 1) b
  · rw [indicator_of_mem hu]
    have he : Prod.mk u ⁻¹' overlapChart b =
        Icc (-arc b u) (arc b u) ×ˢ Ioo (-(Real.sqrt 2 * u - 1)) (Real.sqrt 2 * u - 1) := by
      ext p
      change (_ ∧ _) ↔ p ∈ _
      simp only [hu, true_and, mem_prod, mem_Icc, mem_Ioo, abs_le, abs_lt]
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith [Real.sqrt_nonneg (b^2-u^2), (show 0 ≤ arc b u from Real.sqrt_nonneg _)])]
    congr 1
    unfold overlapHeight
    ring
  · have he : Prod.mk u ⁻¹' overlapChart b = ∅ := by
      ext p
      change (u ∈ Ioc (cutoff 1) b ∧ _) ↔ p ∈ (∅ : Set (ℝ × ℝ))
      simp only [hu, false_and, mem_empty_iff_false]
    rw [indicator_of_notMem hu, he, measure_empty]

private theorem adjacentVolume_unit {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (adjacentVolume b = if b ≤ cutoff 1 then 0 else
      4 * ∫ u in cutoff 1..b, (Real.sqrt 2 * u - 1) * Real.sqrt (b^2-u^2)) ∧
    (0 < adjacentVolume b ↔ cutoff 1 < b) := by
  have hchart : adjacentVolume b = (volume (overlapChart b)).toReal := by
    rw [adjacentVolume, Measure.real, adjacent_eq_chart hb hb',
      preserving_rotateXY.measure_preimage (measurable_overlapChart b).nullMeasurableSet]
  by_cases h : b ≤ cutoff 1
  · have he : overlapChart b = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro p hp
      exact hp.1.1.not_ge (hp.1.2.trans h)
    simp [hchart, he, h, not_lt.mpr h]
  · have hc := lt_of_not_ge h
    have hs : 0 < Real.sqrt 2 := by positivity
    have hpos : 0 < ∫ u in cutoff 1..b, (Real.sqrt 2 * u - 1) * Real.sqrt (b^2-u^2) := by
      apply intervalIntegral.integral_pos hc (by fun_prop)
      · intro u hu
        have hu' := (div_le_iff₀ hs).1 hu.1.le
        exact mul_nonneg (by linarith [mul_comm u (Real.sqrt 2)]) (Real.sqrt_nonneg _)
      · let u := (cutoff 1 + b) / 2
        have hlu : cutoff 1 < u := by dsimp [u]; linarith
        have hub : u < b := by dsimp [u]; linarith
        have hnu : 0 ≤ u := (show 0 ≤ cutoff 1 by unfold cutoff; positivity).trans hlu.le
        have hu' := (div_lt_iff₀ hs).1 hlu
        refine ⟨u, ⟨hlu.le, hub.le⟩, mul_pos (by linarith [mul_comm u (Real.sqrt 2)]) ?_⟩
        exact Real.sqrt_pos.2 (sub_pos.mpr ((sq_lt_sq₀ hnu hb).2 hub))
    have hheight : (∫ u in cutoff 1..b, overlapHeight b u) =
        4 * ∫ u in cutoff 1..b, (Real.sqrt 2 * u - 1) * Real.sqrt (b^2-u^2) :=
      intervalIntegral.integral_const_mul ..
    have hvol : adjacentVolume b =
        4 * ∫ u in cutoff 1..b, (Real.sqrt 2 * u - 1) * Real.sqrt (b^2-u^2) := by
      rw [hchart, volume_overlapChart hc.le, hheight,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hpos.le)]
    have hpositive : 0 < adjacentVolume b := hvol.symm ▸ mul_pos (by norm_num) hpos
    exact ⟨by simpa only [ite_eq_right h] using hvol, by simp [hpositive, hc]⟩

private theorem cylinderSolid_abs (b : ℝ) : cylinderSolid |b| = cylinderSolid b := by
  simp only [cylinderSolid, sq_abs]

/-- The sharp overlap thresholds and the two-branch integral on the physical radius interval. -/
theorem adjacentVolume_exact (b : ℝ) :
    let B := adjacentVolume b
    (0 < B ↔ cutoff 1 < |b|) ∧ (B = 0 ↔ |b| ≤ cutoff 1) ∧
    (0 ≤ b → b ≤ 1 → B = if b ≤ cutoff 1 then 0 else
      4 * ∫ u in cutoff 1..b, (Real.sqrt 2 * u - 1) * Real.sqrt (b^2-u^2)) := by
  have habs : adjacentVolume |b| = adjacentVolume b := by
    simp only [adjacentVolume, adjacentIntersection, cylinderSolid_abs]
  have hpos : 0 < adjacentVolume b ↔ cutoff 1 < |b| := by
    rw [← habs]
    by_cases hr : |b| ≤ 1
    · exact (adjacentVolume_unit (abs_nonneg b) hr).2
    · have hβ₀ : 0 ≤ cutoff 1 := by unfold cutoff; positivity
      have hβ : cutoff 1 < 1 := by
        apply (sq_lt_sq₀ hβ₀ zero_le_one).mp
        rw [cutoff_sq]
        norm_num
      have hlarge := lt_of_not_ge hr
      have hsubset : adjacentIntersection 1 ⊆ adjacentIntersection |b| := by
        intro p hp
        exact ⟨hp.1.trans ((sq_le_sq₀ zero_le_one (abs_nonneg b)).2 hlarge.le), hp.2⟩
      have hfinite : volume (adjacentIntersection |b|) ≠ ∞ :=
        (measure_lt_top_of_subset (fun _ hp => hp.1)
          ((volume_solid (abs_nonneg b)).trans_ne ENNReal.ofReal_ne_top)).ne
      have hunit := (adjacentVolume_unit zero_le_one le_rfl).2.mpr hβ
      exact iff_of_true (hunit.trans_le (measureReal_mono hsubset hfinite)) (hβ.trans hlarge)
  have hzero : adjacentVolume b = 0 ↔ |b| ≤ cutoff 1 := by
    have hn : adjacentVolume b ≤ 0 ↔ adjacentVolume b = 0 :=
      ⟨fun h => le_antisymm h measureReal_nonneg, le_of_eq⟩
    rw [← hn, ← not_lt, hpos, not_lt]
  exact ⟨hpos, hzero, fun hb hb' => (adjacentVolume_unit hb hb').1⟩

private theorem solid_reflect (b : ℝ) (p : Triple) :
    reflect p ∈ cylinderSolid b ↔ p ∈ cylinderSolid b := by
  rcases p with ⟨x,y,z⟩
  simp [reflect, solid_mem]

private theorem reflected_physical_flip (i : Fin 4) (p : Triple) :
    reflect (flip i p) ∈ tetrahedron ↔ reflect p ∈ tetrahedron := by
  rcases p with ⟨x,y,z⟩
  fin_cases i <;> dsimp [tetrahedron, reflect, flip, flipX, flipY] <;> simp only [physical_iff, neg_neg]
  all_goals
    constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private def reflectedExterior (b : ℝ) : Set Triple := reflect ⁻¹' (cylinderSolid b \ tetrahedron)

private theorem measurable_reflectedExterior (b : ℝ) : MeasurableSet (reflectedExterior b) :=
  ((solid_measurable b).diff tetrahedron_measurable).preimage preserving_reflect.measurable

private def overlapAxes (i : Fin 3) (p : Triple) : Triple :=
  ![p, swapYZ p, swapYZ (swapXY p)] i

private theorem preserving_overlapAxes (i : Fin 3) : MeasurePreserving (overlapAxes i) := by
  fin_cases i
  · exact MeasurePreserving.id volume
  · exact preserving_swapYZ
  · exact preserving_swapYZ.comp preserving_swapXY

private theorem overlap_partition (b : ℝ) :
    cap b 0 ∩ reflectedExterior b = ⋃ i, overlapAxes i ⁻¹' adjacentIntersection b := by
  ext ⟨x,y,z⟩
  have hcap : (x,y,z) ∈ cap b 0 ↔ (x,y,z) ∈ cylinderSolid b ∧ 1 < x+y+z := Iff.rfl
  simp only [mem_inter_iff, hcap, reflectedExterior, mem_preimage, Set.mem_sdiff,
    tetrahedron, reflect, mem_ofPred_eq, physical_iff, mem_iUnion,
    Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, overlapAxes, Matrix.cons_val_zero,
    Matrix.cons_val_succ, adjacentIntersection, swapXY, swapYZ]
  have aux (x y z : ℝ) : 1 + |z| < x+y ↔ 1 < x+y+z ∧ 1 < x+y-z := by
    rw [← lt_sub_iff_add_lt', abs_lt]
    constructor <;> intro h <;> rcases h with ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
  constructor
  · rintro ⟨⟨hs,hf⟩,_,ht⟩
    have hnon : ¬ (1 < x+z-y ∨ 1 < y+z-x ∨ 1 < x+y-z) → False := by
      intro h
      push Not at h
      apply ht
      exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2], by linarith⟩
    have hs' := (solid_mem ..).1 hs
    rcases not_not.mp hnon with h | h | h
    · exact Or.inr (Or.inl ⟨(solid_mem ..).2 ⟨hs'.2.1, hs'.1, by linarith [hs'.2.2]⟩,
        (aux ..).2 ⟨by linarith, h⟩⟩)
    · exact Or.inr (Or.inr ⟨(solid_mem ..).2 ⟨hs'.2.2, by linarith [hs'.1], by linarith [hs'.2.1]⟩,
        (aux ..).2 ⟨by linarith, h⟩⟩)
    · exact Or.inl ⟨hs, (aux ..).2 ⟨hf,h⟩⟩
  · rintro (⟨hs,h⟩ | ⟨hs,h⟩ | ⟨hs,h⟩)
    all_goals
      obtain ⟨h₁,h₂⟩ := (aux ..).1 h
      obtain ⟨hxy,hxz,hyz⟩ := (solid_mem ..).1 hs
      have hc : (x,y,z) ∈ cylinderSolid b := (solid_mem ..).2
        ⟨by linarith [hxy,hxz,hyz], by linarith [hxy,hxz,hyz], by linarith [hxy,hxz,hyz]⟩
      exact ⟨⟨hc,by linarith⟩,(solid_reflect b (x,y,z)).2 hc,fun ht => by linarith [ht.1,ht.2.1,ht.2.2.1]⟩

private theorem overlap_disjoint {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Pairwise (Disjoint on fun i => overlapAxes i ⁻¹' adjacentIntersection b) := by
  intro i j hij
  apply Set.disjoint_left.2
  rintro ⟨x,y,z⟩ hi hj
  have hbox (p : Triple) (h : p ∈ cylinderSolid b) :
      p.1 ≤ 1 ∧ p.2.1 ≤ 1 ∧ p.2.2 ≤ 1 := by
    rcases p with ⟨a,c,d⟩
    obtain ⟨ha,hc,hd⟩ := solid_coord hb h
    exact ⟨(le_abs_self a).trans (ha.trans hb'), (le_abs_self c).trans (hc.trans hb'),
      (le_abs_self d).trans (hd.trans hb')⟩
  have hcell := hbox _ hi.1
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    dsimp [overlapAxes, adjacentIntersection, swapXY, swapYZ] at hi hj hcell
    linarith [hi.2, hj.2, hcell.1, hcell.2.1, hcell.2.2,
      le_abs_self x, le_abs_self y, le_abs_self z]

private theorem volume_firstOverlap {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    volume (cap b 0 ∩ reflectedExterior b) = 3 * volume (adjacentIntersection b) := by
  rw [overlap_partition b, measure_iUnion (overlap_disjoint hb hb')
    (fun i => (measurable_adjacent b).preimage (preserving_overlapAxes i).measurable)]
  simp_rw [fun i => (preserving_overlapAxes i).measure_preimage (measurable_adjacent b).nullMeasurableSet]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem cap_overlap_transport (b : ℝ) (i : Fin 4) :
    cap b i ∩ reflectedExterior b = flip i ⁻¹' (cap b 0 ∩ reflectedExterior b) := by
  ext p
  simp only [mem_inter_iff, mem_preimage, cap, reflectedExterior, Set.mem_sdiff,
    solid_reflect, solid_flip, reflected_physical_flip]
  rfl

private theorem volume_doubleExterior {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    volume ((cylinderSolid b \ tetrahedron) ∩ reflectedExterior b) =
      12 * volume (adjacentIntersection b) := by
  rw [exterior_eq_caps, iUnion_inter, measure_iUnion]
  · have hv (i : Fin 4) : volume (cap b i ∩ reflectedExterior b) =
        volume (cap b 0 ∩ reflectedExterior b) := by
      rw [cap_overlap_transport, (preserving_flip i).measure_preimage
        ((cap_measurable b 0).inter (measurable_reflectedExterior b)).nullMeasurableSet]
    simp_rw [hv]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      volume_firstOverlap hb hb', ← mul_assoc]
    norm_num
  · intro i j hij
    exact (caps_disjoint hb hb' hij).mono inter_subset_left inter_subset_left
  · exact fun i => (cap_measurable b i).inter (measurable_reflectedExterior b)

/-- Inclusion–exclusion with four caps of each parity and twelve adjacent pairs. -/
theorem octahedronCDF_balance {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    octahedronCDF b = 6*(2-Real.sqrt 2)*b^3 - 4*clippingLoss b + 9*adjacentVolume b := by
  have hf : volume (cylinderSolid b) ≠ ∞ :=
    (volume_solid hb).trans_ne ENNReal.ofReal_ne_top
  have hn {s : Set Triple} (h : s ⊆ cylinderSolid b) : volume s ≠ ∞ :=
    ne_top_of_le_ne_top hf (measure_mono h)
  have hr : reflectedExterior b = cylinderSolid b \ reflect ⁻¹' tetrahedron := by
    ext p
    simp [reflectedExterior, solid_reflect]
  have hd : cylinderSolid b \ octahedron =
      (cylinderSolid b \ tetrahedron) ∪ reflectedExterior b := by
    rw [octahedron_eq_tetrahedra, hr, sdiff_inter]
  have h₁ := measureReal_inter_add_sdiff (s := cylinderSolid b) measurable_octahedron hf
  have h₂ := measureReal_union_add_inter (s := cylinderSolid b \ tetrahedron)
    (measurable_reflectedExterior b) (hn sdiff_subset) (hn (hr ▸ sdiff_subset))
  have he : volume.real (reflectedExterior b) = volume.real (cylinderSolid b \ tetrahedron) := by
    rw [Measure.real, reflectedExterior, preserving_reflect.measure_preimage
      ((solid_measurable b).diff tetrahedron_measurable).nullMeasurableSet]
    rfl
  have hpair : volume.real ((cylinderSolid b \ tetrahedron) ∩ reflectedExterior b) =
      12 * adjacentVolume b := by
    rw [Measure.real, volume_doubleExterior hb hb', ENNReal.toReal_mul]
    simp [adjacentVolume, Measure.real]
  have hs : volume.real (cylinderSolid b) = 8*(2-Real.sqrt 2)*b^3 := by
    have hroot : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
    rw [Measure.real, volume_solid hb, ENNReal.toReal_ofReal (by positivity)]
  rw [hd, hs, inter_comm] at h₁
  rw [he, hpair] at h₂
  rw [cdf_cell hb, clippingLoss, volume_tetrahedron_real]
  linarith


private def axialTail (s : ℝ) : Set Triple :=
  {p ∈ octahedron | s < |p.1| ∨ s < |p.2.1| ∨ s < |p.2.2|}

private def absAxialCap (s : ℝ) : Set Triple := {p ∈ octahedron | s < |p.1|}

private theorem volume_absAxialCap {s : ℝ} (hs : 0 ≤ s) :
    volume (absAxialCap s) = 2 * volume (axialCap s) := by
  have he : absAxialCap s = axialCap s ∪ reflect ⁻¹' axialCap s := by
    ext p
    simp only [absAxialCap, axialCap, octahedron, reflect, mem_ofPred_eq, mem_union,
      mem_preimage, abs_neg, lt_abs, and_or_left]
  have hd : Disjoint (axialCap s) (reflect ⁻¹' axialCap s) := by
    refine Set.disjoint_left.2 ?_
    intro p hp hq
    have h₁ : s < p.1 := hp.2
    have h₂ : s < -p.1 := hq.2
    linarith
  rw [he, measure_union hd ((measurable_axialCap s).preimage preserving_reflect.measurable),
    preserving_reflect.measure_preimage (measurable_axialCap s).nullMeasurableSet, two_mul]

private def axialAxes (i : Fin 3) (p : Triple) : Triple :=
  ![p, swapXY p, swapXY (swapYZ p)] i

private theorem preserving_axialAxes (i : Fin 3) : MeasurePreserving (axialAxes i) := by
  fin_cases i
  · exact MeasurePreserving.id volume
  · exact preserving_swapXY
  · exact preserving_swapXY.comp preserving_swapYZ

private theorem volume_axialTail {s : ℝ} (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    volume.real (axialTail s) = 4*(1-s)^3 := by
  have he : axialTail s = ⋃ i, axialAxes i ⁻¹' absAxialCap s := by
    ext ⟨x,y,z⟩
    simp only [axialTail, absAxialCap, octahedron, mem_ofPred_eq, mem_iUnion, mem_preimage,
      Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    constructor
    · rintro ⟨h,hx|hy|hz⟩
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr (Or.inl ⟨by change |y| + |x| + |z| ≤ 1; linarith,hy⟩)
      · exact Or.inr (Or.inr ⟨by change |z| + |x| + |y| ≤ 1; linarith,hz⟩)
    · rintro (⟨h,hx⟩ | ⟨h,hy⟩ | ⟨h,hz⟩)
      · exact ⟨h,Or.inl hx⟩
      · change |y| + |x| + |z| ≤ 1 at h
        exact ⟨by linarith,Or.inr (Or.inl hy)⟩
      · change |z| + |x| + |y| ≤ 1 at h
        exact ⟨by linarith,Or.inr (Or.inr hz)⟩
  have hd : Pairwise (Disjoint on fun i => axialAxes i ⁻¹' absAxialCap s) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro ⟨x,y,z⟩ hi hj
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      dsimp [axialAxes, absAxialCap, octahedron, swapXY, swapYZ] at hi hj
      linarith [hi.1,hi.2,hj.2,abs_nonneg x,abs_nonneg y,abs_nonneg z]
  have hm : MeasurableSet (absAxialCap s) :=
    measurable_octahedron.inter (measurableSet_lt measurable_const
      (show Measurable (fun p : Triple => |p.1|) by fun_prop))
  rw [Measure.real, he, measure_iUnion hd (fun i => hm.preimage (preserving_axialAxes i).measurable)]
  simp_rw [fun i => (preserving_axialAxes i).measure_preimage hm.nullMeasurableSet]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    volume_absAxialCap (by linarith : 0 ≤ s), volume_axialCap (by linarith : 0 ≤ s) hs']
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

private theorem axialTail_subset {b : ℝ} (hb : 0 ≤ b) :
    axialTail b ⊆ octahedron \ cylinderSolid b := by
  rintro ⟨x,y,z⟩ ⟨hp,hx|hy|hz⟩
  all_goals
    refine ⟨hp,fun h => ?_⟩
    obtain ⟨hx',hy',hz'⟩ := solid_coord hb h
  · exact hx.not_ge hx'
  · exact hy.not_ge hy'
  · exact hz.not_ge hz'

private theorem pair_near_axis {b a c : ℝ} (hb : 7/8 ≤ b) (hb' : b ≤ 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a+c ≤ 1) (hpair : b^2 < a^2+c^2) :
    b - 4*(1-b)^2 < max a c := by
  wlog hca : c ≤ a generalizing a c
  · rw [max_comm]
    exact this hc ha (by linarith) (by linarith) (le_of_not_ge hca)
  rw [max_eq_left hca]
  have hhalf : 1/2 ≤ a := by
    by_contra! h
    have ha2 := (sq_le_sq₀ ha (by norm_num : (0:ℝ) ≤ 1/2)).2 h.le
    have hc2 := (sq_le_sq₀ hc ha).2 hca
    have hb2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 7/8) (by linarith : 0 ≤ b)).2 hb
    linarith
  have ha' : a ≤ 1 := by linarith
  have hc2 := (sq_le_sq₀ hc (by linarith : 0 ≤ 1-a)).2 (by linarith : c ≤ 1-a)
  have hgap : 1-a ≤ 2*(1-b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 2*a-1 by linarith), sq_nonneg (1-b)]
  have hgap2 := (sq_le_sq₀ (by linarith : 0 ≤ 1-a) (by linarith : 0 ≤ 2*(1-b))).2 hgap
  by_contra! h
  have hba : 0 ≤ b-a := by nlinarith [sq_nonneg (1-b)]
  nlinarith [mul_nonneg hba (show 0 ≤ b+a-1 by linarith)]

private theorem tail_subset_axialTail {b : ℝ} (hb : 7/8 ≤ b) (hb' : b ≤ 1) :
    octahedron \ cylinderSolid b ⊆ axialTail (b-4*(1-b)^2) := by
  rintro ⟨x,y,z⟩ ⟨ho,hn⟩
  change |x| + |y| + |z| ≤ 1 at ho
  have negated : ¬ (x^2+y^2 ≤ b^2 ∧ x^2+z^2 ≤ b^2 ∧ y^2+z^2 ≤ b^2) :=
    fun h => hn ((solid_mem b x y z).2 h)
  simp only [not_and_or, not_le] at negated
  refine ⟨ho,?_⟩
  have estimate (a c d : ℝ) (h : |a|+|c|+|d| ≤ 1) (hp : b^2 < a^2+c^2) :
      b-4*(1-b)^2 < |a| ∨ b-4*(1-b)^2 < |c| := by
    apply lt_max_iff.1
    exact pair_near_axis hb hb' (abs_nonneg a) (abs_nonneg c)
      (by linarith [abs_nonneg d]) (by simpa only [sq_abs] using hp)
  rcases negated with h | h | h
  · rcases estimate x y z ho h with hx | hy
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy)
  · rcases estimate x z y (by linarith) h with hx | hz
    · exact Or.inl hx
    · exact Or.inr (Or.inr hz)
  · exact Or.inr (estimate y z x (by linarith) h)

private theorem octahedron_tail_bounds {b : ℝ} (hb : 7/8 ≤ b) (hb' : b < 1) :
    3*(1-b)^3 ≤ 1-octahedronCDF b ∧
      1-octahedronCDF b ≤ 3*(1-b+4*(1-b)^2)^3 := by
  let s := b-4*(1-b)^2
  have hs : 1/2 ≤ s := by
    have hg := (sq_le_sq₀ (by linarith : 0 ≤ 1-b) (by norm_num : (0:ℝ) ≤ 1/8)).2
      (show 1-b ≤ 1/8 by linarith)
    dsimp [s]
    nlinarith
  have hs' : s ≤ 1 := by dsimp [s]; nlinarith [sq_nonneg (1-b)]
  have hn {t : Set Triple} (ht : t ⊆ octahedron) : volume t ≠ ∞ :=
    ne_top_of_le_ne_top octahedron_finite (measure_mono ht)
  have hlow := measureReal_mono (μ := (volume : Measure Triple))
    (axialTail_subset (by linarith : 0 ≤ b)) (hn sdiff_subset)
  have hhigh := measureReal_mono (μ := (volume : Measure Triple))
    (tail_subset_axialTail hb hb'.le) (hn (fun _ hp => hp.1))
  rw [volume_axialTail (by linarith : 1/2 ≤ b) hb'.le] at hlow
  change volume.real (octahedron \ cylinderSolid b) ≤ volume.real (axialTail s) at hhigh
  rw [volume_axialTail hs hs'] at hhigh
  rw [cdf_cell (by linarith : 0 ≤ b)]
  have hcomp := measureReal_inter_add_sdiff (s := octahedron)
    (solid_measurable b) octahedron_finite
  rw [volume_octahedron_real] at hcomp
  dsimp [s] at hhigh
  constructor <;> linarith

/-- The strict upper tail has sharp cubic coefficient three at unit radius. -/
theorem octahedronCDF_cubic_limit :
    Tendsto (fun b => (1-octahedronCDF b)/(1-b)^3) (𝓝[<] (1 : ℝ)) (𝓝 3) := by
  have hnear : ∀ᶠ b in 𝓝[<] (1 : ℝ), 7/8 ≤ b ∧ b < 1 := by
    have hl : ∀ᶠ b : ℝ in 𝓝[<] (1 : ℝ), (7/8 : ℝ) < b :=
      (eventually_gt_nhds (by norm_num : (7/8 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hl, self_mem_nhdsWithin] with b h₁ h₂
    exact ⟨h₁.le,h₂⟩
  have hlim : Tendsto (fun b : ℝ => 3*(1+4*(1-b))^3) (𝓝[<] (1 : ℝ)) (𝓝 3) := by
    have hc : Continuous (fun b : ℝ => 3*(1+4*(1-b))^3) := by fun_prop
    have ht := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    convert ht using 1
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hnear] with b hb
    exact (le_div_iff₀ (pow_pos (sub_pos.mpr hb.2) 3)).2
      (octahedron_tail_bounds hb.1 hb.2).1
  · filter_upwards [hnear] with b hb
    have hpos : 0 < 1-b := sub_pos.mpr hb.2
    apply (div_le_iff₀ (pow_pos hpos 3)).2
    convert (octahedron_tail_bounds hb.1 hb.2).2 using 1; ring

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
