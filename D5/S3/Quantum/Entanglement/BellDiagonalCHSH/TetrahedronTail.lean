/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact strict CHSH volume tail and its cubic endpoint law. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Slice

/-! The strict spin CHSH tail under normalized volume on the Bell tetrahedron. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory Filter
open scoped ENNReal Topology

private abbrev Triple := ℝ × ℝ × ℝ

private def tetrahedron : Set Triple := {p | physical p.1 p.2.1 p.2.2}

private def strictTail (b : ℝ) : Set Triple :=
  {p ∈ tetrahedron | b ^ 2 < scoreSq p.1 p.2.1 p.2.2}

/-- The strict upper tail of half the optimized spin CHSH score, with uniform volume on
the physical Bell-diagonal correlation tetrahedron. -/
noncomputable def volumeTail (b : ℝ) : ℝ :=
  volume.real (strictTail b) / volume.real tetrahedron

private theorem physical_iff (x y z : ℝ) :
    physical x y z ↔
      0 ≤ 1+x-y+z ∧ 0 ≤ 1-x+y+z ∧ 0 ≤ 1+x+y-z ∧ 0 ≤ 1-x-y-z := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [weights] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i <;> simp [weights] <;> linarith

private theorem tetrahedron_measurable : MeasurableSet tetrahedron := by
  simp only [tetrahedron, physical_iff, Set.ofPred_and]
  refine (measurableSet_le measurable_const ?_).inter
    ((measurableSet_le measurable_const ?_).inter
      ((measurableSet_le measurable_const ?_).inter
        (measurableSet_le measurable_const ?_))) <;> fun_prop

private theorem tail_measurable (b : ℝ) : MeasurableSet (strictTail b) :=
  tetrahedron_measurable.inter
    (measurableSet_lt measurable_const (show Measurable (fun p : Triple =>
      scoreSq p.1 p.2.1 p.2.2) from by unfold scoreSq; fun_prop))

private theorem physical_section (x : ℝ) :
    (fun q : ℝ × ℝ => (x,q)) ⁻¹' tetrahedron =
      (fun q => planeLinear (1/2) (1/2) (-1/2) (1/2) q + (0,0)) ''
        (Icc (-(1+x)) (1+x) ×ˢ Icc (-(1-x)) (1-x)) := by
  ext ⟨y,z⟩
  change physical x y z ↔ _
  rw [physical_iff]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨(y-z,y+z), ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
      Prod.ext (by simp [planeLinear]; ring) (by simp [planeLinear]; ring)⟩
  · rintro ⟨⟨u,v⟩,⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩,he⟩
    have hy := congrArg Prod.fst he
    have hz := congrArg Prod.snd he
    simp [planeLinear] at hy hz
    change -(1+x) ≤ u at hu
    change u ≤ 1+x at hu'
    change -(1-x) ≤ v at hv
    change v ≤ 1-x at hv'
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem volume_tetrahedron : volume tetrahedron = ENNReal.ofReal (8/3 : ℝ) := by
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) tetrahedron = _
  rw [Measure.prod_apply tetrahedron_measurable]
  have hsec (x : ℝ) :
      volume ((fun q : ℝ × ℝ => (x,q)) ⁻¹' tetrahedron) =
        (Icc (-1 : ℝ) 1).indicator (fun x => ENNReal.ofReal (2*(1-x^2))) x := by
    rw [physical_section, volume_planeAffine]
    change _ * ((volume : Measure ℝ).prod volume) (_ ×ˢ _) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    rw [show |(1:ℝ)/2*(1/2)-1/2*(-1/2)| = 1/2 by norm_num]
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (show 0 ≤ 1+x - -(1+x) from
        by have := hx.1; linarith), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      congr 1
      ring
    · rw [indicator_of_notMem hx]
      have h : x < -1 ∨ 1 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
      rcases h with h | h
      · rw [ENNReal.ofReal_eq_zero.mpr (by linarith : 1+x - -(1+x) ≤ 0)]
        simp
      · rw [ENNReal.ofReal_eq_zero.mpr (by linarith : 1-x - -(1-x) ≤ 0)]
        simp
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  · have he : (∫ x in (-1:ℝ)..1, 2*(1-x^2)) = 2*(1-1^3/3) - 2*(-1-(-1)^3/3) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => 2*(x-x^3/3))
        (by norm_num) (by fun_prop) ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x _
      convert (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 3)).const_mul 2)
        using 1 <;> simp
    rw [he]
    norm_num
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
    have hab : |x| ≤ 1 := abs_le.mpr hx
    have := (sq_le_sq₀ (abs_nonneg x) (show (0:ℝ) ≤ 1 by norm_num)).2 hab
    rw [sq_abs] at this
    change 0 ≤ 2 * (1 - x^2)
    linarith

private def swapXY (p : Triple) : Triple := (p.2.1,p.1,p.2.2)
private def swapYZ (p : Triple) : Triple := (p.1,p.2.2,p.2.1)

private theorem preserving_prod {A B C D : Type} [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D] [SFinite (volume : Measure C)]
    {f : A → B} {g : C → D} (hf : MeasurePreserving f) (hg : MeasurePreserving g) :
    MeasurePreserving (Prod.map f g) := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  change Measure.map (Prod.map f g) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]

private theorem preserving_swapXY : MeasurePreserving swapXY := by
  have ha := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)
  have hs := preserving_prod (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)))
      (MeasurePreserving.id (volume : Measure ℝ))
  exact ha.comp (hs.comp (ha.symm MeasurableEquiv.prodAssoc))

private theorem preserving_swapYZ : MeasurePreserving swapYZ :=
  preserving_prod (MeasurePreserving.id (volume : Measure ℝ))
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))

private theorem tail_swapXY (b : ℝ) (p : Triple) :
    swapXY p ∈ strictTail b ↔ p ∈ strictTail b := by
  simp only [strictTail, tetrahedron, swapXY, mem_ofPred_eq, physical_iff, scoreSq]
  rw [add_comm (p.2.1 ^ 2) (p.1 ^ 2), max_comm (p.2.1 ^ 2 + p.2.2 ^ 2)]
  constructor <;> rintro ⟨⟨h₀,h₁,h₂,h₃⟩,h⟩ <;>
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,h⟩

private theorem tail_swapYZ (b : ℝ) (p : Triple) :
    swapYZ p ∈ strictTail b ↔ p ∈ strictTail b := by
  simp only [strictTail, tetrahedron, swapYZ, mem_ofPred_eq, physical_iff, scoreSq]
  rw [add_comm (p.2.2 ^ 2) (p.2.1 ^ 2), max_left_comm]
  constructor <;> rintro ⟨⟨h₀,h₁,h₂,h₃⟩,h⟩ <;>
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,h⟩

private def perm (i : Fin 6) (p : Triple) : Triple :=
  ![p, swapXY p, swapYZ p, swapXY (swapYZ p), swapYZ (swapXY p),
    swapXY (swapYZ (swapXY p))] i

private theorem preserving_perm (i : Fin 6) : MeasurePreserving (perm i) := by
  fin_cases i
  · exact MeasurePreserving.id volume
  · exact preserving_swapXY
  · exact preserving_swapYZ
  · exact preserving_swapXY.comp preserving_swapYZ
  · exact preserving_swapYZ.comp preserving_swapXY
  · exact preserving_swapXY.comp (preserving_swapYZ.comp preserving_swapXY)

private theorem tail_perm (b : ℝ) (i : Fin 6) (p : Triple) :
    perm i p ∈ strictTail b ↔ p ∈ strictTail b := by
  fin_cases i <;> simp [perm, tail_swapXY, tail_swapYZ]

private def sorted (p : Triple) : Prop := |p.2.2| ≤ |p.2.1| ∧ |p.2.1| ≤ |p.1|

private theorem sorted_measurable : MeasurableSet {p | sorted p} := by
  simp only [sorted, Set.ofPred_and]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

private theorem some_sorted (p : Triple) : ∃ i : Fin 6, sorted (perm i p) := by
  rcases le_total |p.2.1| |p.1| with hxy | hyx
  · rcases le_total |p.2.2| |p.2.1| with hzy | hyz
    · exact ⟨0,hzy,hxy⟩
    · rcases le_total |p.2.2| |p.1| with hzx | hxz
      · exact ⟨2,hyz,hzx⟩
      · exact ⟨3,hxy,hxz⟩
  · rcases le_total |p.2.2| |p.1| with hzx | hxz
    · exact ⟨1,hzx,hyx⟩
    · rcases le_total |p.2.2| |p.2.1| with hzy | hyz
      · exact ⟨4,hxz,hzy⟩
      · exact ⟨5,hyx,hyz⟩

private def ties : Set Triple :=
  {p | |p.1| = |p.2.1| ∨ |p.1| = |p.2.2| ∨ |p.2.1| = |p.2.2|}

private theorem volume_abs_graph (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    volume {p : Triple | |p.2.2| = f (p.1,p.2.1)} = 0 := by
  let S : Set ((ℝ × ℝ) × ℝ) := {p | |p.2| = f p.1}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) (hf.comp measurable_fst)
  have hm := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)
  change volume ((MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ Triple).symm ⁻¹' S) = 0
  rw [(hm.symm MeasurableEquiv.prodAssoc).measure_preimage hS.nullMeasurableSet]
  change ((volume : Measure (ℝ × ℝ)).prod volume) S = 0
  rw [Measure.prod_apply hS]
  have hn (q : ℝ × ℝ) : volume (Prod.mk q ⁻¹' S) = 0 := by
    apply measure_mono_null (t := ({f q} : Set ℝ) ∪ {-f q}) ?_
      (measure_union_null (measure_singleton _) (measure_singleton _))
    intro z hz
    change |z| = f q at hz
    rcases abs_choice z with h | h
    · exact Or.inl (by simpa [h] using hz)
    · exact Or.inr (by simp; linarith)
  simp [hn]

private theorem volume_ties : volume ties = 0 := by
  have hx := volume_abs_graph (fun p => |p.1|) (by fun_prop)
  have hy := volume_abs_graph (fun p => |p.2|) (by fun_prop)
  have hxy : volume {p : Triple | |p.1| = |p.2.1|} = 0 := by
    have hm : MeasurableSet {p : Triple | |p.2.2| = |p.1|} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have hp := preserving_swapYZ.measure_preimage hm.nullMeasurableSet
    rw [hx] at hp
    change volume {p : Triple | |p.2.1| = |p.1|} = 0 at hp
    convert hp using 2
    ext p
    exact eq_comm
  have hx' : volume {p : Triple | |p.1| = |p.2.2|} = 0 := by
    convert hx using 2
    ext p
    exact eq_comm
  have hy' : volume {p : Triple | |p.2.1| = |p.2.2|} = 0 := by
    convert hy using 2
    ext p
    exact eq_comm
  exact measure_union_null hxy (measure_union_null hx' hy')

private theorem sorted_overlap {i j : Fin 6} (hij : i ≠ j) {p : Triple}
    (hi : sorted (perm i p)) (hj : sorted (perm j p)) : p ∈ ties := by
  change |p.1| = |p.2.1| ∨ |p.1| = |p.2.2| ∨ |p.2.1| = |p.2.2|
  fin_cases i <;> fin_cases j <;> (try contradiction) <;>
    simp [sorted, perm, swapXY, swapYZ] at hi hj <;>
    obtain ⟨hi₁,hi₂⟩ := hi <;> obtain ⟨hj₁,hj₂⟩ := hj <;>
    first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
      exact Or.inr (Or.inr (by linarith))

private def sortedTail (b : ℝ) : Set Triple := strictTail b ∩ {p | sorted p}

private theorem sortedTail_measurable (b : ℝ) : MeasurableSet (sortedTail b) :=
  (tail_measurable b).inter sorted_measurable

private theorem volume_sortedTail (b : ℝ) : volume (strictTail b) = 6 * volume (sortedTail b) := by
  let S := fun i : Fin 6 => perm i ⁻¹' sortedTail b
  have he : strictTail b = ⋃ i, S i := by
    ext p
    simp only [mem_iUnion]
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := some_sorted p
      exact ⟨i,(tail_perm b i p).mpr hp,hi⟩
    · rintro ⟨i,hi⟩
      exact (tail_perm b i p).mp hi.1
  have hd : Pairwise (Function.onFun (AEDisjoint volume) S) := by
    intro i j hij
    exact measure_mono_null (fun _ hp => sorted_overlap hij hp.1.2 hp.2.2) volume_ties
  rw [he, measure_iUnion₀ hd]
  · simp only [S, fun i => (preserving_perm i).measure_preimage
      (sortedTail_measurable b).nullMeasurableSet, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  · intro i
    exact ((sortedTail_measurable b).preimage (preserving_perm i).measurable).nullMeasurableSet

private def flipX (p : Triple) : Triple := (-p.1,p.2.1,-p.2.2)
private def flipY (p : Triple) : Triple := (p.1,-p.2.1,-p.2.2)

private theorem preserving_neg_real : MeasurePreserving (fun x : ℝ => -x) :=
  Measure.measurePreserving_neg volume

private theorem preserving_flipX : MeasurePreserving flipX :=
  preserving_prod preserving_neg_real
    (preserving_prod (MeasurePreserving.id volume) preserving_neg_real)

private theorem preserving_flipY : MeasurePreserving flipY :=
  preserving_prod (MeasurePreserving.id volume)
    (preserving_prod preserving_neg_real preserving_neg_real)

private theorem sortedTail_flipX (b : ℝ) (p : Triple) :
    flipX p ∈ sortedTail b ↔ p ∈ sortedTail b := by
  simp only [sortedTail, mem_inter_iff, sorted, strictTail, tetrahedron, flipX,
    mem_ofPred_eq, physical_iff, scoreSq, even_two.neg_pow, abs_neg]
  constructor <;> rintro ⟨⟨⟨h₀,h₁,h₂,h₃⟩,h⟩,hs⟩ <;>
    exact ⟨⟨⟨by linarith,by linarith,by linarith,by linarith⟩,h⟩,hs⟩

private theorem sortedTail_flipY (b : ℝ) (p : Triple) :
    flipY p ∈ sortedTail b ↔ p ∈ sortedTail b := by
  simp only [sortedTail, mem_inter_iff, sorted, strictTail, tetrahedron, flipY,
    mem_ofPred_eq, physical_iff, scoreSq, even_two.neg_pow, abs_neg]
  constructor <;> rintro ⟨⟨⟨h₀,h₁,h₂,h₃⟩,h⟩,hs⟩ <;>
    exact ⟨⟨⟨by linarith,by linarith,by linarith,by linarith⟩,h⟩,hs⟩

private def flip (i : Fin 4) (p : Triple) : Triple :=
  ![p, flipX p, flipY p, flipX (flipY p)] i

private theorem preserving_flip (i : Fin 4) : MeasurePreserving (flip i) := by
  fin_cases i
  · exact MeasurePreserving.id volume
  · exact preserving_flipX
  · exact preserving_flipY
  · exact preserving_flipX.comp preserving_flipY

private theorem sortedTail_flip (b : ℝ) (i : Fin 4) (p : Triple) :
    flip i p ∈ sortedTail b ↔ p ∈ sortedTail b := by
  fin_cases i <;> simp [flip, sortedTail_flipX, sortedTail_flipY]

private theorem physical_x {x y z : ℝ} (h : physical x y z) : |x| ≤ 1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := (physical_iff x y z).mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem score_sorted {p : Triple} (hp : sorted p) :
    scoreSq p.1 p.2.1 p.2.2 = p.1^2 + p.2.1^2 := by
  have hz := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hp.1
  have hy := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hp.2
  simp only [sq_abs] at hz hy
  unfold scoreSq
  rw [max_eq_left (max_le (by linarith) (by linarith))]

private def chamber (b : ℝ) : Set Triple := {p ∈ sortedTail b | 0 < p.1 ∧ p.2.1 < 0}

private theorem chamber_measurable (b : ℝ) : MeasurableSet (chamber b) :=
  (sortedTail_measurable b).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const))

private theorem volume_chamber_factor {b : ℝ} (hb : 1 ≤ b) :
    volume (sortedTail b) = 4 * volume (chamber b) := by
  let S := fun i : Fin 4 => flip i ⁻¹' chamber b
  have he : sortedTail b = ⋃ i, S i := by
    ext p
    simp only [mem_iUnion]
    constructor
    · intro hp
      have ht := hp.1.2
      change b^2 < scoreSq p.1 p.2.1 p.2.2 at ht
      rw [score_sorted hp.2] at ht
      have hx := physical_x hp.1.1
      have hxx := (sq_le_sq₀ (abs_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)).2 hx
      have hyy := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hp.2.2
      simp only [sq_abs, one_pow] at hxx hyy
      have hb' : 1 ≤ b^2 := by nlinarith
      have hnx : p.1 ≠ 0 := by intro h; rw [h] at ht hyy; nlinarith
      have hny : p.2.1 ≠ 0 := by intro h; rw [h] at ht; nlinarith
      rcases lt_or_gt_of_ne hnx with hxp | hxp <;>
        rcases lt_or_gt_of_ne hny with hyp | hyp
      · exact ⟨1,(sortedTail_flip b 1 p).mpr hp,by change 0 < -p.1; linarith,hyp⟩
      · exact ⟨3,(sortedTail_flip b 3 p).mpr hp,by change 0 < -p.1; linarith,
          by change -p.2.1 < 0; linarith⟩
      · exact ⟨0,hp,hxp,hyp⟩
      · exact ⟨2,(sortedTail_flip b 2 p).mpr hp,hxp,by change -p.2.1 < 0; linarith⟩
    · rintro ⟨i,hi⟩
      exact (sortedTail_flip b i p).mp hi.1
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro p hi hj
    have hi' := hi.2
    have hj' := hj.2
    fin_cases i <;> fin_cases j <;> (try contradiction) <;>
      simp [flip, flipX, flipY] at hi' hj' <;>
      obtain ⟨hi₁,hi₂⟩ := hi' <;> obtain ⟨hj₁,hj₂⟩ := hj' <;> linarith
  rw [he, measure_iUnion hd]
  · simp only [S, fun i => (preserving_flip i).measure_preimage
      (chamber_measurable b).nullMeasurableSet, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  · intro i
    exact (chamber_measurable b).preimage (preserving_flip i).measurable

private noncomputable def cutoff (b : ℝ) : ℝ := b / Real.sqrt 2

private theorem cutoff_sq (b : ℝ) : cutoff b ^ 2 = b^2 / 2 := by
  rw [cutoff, div_pow, sqrt_two_sq]

private theorem cutoff_le_one {b : ℝ} (hb : b ≤ Real.sqrt 2) : cutoff b ≤ 1 :=
  (div_le_one (by positivity)).2 hb

private theorem sum_gt_one {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 1 ≤ b) (ht : b^2 < x^2 + y^2) : 1 < x+y := by
  by_contra! h
  have hsq := (sq_le_sq₀ (add_nonneg hx hy) zero_le_one).2 h
  nlinarith [mul_nonneg hx hy]

private theorem chamber_iff {b x y z : ℝ} (hb : 1 ≤ b) :
    (x,y,z) ∈ chamber b ↔
      x ∈ Ioc (cutoff b) 1 ∧ y ∈ Ico (-x) (-arc b x) ∧ z ∈ Icc (x-y-1) (-y) := by
  have ha : 0 ≤ cutoff b := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hab : 0 ≤ arc b x := Real.sqrt_nonneg _
  constructor
  · rintro ⟨⟨⟨hp,ht⟩,hs⟩,hx,hy⟩
    change 0 < x at hx
    change y < 0 at hy
    change b^2 < scoreSq x y z at ht
    rw [score_sorted hs] at ht
    change |z| ≤ |y| ∧ |y| ≤ |x| at hs
    rw [abs_of_neg hy, abs_of_pos hx] at hs
    have hx1 : x ≤ 1 := (abs_le.mp (physical_x hp)).2
    obtain ⟨_,h₁,_,_⟩ := (physical_iff x y z).mp hp
    have hsum := sum_gt_one hx.le (neg_nonneg.mpr hy.le) hb (by simpa using ht)
    have hz : 0 ≤ z := by linarith
    rw [abs_of_nonneg hz] at hs
    have hysq := (sq_le_sq₀ (neg_nonneg.mpr hy.le) hx.le).2 hs.2
    have hxa : cutoff b < x := (sq_lt_sq₀ ha hx.le).mp (by
      rw [cutoff_sq]
      nlinarith)
    have hrad : 0 ≤ b^2 - x^2 := by nlinarith
    have hay : arc b x < -y := (sq_lt_sq₀ hab (neg_nonneg.mpr hy.le)).mp (by
      rw [show arc b x ^ 2 = b^2 - x^2 from Real.sq_sqrt hrad]
      nlinarith)
    exact ⟨⟨hxa,hx1⟩,⟨by linarith [hs.2], by linarith⟩,⟨by linarith,hs.1⟩⟩
  · rintro ⟨⟨hxa,hx1⟩,⟨hyx,hy⟩,⟨hz₁,hz₂⟩⟩
    have hx := ha.trans_lt hxa
    have hy0 : y < 0 := by linarith
    have hrad : 0 ≤ b^2 - x^2 := by nlinarith
    have hay : arc b x < -y := by linarith
    have ht := (sq_lt_sq₀ hab (by linarith : 0 ≤ -y)).2 hay
    rw [show arc b x ^ 2 = b^2 - x^2 from Real.sq_sqrt hrad] at ht
    have hsum := sum_gt_one hx.le (by linarith : 0 ≤ -y) hb (by linarith [ht])
    have hz : 0 ≤ z := by linarith
    have hs : sorted (x,y,z) := by
      change |z| ≤ |y| ∧ |y| ≤ |x|
      rw [abs_of_nonneg hz, abs_of_neg hy0, abs_of_pos hx]
      exact ⟨hz₂,by linarith⟩
    have hp : physical x y z :=
      (physical_iff x y z).2 ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨⟨⟨hp,?_⟩,hs⟩,hx,hy0⟩
    change b^2 < scoreSq x y z
    rw [score_sorted hs]
    nlinarith

private noncomputable def tailIntegrand (b x : ℝ) : ℝ := (1-x)*(x-arc b x)

private theorem continuous_tailIntegrand (b : ℝ) : Continuous (tailIntegrand b) := by
  unfold tailIntegrand arc
  fun_prop

private theorem arc_le_x {b x : ℝ} (hb : 1 ≤ b) (hx : x ∈ Icc (cutoff b) 1) :
    arc b x ≤ x := by
  have hpos : 0 ≤ cutoff b := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hx0 := hpos.trans hx.1
  have hxx := (sq_le_sq₀ hpos hx0).2 hx.1
  have hx1 := hx.2
  rw [cutoff_sq] at hxx
  exact (Real.sqrt_le_iff.mpr ⟨hx0, by linarith⟩)

private theorem volume_chamber {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ Real.sqrt 2) :
    volume (chamber b) = ENNReal.ofReal (∫ x in cutoff b..1, tailIntegrand b x) := by
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) (chamber b) = _
  rw [Measure.prod_apply (chamber_measurable b)]
  have sections (x : ℝ) : volume (Prod.mk x ⁻¹' chamber b) =
      (Ioc (cutoff b) 1).indicator (fun x => ENNReal.ofReal (tailIntegrand b x)) x := by
    by_cases hx : x ∈ Ioc (cutoff b) 1
    · rw [indicator_of_mem hx]
      have hm : MeasurableSet (Prod.mk x ⁻¹' chamber b) :=
        (chamber_measurable b).preimage measurable_prodMk_left
      change ((volume : Measure ℝ).prod volume) (Prod.mk x ⁻¹' chamber b) = _
      rw [Measure.prod_apply hm]
      have inner (y : ℝ) : volume (Prod.mk y ⁻¹' (Prod.mk x ⁻¹' chamber b)) =
          (Ico (-x) (-arc b x)).indicator (fun _ => ENNReal.ofReal (1-x)) y := by
        by_cases hy : y ∈ Ico (-x) (-arc b x)
        · have he : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' chamber b) = Icc (x-y-1) (-y) := by
            ext z
            change (x,y,z) ∈ chamber b ↔ _
            simp [chamber_iff hb, hx, hy]
          rw [indicator_of_mem hy, he, Real.volume_Icc]
          congr 1
          ring
        · have he : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' chamber b) = (∅ : Set ℝ) := by
            ext z
            change (x,y,z) ∈ chamber b ↔ _
            simp [chamber_iff hb, hy]
          rw [indicator_of_notMem hy, he, measure_empty]
      simp_rw [inner]
      rw [lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ico, tailIntegrand, ENNReal.ofReal_mul (sub_nonneg.mpr hx.2)]
      congr 1
      ring
    · have he : Prod.mk x ⁻¹' chamber b = (∅ : Set (ℝ × ℝ)) := by
        ext ⟨y,z⟩
        change (x,y,z) ∈ chamber b ↔ _
        simp [chamber_iff hb, hx]
      rw [indicator_of_notMem hx, he, measure_empty]
  simp_rw [sections]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le (cutoff_le_one hb')]
  · exact (continuous_tailIntegrand b).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    exact mul_nonneg (sub_nonneg.mpr hx.2)
      (sub_nonneg.mpr (arc_le_x hb (Ioc_subset_Icc_self hx)))

private theorem volumeTail_integral {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ Real.sqrt 2) :
    volumeTail b = 9 * ∫ x in cutoff b..1, tailIntegrand b x := by
  have hn : 0 ≤ ∫ x in cutoff b..1, tailIntegrand b x :=
    intervalIntegral.integral_nonneg (cutoff_le_one hb') (fun x hx =>
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr (arc_le_x hb hx)))
  unfold volumeTail Measure.real
  rw [volume_tetrahedron, volume_sortedTail, volume_chamber_factor hb, volume_chamber hb hb',
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal (by norm_num)]
  norm_num
  ring

private theorem integral_x_arc {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    ∫ x in a..b, x * arc r x = -(arc r b)^3/3 + (arc r a)^3/3 := by
  let J := fun x => -(arc r x)^3/3
  have hJ : Continuous J := by dsimp [J, arc]; fun_prop
  have he : (∫ x in a..b, x * arc r x) = J b - J a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hJ.continuousOn ?_
      (Continuous.intervalIntegrable (by unfold arc; fun_prop) _ _)
    intro x hx
    have hx₀ := ha.trans_lt hx.1
    have hxr := hx.2.trans_le hb
    have hd : 0 < r^2-x^2 := by nlinarith
    have hs : 0 < arc r x := Real.sqrt_pos.2 hd
    have hrad := ((hasDerivAt_id x).pow 2).const_sub (r^2)
    have hroot := (Real.hasDerivAt_sqrt hd.ne').comp x hrad
    have H := ((hroot.pow 3).neg).div_const 3
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one] at H
    change HasDerivAt J (-(3 * arc r x ^ 2 *
      (1 / (2 * arc r x) * -(2*x))) / 3) x at H
    convert H using 1
    field_simp
  rw [he]
  dsimp [J]
  ring

private theorem one_div_sqrt_two : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have h : 0 < Real.sqrt 2 := by positivity
  field_simp
  nlinarith [sqrt_two_sq]

private theorem arcsin_one_div_sqrt_two : Real.arcsin (1 / Real.sqrt 2) = Real.pi/4 := by
  rw [one_div_sqrt_two, ← Real.sin_pi_div_four, Real.arcsin_sin] <;>
    linarith [Real.pi_pos]

private theorem integral_tail_closed {b : ℝ} (hb : 1 ≤ b) (hbr : b ≤ Real.sqrt 2) :
    9 * ∫ x in cutoff b..1, tailIntegrand b x =
      3/2 + 3*b^3 / Real.sqrt 2 - 3/2*(2*b^2+1)*Real.sqrt (b^2-1) -
        9/2*b^2*(Real.arcsin (1/b)-Real.pi/4) := by
  have hb0 : 0 < b := by linarith
  have hc : cutoff b ≤ 1 := cutoff_le_one hbr
  have hca : 0 ≤ cutoff b := div_nonneg hb0.le (Real.sqrt_nonneg _)
  have harc : Continuous (arc b) := by unfold arc; fun_prop
  have hp : Continuous (fun x : ℝ => x-x^2) := by fun_prop
  have hpa : Continuous (fun x : ℝ => x * arc b x) := continuous_id.mul harc
  have he : (∫ x in cutoff b..1, tailIntegrand b x) =
      (∫ x in cutoff b..1, x-x^2) - (∫ x in cutoff b..1, arc b x) +
        (∫ x in cutoff b..1, x*arc b x) := by
    rw [← intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (harc.intervalIntegrable _ _)]
    have hsub : Continuous (fun x => x - x^2 - arc b x) := hp.sub harc
    rw [← intervalIntegral.integral_add (hsub.intervalIntegrable _ _)
      (hpa.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    unfold tailIntegrand
    ring
  have hj : (∫ x in cutoff b..1, x-x^2) =
      (1^2/2-1^3/3) - (cutoff b^2/2-(cutoff b)^3/3) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => x^2/2-x^3/3)
      hc (by fun_prop) ?_ (hp.intervalIntegrable _ _)
    intro x _
    convert (((hasDerivAt_id x).pow 2).div_const 2).sub
      (((hasDerivAt_id x).pow 3).div_const 3) using 1
    · rfl
    · simp
  have hsc : arc b (cutoff b) = cutoff b := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hca).mp
    rw [cutoff_sq, Real.sq_sqrt (by nlinarith [sq_nonneg b])]
    ring
  have hang : Real.arcsin (cutoff b / b) = Real.pi/4 := by
    rw [show cutoff b / b = 1 / Real.sqrt 2 by
      unfold cutoff
      have hr : 0 < Real.sqrt 2 := by positivity
      field_simp, arcsin_one_div_sqrt_two]
  have hcube : (cutoff b)^3 = b^3 / (2*Real.sqrt 2) := by
    rw [pow_succ, cutoff_sq, cutoff]
    ring
  have hs1 : arc b 1 ^ 2 = b^2-1 := by
    unfold arc
    rw [one_pow, Real.sq_sqrt (by nlinarith)]
  have hs3 : (arc b 1)^3 = (b^2-1)*arc b 1 := by rw [pow_succ, hs1]
  rw [he, hj, integral_arc hca hc hb, integral_x_arc hca hc hb]
  unfold arcPrimitive
  rw [hsc, hang, hs3, hcube, ← pow_two, cutoff_sq]
  simp only [arc, one_pow, one_mul]
  ring

/-- The upper tail has both an integral and an elementary expression on the closed
threshold interval. The event is strict at both endpoints. -/
theorem volumeTail_exact {b : ℝ} (hb : 1 ≤ b) (hbr : b ≤ Real.sqrt 2) :
    volumeTail b = 9 * (∫ x in b / Real.sqrt 2..1, (1-x)*(x-Real.sqrt (b^2-x^2))) ∧
    9 * (∫ x in b / Real.sqrt 2..1, (1-x)*(x-Real.sqrt (b^2-x^2))) =
      3/2 + 3*b^3 / Real.sqrt 2 -
      3/2*(2*b^2+1)*Real.sqrt (b^2-1) -
      9/2*b^2*(Real.arcsin (1/b)-Real.pi/4) :=
  ⟨volumeTail_integral hb hbr, integral_tail_closed hb hbr⟩

private theorem integral_wedge {a : ℝ} (ha : a ≤ 1) :
    ∫ x in a..1, (1-x)*(x-a) = (1-a)^3/6 := by
  let P := fun x : ℝ => -x^3/3 + (1+a)*x^2/2 - a*x
  have he : (∫ x in a..1, (1-x)*(x-a)) = P 1 - P a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha (by dsimp [P]; fun_prop)
      ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x _
    have h := (((((hasDerivAt_id x).pow 3).neg.div_const 3).add
      (((hasDerivAt_id x).pow 2).const_mul (1+a) |>.div_const 2)).sub
      ((hasDerivAt_id x).const_mul a))
    convert h using 1
    · rfl
    · simp
      ring
  rw [he]
  dsimp [P]
  ring

private noncomputable def endpointFactor (b : ℝ) : ℝ :=
  (1+cutoff b)/(cutoff b + arc b 1)

private theorem volumeTail_bounds {b : ℝ} (hb : 1 ≤ b) (hbr : b ≤ Real.sqrt 2) :
    3*(1-cutoff b)^3 ≤ volumeTail b ∧
      volumeTail b ≤ endpointFactor b * (3*(1-cutoff b)^3) := by
  let a := cutoff b
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have hab : a ≤ 1 := cutoff_le_one hbr
  let w := fun x : ℝ => (1-x)*(x-a)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hInt := (continuous_tailIntegrand b).intervalIntegrable (μ := volume) a 1
  have cmp (x : ℝ) (hx : x ∈ Icc a 1) :
      2*w x ≤ tailIntegrand b x ∧ tailIntegrand b x ≤ 2*endpointFactor b*w x := by
    have hx0 := ha.trans_le hx.1
    have hrad : 0 ≤ b^2-x^2 := by nlinarith [hx.2]
    have hsx := arc_le_x hb hx
    have hs1 : arc b 1 ≤ arc b x := by
      unfold arc
      exact Real.sqrt_le_sqrt (by nlinarith [hx.2])
    have hs0 : 0 ≤ arc b x := Real.sqrt_nonneg _
    have hden : 0 < x + arc b x := by linarith
    have hden' : 0 < a + arc b 1 := add_pos_of_pos_of_nonneg ha (Real.sqrt_nonneg _)
    have hs2 : arc b x ^ 2 = b^2-x^2 := Real.sq_sqrt hrad
    have ha2 : a^2 = b^2/2 := cutoff_sq b
    have he : x-arc b x = 2*(x-a)*((x+a)/(x+arc b x)) := by
      field_simp
      nlinarith
    have hl : 1 ≤ (x+a)/(x+arc b x) := by
      apply (le_div_iff₀ hden).2
      have hss : arc b x ≤ a := by
        apply (sq_le_sq₀ hs0 ha.le).1
        rw [hs2,ha2]
        nlinarith [sq_nonneg (x-a), mul_nonneg ha.le (sub_nonneg.mpr hx.1)]
      linarith
    have hu : (x+a)/(x+arc b x) ≤ endpointFactor b := by
      unfold endpointFactor
      exact div_le_div₀ (by positivity) (by linarith [hx.2]) hden'
        (add_le_add hx.1 hs1)
    have hW : 0 ≤ 2*w x := mul_nonneg (by norm_num)
      (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1))
    have hF : tailIntegrand b x = (2*w x)*((x+a)/(x+arc b x)) := by
      unfold tailIntegrand w
      rw [he]
      ring
    rw [hF]
    constructor
    · simpa only [mul_one] using (mul_le_mul_of_nonneg_left hl hW)
    · convert mul_le_mul_of_nonneg_left hu hW using 1
      ring
  have hl := intervalIntegral.integral_mono_on hab
    ((hw.const_mul 2).intervalIntegrable a 1) hInt (fun x hx => (cmp x hx).1)
  have hu := intervalIntegral.integral_mono_on hab hInt
    ((hw.const_mul (2*endpointFactor b)).intervalIntegrable a 1) (fun x hx => (cmp x hx).2)
  change (∫ x in a..1, 2*w x) ≤ _ at hl
  change _ ≤ (∫ x in a..1, (2*endpointFactor b)*w x) at hu
  rw [intervalIntegral.integral_const_mul, integral_wedge hab] at hl hu
  rw [volumeTail_integral hb hbr]
  constructor <;> linarith

/-- The strict normalized volume decays cubically in the squared-score deficit. -/
theorem volumeTail_cubic_limit :
    Tendsto (fun b => volumeTail b / (2-b^2)^3) (𝓝[<] (Real.sqrt 2)) (𝓝 (3/64)) := by
  let lo := fun b => (3 : ℝ)/(2*(1+cutoff b))^3
  have hc : cutoff (Real.sqrt 2) = 1 := div_self (by positivity)
  have hF : endpointFactor (Real.sqrt 2) = 1 := by
    unfold endpointFactor arc
    rw [hc, sqrt_two_sq]
    norm_num
  have hlo : ContinuousAt lo (Real.sqrt 2) := by
    apply continuousAt_const.div
    · unfold cutoff
      fun_prop
    · rw [hc]
      norm_num
  have hhi : ContinuousAt endpointFactor (Real.sqrt 2) := by
    unfold endpointFactor
    apply ContinuousAt.div
    · unfold cutoff
      fun_prop
    · unfold cutoff arc
      fun_prop
    · rw [hc]
      exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))
  have hlo' : Tendsto lo (𝓝[<] (Real.sqrt 2)) (𝓝 (3/64)) := by
    have h := hlo.continuousWithinAt (s := Iio (Real.sqrt 2))
    have he : lo (Real.sqrt 2) = 3/64 := by simp [lo,hc]; norm_num
    simpa only [ContinuousWithinAt, he] using h
  have hhi' : Tendsto (fun b => endpointFactor b * lo b) (𝓝[<] (Real.sqrt 2)) (𝓝 (3/64)) := by
    have h := hhi.continuousWithinAt (s := Iio (Real.sqrt 2))
    have ht : Tendsto endpointFactor (𝓝[<] (Real.sqrt 2)) (𝓝 1) := by
      simpa only [ContinuousWithinAt, hF] using h
    simpa using ht.mul hlo'
  have hev : ∀ᶠ b in 𝓝[<] (Real.sqrt 2), 1 ≤ b ∧ b < Real.sqrt 2 := by
    have h : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hn : ∀ᶠ b in 𝓝 (Real.sqrt 2), (1 : ℝ) < b := Ioi_mem_nhds h
    exact ((hn.filter_mono nhdsWithin_le_nhds).mono fun _ hb => hb.le).and self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hhi' ?_ ?_
  all_goals
    filter_upwards [hev] with b hb
    have ha : cutoff b < 1 := (div_lt_one (by positivity)).2 hb.2
    have ha0 : 0 ≤ cutoff b := div_nonneg (by linarith [hb.1]) (Real.sqrt_nonneg _)
    have hdef : 2-b^2 = (1-cutoff b)*(2*(1+cutoff b)) := by
      nlinarith [cutoff_sq b]
    have hd : 0 < 2-b^2 := by rw [hdef]; positivity
    have he : lo b * (2-b^2)^3 = 3*(1-cutoff b)^3 := by
      rw [hdef, mul_pow]
      dsimp [lo]
      have hn : (2*(1+cutoff b))^3 ≠ 0 := by positivity
      field_simp
    have bounds := volumeTail_bounds hb.1 hb.2.le
  · exact (le_div_iff₀ (pow_pos hd 3)).2 (he.trans_le bounds.1)
  · apply (div_le_iff₀ (pow_pos hd 3)).2
    rw [mul_assoc, he]
    exact bounds.2

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
