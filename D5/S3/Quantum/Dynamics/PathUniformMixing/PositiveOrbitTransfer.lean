/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer
   mirror-E: none(waiver:symbolic-orbit-and-convex-transfer)
   anchors: []
   utility: none
   digest: Folded phase constraints and exact transfer to finite positive time laws. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
import D5.S3.Fourier.WeightedPhaseRelationLattice
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The prime-power phase torus and exact transfer of stretched cosine moments. -/

open Set MeasureTheory
open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer

open PrimePowerRelations

/-- The simultaneous circle phases of the even-index path frequencies. -/
noncomputable def phaseOrbit (q : ℕ) (t : ℝ) (i : PathIndex q) : Circle :=
  Circle.exp (frequency q i * t)

/-- Circle phases of product one on each nonzero folded residue block.
The indices with folded residue zero are unconstrained. -/
def foldedPhaseTorus (q h : ℕ) : Set (PathIndex q → Circle) :=
  {z | ∀ r ∈ Finset.Icc 1 (h / 2),
    (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => foldedResidue h i.val = r), z i) = 1}

private theorem phaseCharacters {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    let q := p ^ (e + 1)
    let h := p ^ e
    ∀ z : PathIndex q → Circle,
      (∀ c : PathIndex q → ℤ, (∑ i, (c i : ℝ) * frequency q i) = 0 →
        (∏ i, z i ^ c i) = 1) ↔
      (∀ r ∈ Finset.Icc 1 (h / 2),
        (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => foldedResidue h i.val = r), z i) = 1) := by
  intro q h z
  constructor
  · intro hchar r hr
    let c (i : PathIndex q) : ℤ := if foldedResidue h i.val = r then 1 else 0
    have hc := (sum_frequencies_eq_zero_iff hp hpodd c).2
      ⟨
      (fun x => if x = r then 1 else 0), fun i => by
        change c i = ∑ a ∈ Finset.Icc 1 (h / 2),
          if a = foldedResidue h i.val then (if a = r then 1 else 0) else 0
        simp only [c, Finset.sum_ite_eq']
        by_cases hi : foldedResidue h i.val = r
        · simp [hi, hr]
        · simp [hi]⟩
    have heq := hchar c hc
    rw [Finset.prod_filter]
    refine (Finset.prod_congr rfl fun i _ => ?_).trans heq
    by_cases hi : foldedResidue h i.val = r <;> simp [c, hi]
  · intro hblock c hc
    obtain ⟨w, hw⟩ := (sum_frequencies_eq_zero_iff hp hpodd c).1 hc
    change ∀ i : PathIndex q, c i = ∑ r ∈ Finset.Icc 1 (h / 2),
      if r = foldedResidue h i.val then w r else 0 at hw
    have hexp (x : Circle) (f : ℕ → ℤ) (t : Finset ℕ) :
        x ^ (∑ r ∈ t, f r) = ∏ r ∈ t, x ^ f r := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert r t hrt ih => rw [Finset.sum_insert hrt, zpow_add, ih, Finset.prod_insert hrt]
    simp_rw [hw, hexp]
    rw [Finset.prod_comm]
    apply Finset.prod_eq_one
    intro r hr
    rw [← one_zpow (w r), ← hblock r hr, ← Finset.prod_zpow, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : foldedResidue h i.val = r
    · simp [hi]
    · simp [hi, Ne.symm hi]

/-- At an odd prime-power modulus, strictly positive times are dense in exactly
the circle phases satisfying the folded block constraints. -/
theorem closure_positive_phaseOrbit {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    let q := p ^ (e + 1)
    let h := p ^ e
    closure (phaseOrbit q '' Ioi 0) = foldedPhaseTorus q h := by
  intro q h
  have hc := D5.S3.Fourier.WeightedPhaseRelationLattice.closure_real_phase_orbit (frequency q)
  change closure ((fun (t : ℝ) (i : PathIndex q) => Circle.exp (frequency q i * t)) '' Ioi 0) = _
  rw [(hc.2 0).2, hc.1]
  exact Set.ext (phaseCharacters (e := e) hp hpodd)

noncomputable section

/-- The upper triangle stores differences. The lower triangle and diagonal store sums. -/
def momentFrequency (q : ℕ) (ij : PathIndex q × PathIndex q) : ℝ :=
  if ij.1 < ij.2 then frequency q ij.1 - frequency q ij.2
  else frequency q ij.1 + frequency q ij.2

private def phaseCharacter {q : ℕ} (z : PathIndex q → Circle)
    (ij : PathIndex q × PathIndex q) : Circle :=
  if ij.1 < ij.2 then z ij.1 / z ij.2 else z ij.1 * z ij.2

/-- The real moments are the projections of the difference and sum characters.
Circle division is multiplication by the conjugate of the denominator. -/
def phaseMoments {q : ℕ} (z : PathIndex q → Circle) : PathIndex q × PathIndex q → ℝ :=
  fun ij => if ij.1 < ij.2 then ((z ij.1 : ℂ) * conj (z ij.2 : ℂ)).re
    else ((z ij.1 : ℂ) * (z ij.2 : ℂ)).re

private theorem phaseMoments_eq_character_re {q : ℕ} (z : PathIndex q → Circle)
    (ij : PathIndex q × PathIndex q) :
    phaseMoments z ij = (phaseCharacter z ij : ℂ).re := by
  by_cases hij : ij.1 < ij.2
  · simp only [phaseMoments, phaseCharacter, hij, ite_true, div_eq_mul_inv,
      Circle.coe_mul, Circle.coe_inv_eq_conj]
  · simp only [phaseMoments, phaseCharacter, hij, ite_false, Circle.coe_mul]

/-- The moments at a time are the cosines of the corresponding Bohr frequencies. -/
def timeMoments (q : ℕ) (t : ℝ) : PathIndex q × PathIndex q → ℝ :=
  fun ij => Real.cos (momentFrequency q ij * t)

private theorem phaseCharacter_mul {q : ℕ} (z w : PathIndex q → Circle)
    (ij : PathIndex q × PathIndex q) :
    phaseCharacter (z * w) ij = phaseCharacter z ij * phaseCharacter w ij := by
  by_cases hij : ij.1 < ij.2
  · simp [phaseCharacter, hij, mul_div_mul_comm]
  · simp [phaseCharacter, hij, mul_mul_mul_comm]

private theorem phaseCharacter_orbit {q : ℕ} (t : ℝ) (ij : PathIndex q × PathIndex q) :
    phaseCharacter (phaseOrbit q t) ij = Circle.exp (momentFrequency q ij * t) := by
  by_cases hij : ij.1 < ij.2
  · simp [phaseCharacter, phaseOrbit, momentFrequency, hij, sub_mul, Circle.exp_sub]
  · simp [phaseCharacter, phaseOrbit, momentFrequency, hij, add_mul, Circle.exp_add]

theorem phaseMoments_phaseOrbit {q : ℕ} (t : ℝ) :
    phaseMoments (phaseOrbit q t) = timeMoments q t := by
  funext ij
  simp only [phaseMoments_eq_character_re, timeMoments, phaseCharacter_orbit, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]

private theorem continuous_phaseMoments (q : ℕ) :
    Continuous (phaseMoments (q := q)) := by
  apply continuous_pi
  intro ij
  simp only [phaseMoments_eq_character_re]
  have hχ : Continuous (fun z : PathIndex q → Circle => phaseCharacter z ij) := by
    by_cases hij : ij.1 < ij.2
    · simp only [phaseCharacter, hij, ite_true]
      fun_prop
    · simp only [phaseCharacter, hij, ite_false]
      fun_prop
  exact Complex.continuous_re.comp (continuous_subtype_val.comp hχ)

private theorem momentFrequency_ne_zero {q : ℕ} (hq : Odd q)
    (ij : PathIndex q × PathIndex q) : momentFrequency q ij ≠ 0 := by
  have hqpos : 0 < q := Odd.pos hq
  let θ (i : PathIndex q) : ℝ := 2 * Real.pi * i.val / q
  have hangle (i : PathIndex q) : θ i ∈ Icc 0 Real.pi := by
    refine ⟨by dsimp [θ]; positivity, ?_⟩
    have hi := (Finset.mem_Icc.mp i.property).2
    have hi' : 2 * (i.val : ℝ) ≤ q := by exact_mod_cast (show 2 * i.val ≤ q by omega)
    dsimp [θ]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hqpos)]
    nlinarith [mul_le_mul_of_nonneg_right hi' Real.pi_pos.le]
  have hfactor : 0 < 2 * Real.pi / (q : ℝ) := by positivity
  have hθ (i : PathIndex q) : θ i = (2 * Real.pi / (q : ℝ)) * i.val := by
    dsimp [θ]
    ring
  by_cases hij : ij.1 < ij.2
  · rw [momentFrequency, ite_eq_left hij, sub_ne_zero]
    intro heq
    have hcos : Real.cos (θ ij.1) = Real.cos (θ ij.2) := by
      change 2 * Real.cos (θ ij.1) = 2 * Real.cos (θ ij.2) at heq
      linarith
    have harg := Real.injOn_cos (hangle ij.1) (hangle ij.2) hcos
    rw [hθ, hθ, mul_right_inj' hfactor.ne'] at harg
    exact (ne_of_lt hij) (Subtype.ext (by exact_mod_cast harg))
  · rw [momentFrequency, ite_eq_right hij]
    intro heq
    have hcos : Real.cos (θ ij.1) = Real.cos (Real.pi - θ ij.2) := by
      rw [Real.cos_pi_sub]
      change 2 * Real.cos (θ ij.1) + 2 * Real.cos (θ ij.2) = 0 at heq
      linarith
    have hj := hangle ij.2
    have harg := Real.injOn_cos (hangle ij.1)
      (show Real.pi - θ ij.2 ∈ Icc 0 Real.pi by exact ⟨sub_nonneg.mpr hj.2, sub_le_self _ hj.1⟩)
      hcos
    have hsum : θ ij.1 + θ ij.2 = Real.pi := by linarith
    have hmul : 2 * (ij.1.val : ℝ) + 2 * (ij.2.val : ℝ) = q := by
      dsimp [θ] at hsum
      field_simp at hsum
      linarith
    have hnat : 2 * ij.1.val + 2 * ij.2.val = q := by exact_mod_cast hmul
    obtain ⟨k, hk⟩ := hq
    omega

private def phaseOrbitHom (q : ℕ) : Multiplicative ℝ →* (PathIndex q → Circle) where
  toFun t := phaseOrbit q t.toAdd
  map_one' := by ext i; simp [phaseOrbit]
  map_mul' t s := by
    funext i
    change Circle.exp (frequency q i * (t.toAdd + s.toAdd)) = _
    simp [phaseOrbit, mul_add, Circle.exp_add]

private def phaseOrbitGroup (q : ℕ) : Subgroup (PathIndex q → Circle) :=
  (phaseOrbitHom q).range.topologicalClosure

private theorem coe_phaseOrbitGroup (q : ℕ) :
    (phaseOrbitGroup q : Set (PathIndex q → Circle)) = closure (range (phaseOrbit q)) := by
  rw [phaseOrbitGroup, Subgroup.topologicalClosure_coe, MonoidHom.coe_range]
  rfl

private theorem phaseOrbit_mem_group (q : ℕ) (t : ℝ) : phaseOrbit q t ∈ phaseOrbitGroup q := by
  change phaseOrbit q t ∈ (phaseOrbitGroup q : Set (PathIndex q → Circle))
  rw [coe_phaseOrbitGroup]
  exact subset_closure (mem_range_self t)

private theorem intrinsicInterior_closure_convex_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) :
    intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C := by
  have hA : affineSpan ℝ (closure C) = affineSpan ℝ C :=
    le_antisymm
      (affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ C)
        (affineSpan ℝ C).closed_of_finiteDimensional))
      (affineSpan_mono ℝ subset_closure)
  have hcl : ((↑) : affineSpan ℝ C → E) ⁻¹' closure C =
      closure (((↑) : affineSpan ℝ C → E) ⁻¹' C) := by
    have hc : intrinsicClosure ℝ C = closure C := intrinsicClosure_eq_closure ℝ C
    rw [← hc, intrinsicClosure, preimage_image_eq _ Subtype.val_injective]
  by_cases hn : C.Nonempty
  · have hi : (interior (((↑) : affineSpan ℝ C → E) ⁻¹' C)).Nonempty :=
      image_nonempty.mp (hn.intrinsicInterior hC)
    rw [intrinsicInterior, intrinsicInterior, hA, hcl]
    obtain ⟨x, hx⟩ := hi
    let : Nonempty (affineSpan ℝ C) := ⟨x⟩
    let e := (AffineIsometryEquiv.constVSub ℝ x).symm
    let he := e.toHomeomorph
    let f := (affineSpan ℝ C).subtype.comp e.toAffineEquiv.toAffineMap
    have hf : ⇑f = Subtype.val ∘ he := rfl
    have hfconv := hC.affine_preimage f
    rw [hf, preimage_comp] at hfconv
    have hnon : (interior (he ⁻¹' (((↑) : affineSpan ℝ C → E) ⁻¹' C))).Nonempty :=
      ⟨he.symm x, by rw [← he.preimage_interior]; simpa using hx⟩
    have heq := hfconv.interior_closure_eq_interior_of_nonempty_interior hnon
    rw [← he.preimage_closure, ← he.preimage_interior, ← he.preimage_interior] at heq
    rw [he.surjective.preimage_injective heq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, closure_empty]

private theorem mem_convex_of_stretch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) {u : E} {l : ℝ} (hl : 1 < l)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (closure C)) (hu : l • u ∈ closure C) : u ∈ C := by
  rw [intrinsicInterior_closure_convex_eq hC] at h0
  apply intrinsicInterior_subset (𝕜 := ℝ)
  apply hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior h0
    (intrinsicClosure_eq_closure ℝ C ▸ hu)
  have hlpos : 0 < l := by linarith
  refine ⟨1 - l⁻¹, l⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hl), inv_pos.mpr hlpos,
    sub_add_cancel _ _, ?_⟩
  simp [smul_smul, inv_mul_cancel₀ hlpos.ne']

private theorem zero_mem_intrinsicInterior_of_integral_eq_zero
    {G E : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {f : G → E} (hf : Continuous f) (hfi : Integrable f μ) (hzero : ∫ x, f x ∂μ = 0) :
    (0 : E) ∈ intrinsicInterior ℝ (closedConvexHull ℝ (range f)) := by
  let C := closedConvexHull ℝ (range f)
  have hC : Convex ℝ C := convex_closedConvexHull
  have hclosed : IsClosed C := isClosed_closedConvexHull
  have hfC (x : G) : f x ∈ C := subset_closedConvexHull (mem_range_self x)
  have h0 : 0 ∈ C := hzero ▸ hC.integral_mem hclosed (Filter.Eventually.of_forall hfC) hfi
  let A := (affineSpan ℝ C).direction
  have hA : A.toAffineSubspace = affineSpan ℝ C :=
    AffineSubspace.direction_eq_self_iff_zero_mem.mpr (subset_affineSpan ℝ C h0)
  let D : Set A := A.subtypeL ⁻¹' C
  have hD : Convex ℝ D := hC.linear_preimage A.subtype
  have hDint : (interior D).Nonempty := by
    apply (hD.interior_nonempty_iff_affineSpan_eq_top).2
    let origin : affineSpan ℝ C := ⟨0, subset_affineSpan ℝ C h0⟩
    let : Nonempty C := ⟨⟨0, h0⟩⟩
    let e := AffineIsometryEquiv.vaddConst ℝ origin
    let L := (affineSpan ℝ C).subtype.comp e.toAffineEquiv.toAffineMap
    have hL : ⇑L = A.subtypeL := by
      funext a
      change (a : E) + 0 = (a : E)
      simp
    change affineSpan ℝ (A.subtypeL ⁻¹' C) = ⊤
    rw [← hL]
    change affineSpan ℝ (e.toAffineEquiv ⁻¹' (((↑) : affineSpan ℝ C → E) ⁻¹' C)) = ⊤
    rw [← AffineSubspace.comap_span,
      affineSpan_coe_preimage_eq_top, AffineSubspace.comap_top]
  have h0int : (0 : A) ∈ interior D := by
    by_contra hn
    obtain ⟨g, hg, hgD⟩ := geometric_hahn_banach_of_nonempty_interior_point hD hn hDint
    let F (x : G) : A := ⟨f x, show f x ∈ A.toAffineSubspace from
      hA ▸ subset_affineSpan ℝ C (hfC x)⟩
    have hFc : Continuous F := hf.subtype_mk _
    have hFi : Integrable F μ := (A.subtypeₗᵢ.lipschitzWith.integrable_comp_iff_of_antilipschitz
      A.subtypeₗᵢ.antilipschitzWith (map_zero _)).mp hfi
    have hFzero : (∫ x, F x ∂μ) = 0 := by
      apply Subtype.val_injective
      change A.subtypeL (∫ x, F x ∂μ) = A.subtypeL 0
      rw [← A.subtypeL.integral_comp_comm hFi, map_zero]
      exact hzero
    have hgF (x : G) : g (F x) ≤ 0 := by
      simpa only [map_zero] using hgD (F x) (hfC x)
    have hI : (∫ x, -g (F x) ∂μ) = 0 := by
      rw [integral_neg, g.integral_comp_comm hFi, hFzero, map_zero, neg_zero]
    have hvanish (x : G) : g (F x) = 0 := by
      by_contra hnx
      have hpos := integral_pos_of_integrable_nonneg_nonzero
        ((g.continuous.comp hFc).neg) (g.integrable_comp hFi).neg
        (fun y => neg_nonneg.mpr (hgF y)) (x := x) (neg_ne_zero.mpr hnx)
      exact hpos.ne' hI
    let K : AffineSubspace ℝ E := (g.ker.toAffineSubspace).map A.subtype.toAffineMap
    have hK : IsClosed (K : Set E) := K.closed_of_finiteDimensional
    have hCK : C ⊆ K := by
      rw [show C = closure (convexHull ℝ (range f)) from closedConvexHull_eq_closure_convexHull]
      apply closure_minimal _ hK
      apply convexHull_min _ K.convex
      rintro _ ⟨x, rfl⟩
      exact ⟨F x, hvanish x, rfl⟩
    have hAK : A.toAffineSubspace ≤ K := hA ▸ affineSpan_le.mpr hCK
    apply hg
    ext a
    obtain ⟨b, hb, hab⟩ := hAK (show (a : E) ∈ A.toAffineSubspace from a.property)
    have hba : b = a := Subtype.val_injective hab
    simpa [hba] using hb
  unfold intrinsicInterior
  rw [← hA]
  exact ⟨(0 : A), h0int, rfl⟩

private theorem integral_phaseMoments_eq_zero {q : ℕ} (hq : Odd q)
    [MeasurableSpace (phaseOrbitGroup q)] [BorelSpace (phaseOrbitGroup q)]
    {μ : Measure (phaseOrbitGroup q)} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] :
    (∫ z : phaseOrbitGroup q, phaseMoments (z : PathIndex q → Circle) ∂μ) = 0 := by
  have hc : Continuous (fun z : phaseOrbitGroup q => phaseMoments (z : PathIndex q → Circle)) :=
    (continuous_phaseMoments q).comp continuous_subtype_val
  have hfi : Integrable
      (fun z : phaseOrbitGroup q => phaseMoments (z : PathIndex q → Circle)) μ := by
    have : CompactSpace (phaseOrbitGroup q) :=
      isCompact_iff_compactSpace.mp ((phaseOrbitHom q).range.isClosed_topologicalClosure.isCompact)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  funext ij
  rw [eval_integral (fun j => hfi.eval j)]
  change (∫ z : phaseOrbitGroup q, phaseMoments (z : PathIndex q → Circle) ij ∂μ) = 0
  let t := Real.pi / momentFrequency q ij
  let g : phaseOrbitGroup q := ⟨phaseOrbit q t, phaseOrbit_mem_group q t⟩
  have ht : momentFrequency q ij * t = Real.pi := by
    dsimp [t]
    field_simp [momentFrequency_ne_zero hq ij]
  apply integral_eq_zero_of_mul_left_eq_neg (g := g)
  intro z
  change phaseMoments (phaseOrbit q t * (z : PathIndex q → Circle)) ij = _
  simp only [phaseMoments_eq_character_re, phaseCharacter_mul, phaseCharacter_orbit, ht, Circle.coe_mul,
    Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul, Complex.neg_re]

private theorem zero_mem_intrinsicInterior_timeMoments {q : ℕ} (hq : Odd q) :
    (0 : PathIndex q × PathIndex q → ℝ) ∈
      intrinsicInterior ℝ (closure (convexHull ℝ (timeMoments q '' Ioi 0))) := by
  let G := phaseOrbitGroup q
  let : CompactSpace G :=
    isCompact_iff_compactSpace.mp ((phaseOrbitHom q).range.isClosed_topologicalClosure.isCompact)
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f : G → PathIndex q × PathIndex q → ℝ := phaseMoments ∘ Subtype.val
  have hf : Continuous f := (continuous_phaseMoments q).comp continuous_subtype_val
  have hfi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ z, f z ∂μ) = 0 := integral_phaseMoments_eq_zero hq
  have hinner := zero_mem_intrinsicInterior_of_integral_eq_zero hf hfi hzero
  have horbit : (G : Set (PathIndex q → Circle)) = closure (phaseOrbit q '' Ioi 0) := by
    rw [coe_phaseOrbitGroup]
    exact ((D5.S3.Fourier.WeightedPhaseRelationLattice.closure_real_phase_orbit
      (frequency q)).2 0).2.symm
  have hrange : range f = phaseMoments '' (G : Set (PathIndex q → Circle)) := by
    rw [show f = phaseMoments ∘ Subtype.val from rfl, range_comp]
    congr 1
    exact Subtype.range_coe_subtype
  have htime : timeMoments q '' Ioi 0 = phaseMoments '' (phaseOrbit q '' Ioi 0) := by
    rw [image_image]
    congr 1
    exact funext (fun t => (phaseMoments_phaseOrbit t).symm)
  have hclosure : closure (range f) = closure (timeMoments q '' Ioi 0) := by
    rw [hrange, horbit, htime, closure_image_closure (continuous_phaseMoments q)]
  rw [← closedConvexHull_closure_eq_closedConvexHull (s := range f), hclosure,
    closedConvexHull_closure_eq_closedConvexHull, closedConvexHull_eq_closure_convexHull] at hinner
  exact hinner

/-- Every finite phase law on the folded torus with moments stretched by a factor
strictly larger than one gives exact moments at distinct positive times. -/
theorem exists_positive_time_law {p e : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {A : Type*} [Fintype A] :
    let q := p ^ (e + 1)
    let h := p ^ e
    ∀ (z : A → PathIndex q → Circle) (w : A → ℝ)
      (u : PathIndex q × PathIndex q → ℝ) (l : ℝ),
      (∀ a, z a ∈ foldedPhaseTorus q h) →
      (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
      1 < l → (∑ a, w a • phaseMoments (z a)) = l • u →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ (q / 2)^2 + 1 ∧
        ∃ (t v : Fin k → ℝ), Function.Injective t ∧ (∀ j, 0 < t j) ∧
          (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧ (∑ j, v j • timeMoments q (t j)) = u := by
  classical
  intro q h z w u l hz hw hws hl hmean
  let S := timeMoments q '' Ioi 0
  let C := convexHull ℝ S
  have hC : Convex ℝ C := convex_convexHull ℝ S
  have hzC (a : A) : phaseMoments (z a) ∈ closure C := by
    have hza : z a ∈ closure (phaseOrbit q '' Ioi 0) := by
      rw [closure_positive_phaseOrbit (e := e) hp hpodd]
      exact hz a
    have himg := mem_closure_image (continuous_phaseMoments q).continuousAt hza
    rw [image_image] at himg
    exact closure_mono (subset_convexHull ℝ S) (by simpa only [phaseMoments_phaseOrbit] using himg)
  have hstretch : l • u ∈ closure C := by
    rw [← hmean]
    exact hC.closure.sum_mem (fun a _ => hw a) hws (fun a _ => hzC a)
  have hu : u ∈ C :=
    mem_convex_of_stretch hC hl (zero_mem_intrinsicInterior_timeMoments hpodd.pow) hstretch
  obtain ⟨I, hI, y, v, hy, hyind, hv, hvs, hvy⟩ := eq_pos_convex_span_of_mem_convexHull hu
  let : Fintype I := hI
  have hcard : 1 ≤ Fintype.card I := by
    by_contra! h
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hvs
  have hbound : Fintype.card I ≤ (q / 2)^2 + 1 := by
    have hdim := hyind.card_le_finrank_succ.trans (Nat.add_le_add_right
      (Submodule.finrank_le (vectorSpan ℝ (range y))) 1)
    simpa [Module.finrank_pi, Fintype.card_prod, PathIndex, Fintype.card_coe, Nat.card_Icc, pow_two]
      using hdim
  have hypos (i : I) : ∃ t : ℝ, 0 < t ∧ timeMoments q t = y i :=
    hy (mem_range_self i)
  choose t ht hty using hypos
  have htinj : Function.Injective t := fun i j hij =>
    hyind.injective ((hty i).symm.trans ((congrArg (timeMoments q) hij).trans (hty j)))
  let eI := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, hcard, hbound, t ∘ eI, v ∘ eI, htinj.comp eI.injective,
    fun i => ht (eI i), fun i => hv (eI i), ?_, ?_⟩
  · exact (eI.sum_comp v).trans hvs
  · simpa [Function.comp_def, hty] using
      (eI.sum_comp (fun i => v i • y i)).trans hvy

end
end D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
