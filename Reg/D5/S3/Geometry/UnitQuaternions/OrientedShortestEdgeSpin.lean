import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for oriented edge rotations and their boundary. -/

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin

open _root_.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
open _root_.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix
open scoped Matrix Quaternion

noncomputable section

private abbrev Triple := Fin 3 → ℝ

private def first : Triple := ![1, 0, 0]
private def second : Triple := ![0, 1, 0]

private theorem first_ne_zero : first ≠ 0 := by
  intro h
  have value := congrFun h 0
  norm_num [first] at value

private theorem second_ne_zero : second ≠ 0 := by
  intro h
  have value := congrFun h 1
  norm_num [second] at value

private theorem first_dot_first : first ⬝ᵥ first = 1 := by
  norm_num [first, vec3_dotProduct]

private theorem first_dot_second : first ⬝ᵥ second = 0 := by
  norm_num [first, second, vec3_dotProduct]

private theorem direction_first : direction first = first := by
  simp [direction, rayNorm, first_dot_first]

private theorem direction_second : direction second = second := by
  have h : second ⬝ᵥ second = 1 := by norm_num [second, vec3_dotProduct]
  simp [direction, rayNorm, h]

private abbrev angleSignature := signature Unit (fun _ => ℍ[ℝ]) (fun _ => ℝ)

private def angleActual : Realization angleSignature :=
  realize angleSignature (fun _ _ s => principalAngle s) (fun e => nomatch e)

private def angleBad : Realization angleSignature :=
  realize angleSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev angleArena : Arena where
  signature := angleSignature
  Law R := ∀ s, R.readout () () s ∈ Set.Icc 0 Real.pi

private theorem angleBad_fails : ¬ angleArena.Law angleBad := by
  intro law
  have h : (0 : ℝ) ≤ -1 := (law 1).1
  norm_num at h

private theorem angleChanges : principalAngle (1 : ℍ[ℝ]) ≠ principalAngle (pure first) := by
  simp [principalAngle, _root_.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.pure]

def angleEvidence : Registration angleArena (type_of% @principalAngle_mem_Icc) where
  actual := angleActual
  bridge := Iff.rfl
  variation := ⟨principalAngle_mem_Icc, angleBad, angleBad_fails⟩
  sensitivity := sensitivity angleArena.Law angleActual angleBad angleBad_fails
  dependence := fun _ => ⟨(), 1, pure first, angleChanges⟩

private abbrev edgeSignature := signature Unit (fun _ => Triple) (fun _ => Triple → ℝ)

private def edgeActual : Realization edgeSignature :=
  realize edgeSignature (fun _ _ p q => edgeScale p q) (fun e => nomatch e)

private def edgeBad : Realization edgeSignature :=
  realize edgeSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev edgeArena : Arena where
  signature := edgeSignature
  Law R := ∀ {p q : Triple}, p ≠ 0 → q ≠ 0 → 0 ≤ p ⬝ᵥ q →
    0 < R.readout () () p q ∧ edge p q = edgeScale p q • shortestSpin p q

private theorem edgeBad_fails : ¬ edgeArena.Law edgeBad := by
  intro law
  have h : (0 : ℝ) < 0 :=
    (law first_ne_zero first_ne_zero (by rw [first_dot_first]; norm_num)).1
  exact (lt_irrefl 0) h

private theorem edgeChanges : edgeScale 0 ≠ edgeScale first := by
  intro h
  have hpos := (edge_eq_pos_smul_shortestSpin first_ne_zero first_ne_zero
    (by rw [first_dot_first]; norm_num)).1
  rw [← congrFun h first] at hpos
  simp [edgeScale, rayNorm] at hpos

def edgeEvidence : Registration edgeArena (type_of% @edge_eq_pos_smul_shortestSpin) where
  actual := edgeActual
  bridge := Iff.rfl
  variation := ⟨@edge_eq_pos_smul_shortestSpin, edgeBad, edgeBad_fails⟩
  sensitivity := sensitivity edgeArena.Law edgeActual edgeBad edgeBad_fails
  dependence := fun _ => ⟨(), 0, first, edgeChanges⟩

private abbrev normSignature := signature Unit (fun _ => ℍ[ℝ]) (fun _ => ℝ)

private def normActual : Realization normSignature :=
  realize normSignature (fun _ _ r => Quaternion.normSq r) (fun e => nomatch e)

private def normBad : Realization normSignature :=
  realize normSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem normChanges : Quaternion.normSq (0 : ℍ[ℝ]) ≠ Quaternion.normSq 1 := by simp

private def shortestAngleBad : Realization angleSignature :=
  realize angleSignature (fun _ _ _ => Real.pi + 1) (fun e => nomatch e)

private abbrev shortestArena : Arena where
  signature := angleSignature
  Law R := ∀ {p q : Triple}, p ≠ 0 → q ≠ 0 → 0 ≤ p ⬝ᵥ q →
    let u := direction p
    let v := direction q
    let r := shortestSpin p q
    Quaternion.normSq r = 1 ∧ 0 < r.re ∧
      r * pure u * star r = pure v ∧
      (∃ k : ℝ, 0 < k ∧ imaginary r = k • (u ⨯₃ v)) ∧
      principalAngle r = Real.arccos (u ⬝ᵥ v) ∧
      ∀ s : ℍ[ℝ], Quaternion.normSq s = 1 → s * pure u * star s = pure v →
        R.readout () () r ≤ principalAngle s

private theorem shortestBad_fails : ¬ shortestArena.Law shortestAngleBad := by
  intro law
  have hdot : 0 ≤ first ⬝ᵥ first := first_dot_first.symm ▸ zero_le_one
  have act := shortestSpin_spec first_ne_zero first_ne_zero hdot
  have bound : Real.pi + 1 ≤ principalAngle (shortestSpin first first) :=
    (law first_ne_zero first_ne_zero hdot).2.2.2.2.2 _ act.1 act.2.2.1
  linarith [(principalAngle_mem_Icc (shortestSpin first first)).2]

def shortestEvidence : Registration shortestArena (type_of% @shortestSpin_spec) where
  actual := angleActual
  bridge := Iff.rfl
  variation := ⟨@shortestSpin_spec, shortestAngleBad, shortestBad_fails⟩
  sensitivity := sensitivity shortestArena.Law angleActual shortestAngleBad shortestBad_fails
  dependence := fun _ => ⟨(), 1, pure first, angleChanges⟩

private abbrev tangentSignature := signature Unit (fun _ => ℍ[ℝ]) (fun _ => Triple)

private def tangentActual : Realization tangentSignature :=
  realize tangentSignature (fun _ _ r => imaginary r) (fun e => nomatch e)

private def tangentBad : Realization tangentSignature :=
  realize tangentSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev tangentArena : Arena where
  signature := tangentSignature
  Law R := ∀ {p q : Triple}, p ≠ 0 → q ≠ 0 → 0 ≤ p ⬝ᵥ q →
    let u := direction p
    let v := direction q
    ∃ k : ℝ, 0 < k ∧ R.readout () () (shortestSpin p q) ⨯₃ u =
      k • (v - (u ⬝ᵥ v) • u)

private theorem tangentBad_fails : ¬ tangentArena.Law tangentBad := by
  intro law
  obtain ⟨k, hk, h⟩ :=
    law first_ne_zero second_ne_zero (by rw [first_dot_second])
  change (0 : Triple) ⨯₃ direction first =
    k • (direction second - (direction first ⬝ᵥ direction second) • direction first) at h
  rw [direction_first, direction_second, first_dot_second, zero_smul, sub_zero] at h
  have value := congrFun h 1
  simp [second] at value
  exact hk.ne' value.symm

private theorem tangentChanges : imaginary 0 ≠ imaginary (pure first) := by
  intro h
  have value := congrFun h 0
  norm_num [imaginary, _root_.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.pure, first] at value

def tangentEvidence : Registration tangentArena (type_of% @shortestSpin_axis_tangent) where
  actual := tangentActual
  bridge := Iff.rfl
  variation := ⟨@shortestSpin_axis_tangent, tangentBad, tangentBad_fails⟩
  sensitivity := sensitivity tangentArena.Law tangentActual tangentBad tangentBad_fails
  dependence := fun _ => ⟨(), 0, pure first, tangentChanges⟩

private abbrev directionSignature := signature Unit (fun _ => Triple) (fun _ => Triple)

private def directionActual : Realization directionSignature :=
  realize directionSignature (fun _ _ p => direction p) (fun e => nomatch e)

private def directionBad : Realization directionSignature :=
  realize directionSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev directionArena : Arena where
  signature := directionSignature
  Law R := ∀ {p : Triple}, p ≠ 0 → R.readout () () p ⬝ᵥ direction p = 1

private theorem directionBad_fails : ¬ directionArena.Law directionBad := by
  intro law
  have h := law first_ne_zero
  change (0 : Triple) ⬝ᵥ direction first = 1 at h
  simp at h

private theorem directionChanges : direction first ≠ direction second := by
  rw [direction_first, direction_second]
  intro h
  have value := congrFun h 0
  norm_num [first, second] at value

def directionEvidence : Registration directionArena (type_of% @direction_unit) where
  actual := directionActual
  bridge := Iff.rfl
  variation := ⟨@direction_unit, directionBad, directionBad_fails⟩
  sensitivity := sensitivity directionArena.Law directionActual directionBad directionBad_fails
  dependence := fun _ => ⟨(), first, second, directionChanges⟩

private theorem first_dot_nonneg : 0 ≤ first ⬝ᵥ first := first_dot_first.symm ▸ zero_le_one

private abbrev boundaryUnitArena : Arena where
  signature := normSignature
  Law R := ∀ {a b c : Triple}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    0 ≤ a ⬝ᵥ b → 0 ≤ b ⬝ᵥ c → 0 ≤ c ⬝ᵥ a →
    R.readout () () (shortestBoundary a b c) = 1

private theorem boundaryUnitBad_fails : ¬ boundaryUnitArena.Law normBad := by
  intro law
  exact (zero_ne_one : (0 : ℝ) ≠ 1)
    (law first_ne_zero first_ne_zero first_ne_zero
      first_dot_nonneg first_dot_nonneg first_dot_nonneg)

def boundaryUnitEvidence : Registration boundaryUnitArena (type_of% @shortestBoundary_normSq) where
  actual := normActual
  bridge := Iff.rfl
  variation := ⟨@shortestBoundary_normSq, normBad, boundaryUnitBad_fails⟩
  sensitivity := sensitivity boundaryUnitArena.Law normActual normBad boundaryUnitBad_fails
  dependence := fun _ => ⟨(), 0, 1, normChanges⟩

private theorem shortestFirstBoundary_ne_zero : shortestBoundary first first first ≠ 0 := by
  intro h
  have hn := shortestBoundary_normSq first_ne_zero first_ne_zero first_ne_zero
    first_dot_nonneg first_dot_nonneg first_dot_nonneg
  simp [h] at hn

private theorem firstBoundary_ne_zero : boundary first first first ≠ 0 := by
  obtain ⟨k, hk, h⟩ := boundary_eq_pos_smul_shortestBoundary
    first_ne_zero first_ne_zero first_ne_zero first_dot_nonneg first_dot_nonneg first_dot_nonneg
  exact h.symm ▸ smul_ne_zero hk.ne' shortestFirstBoundary_ne_zero

private theorem projectiveTop {q : ℍ[ℝ]} (hq : q ≠ 0) :
    HasProjectiveCoefficients (⊤ : IntermediateField ℚ ℝ) q :=
  ⟨hq, 1, one_ne_zero, by simp⟩

private abbrev boundarySignature :=
  signature Unit (fun _ => Triple) (fun _ => Triple → Triple → ℍ[ℝ])

private def boundaryActual : Realization boundarySignature :=
  realize boundarySignature (fun _ _ a b c => boundary a b c) (fun e => nomatch e)

private def boundaryBad : Realization boundarySignature :=
  realize boundarySignature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private theorem boundaryChanges : boundary 0 ≠ boundary first := by
  intro h
  have value := congrFun (congrFun h first) first
  apply firstBoundary_ne_zero
  have hzero : edge (0 : Triple) first = 0 := by
    apply Quaternion.ext <;> simp [edge]
  simpa [boundary, hzero] using value.symm

private abbrev boundaryScaleArena : Arena where
  signature := boundarySignature
  Law R := ∀ {a b c : Triple}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    0 ≤ a ⬝ᵥ b → 0 ≤ b ⬝ᵥ c → 0 ≤ c ⬝ᵥ a →
    ∃ k : ℝ, 0 < k ∧ R.readout () () a b c = k • shortestBoundary a b c

private theorem boundaryScaleBad_fails : ¬ boundaryScaleArena.Law boundaryBad := by
  intro law
  obtain ⟨k, hk, h⟩ := law first_ne_zero first_ne_zero first_ne_zero
    first_dot_nonneg first_dot_nonneg first_dot_nonneg
  exact smul_ne_zero hk.ne' shortestFirstBoundary_ne_zero h.symm

def boundaryScaleEvidence :
    Registration boundaryScaleArena (type_of% @boundary_eq_pos_smul_shortestBoundary) where
  actual := boundaryActual
  bridge := Iff.rfl
  variation := ⟨@boundary_eq_pos_smul_shortestBoundary, boundaryBad, boundaryScaleBad_fails⟩
  sensitivity := sensitivity boundaryScaleArena.Law boundaryActual boundaryBad boundaryScaleBad_fails
  dependence := fun _ => ⟨(), 0, first, boundaryChanges⟩

private abbrev boundaryFieldArena : Arena where
  signature := boundarySignature
  Law R := ∀ (F : IntermediateField ℚ ℝ) {a b c : Triple}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    0 ≤ a ⬝ᵥ b → 0 ≤ b ⬝ᵥ c → 0 ≤ c ⬝ᵥ a →
    (HasProjectiveCoefficients F (R.readout () () a b c) ↔
      HasProjectiveCoefficients F (shortestBoundary a b c))

private theorem boundaryFieldBad_fails : ¬ boundaryFieldArena.Law boundaryBad := by
  intro law
  have h := law ⊤ first_ne_zero first_ne_zero first_ne_zero
    first_dot_nonneg first_dot_nonneg first_dot_nonneg
  exact (h.mpr (projectiveTop shortestFirstBoundary_ne_zero)).1 rfl

def boundaryFieldEvidence :
    Registration boundaryFieldArena (type_of% @boundary_coefficients_iff_shortestBoundary) where
  actual := boundaryActual
  bridge := Iff.rfl
  variation := ⟨@boundary_coefficients_iff_shortestBoundary, boundaryBad, boundaryFieldBad_fails⟩
  sensitivity := sensitivity boundaryFieldArena.Law boundaryActual boundaryBad boundaryFieldBad_fails
  dependence := fun _ => ⟨(), 0, first, boundaryChanges⟩

open _root_.D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame (Vertex Triangle frame)
open _root_.D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields
  (hamiltonBoundary faceField sixPrimeField)

private def corner : Triangle := ⟨⟨1, 0, 0⟩, ⟨3, 1, 0⟩, ⟨3, 0, 1⟩⟩
private theorem corner_mem : corner ∈ frame := by decide

private abbrev vertexSignature := signature Unit (fun _ => Vertex) (fun _ => Triple)

private def vertexActual : Realization vertexSignature :=
  realize vertexSignature (fun _ _ x => frameVertex x) (fun e => nomatch e)

private def vertexBad : Realization vertexSignature :=
  realize vertexSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev frameDotsArena : Arena where
  signature := vertexSignature
  Law R := ∀ {t : Triangle}, t ∈ frame →
    0 < R.readout () () t.a ⬝ᵥ frameVertex t.b ∧
    0 < frameVertex t.b ⬝ᵥ frameVertex t.c ∧
    0 < frameVertex t.c ⬝ᵥ frameVertex t.a

private theorem frameDotsBad_fails : ¬ frameDotsArena.Law vertexBad := by
  intro law
  have h := (law corner_mem).1
  change 0 < (0 : Triple) ⬝ᵥ frameVertex corner.b at h
  simp at h

private theorem vertexChanges : frameVertex ⟨0, 0, 0⟩ ≠ frameVertex ⟨1, 0, 0⟩ := by
  intro h
  have value := congrFun h 0
  norm_num [frameVertex, realVector] at value

def frameDotsEvidence : Registration frameDotsArena (type_of% @frame_edge_dots_pos) where
  actual := vertexActual
  bridge := Iff.rfl
  variation := ⟨@frame_edge_dots_pos, vertexBad, frameDotsBad_fails⟩
  sensitivity := sensitivity frameDotsArena.Law vertexActual vertexBad frameDotsBad_fails
  dependence := fun _ => ⟨(), ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, vertexChanges⟩

private def zeroFace : Triangle := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

private theorem frameVertex_ne_zero {p q : Triple} (h : 0 < p ⬝ᵥ q) : p ≠ 0 := by
  intro hp
  simp [hp] at h

private theorem frameShortestUnit {t : Triangle} (ht : t ∈ frame) :
    Quaternion.normSq (frameShortestBoundary t) = 1 := by
  obtain ⟨hab, hbc, hca⟩ := frame_edge_dots_pos ht
  exact shortestBoundary_normSq (frameVertex_ne_zero hab) (frameVertex_ne_zero hbc)
    (frameVertex_ne_zero hca) hab.le hbc.le hca.le

private theorem frameShortestNonzero {t : Triangle} (ht : t ∈ frame) :
    frameShortestBoundary t ≠ 0 := by
  intro hz
  have h := frameShortestUnit ht
  simp [hz] at h

private theorem hamiltonCornerNonzero : hamiltonBoundary corner ≠ 0 := by
  obtain ⟨k, hk, h⟩ := hamiltonBoundary_eq_pos_smul_frameShortestBoundary corner_mem
  exact h.symm ▸ smul_ne_zero hk.ne' (frameShortestNonzero corner_mem)

private abbrev frameSignature := signature Unit (fun _ => Triangle) (fun _ => ℍ[ℝ])

private def frameHamiltonActual : Realization frameSignature :=
  realize frameSignature (fun _ _ t => hamiltonBoundary t) (fun e => nomatch e)

private def frameActual : Realization frameSignature :=
  realize frameSignature (fun _ _ t => frameShortestBoundary t) (fun e => nomatch e)

private def frameBad : Realization frameSignature :=
  realize frameSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev frameScaleArena : Arena where
  signature := frameSignature
  Law R := ∀ {t : Triangle}, t ∈ frame →
    ∃ k : ℝ, 0 < k ∧ R.readout () () t = k • frameShortestBoundary t

private theorem frameScaleBad_fails : ¬ frameScaleArena.Law frameBad := by
  intro law
  obtain ⟨k, hk, h⟩ := law corner_mem
  exact smul_ne_zero hk.ne' (frameShortestNonzero corner_mem) h.symm

private theorem frameHamiltonChanges : hamiltonBoundary zeroFace ≠ hamiltonBoundary corner := by
  have h : hamiltonBoundary zeroFace = 0 := by
    have v : realVector (![0, 0, 0] : Fin 3 → ℚ) = (0 : Triple) := by
      funext i
      fin_cases i <;> norm_num [realVector]
    change boundary (realVector ![0, 0, 0]) (realVector ![0, 0, 0])
      (realVector ![0, 0, 0]) = 0
    rw [v]
    have e : edge (0 : Triple) 0 = 0 := by
      apply Quaternion.ext <;> simp [edge]
    simp [boundary, e]
  rw [h]
  exact hamiltonCornerNonzero.symm

def frameScaleEvidence :
    Registration frameScaleArena (type_of% @hamiltonBoundary_eq_pos_smul_frameShortestBoundary) where
  actual := frameHamiltonActual
  bridge := Iff.rfl
  variation := ⟨@hamiltonBoundary_eq_pos_smul_frameShortestBoundary, frameBad, frameScaleBad_fails⟩
  sensitivity := sensitivity frameScaleArena.Law frameHamiltonActual frameBad frameScaleBad_fails
  dependence := fun _ => ⟨(), zeroFace, corner, frameHamiltonChanges⟩

private theorem frameChanges : frameShortestBoundary zeroFace ≠ frameShortestBoundary corner := by
  intro h
  have unit := frameShortestUnit corner_mem
  rw [← h] at unit
  have spinZero : shortestSpin (0 : Triple) 0 = (Real.sqrt 2)⁻¹ • (1 : ℍ[ℝ]) := by
    change ((Real.sqrt (2 * (1 + direction (0 : Triple) ⬝ᵥ direction 0)))⁻¹) •
      (1 - pure (direction (0 : Triple)) * pure (direction 0)) = _
    have pureZero : pure (0 : Triple) = 0 := rfl
    simp [direction, pureZero]
  have v : frameVertex ⟨0, 0, 0⟩ = (0 : Triple) := by
    funext i
    fin_cases i <;> norm_num [frameVertex, realVector]
  change Quaternion.normSq (shortestBoundary (frameVertex ⟨0, 0, 0⟩)
    (frameVertex ⟨0, 0, 0⟩) (frameVertex ⟨0, 0, 0⟩)) = 1 at unit
  rw [v] at unit
  simp only [shortestBoundary, spinZero, map_mul, Quaternion.normSq_smul, map_one, mul_one] at unit
  have rootSq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [inv_pow, rootSq] at unit
  norm_num at unit

private abbrev histogramArena : Arena where
  signature := frameSignature
  Law R := (∀ t ∈ frame, ∀ F : IntermediateField ℚ ℝ,
      faceField t ≤ F ↔ HasProjectiveCoefficients F (R.readout () () t)) ∧
    frame.length = 64 ∧
    ([1, 2, 4].map fun d =>
      (frame.filter fun t => Module.finrank ℚ (faceField t) == d).length) = [1, 21, 42]

private theorem histogramBad_fails : ¬ histogramArena.Law frameBad := by
  intro law
  exact ((law.1 corner corner_mem ⊤).mp le_top).1 rfl

def histogramEvidence :
    Registration histogramArena (type_of% @frame_shortestBoundary_field_histogram) where
  actual := frameActual
  bridge := Iff.rfl
  variation := ⟨@frame_shortestBoundary_field_histogram, frameBad, histogramBad_fails⟩
  sensitivity := sensitivity histogramArena.Law frameActual frameBad histogramBad_fails
  dependence := fun _ => ⟨(), zeroFace, corner, frameChanges⟩

private abbrev commonArena : Arena where
  signature := frameSignature
  Law R := (∀ F : IntermediateField ℚ ℝ, sixPrimeField ≤ F ↔
      ∀ t ∈ frame, HasProjectiveCoefficients F (R.readout () () t)) ∧
    Module.finrank ℚ sixPrimeField = 64

private theorem commonBad_fails : ¬ commonArena.Law frameBad := by
  intro law
  exact (((law.1 ⊤).mp le_top) corner corner_mem).1 rfl

def commonEvidence :
    Registration commonArena (type_of% @frame_common_shortestBoundary_field) where
  actual := frameActual
  bridge := Iff.rfl
  variation := ⟨@frame_common_shortestBoundary_field, frameBad, commonBad_fails⟩
  sensitivity := sensitivity commonArena.Law frameActual frameBad commonBad_fails
  dependence := fun _ => ⟨(), zeroFace, corner, frameChanges⟩

def angleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@principalAngle_mem_Icc) (Realization angleSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.principalAngle_mem_Icc.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.angleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨angleArena⟩
  objectArena := .source ⟨angleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angleArena ⟨angleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize angleSignature (fun _ _ s => principalAngle s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def edgeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edge_eq_pos_smul_shortestSpin) (Realization edgeSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.edge_eq_pos_smul_shortestSpin.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.edgeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨edgeArena⟩
  objectArena := .source ⟨edgeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source edgeArena ⟨edgeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ _ p q => edgeScale p q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def shortestAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shortestSpin_spec) (Realization angleSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.shortestSpin_spec.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.shortestEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨shortestArena⟩
  objectArena := .source ⟨shortestArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shortestArena ⟨shortestEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize angleSignature (fun _ _ s => principalAngle s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "arg", "arg", "arg", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tangentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shortestSpin_axis_tangent) (Realization tangentSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.shortestSpin_axis_tangent.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.tangentEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨tangentArena⟩
  objectArena := .source ⟨tangentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tangentArena ⟨tangentEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tangentSignature (fun _ _ r => imaginary r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def directionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@direction_unit) (Realization directionSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.direction_unit.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.directionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨directionArena⟩
  objectArena := .source ⟨directionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source directionArena ⟨directionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize directionSignature (fun _ _ p => direction p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundaryUnitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shortestBoundary_normSq) (Realization normSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.shortestBoundary_normSq.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.boundaryUnitEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryUnitArena⟩
  objectArena := .source ⟨boundaryUnitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryUnitArena ⟨boundaryUnitEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normSignature (fun _ _ r => Quaternion.normSq r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundaryScaleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boundary_eq_pos_smul_shortestBoundary) (Realization boundarySignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.boundary_eq_pos_smul_shortestBoundary.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.boundaryScaleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryScaleArena⟩
  objectArena := .source ⟨boundaryScaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryScaleArena ⟨boundaryScaleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundarySignature (fun _ _ a b c => boundary a b c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundaryFieldAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boundary_coefficients_iff_shortestBoundary) (Realization boundarySignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.boundary_coefficients_iff_shortestBoundary.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.boundaryFieldEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryFieldArena⟩
  objectArena := .source ⟨boundaryFieldArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryFieldArena ⟨boundaryFieldEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundarySignature (fun _ _ a b c => boundary a b c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def frameDotsAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frame_edge_dots_pos) (Realization vertexSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.frame_edge_dots_pos.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.frameDotsEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨frameDotsArena⟩
  objectArena := .source ⟨frameDotsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source frameDotsArena ⟨frameDotsEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize vertexSignature (fun _ _ x => frameVertex x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def frameScaleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hamiltonBoundary_eq_pos_smul_frameShortestBoundary) (Realization frameSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.hamiltonBoundary_eq_pos_smul_frameShortestBoundary.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.frameScaleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨frameScaleArena⟩
  objectArena := .source ⟨frameScaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source frameScaleArena ⟨frameScaleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frameSignature (fun _ _ t => hamiltonBoundary t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def histogramAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frame_shortestBoundary_field_histogram) (Realization frameSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.frame_shortestBoundary_field_histogram.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.histogramEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨histogramArena⟩
  objectArena := .source ⟨histogramArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source histogramArena ⟨histogramEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frameSignature (fun _ _ t => frameShortestBoundary t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def commonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frame_common_shortestBoundary_field) (Realization frameSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.frame_common_shortestBoundary_field.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin.commonEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨commonArena⟩
  objectArena := .source ⟨commonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source commonArena ⟨commonEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frameSignature (fun _ _ t => frameShortestBoundary t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "arg", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
