import D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source registrations for the canonical countable qubit GNS criteria and representative identities. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.PureGNSExtensionSectors
open Omega.Analysis.TailProducts
open Omega.QubitProduct
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Σ _ : ProductRay, ProductRay
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def modulusReadout : ∀ i p, signature.State p → signature.Output i p :=
  fun _ p => overlaps (productRayOverlaps p.1 p.2)

private def actual : Realization signature :=
  realize signature modulusReadout (fun e => nomatch e)

private def positiveTailLaw (R : Realization signature) : Prop :=
  ∀ a b : ProductRay,
    let r := productRayOverlaps a b
    GNSEquivalent (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      ∃ s, 0 < tailProduct (R.readout () ⟨a, b⟩) s

private abbrev arena : Arena where
  signature := signature
  Law := positiveTailLaw

private def axis (i : Fin 2) : Qubit := EuclideanSpace.single i 1

private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one i

private def axisRay (i : Fin 2) : QubitRay := rayOfUnit (axis i) (axis_norm i)

private theorem modulus_axis (f g : ℕ → Fin 2) (k : ℕ) :
    overlaps (productRayOverlaps (fun n => axisRay (f n)) (fun n => axisRay (g n))) k =
      ‖inner ℂ (axis (f k)) (axis (g k))‖ := by
  simpa only [axisRay] using
    productRayOverlaps_rayOfUnit_apply (fun n => axis (f n)) (fun n => axis (g n))
      (fun n => axis_norm (f n)) (fun n => axis_norm (g n)) k

private def constantRay (i : Fin 2) : ProductRay := fun _ => axisRay i

private theorem equal_modulus (k : ℕ) :
    overlaps (productRayOverlaps (constantRay 0) (constantRay 0)) k = 1 := by
  unfold constantRay
  rw [modulus_axis]
  simp [axis_norm]

private theorem orthogonal_inner :
    inner ℂ (axis 0) (axis 1) = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).inner_eq_zero (by decide)

private theorem orthogonal_modulus (k : ℕ) :
    overlaps (productRayOverlaps (constantRay 0) (constantRay 1)) k = 0 := by
  unfold constantRay
  rw [modulus_axis, orthogonal_inner, norm_zero]

private theorem equal_tail :
    ∃ s, 0 < tailProduct (overlaps (productRayOverlaps (constantRay 0) (constantRay 0))) s := by
  have h : 0 < tailProduct (fun _ => (1 : ℝ)) 0 := by
    simp [tailProduct, tailPrefix]
  exact ⟨0, by simpa only [funext equal_modulus] using h⟩

private theorem orthogonal_tail :
    ∀ s, tailProduct (overlaps (productRayOverlaps (constantRay 0) (constantRay 1))) s = 0 := by
  let r := productRayOverlaps (constantRay 0) (constantRay 1)
  apply (all_tail_products_zero_iff (overlaps r) (fun k => (r k).2)).2
  simp only [r, orthogonal_modulus, sub_zero, summable_const_iff, one_ne_zero, not_false_eq_true]

private def changed : Realization signature :=
  realize signature (fun _ _ => overlaps (productRayOverlaps (constantRay 0) (constantRay 1)))
    (fun e => nomatch e)

private theorem changed_law : ¬ arena.Law changed := by
  intro law
  have equivalent := (product_ray_gnsEquivalent_iff_exists_tailProduct_pos
    (constantRay 0) (constantRay 0)).2 equal_tail
  obtain ⟨s, hs⟩ := (law (constantRay 0) (constantRay 0)).1 equivalent
  exact hs.ne' (orthogonal_tail s)

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨changed, ?_, funext (fun e => nomatch e), changed_law⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨constantRay 0, fun n => axisRay (if n = 0 then 1 else 0)⟩, 0, 1, ?_⟩
  change overlaps (productRayOverlaps (constantRay 0)
    (fun n => axisRay (if n = 0 then 1 else 0))) 0 ≠
    overlaps (productRayOverlaps (constantRay 0) (fun n => axisRay (if n = 0 then 1 else 0))) 1
  unfold constantRay
  rw [modulus_axis, modulus_axis]
  simp [orthogonal_inner, axis_norm]

def positiveTailFamily :
    Registration arena (type_of% @product_ray_gnsEquivalent_iff_exists_tailProduct_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨product_ray_gnsEquivalent_iff_exists_tailProduct_pos, changed, changed_law⟩
  sensitivity := sensitivity
  dependence := dependence

def positiveTailRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@product_ray_gnsEquivalent_iff_exists_tailProduct_pos) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS.product_ray_gnsEquivalent_iff_exists_tailProduct_pos.__information_unit
  realizationName := ``positiveTailFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨positiveTailFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature modulusReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
        stateBinder := 0, functionOperand := true
        stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! Observe the squared local angle separately in each clause of the qubit GNS dichotomy. -/

namespace ProjectiveDichotomy

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.PureGNSExtensionSectors
open _root_.D5.S3.QuantumBounds.FubiniStudyRecordTime (fsAngle)
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Σ _ : ProductRay, ProductRay
  State _ := ℕ
  Role := Bool
  finiteRole := ⟨⟨{false, true}, by simp⟩, fun i => by cases i <;> simp⟩
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def squaredAngleReadout : ∀ i p, signature.State p → signature.Output i p :=
  fun _ p k => rayFsAngle (p.1 k) (p.2 k) ^ 2

private def actual : Realization signature :=
  realize signature squaredAngleReadout (fun e => nomatch e)

-- The false role observes equivalence and the true role observes disjointness.
private def dichotomyLaw (R : Realization signature) : Prop :=
  ∀ a b : ProductRay,
    let r := productRayOverlaps a b
    (GNSEquivalent (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      Summable (fun k => R.readout false ⟨a, b⟩ k)) ∧
    (GNSDisjoint (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      ¬ Summable (fun k => R.readout true ⟨a, b⟩ k))

private abbrev arena : Arena where
  signature := signature
  Law := dichotomyLaw

private def axis (i : Fin 2) : Qubit := EuclideanSpace.single i 1

private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one i

private def axisRay (i : Fin 2) : QubitRay := rayOfUnit (axis i) (axis_norm i)

private theorem equal_angle : rayFsAngle (axisRay 0) (axisRay 0) = 0 := by
  rw [axisRay, rayFsAngle_rayOfUnit]
  simp [fsAngle, axis_norm]

private theorem orthogonal_angle : rayFsAngle (axisRay 0) (axisRay 1) = Real.pi / 2 := by
  simp only [axisRay, rayFsAngle_rayOfUnit, fsAngle]
  have h : inner ℂ (axis 0) (axis 1) = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).inner_eq_zero (by decide)
  rw [h, norm_zero, Real.arccos_zero]

private def constantRay (i : Fin 2) : ProductRay := fun _ => axisRay i

private def singleOrthogonal (k : ℕ) : QubitRay :=
  if k = 0 then axisRay 1 else axisRay 0

private theorem orthogonal_square_ne_zero : (Real.pi / 2) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt (by positivity))

private theorem equal_summable :
    Summable (fun k => rayFsAngle (constantRay 0 k) (constantRay 0 k) ^ 2) := by
  simp [constantRay, equal_angle]

private theorem orthogonal_not_summable :
    ¬ Summable (fun k => rayFsAngle (constantRay 0 k) (constantRay 1 k) ^ 2) := by
  simpa only [constantRay, orthogonal_angle, summable_const_iff] using orthogonal_square_ne_zero

-- At the selected role, substitute the squared angles of a pointwise orthogonal pair.
private def changed (selected : Bool) : Realization signature :=
  realize signature
    (fun i p k =>
      if i = selected then squaredAngleReadout i ⟨constantRay 0, constantRay 1⟩ k
      else squaredAngleReadout i p k)
    (fun e => nomatch e)

private theorem changed_law (selected : Bool) : ¬ arena.Law (changed selected) := by
  intro law
  have actualLaw := product_ray_gns_dichotomy (constantRay 0) (constantRay 0)
  have changedLaw := law (constantRay 0) (constantRay 0)
  cases selected
  · apply orthogonal_not_summable
    exact (changedLaw.1.mp (actualLaw.1.mpr equal_summable))
  · exact (actualLaw.2.mp (changedLaw.2.mpr orthogonal_not_summable)) equal_summable

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨changed i, ?_, funext (fun e => nomatch e), changed_law i⟩
    intro j h
    funext p k
    simp only [actual, changed, realize, ite_eq_right h]
  · intro e
    exact nomatch e

-- Holding both rays fixed, changing site 0 to site 1 changes either readout.
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨constantRay 0, singleOrthogonal⟩, 0, 1, ?_⟩
  change rayFsAngle (axisRay 0) (singleOrthogonal 0) ^ 2 ≠
    rayFsAngle (axisRay 0) (singleOrthogonal 1) ^ 2
  simp [singleOrthogonal, equal_angle, orthogonal_angle]

def dichotomyFamily : Registration arena (type_of% @product_ray_gns_dichotomy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨product_ray_gns_dichotomy, changed false, changed_law false⟩
  sensitivity := sensitivity
  dependence := dependence

def dichotomyRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@product_ray_gns_dichotomy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS.product_ray_gns_dichotomy.__information_unit
  realizationName := ``dichotomyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨dichotomyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature squaredAngleReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg", "body"]
        stateBinder := 3
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg", "body"]
        stateBinder := 3
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProjectiveDichotomy

/-! Observe the two squared arccos occurrences in the canonical GNS dichotomy for scalar overlaps. -/

namespace ScalarDichotomy

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.PureGNSExtensionSectors
open Omega.QubitProduct
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Overlaps
  State _ := ℕ
  Role := Bool
  finiteRole := ⟨⟨{false, true}, by simp⟩, fun i => by cases i <;> simp⟩
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def squaredAngleReadout : ∀ i p, signature.State p → signature.Output i p :=
  fun _ p k => Real.arccos (overlaps p k) ^ 2

private def actual : Realization signature :=
  realize signature squaredAngleReadout (fun e => nomatch e)

-- The false role observes equivalence and the true role observes disjointness.
private def dichotomyLaw (R : Realization signature) : Prop :=
  ∀ r : Overlaps,
    (GNSEquivalent (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      Summable (fun k => R.readout false r k)) ∧
    (GNSDisjoint (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      ¬ Summable (fun k => R.readout true r k))

private abbrev arena : Arena where
  signature := signature
  Law := dichotomyLaw

private def equalOverlaps : Overlaps := fun _ => ⟨1, by simp⟩
private def orthogonalOverlaps : Overlaps := fun _ => ⟨0, by simp⟩
private def singleZero (k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  if k = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩

private theorem orthogonal_square_ne_zero : (Real.pi / 2) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt (by positivity))

private theorem equal_summable :
    Summable (fun k => Real.arccos (overlaps equalOverlaps k) ^ 2) := by
  simp [overlaps, equalOverlaps]

private theorem orthogonal_not_summable :
    ¬ Summable (fun k => Real.arccos (overlaps orthogonalOverlaps k) ^ 2) := by
  simpa only [overlaps, orthogonalOverlaps, Real.arccos_zero, summable_const_iff]
    using orthogonal_square_ne_zero

-- At the selected role, substitute the squared angles of a pointwise orthogonal pair.
private def changed (selected : Bool) : Realization signature :=
  realize signature
    (fun i p k =>
      if i = selected then squaredAngleReadout i orthogonalOverlaps k
      else squaredAngleReadout i p k)
    (fun e => nomatch e)

private theorem changed_law (selected : Bool) : ¬ arena.Law (changed selected) := by
  intro law
  have actualLaw := pure_product_gns_fsAngle_dichotomy equalOverlaps
  have changedLaw := law equalOverlaps
  cases selected
  · apply orthogonal_not_summable
    exact (changedLaw.1.mp (actualLaw.1.mpr equal_summable))
  · exact (actualLaw.2.mp (changedLaw.2.mpr orthogonal_not_summable)) equal_summable

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨changed i, ?_, funext (fun e => nomatch e), changed_law i⟩
    intro j h
    funext p k
    simp only [actual, changed, realize, ite_eq_right h]
  · intro e
    exact nomatch e

-- With the overlap sequence fixed, changing site 0 to site 1 changes either readout.
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨singleZero, 0, 1, ?_⟩
  change Real.arccos (overlaps singleZero 0) ^ 2 ≠ Real.arccos (overlaps singleZero 1) ^ 2
  simp [overlaps, singleZero]

def dichotomyFamily : Registration arena (type_of% @pure_product_gns_fsAngle_dichotomy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pure_product_gns_fsAngle_dichotomy, changed false, changed_law false⟩
  sensitivity := sensitivity
  dependence := dependence

def dichotomyRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pure_product_gns_fsAngle_dichotomy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS.pure_product_gns_fsAngle_dichotomy.__information_unit
  realizationName := ``dichotomyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨dichotomyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature squaredAngleReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "fn", "arg", "arg", "fn", "arg", "body"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "arg", "arg", "arg", "fn", "arg", "body"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScalarDichotomy

/-! Read the representative angle as a function of the second qubit. -/

namespace RepresentativeAngle

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
open _root_.D5.S3.QuantumBounds.FubiniStudyRecordTime (fsAngle)
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Qubit
  State _ := Qubit
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def angleReadout : ∀ i p, signature.State p → signature.Output i p :=
  fun _ a b => fsAngle a b

private def actual : Realization signature :=
  realize signature angleReadout (fun e => nomatch e)

private def angleLaw (R : Realization signature) : Prop :=
  ∀ (a b : Qubit) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1),
    rayFsAngle (rayOfUnit a ha) (rayOfUnit b hb) = R.readout () a b

private abbrev arena : Arena where
  signature := signature
  Law := angleLaw

private def axis (i : Fin 2) : Qubit := EuclideanSpace.single i 1

private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one i

private theorem equal_angle : fsAngle (axis 0) (axis 0) = 0 := by
  simp [fsAngle, axis_norm]

private theorem orthogonal_angle : fsAngle (axis 0) (axis 1) = Real.pi / 2 := by
  have h : inner ℂ (axis 0) (axis 1) = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).inner_eq_zero (by decide)
  simp [fsAngle, h]

private def changed : Realization signature :=
  realize signature (fun _ _ _ => fsAngle (axis 0) (axis 1)) (fun e => nomatch e)

private theorem changed_law : ¬ arena.Law changed := by
  intro law
  have h := (rayFsAngle_rayOfUnit (axis 0) (axis 0) (axis_norm 0) (axis_norm 0)).symm.trans
    (law (axis 0) (axis 0) (axis_norm 0) (axis_norm 0))
  change fsAngle (axis 0) (axis 0) = fsAngle (axis 0) (axis 1) at h
  rw [equal_angle, orthogonal_angle] at h
  exact (ne_of_gt (by positivity : 0 < Real.pi / 2)) h.symm

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨changed, ?_, funext (fun e => nomatch e), changed_law⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨axis 0, axis 0, axis 1, ?_⟩
  change fsAngle (axis 0) (axis 0) ≠ fsAngle (axis 0) (axis 1)
  rw [equal_angle, orthogonal_angle]
  exact (ne_of_gt (by positivity : 0 < Real.pi / 2)).symm

def angleFamily :
    Registration arena (type_of% @rayFsAngle_rayOfUnit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rayFsAngle_rayOfUnit, changed, changed_law⟩
  sensitivity := sensitivity
  dependence := dependence

def angleRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rayFsAngle_rayOfUnit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS.rayFsAngle_rayOfUnit.__information_unit
  realizationName := ``angleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨angleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature angleReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RepresentativeAngle

/-! Read the local overlap of unit representatives at the chosen site. -/

namespace RepresentativeOverlap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
open Omega.QubitProduct
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Σ _ : (ℕ → Qubit), ℕ → Qubit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def overlapReadout : ∀ i p, signature.State p → signature.Output i p :=
  fun _ p k => ‖inner ℂ (p.1 k) (p.2 k)‖

private def actual : Realization signature :=
  realize signature overlapReadout (fun e => nomatch e)

private def overlapLaw (R : Realization signature) : Prop :=
  ∀ (a b : ℕ → Qubit) (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1)
    (k : ℕ), overlaps (productRayOverlaps (fun n => rayOfUnit (a n) (ha n))
      (fun n => rayOfUnit (b n) (hb n))) k = R.readout () ⟨a, b⟩ k

private abbrev arena : Arena where
  signature := signature
  Law := overlapLaw

private def axis (i : Fin 2) : Qubit := EuclideanSpace.single i 1

private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one i

private def axisSequence (i : Fin 2) : ℕ → Qubit := fun _ => axis i

private theorem equal_overlap : ‖inner ℂ (axis 0) (axis 0)‖ = 1 := by
  simp [axis_norm]

private theorem orthogonal_overlap : ‖inner ℂ (axis 0) (axis 1)‖ = 0 := by
  have h : inner ℂ (axis 0) (axis 1) = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).inner_eq_zero (by decide)
  simp [h]

private def changed : Realization signature :=
  realize signature (fun _ _ k => overlapReadout () ⟨axisSequence 0, axisSequence 1⟩ k)
    (fun e => nomatch e)

private theorem changed_law : ¬ arena.Law changed := by
  intro law
  have ha : ∀ k, ‖axisSequence 0 k‖ = 1 := fun _ => axis_norm 0
  have h := (productRayOverlaps_rayOfUnit_apply (axisSequence 0) (axisSequence 0) ha ha 0).symm.trans
    (law (axisSequence 0) (axisSequence 0) ha ha 0)
  change ‖inner ℂ (axis 0) (axis 0)‖ = ‖inner ℂ (axis 0) (axis 1)‖ at h
  exact one_ne_zero (equal_overlap.symm.trans (h.trans orthogonal_overlap))

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨changed, ?_, funext (fun e => nomatch e), changed_law⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  let singleOrthogonal k := if k = 0 then axis 1 else axis 0
  refine ⟨⟨axisSequence 0, singleOrthogonal⟩, 0, 1, ?_⟩
  change ‖inner ℂ (axis 0) (singleOrthogonal 0)‖ ≠
    ‖inner ℂ (axis 0) (singleOrthogonal 1)‖
  simp [singleOrthogonal, orthogonal_overlap, axis_norm]

def overlapFamily :
    Registration arena (type_of% @productRayOverlaps_rayOfUnit_apply) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨productRayOverlaps_rayOfUnit_apply, changed, changed_law⟩
  sensitivity := sensitivity
  dependence := dependence

def overlapRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@productRayOverlaps_rayOfUnit_apply) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS.productRayOverlaps_rayOfUnit_apply.__information_unit
  realizationName := ``overlapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨overlapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature overlapReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RepresentativeOverlap

end Reg.D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
