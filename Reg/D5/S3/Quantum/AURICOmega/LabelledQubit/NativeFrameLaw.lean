import D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw (vertexFrame)
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation (Gate action)
open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Axis gateMatrix)
open MeasureTheory
open scoped Matrix Quaternion

open private coord throat basis from D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open private frame_card prefixMass_eq_product from D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
attribute [local instance] D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.instDecidableEqQuaternionRat_d5

noncomputable section

namespace GateFrame

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Row) (fun _ => Finset ℍ[ℚ])

private def actual : Realization signature :=
  realize signature (fun _ _ => vertexFrame) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Gate) (j : Row),
    (vertexFrame j).image (action g) = r.readout () () ((gatePerm g) j)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 0
  rw [gate_frame_image] at e
  have count := congrArg Finset.card e
  simp [erased, realize, frame_card] at count

def family : Registration arena (type_of% @gate_frame_image) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gate_frame_image, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have hm : (1 : ℍ[ℚ]) ∈ vertexFrame 0 := by decide +kernel
    have hn : (1 : ℍ[ℚ]) ∉ vertexFrame 1 := by decide +kernel
    change vertexFrame 0 = vertexFrame 1 at h
    exact hn (h ▸ hm)

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@gate_frame_image) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.gate_frame_image.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.GateFrame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => vertexFrame) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GateFrame

namespace BeatFrame

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Row) (fun _ => Finset ℍ[ℚ])

private def actual : Realization signature :=
  realize signature (fun _ _ => vertexFrame) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Gate) (j : Row),
    (vertexFrame j).image (throatAction ∘ action g) = r.readout () () ((beatPerm g) j)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 0
  rw [beat_frame_image] at e
  have count := congrArg Finset.card e
  simp [erased, realize, frame_card] at count

def family : Registration arena (type_of% @beat_frame_image) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@beat_frame_image, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have hm : (1 : ℍ[ℚ]) ∈ vertexFrame 0 := by decide +kernel
    have hn : (1 : ℍ[ℚ]) ∉ vertexFrame 1 := by decide +kernel
    change vertexFrame 0 = vertexFrame 1 at h
    exact hn (h ▸ hm)

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@beat_frame_image) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.beat_frame_image.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.BeatFrame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => vertexFrame) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BeatFrame

namespace ProductFrame

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Row) (fun _ => Finset ℍ[ℚ])

private def actual : Realization signature :=
  realize signature (fun _ _ => vertexFrame) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (gs : List Gate) (j : Row),
    (vertexFrame j).image (productAction gs) = r.readout () () ((productPerm gs) j)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h ([] : List Gate) 0
  rw [product_frame_image] at e
  have count := congrArg Finset.card e
  simp [erased, realize, frame_card] at count

def family : Registration arena (type_of% @product_frame_image) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_frame_image, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have hm : (1 : ℍ[ℚ]) ∈ vertexFrame 0 := by decide +kernel
    have hn : (1 : ℍ[ℚ]) ∉ vertexFrame 1 := by decide +kernel
    change vertexFrame 0 = vertexFrame 1 at h
    exact hn (h ▸ hm)

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@product_frame_image) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.product_frame_image.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.ProductFrame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => vertexFrame) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductFrame

namespace InverseProduct

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Equiv.Perm Row) (fun _ => Equiv.Perm Row)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p.symm) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => Equiv.swap 1 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (gs : List Gate) (g : Gate),
    (productPerm (gs ++ [g])).symm =
      (beatPerm g).symm.trans (r.readout () () (productPerm gs))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h [] 0
  rw [productPerm_append_symm] at e
  have atOne := DFunLike.congr_fun e (beatPerm 0 1)
  simp [erased, realize, productPerm] at atOne

def family : Registration arena (type_of% @productPerm_append_symm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@productPerm_append_symm, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), Equiv.refl Row, Equiv.swap 1 2, ?_⟩
    intro h
    have atOne := DFunLike.congr_fun h 1
    simp [actual, realize, Equiv.symm_swap] at atOne

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@productPerm_append_symm) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.productPerm_append_symm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.InverseProduct.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p.symm) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseProduct

namespace GateCoordinates

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => ℍ[ℚ]) (fun _ => Axis → ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ => coord) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => coord 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Gate) (q : ℍ[ℚ]), gateMatrix g *ᵥ coord q = r.readout () () (action g q)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 0
  have atScalar := congrFun e 0
  have zeroCoord : coord (0 : ℍ[ℚ]) = 0 := by
    funext i
    fin_cases i <;> rfl
  simp [erased, realize, zeroCoord, coord] at atScalar

def family : Registration arena (type_of% @gateMatrix_mulVec_coord) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gateMatrix_mulVec_coord, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have atScalar := congrFun h 0
    norm_num [actual, realize, coord, basis] at atScalar

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@gateMatrix_mulVec_coord) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.gateMatrix_mulVec_coord.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.GateCoordinates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => coord) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GateCoordinates

namespace BeatCoordinates

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => ℍ[ℚ]) (fun _ => Axis → ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ => coord) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => coord 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Gate) (q : ℍ[ℚ]), (throat * gateMatrix g) *ᵥ coord q = r.readout () () (throatAction (action g q))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 0
  have atScalar := congrFun e 0
  have zeroCoord : coord (0 : ℍ[ℚ]) = 0 := by
    funext i
    fin_cases i <;> rfl
  simp [erased, realize, zeroCoord, coord] at atScalar

def family : Registration arena (type_of% @beatMatrix_mulVec_coord) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@beatMatrix_mulVec_coord, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have atScalar := congrFun h 0
    norm_num [actual, realize, coord, basis] at atScalar

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@beatMatrix_mulVec_coord) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.beatMatrix_mulVec_coord.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.BeatCoordinates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => coord) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BeatCoordinates

namespace AxisFibreCardinality

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Finset Gate) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ S => S.card) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ j : Row, r.readout () ()
      (Finset.univ.filter fun g : Gate => (gatePerm g).symm 0 = j) =
      if j = 0 then 32 else 16

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  simpa [erased, realize] using h 0

def family : Registration arena (type_of% @gate_axis_preimage_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gate_axis_preimage_count, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), ∅, {0}, by simp [actual, realize]⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@gate_axis_preimage_count) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.gate_axis_preimage_count.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.AxisFibreCardinality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AxisFibreCardinality

namespace ConditionalFibreCardinality

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Finset Gate) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ S => S.card) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (target : Row), r.readout () ()
      (Finset.univ.filter fun g : Gate => prior ((beatPerm g).symm 0) = target) =
      if prior 0 = target then 32 else 16

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  simpa [erased, realize] using h (Equiv.refl Row) 0

def family : Registration arena (type_of% @conditional_row_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conditional_row_count, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), ∅, {0}, by simp [actual, realize]⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@conditional_row_count) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.conditional_row_count.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.ConditionalFibreCardinality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConditionalFibreCardinality

namespace ConditionalWeight

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Finset Gate) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ S => S.card) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (target : Row), (r.readout () ()
      (Finset.univ.filter fun g : Gate => prior ((beatPerm g).symm 0) = target) : ℝ) /
      64 = rowWeight (prior 0) target

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  norm_num [erased, realize, rowWeight] at h
  simpa using h (Equiv.refl Row) 0

def family : Registration arena (type_of% @conditional_rowWeight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conditional_rowWeight, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), ∅, {0}, by simp [actual, realize]⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@conditional_rowWeight) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.conditional_rowWeight.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.ConditionalWeight.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConditionalWeight

namespace PrefixProbability

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Equiv.Perm Row) (fun _ => (ℕ → Row) → ℕ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ prior => prefixMass prior) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (fun _ _ => 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ),
    r.readout () () prior word n =
      (rowLaw (prior 0)).real {rows | ∀ k : Fin n, rows k = word k}

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h (Equiv.refl Row) (fun _ => 0) 0
  rw [← prefixMass_eq_rowLaw (Equiv.refl Row) (fun _ => 0) 0] at e
  norm_num [erased, realize, prefixMass] at e

def family : Registration arena (type_of% @prefixMass_eq_rowLaw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prefixMass_eq_rowLaw, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), Equiv.refl Row, Equiv.swap 0 1, ?_⟩
    intro h
    have e := congrFun (congrFun h (fun _ => 0)) 1
    change prefixMass (Equiv.refl Row) (fun _ => 0) 1 =
      prefixMass (Equiv.swap 0 1) (fun _ => 0) 1 at e
    norm_num [prefixMass_eq_product, rowBefore, rowWeight] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@prefixMass_eq_rowLaw) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.prefixMass_eq_rowLaw.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.PrefixProbability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ prior => prefixMass prior) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrefixProbability

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
