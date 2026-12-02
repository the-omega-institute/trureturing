import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.SpinChains.MaitySimilarityLocal

namespace Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal
open Matrix LeanInformationAudit
open scoped Matrix Kronecker
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.SpinChains.MaitySimilarity

noncomputable section

private abbrev observation (X Y : Type) :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => X) (fun _ => Y)

private theorem tensor_zero_one : tensor (0 : Matrix Site Site ℂ) 1 = 0 := by
  ext i j
  simp [tensor]

private theorem bondAlgebra_zero : bondAlgebra 0 = ⊥ := by
  apply le_antisymm _ bot_le
  apply StarAlgebra.adjoin_le
  intro B hb
  rw [Set.mem_singleton_iff.mp hb]
  exact (⊥ : StarSubalgebra ℂ (M ℂ)).zero_mem

private theorem scalarAlgebra_ne_full : (⊥ : StarSubalgebra ℂ (M ℂ)) ≠ ⊤ := by
  intro hEq
  have hm : single (0 : Bond) 1 (1 : ℂ) ∈ (⊥ : StarSubalgebra ℂ (M ℂ)) := by
    rw [hEq]
    trivial
  obtain ⟨z, hz⟩ := StarSubalgebra.mem_bot.mp hm
  have he := congrArg (fun A : M ℂ => A 0 1) hz
  norm_num [Matrix.algebraMap_eq_diagonal] at he

namespace SiteInverse

abbrev signature := observation (Matrix Site Site ℂ) (Matrix Site Site ℂ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => G * X) (fun a => nomatch a)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := R.readout () () GInv = 1 ∧ GInv * G = 1

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro bad
  exact zero_ne_one bad.1

def family : DependentFamily.Registration arena (type_of% (@g_inverse)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨g_inverse, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), (0 : Matrix Site Site ℂ), GInv, ?_⟩
    change G * 0 ≠ G * GInv
    rw [mul_zero, g_inverse.1]
    exact zero_ne_one

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@g_inverse) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.SpinChains.MaitySimilarity.g_inverse.__information_unit
  realizationName := `Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal.SiteInverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ X => G * X) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.SpinChains.MaitySimilarityLocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SiteInverse

namespace TensorIdentity

abbrev signature := observation (Matrix Site Site ℂ) (M ℂ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => tensor X 1) (fun a => nomatch a)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := R.readout () () (1 : Matrix Site Site ℂ) = 1

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro bad
  exact zero_ne_one (show (0 : M ℂ) = 1 from bad)

def family : DependentFamily.Registration arena (type_of% (@tensor_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tensor_one, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), (0 : Matrix Site Site ℂ), (1 : Matrix Site Site ℂ), ?_⟩
    change tensor (0 : Matrix Site Site ℂ) 1 ≠ tensor (1 : Matrix Site Site ℂ) 1
    rw [tensor_zero_one, tensor_one]
    exact zero_ne_one

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@tensor_one) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.SpinChains.MaitySimilarity.tensor_one.__information_unit
  realizationName := `Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal.TensorIdentity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ X => tensor X 1) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.SpinChains.MaitySimilarityLocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TensorIdentity

namespace BondAdjoint

abbrev signature := observation (M ℂ) (M ℂ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => Xᴴ) (fun a => nomatch a)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => Xᴴ + 1) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := R.readout () () h = h

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro bad
  change hᴴ + 1 = h at bad
  rw [original_hermitian] at bad
  exact one_ne_zero (add_left_cancel (bad.trans (add_zero h).symm))

def family : DependentFamily.Registration arena (type_of% (@original_hermitian)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨original_hermitian, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), (0 : M ℂ), (1 : M ℂ), ?_⟩
    change (0 : M ℂ)ᴴ ≠ (1 : M ℂ)ᴴ
    rw [conjTranspose_zero, conjTranspose_one]
    exact zero_ne_one

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@original_hermitian) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.SpinChains.MaitySimilarity.original_hermitian.__information_unit
  realizationName := `Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal.BondAdjoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ X => Xᴴ) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.SpinChains.MaitySimilarityLocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BondAdjoint

namespace SiteOccupation

abbrev signature := observation (ℂ) (Matrix Site Site ℂ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => single 2 2 X) (fun a => nomatch a)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := siteTwo = R.readout () () (1 : ℂ)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro bad
  change siteTwo = 0 at bad
  rw [siteTwo_eq_single] at bad
  have he := congrArg (fun A : Matrix Site Site ℂ => A 2 2) bad
  norm_num at he

def family : DependentFamily.Registration arena (type_of% (@siteTwo_eq_single)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨siteTwo_eq_single, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
    intro hEq
    have he := congrArg (fun A : Matrix Site Site ℂ => A 2 2) hEq
    change (single 2 2 (0 : ℂ) : Matrix Site Site ℂ) 2 2 = single 2 2 (1 : ℂ) 2 2 at he
    norm_num at he

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@siteTwo_eq_single) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.SpinChains.MaitySimilarity.siteTwo_eq_single.__information_unit
  realizationName := `Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal.SiteOccupation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ X => single 2 2 X) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.SpinChains.MaitySimilarityLocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SiteOccupation

namespace LeftCenter

abbrev signature := observation (M ℂ) (M ℂ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => Xᴴ) (fun a => nomatch a)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => Xᴴ + 1) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := qLeft ∈ bondAlgebra h ∧ R.readout () () qLeft = qLeft ∧ qLeft * qLeft = qLeft ∧
      ∀ B ∈ bondAlgebra h, B * qLeft = qLeft * B

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro bad
  have he := bad.2.1
  change qLeftᴴ + 1 = qLeft at he
  rw [original_left_central.2.1] at he
  exact one_ne_zero (add_left_cancel (he.trans (add_zero qLeft).symm))

def family : DependentFamily.Registration arena (type_of% (@original_left_central)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨original_left_central, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), (0 : M ℂ), (1 : M ℂ), ?_⟩
    change (0 : M ℂ)ᴴ ≠ (1 : M ℂ)ᴴ
    rw [conjTranspose_zero, conjTranspose_one]
    exact zero_ne_one

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@original_left_central) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.SpinChains.MaitySimilarity.original_left_central.__information_unit
  realizationName := `Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal.LeftCenter.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ X => Xᴴ) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.SpinChains.MaitySimilarityLocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeftCenter

namespace RightCenter

abbrev signature := observation (M ℂ) (M ℂ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => Xᴴ) (fun a => nomatch a)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => Xᴴ + 1) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := qRight ∈ bondAlgebra h ∧ R.readout () () qRight = qRight ∧ qRight * qRight = qRight ∧
      ∀ B ∈ bondAlgebra h, B * qRight = qRight * B

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro bad
  have he := bad.2.1
  change qRightᴴ + 1 = qRight at he
  rw [original_right_central.2.1] at he
  exact one_ne_zero (add_left_cancel (he.trans (add_zero qRight).symm))

def family : DependentFamily.Registration arena (type_of% (@original_right_central)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨original_right_central, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), (0 : M ℂ), (1 : M ℂ), ?_⟩
    change (0 : M ℂ)ᴴ ≠ (1 : M ℂ)ᴴ
    rw [conjTranspose_zero, conjTranspose_one]
    exact zero_ne_one

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@original_right_central) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.SpinChains.MaitySimilarity.original_right_central.__information_unit
  realizationName := `Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal.RightCenter.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ X => Xᴴ) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.SpinChains.MaitySimilarityLocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RightCenter

namespace TransformedAlgebra

abbrev signature := observation (M ℂ) (StarSubalgebra ℂ (M ℂ))

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ X => bondAlgebra X) (fun a => nomatch a)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => ⊥) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := R.readout () () transformed = ⊤

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro bad
  exact scalarAlgebra_ne_full bad

def family : DependentFamily.Registration arena (type_of% (@transformed_bond_algebra)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨transformed_bond_algebra, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), (0 : M ℂ), transformed, ?_⟩
    change bondAlgebra 0 ≠ bondAlgebra transformed
    rw [bondAlgebra_zero, transformed_bond_algebra]
    exact scalarAlgebra_ne_full

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@transformed_bond_algebra) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.SpinChains.MaitySimilarity.transformed_bond_algebra.__information_unit
  realizationName := `Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal.TransformedAlgebra.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ X => bondAlgebra X) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.SpinChains.MaitySimilarityLocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TransformedAlgebra

end
end Reg.D5.S3.Quantum.SpinChains.MaitySimilarityLocal
