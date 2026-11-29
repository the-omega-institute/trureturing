import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau
import Reg.Support.DependentFamily
import Reg.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant

/-! Source registrations for the two dihedral PSD claims and the real threshold. -/

namespace Reg.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau

noncomputable section

open Reg.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant

private abbrev blocksArena.{u} : Arena.{u + 1, u, 0, u, 0} where
  signature := squareSignature.{u}
  Law F := ∀ {R : Type u} [ir : CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [StarRing R] [TrivialStar R] (t : R),
    (pentagonDihedralKernel t).PosSemidef ↔ 0 ≤ 1 + 2 * t ∧ F.readout () ⟨R, ir⟩ t + t ≤ 1

private theorem blocksRejected.{u} : ¬ blocksArena.{u}.Law (constantSquare 2) := by
  intro h
  have h₀ := (pentagonDihedralKernel_posSemidef_iff (0 : AuditInt.{u})).2 (by decide)
  have bad := ((h (0 : AuditInt.{u})).1 h₀).2
  exact (by decide : ¬ ((2 : AuditInt.{u}) + 0 ≤ 1)) bad

private abbrev witnessArena.{u} : Arena.{u + 1, u, 0, u, 0} where
  signature := squareSignature.{u}
  Law F := ∀ {R : Type u} [ir : CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [StarRing R] [TrivialStar R] {t : R}, 0 ≤ t → F.readout () ⟨R, ir⟩ t + t ≤ 1 →
    let K := pentagonDihedralKernel t
    let g : DihedralGroup 5 := .r 1
    let h : DihedralGroup 5 := .sr 0
    K.PosSemidef ∧ K 1 1 = 1 ∧ (∀ x y, 0 ≤ K x y) ∧
      (∀ z x y, K (z * x) (z * y) = K x y) ∧
      (∀ z x y, K (x * z) (y * z) = K x y) ∧
      K 1 g = t ∧ K 1 h = 0 ∧ K g h = 0 ∧ K (g * h) (h * g) = 0 ∧
      K (h⁻¹ * (g * h)) (g * g) = 0

private theorem witnessRejected.{u} : ¬ witnessArena.{u}.Law (constantSquare 0) := by
  intro h
  have hK := (h (t := (1 : AuditInt.{u})) (by decide) (by decide)).1
  exact (by decide : ¬ ((1 : AuditInt.{u}) ^ (2 : ℕ) + 1 ≤ 1))
    ((pentagonDihedralKernel_posSemidef_iff _).1 hK).2

private abbrev thresholdSignature : Signature.{0,0,0,0,0} where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualThreshold : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ x => -x) (fun e => nomatch e)

private def rejectedThreshold : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem thresholdDependence : ObservationalDependence thresholdSignature actualThreshold := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change -(0 : ℝ) ≠ -1
  norm_num

private abbrev fixedArena : Arena.{0,0,0,0,0} where
  signature := thresholdSignature
  Law F := ∀ t : ℝ,
    (∃ (K : Matrix (DihedralGroup 5) (DihedralGroup 5) ℝ) (g h : DihedralGroup 5),
      K.PosSemidef ∧ K 1 1 = 1 ∧ (∀ x y, 0 ≤ K x y) ∧
        (∀ z x y, K (z * x) (z * y) = K x y) ∧
        (∀ z x y, K (x * z) (y * z) = K x y) ∧
        K 1 g = t ∧ K 1 h = K g h ∧ K (g * h) (h * g) = 0) ↔
    0 ≤ t ∧ t ≤ F.readout () () Real.goldenConj

private abbrev generalArena : Arena.{0,0,0,0,0} where
  signature := thresholdSignature
  Law F := ∀ t : ℝ,
    (∃ (G : Type) (_ : Group G) (K : Matrix G G ℝ) (g h : G),
      K.PosSemidef ∧ K 1 1 = 1 ∧ (∀ x y, 0 ≤ K x y) ∧
        (∀ z x y, K (z * x) (z * y) = K x y) ∧
        (∀ z x y, K (x * z) (y * z) = K x y) ∧
        K 1 g = t ∧ K 1 h = K g h ∧ K (g * h) (h * g) = 0) ↔
    0 ≤ t ∧ t ≤ F.readout () () Real.goldenConj

private theorem fixedRejected : ¬ fixedArena.Law rejectedThreshold := by
  intro h
  have h₀ := (exists_dihedralGroupKernel_plateau_iff 0).2
    ⟨le_rfl, (neg_pos.mpr Real.goldenConj_neg).le⟩
  have bad := ((h 0).1 h₀).2
  exact (by norm_num : ¬ ((0 : ℝ) ≤ -1)) bad

private theorem generalRejected : ¬ generalArena.Law rejectedThreshold := by
  intro h
  have h₀ := (exists_groupKernel_plateau_iff 0).2
    ⟨le_rfl, (neg_pos.mpr Real.goldenConj_neg).le⟩
  have bad := ((h 0).1 h₀).2
  exact (by norm_num : ¬ ((0 : ℝ) ≤ -1)) bad

def pentagonDihedralKernel_posSemidef_iffFamily.{u} :
    Registration blocksArena.{u} (type_of% @_root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.pentagonDihedralKernel_posSemidef_iff.{u}) where
  actual := actualSquare
  bridge := Iff.rfl
  variation := ⟨@pentagonDihedralKernel_posSemidef_iff, (constantSquare 2), @blocksRejected.{u}⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨(constantSquare 2), fun j hj => (hj (Subsingleton.elim j i)).elim,
        rfl, @blocksRejected.{u}⟩
    · intro e
      exact nomatch e
  dependence := square_dependence

def pentagonDihedralKernel_posSemidef_iffRegistration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.pentagonDihedralKernel_posSemidef_iff.{u})
      (Realization squareSignature.{u}) (Type (u + 1)) Unit where
  unitName := `D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.pentagonDihedralKernel_posSemidef_iff.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.pentagonDihedralKernel_posSemidef_iffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨blocksArena.{u}⟩
  objectArena := .source ⟨blocksArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source blocksArena.{u} ⟨pentagonDihedralKernel_posSemidef_iffFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature.{u} (fun _ p x => letI := p.2; x ^ (2 : ℕ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def pentagonDihedralKernel_plateauFamily.{u} :
    Registration witnessArena.{u} (type_of% @_root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.pentagonDihedralKernel_plateau.{u}) where
  actual := actualSquare
  bridge := Iff.rfl
  variation := ⟨@pentagonDihedralKernel_plateau, (constantSquare 0), @witnessRejected.{u}⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨(constantSquare 0), fun j hj => (hj (Subsingleton.elim j i)).elim,
        rfl, @witnessRejected.{u}⟩
    · intro e
      exact nomatch e
  dependence := square_dependence

def pentagonDihedralKernel_plateauRegistration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.pentagonDihedralKernel_plateau.{u})
      (Realization squareSignature.{u}) (Type (u + 1)) Unit where
  unitName := `D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.pentagonDihedralKernel_plateau.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.pentagonDihedralKernel_plateauFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena.{u}⟩
  objectArena := .source ⟨witnessArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena.{u} ⟨pentagonDihedralKernel_plateauFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature.{u} (fun _ p x => letI := p.2; x ^ (2 : ℕ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def exists_dihedralGroupKernel_plateau_iffFamily :
    Registration fixedArena (type_of% @_root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.exists_dihedralGroupKernel_plateau_iff) where
  actual := actualThreshold
  bridge := Iff.rfl
  variation := ⟨exists_dihedralGroupKernel_plateau_iff, rejectedThreshold, fixedRejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejectedThreshold, fun j hj => (hj (Subsingleton.elim j i)).elim,
        rfl, fixedRejected⟩
    · intro e
      exact nomatch e
  dependence := thresholdDependence

def exists_dihedralGroupKernel_plateau_iffRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.exists_dihedralGroupKernel_plateau_iff)
      (Realization thresholdSignature) (Type 0) Unit where
  unitName := `D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.exists_dihedralGroupKernel_plateau_iff.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.exists_dihedralGroupKernel_plateau_iffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fixedArena⟩
  objectArena := .source ⟨fixedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedArena ⟨exists_dihedralGroupKernel_plateau_iffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ x => -x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def exists_groupKernel_plateau_iffFamily :
    Registration generalArena (type_of% @_root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.exists_groupKernel_plateau_iff) where
  actual := actualThreshold
  bridge := Iff.rfl
  variation := ⟨exists_groupKernel_plateau_iff, rejectedThreshold, generalRejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejectedThreshold, fun j hj => (hj (Subsingleton.elim j i)).elim,
        rfl, generalRejected⟩
    · intro e
      exact nomatch e
  dependence := thresholdDependence

def exists_groupKernel_plateau_iffRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.exists_groupKernel_plateau_iff)
      (Realization thresholdSignature) (Type 0) Unit where
  unitName := `D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.exists_groupKernel_plateau_iff.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau.exists_groupKernel_plateau_iffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨generalArena⟩
  objectArena := .source ⟨generalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source generalArena ⟨exists_groupKernel_plateau_iffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ x => -x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau
