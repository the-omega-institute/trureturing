import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.NearSquareLatticeRigidity
import Reg.Support.DependentFamily

/-! Exact determinant readout for the consumed two-generator index identity. -/

namespace Reg.D5.S3.FiniteGroups.NearSquareLatticeRigidity

open _root_.D5.S3.FiniteGroups.NearSquareLatticeRigidity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev determinantSignature : Signature where
  Params := Plane
  State _ := Plane
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def determinantActual : Realization determinantSignature := realize determinantSignature
  (fun _ v u => u 0 * v 1 - u 1 * v 0) (fun e => nomatch e)

def determinantRejected : Realization determinantSignature := realize determinantSignature
  (fun _ _ _ => 0) (fun e => nomatch e)

abbrev determinantArena : Arena where
  signature := determinantSignature
  Law R := ∀ (u v : Plane) (_ : u 0 * v 1 - u 1 * v 0 ≠ 0),
    (Submodule.span ℤ (Set.range ![u, v])).toAddSubgroup.index =
      (R.readout () v u).natAbs

private theorem determinantRejected_law : ¬ determinantArena.Law determinantRejected := by
  intro h
  have hh := h ![1,0] ![0,1] (by norm_num)
  rw [span_pair_index _ _ (by norm_num)] at hh
  norm_num [determinantRejected, realize] at hh

def determinantSource : Registration determinantArena (type_of% (@span_pair_index)) where
  actual := determinantActual
  bridge := Iff.rfl
  variation := ⟨span_pair_index, determinantRejected, determinantRejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨determinantRejected, ?_, rfl, determinantRejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨![0,1], ![1,0], ![2,0], ?_⟩
    norm_num [determinantActual, realize]

def determinantRegistration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@span_pair_index) (Realization determinantSignature) Unit Unit := {
  unitName := `D5.S3.FiniteGroups.NearSquareLatticeRigidity.span_pair_index.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.NearSquareLatticeRigidity.determinantSource
  realizationSource := none
  generated := false
  arena := .source ⟨determinantArena⟩
  objectArena := .source ⟨determinantArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source determinantArena ⟨determinantSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize determinantSignature
    (fun _ v u => u 0 * v 1 - u 1 * v 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.NearSquareLatticeRigidity
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

abbrev coveringSignature : Signature where
  Params := ℤ × ℤ
  State _ := Submodule ℤ Plane
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def coveringActual : Realization coveringSignature := realize coveringSignature
  (fun _ p L => RectangleCovers L p.1 p.1) (fun e => nomatch e)

def coveringRejected : Realization coveringSignature := realize coveringSignature
  (fun _ _ _ => True) (fun e => nomatch e)

abbrev coveringArena : Arena where
  signature := coveringSignature
  Law R := ∀ (L : Submodule ℤ Plane) {n δ : ℤ}
    (_ : 2 ≤ n) (_ : 0 ≤ δ) (_ : δ < n)
    (_ : (L.toAddSubgroup.index : ℤ) = n ^ 2 - δ)
    (_ : R.readout () (n,δ) L),
    ∃ a b ε : ℤ, 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n ∧
      (ε = 1 ∨ ε = -1) ∧ a * b = δ ∧
      L = Submodule.span ℤ (Set.range ![![n, -ε*b], ![-a, ε*n]])

private def badLattice : Submodule ℤ Plane :=
  Submodule.span ℤ (Set.range ![![(3 : ℤ),0], ![(0 : ℤ),1]])

private def tripleX : Submodule ℤ Plane where
  carrier := {z | 3 ∣ z 0}
  zero_mem' := dvd_zero _
  add_mem' hx hy := dvd_add hx hy
  smul_mem' c _ hz := dvd_mul_of_dvd_right hz c

private theorem badLattice_le : badLattice ≤ tripleX := by
  apply Submodule.span_le.mpr
  rintro z ⟨i, rfl⟩
  fin_cases i
  · change (3 : ℤ) ∣ 3
    norm_num
  · change (3 : ℤ) ∣ 0
    norm_num

private theorem coveringRejected_law : ¬ coveringArena.Law coveringRejected := by
  intro h
  have hi : (badLattice.toAddSubgroup.index : ℤ) = 2^2 - 1 := by
    rw [badLattice, span_pair_index _ _ (by norm_num)]
    norm_num
  obtain ⟨a,b,ε,_,_,_,_,_,_,he⟩ := h badLattice (n := 2) (δ := 1)
    (by norm_num) (by norm_num) (by norm_num) hi trivial
  have hm : ![2, -ε*b] ∈ badLattice := by
    rw [he]
    exact Submodule.subset_span ⟨0,rfl⟩
  have hh : (3 : ℤ) ∣ 2 := badLattice_le hm
  norm_num at hh

private theorem badLattice_not_cover : ¬ RectangleCovers badLattice 2 2 := by
  intro h
  obtain ⟨x,y,hx,hx2,_,_,hm⟩ := h ![2,0]
  have hh := badLattice_le hm
  change 3 ∣ 2-x at hh
  omega

def coveringSource : Registration coveringArena (type_of% (@near_square_rigidity)) where
  actual := coveringActual
  bridge := Iff.rfl
  variation := ⟨near_square_rigidity, coveringRejected, coveringRejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨coveringRejected, ?_, rfl, coveringRejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(2,1), ⊤, badLattice, ?_⟩
    intro he
    have hgood : RectangleCovers (⊤ : Submodule ℤ Plane) 2 2 := by
      intro z
      exact ⟨0,0,by norm_num,by norm_num,by norm_num,by norm_num,Submodule.mem_top⟩
    exact badLattice_not_cover (Eq.mp he hgood)

def coveringRegistration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@near_square_rigidity) (Realization coveringSignature) Unit Unit := {
  unitName := `D5.S3.FiniteGroups.NearSquareLatticeRigidity.near_square_rigidity.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.NearSquareLatticeRigidity.coveringSource
  realizationSource := none
  generated := false
  arena := .source ⟨coveringArena⟩
  objectArena := .source ⟨coveringArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coveringArena ⟨coveringSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coveringSignature
    (fun _ p L => RectangleCovers L p.1 p.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.NearSquareLatticeRigidity
    definition := none
    coordinates := #[1,2]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.FiniteGroups.NearSquareLatticeRigidity
