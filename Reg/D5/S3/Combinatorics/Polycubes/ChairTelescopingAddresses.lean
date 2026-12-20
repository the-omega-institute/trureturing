import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Polycubes.ChairTelescopingAddresses

/-! Information audit for fixed-header voxel decoding. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.ChairTelescopingAddresses

open _root_.ChairTelescopingAddresses
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => BitVec 64) (fun _ => Point)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (header : BitVec 4) (p : Point), inBox (2 ^ 20) p ↔
    ∃! word : BitVec 64,
      word.extractLsb' 60 4 = header ∧ R.readout () () word = p

def actual : Realization signature :=
  realize signature (fun _ _ word => decodeAddress word) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let p : Point := fun i => if i = 0 then 1 else 0
  have hp : inBox (2 ^ 20) p := by
    intro i
    by_cases hi : i = 0 <;> simp [p, hi]
  obtain ⟨word, ⟨_, hword⟩, _⟩ := (h 0 p).mp hp
  have hcoord := congrFun hword 0
  change (0 : ℤ) = p 0 at hcoord
  simp [p] at hcoord

def family : Registration arena (type_of% unique_address) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unique_address, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    let zero : Point := fun _ => 0
    let one : Point := fun i => if i = 0 then 1 else 0
    have hzero : inBox (2 ^ 20) zero := by
      intro i
      simp [zero]
    have hone : inBox (2 ^ 20) one := by
      intro i
      by_cases hi : i = 0 <;> simp [one, hi]
    obtain ⟨wzero, hzero_w, _⟩ := (unique_address 0 zero).mp hzero
    obtain ⟨wone, hone_w, _⟩ := (unique_address 0 one).mp hone
    refine ⟨(), wzero, wone, ?_⟩
    intro hread
    have hzero_read : decodeAddress wzero = zero := hzero_w.2
    have hone_read : decodeAddress wone = one := hone_w.2
    change decodeAddress wzero = decodeAddress wone at hread
    have hcoord := congrFun (hzero_read.symm.trans (hread.trans hone_read)) 0
    simp [zero, one] at hcoord

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      unique_address (Realization signature) Unit Unit where
  unitName := `ChairTelescopingAddresses.unique_address.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ChairTelescopingAddresses.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ word => decodeAddress word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ChairTelescopingAddresses
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg"],
      stateBinder := 2,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.ChairTelescopingAddresses
