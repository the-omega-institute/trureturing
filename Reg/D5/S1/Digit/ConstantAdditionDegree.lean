import D5.S1.Digit.ConstantAdditionDegree
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S1.Digit.ConstantAdditionDegree

open _root_.D5.S1.Digit.ConstantAdditionDegree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

/-- The word length `n` in the exponent `2 ^ (n - 1 - d)` of part (a). -/
private abbrev degreeArena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (c : BitVec n),
    (∀ d, 1 ≤ d →
      ((∀ us : List (BitVec n), us.length = d + 1 → ∀ x, xorDiff (fun y => y + c) us x = 0) ↔
        2 ^ (R.readout () () n - 1 - d) ∣ c.toNat)) ∧
    (∀ i < n, ∀ k,
      ((∀ us : List (BitVec n), us.length = k + 1 → ∀ x,
          bitXorDiff (fun y => (y + c).getLsbD i) us x = false) ↔
        1 ≤ k ∧ 2 ^ (i - k) ∣ c.toNat))

/-- With the exponent read from the constant `1`, the word `x ↦ x + 1` on three bits would be
affine; by part (a) it is not, since `2 ∤ 1`. -/
private theorem degree_rejected : ¬ degreeArena.Law one := by
  intro h
  have hone : (2 ^ (1 - 1 - 1) ∣ (1#3).toNat) := by decide
  have hlhs := ((h 3 1#3).1 1 le_rfl).2 hone
  have hbad := ((add_const_xorDiff_iff 3 1#3).1 1 le_rfl).1 hlhs
  revert hbad
  decide

def degreeFamily : Registration degreeArena (type_of% @add_const_xorDiff_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@add_const_xorDiff_iff,one,degree_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ degree_rejected
  dependence := depends

def degreeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@add_const_xorDiff_iff) (Realization signature) Unit Unit where
  unitName := `D5.S1.Digit.ConstantAdditionDegree.add_const_xorDiff_iff.__information_unit
  realizationName := `Reg.D5.S1.Digit.ConstantAdditionDegree.degreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨degreeArena⟩
  objectArena := .source ⟨degreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source degreeArena ⟨degreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.ConstantAdditionDegree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "arg", "fn", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The bit index `i` of the sum bit whose top cube is taken. -/
private abbrev cubeArena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (c : BitVec n) (v : ℕ), 2 ^ v ∣ c.toNat → ¬ 2 ^ (v + 1) ∣ c.toNat →
    ∀ {i : ℕ}, v < i → i < n →
    (∀ J : List ℕ, J.Perm (List.range' v (i - v)) → ∀ x,
      bitXorDiff (fun y => (y + c).getLsbD (R.readout () () i)) (J.map (BitVec.twoPow n)) x =
        true) ∧
    (v + 2 ≤ i → ∀ J : List ℕ, J.length = i - v → ¬ J.Perm (List.range' v (i - v)) → ∀ x,
        bitXorDiff (fun y => (y + c).getLsbD i) (J.map (BitVec.twoPow n)) x = false)

/-- With the bit read from the constant `1`, the second difference of bit `1` of `x + 1` on three
bits along `e₀, e₁` would be `1`; by part (b) every second difference of that bit vanishes. -/
private theorem cube_rejected : ¬ cubeArena.Law one := by
  intro h
  have htrue := (h 3 1#3 0 (by decide) (by decide) (i := 2) (by decide) (by decide)).1
    [0, 1] (List.Perm.refl _) 0#3
  have hvan := ((add_const_xorDiff_iff 3 1#3).2 1 (by decide) 1).2 ⟨le_rfl, by decide⟩
  have hfalse := hvan ([0, 1].map (BitVec.twoPow 3)) rfl 0#3
  have : bitXorDiff (fun y => (y + 1#3).getLsbD 1) ([0, 1].map (BitVec.twoPow 3)) 0#3 = true :=
    htrue
  rw [hfalse] at this
  exact Bool.noConfusion this

def cubeFamily : Registration cubeArena (type_of% @add_const_top_cube) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@add_const_top_cube,one,cube_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ cube_rejected
  dependence := depends

def cubeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@add_const_top_cube) (Realization signature) Unit Unit where
  unitName := `D5.S1.Digit.ConstantAdditionDegree.add_const_top_cube.__information_unit
  realizationName := `Reg.D5.S1.Digit.ConstantAdditionDegree.cubeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨cubeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.ConstantAdditionDegree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "fn", "arg", "fn", "fn", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Digit.ConstantAdditionDegree
