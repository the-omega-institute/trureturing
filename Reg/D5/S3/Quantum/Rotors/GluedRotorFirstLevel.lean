import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Rotors.GluedRotorFirstLevel
import Reg.Support.SingleDependentReadout

/-! Replacing the tested value by a constant breaks the equivalence with the least candidate. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Rotors.GluedRotorFirstLevel
open LeanInformationAudit
namespace Reg.D5.S3.Quantum.Rotors.GluedRotorFirstLevel
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature := realize signature (fun _ _ x => x) (fun e => nomatch e)
def constant : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {N : ℕ} {a : Fin N → ℝ} [NeZero N] (_ha : ∀ i, 0 < a i)
    (D : Set (Fin N → ZMod 2)),
    (∀ k : Fin N → ℕ, 3 * weight a (parity k) ≤ energy a k ∧
      (energy a k = 3 * weight a (parity k) ↔ k = lift (parity k))) ∧
    (∀ k : Fin N → ℕ, k ≠ 0 → parity k = 0 →
      8 * minScale a ≤ energy a k ∧
      (energy a k = 8 * minScale a ↔ ∃ i, a i = minScale a ∧ k = Pi.single i 2)) ∧
    ((∃ e, IsLeast (positiveLevels a D) e) ↔ D.Nonempty) ∧
    ∀ e : ℝ, (IsLeast (positiveLevels a D) e ↔
        IsLeast (candidates a D) (R.readout () () e)) ∧
      (IsLeast (positiveLevels a D) e →
        (∀ k : Fin N → ℕ, (parity k ∈ D ∧ energy a k = e) ↔
          (0 ∈ D ∧ 8 * minScale a = e ∧ ∃ i, a i = minScale a ∧ k = Pi.single i 2) ∨
          ∃ v ∈ D, v ≠ 0 ∧ 3 * weight a v = e ∧ k = lift v) ∧
        (0 ∈ D → ∀ v ∈ D, 2 < (Finset.univ.filter fun i => v i = 1).card →
          e < 3 * weight a v))

private theorem constant_fails : ¬arena.Law constant := by
  intro law
  obtain ⟨-, -, hex, h⟩ := law (N := 1) (a := fun _ => 1) (fun _ => one_pos) {0}
  obtain ⟨e, he⟩ := hex.mpr (Set.singleton_nonempty 0)
  have hc : IsLeast (candidates (fun _ : Fin 1 => (1 : ℝ)) {0}) 0 := (h e).1.mp he
  have h1 : minScale (fun _ : Fin 1 => (1 : ℝ)) = 1 := Finset.inf'_const _ _
  rcases hc.1 with ⟨-, h0⟩ | ⟨v, hv, hv0, -⟩
  · rw [h1, mul_one] at h0
    exact OfNat.ofNat_ne_zero 8 h0
  · exact hv0 hv

def family : Registration arena (type_of% @glued_first_level) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@glued_first_level, constant, constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constant constant_fails
  dependence := by
    intro i
    exact ⟨(), (0 : ℝ), (1 : ℝ), (zero_ne_one : (0 : ℝ) ≠ 1)⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Quantum.Rotors.GluedRotorFirstLevel.glued_first_level)
    (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Rotors.GluedRotorFirstLevel.unit
  realizationName := `Reg.D5.S3.Quantum.Rotors.GluedRotorFirstLevel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Rotors.GluedRotorFirstLevel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg",
        "body", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Rotors.GluedRotorFirstLevel
