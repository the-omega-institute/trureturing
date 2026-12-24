import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories
import Reg.Support.SingleDependentReadout

/-! The registered observation is the cardinality of the integer finset witness. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories

open _root_.D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories
  (three_element_sumset_trajectories)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Pointwise

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset ℤ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ A => A.card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The law replaces the left operand of the three-element witness equality. -/
def arena : Arena where
  signature := signature
  Law family :=
    ∀ (ℓ : ℕ) (hℓ : 4 ≤ ℓ),
      let profile : ℕ → Fin ℓ → ℕ := fun b i =>
        (i.val + 1 + 2).choose 2 - (i.val + 1 + 2 - b).choose 2
      let trajectories := (Finset.Icc 2 (ℓ + 1)).image profile
      trajectories.card = ℓ ∧ ∀ t : Fin ℓ → ℕ,
        t ∈ trajectories ↔ ∃ A : Finset ℤ, family.readout () () A = 3 ∧
          ∀ i : Fin ℓ, t i = ((i.val + 1) • A).card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let profile : ℕ → Fin 4 → ℕ := fun b i =>
    (i.val + 1 + 2).choose 2 - (i.val + 1 + 2 - b).choose 2
  have hmem : profile 2 ∈ (Finset.Icc 2 (4 + 1)).image profile :=
    Finset.mem_image.mpr ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, rfl⟩
  obtain ⟨A, hcard, _⟩ := ((h 4 (by decide)).2 (profile 2)).mp hmem
  change (0 : ℕ) = 3 at hcard
  exact (by decide : (0 : ℕ) ≠ 3) hcard

def evidence : Registration arena (type_of% three_element_sumset_trajectories) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨three_element_sumset_trajectories, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), ({0} : Finset ℤ), (∅ : Finset ℤ), ?_⟩
    change ({0} : Finset ℤ).card ≠ (∅ : Finset ℤ).card
    simp

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_element_sumset_trajectories) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories.three_element_sumset_trajectories.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Candidate raw path. The observation and state type require no coordinates.
      -- Enter the two forall bodies and two let bodies, then the right conjunct,
      -- the t body, the right side of Iff and the existential witness body.
      -- Take the left conjunct and the left operand of Eq. Scope: ℓ, hℓ,
      -- profile, trajectories, t, A.
      path := #["body", "body", "body", "body", "arg", "body", "arg",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories
