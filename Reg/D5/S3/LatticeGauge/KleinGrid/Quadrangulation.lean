import D5.S3.LatticeGauge.KleinGrid.Quadrangulation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the number of black vertices of a quadrangulation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.Quadrangulation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.Quadrangulation
open BipartiteQuadrangulation

/-- One square whose sides are glued in pairs that share their white corner. -/
private def foldBlack : BipartiteQuadrangulation Unit where
  glue s := (s.1, !s.2.1, s.2.2)
  glue_glue s := by simp
  glue_ne s h := by simpa using congrArg (fun p => p.2.1) h

/-- One square whose sides are glued in pairs that share their black corner. -/
private def foldWhite : BipartiteQuadrangulation Unit where
  glue s := (s.1, s.2.1, !s.2.2)
  glue_glue s := by simp
  glue_ne s h := by simpa using congrArg (fun p => p.2.2) h

namespace ExistsQuadrangulation

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type) (fun F => BipartiteQuadrangulation F) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ Q => Nat.card Q.BlackVertex) (fun e => nomatch e)

/-- The number of black vertices is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : ℤ),
    (∀ g : ℕ, ∃ (F : Type) (_ : Finite F) (Q : BipartiteQuadrangulation F),
        Q.Connected ∧ Q.Orientable ∧
      Q.eulerChar = 2 - 2 * g ∧ ((R.readout () F Q : ℕ) : ℤ) - Nat.card Q.WhiteVertex = d) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (F : Type) (_ : Finite F) (Q : BipartiteQuadrangulation F), Q.Connected ∧
      ¬ Q.Orientable ∧ Q.eulerChar = 2 - k ∧
      ((Nat.card Q.BlackVertex : ℕ) : ℤ) - Nat.card Q.WhiteVertex = d

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨F, _, Q, -, -, -, h⟩ := (law 1).1 0
  simp only [rejected, realize] at h
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨Unit, foldBlack, foldWhite, ?_⟩
  change Nat.card foldBlack.BlackVertex ≠ Nat.card foldWhite.BlackVertex
  have h1 : Subsingleton foldBlack.BlackVertex := by
    refine ⟨fun p q => ?_⟩
    induction p using Quot.inductionOn with | _ p => ?_
    induction q using Quot.inductionOn with | _ q => ?_
    obtain ⟨⟨⟩, x⟩ := p
    obtain ⟨⟨⟩, y⟩ := q
    by_cases h : x = y
    · rw [h]
    · exact Quot.sound ⟨((), x, true), rfl, by
        simp only [black, foldBlack]
        rw [Bool.eq_not.mpr h, Bool.not_not]⟩
  let f : foldWhite.BlackVertex → Bool := Quot.lift (fun p => p.2) (by
    rintro _ _ ⟨s, rfl, rfl⟩
    rfl)
  have : Finite foldWhite.BlackVertex :=
    Finite.of_surjective (fun p : Unit × Bool => Quot.mk _ p) Quot.mk_surjective
  have h2 : 1 < Nat.card foldWhite.BlackVertex := by
    rw [Finite.one_lt_card_iff_nontrivial]
    exact ⟨⟨Quot.mk _ ((), true), Quot.mk _ ((), false), fun h => by
      simpa [f] using congrArg f h⟩⟩
  have h3 := Finite.card_le_one_iff_subsingleton.mpr h1
  omega

noncomputable def source : Registration arena (type_of% @exists_quadrangulation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_quadrangulation, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_quadrangulation)
    (Realization signature) Unit Unit where
  unitName := .str ``exists_quadrangulation "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ Q => Nat.card Q.BlackVertex) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.Quadrangulation
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsQuadrangulation

end Reg.D5.S3.LatticeGauge.KleinGrid.Quadrangulation
