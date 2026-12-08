import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Recovery.Repetition.OddRound

/-! Source-bound readouts for the odd repetition recovery round. -/

noncomputable section
open scoped Matrix BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery
open _root_.D5.S3.Quantum.Recovery.Repetition
open OddRound InverseCompatibility

namespace Reg.D5.S3.Quantum.Recovery.Repetition.OddRound

/-- One input-bearing role for a dependent family of observations. -/
abbrev readoutSignature (P : Type) (S : P → Type) (O : P → Type) : Signature where
  Params := P
  State := S
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := O
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Form the source realization and its one-role sensitivity from a complete law contrast. -/
def oneRoleSource {P : Type} {S O : P → Type}
    {law : Realization (readoutSignature P S O) → Prop} {statement : Prop}
    (actual rejected : Realization (readoutSignature P S O))
    (bridge : statement ↔ law actual) (good : law actual) (bad : ¬ law rejected)
    (dependence : ObservationalDependence (readoutSignature P S O) actual) :
    Registration ⟨readoutSignature P S O, law⟩ statement where
  actual := actual
  bridge := bridge
  variation := ⟨good, rejected, bad⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, bad⟩
      · intro j hj
        exact (hj (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

namespace Decoded

abbrev Logical := Matrix (Fin 2) (Fin 2) ℂ
abbrev signature := readoutSignature Unit (fun _ => Logical) (fun _ => Logical)

def actual : Realization signature :=
  realize signature (fun _ _ ρ => ρ) (fun e _ => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e _ => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (θ : Fin (2 * r + 1) → ℝ),
    (∀ E : Representative r, (branch θ E)ᴴ * branch θ E = (syndromeWeight θ E : ℂ) • 1) ∧
    ∀ ρ, decodedRound θ ρ = normalChannel (majority (fun j => Real.cos (θ j)))
      (-(tie r / 2) * ∏ j, Real.sin (θ j)) (R.readout () () ρ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let θ : Fin (2 * 0 + 1) → ℝ := fun _ => 0
  have h' := (h θ).2 (1 : Logical)
  rw [(decoded_round_normal θ).2] at h'
  have hk : -(tie 0 / 2) * ∏ j, Real.sin (θ j) = 0 := by simp [θ]
  rw [hk] at h'
  have ht : majority (fun j => Real.cos (θ j)) = 1 := by
    have onlyEmpty (E : Representative 0) : E.val = ∅ := by
      have h := E.property
      have hz : E.val.card = 0 := by omega
      exact Finset.card_eq_zero.mp hz
    have : Unique (Representative 0) :=
      { default := ⟨∅, by simp⟩, uniq := fun E => Subtype.ext (onlyEmpty E) }
    simp [majority, onlyEmpty, θ, weight]
  rw [ht] at h'
  have he := congrArg (fun M : Logical => M 0 0) h'
  norm_num [normalChannel, rejected, realize, Matrix.one_apply] at he

def source : Registration arena (type_of% (@decoded_round_normal)) :=
  oneRoleSource (law := arena.Law) actual rejected Iff.rfl (@decoded_round_normal) rejected_law
    (fun _ => ⟨(), 0, 1, by simp [actual, realize]⟩)

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddRound.decoded_round_normal)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Decoded.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Decoded.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end Decoded

namespace Branch

abbrev signature := readoutSignature ℕ Representative Representative

def actual : Realization signature :=
  realize signature (fun _ _ E => E) (fun e _ => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⟨∅, by simp⟩) (fun e _ => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r,
    (∀ E F : Word r, checks E = checks F ↔ F = E ∨ F = Eᶜ) ∧
    OrthogonalSyndromeDecoding.OrthogonalSyndromes (frame (r := r)) ∧
    ∀ (θ : Fin (2 * r + 1) → ℝ) (E : Representative r),
      branch θ (R.readout () r E) =
        amplitude θ E.val • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        amplitude θ E.valᶜ • (Matrix.of fun i j : Fin 2 => if i = j then (0 : ℂ) else 1)

private def emptyError : Representative 1 := ⟨∅, by simp⟩
private def oneError : Representative 1 := ⟨{0}, by simp⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let θ : Fin (2 * 1 + 1) → ℝ := fun _ => 0
  have h' := (h 1).2.2 θ oneError
  change branch θ emptyError = _ at h'
  rw [(complementary_syndrome_recovery 1).2.2 θ emptyError] at h'
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h'
  norm_num [amplitude, localEntry, θ, emptyError, oneError, Matrix.one_apply,
    Matrix.smul_apply, Matrix.add_apply, Fin.prod_univ_succ] at he

def source : Registration arena (type_of% complementary_syndrome_recovery) :=
  oneRoleSource (law := arena.Law) actual rejected Iff.rfl complementary_syndrome_recovery
    rejected_law (fun _ => ⟨1, emptyError, oneError, by
      intro h
      have he := congrArg Subtype.val h
      simp [actual, realize, emptyError, oneError] at he⟩)

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddRound.complementary_syndrome_recovery)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Branch.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Branch.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end Branch

end Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
