import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.LadderCut.InteriorSupport
import Reg.Support.UniverseSingleReadout

/-! The support equivalence depends on the incoming-loss indicator, observed at a
fixed deletion set and distinguished vertex as the seam-specific function varies. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.InteriorSupport

open LeanInformationAudit
open _root_.BipartiteLadder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private abbrev Parameters := Σ n : ℕ, Σ _ : Finset (Vertex n), Vertex n

private abbrev IncomingSignature :=
  signature Parameters (fun p => Finset (Vertex p.1) → Vertex p.1 → ℕ) (fun _ => ℕ)

private def incoming : Realization IncomingSignature :=
  realize IncomingSignature (fun _ p loss => loss p.2.1 p.2.2) (fun e => nomatch e)

private def zeroIncoming : Realization IncomingSignature :=
  realize IncomingSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev incomingArena : Arena where
  signature := IncomingSignature
  Law R := ∀ {n : ℕ} [NeZero n] (twisted : Bool) (hn : 2 ≤ n)
    (d : Finset (Vertex n)) (v : Vertex n) (P : Finset (Vertex n)),
    v ∉ d → (∀ r : Bool, (next v.1, r) ∉ d) →
    2 ≤ P.card → v ∉ P → (∀ w ∈ P, w ∉ d) →
    ((∃ w ∈ P, ¬ (rowSurvivorGraph twisted hn (insert v d)).Connected ∧
      ¬ (rowSurvivorGraph twisted hn (insert w d)).Connected) ↔
      2 ≤ startCount twisted hn d ∨
        (startCount twisted hn d = 1 ∧
          R.readout () ⟨n, d, v⟩ (incomingLoss twisted hn) = 1 ∧
          ∃ w ∈ P, occupancyLoss d w < (lostBoundaries twisted hn d w).card))

private theorem zeroIncoming_rejected : ¬ incomingArena.Law zeroIncoming := by
  intro h
  let hn : 2 ≤ (4 : ℕ) := by decide
  let d : Finset (Vertex 4) := {(1, false), (1, true), (2, true), (3, true)}
  let v : Vertex 4 := (3, false)
  let P : Finset (Vertex 4) := {(0, false), (0, true)}
  have hv : v ∉ d := by decide
  have hfull : ∀ r : Bool, (next v.1, r) ∉ d := by decide
  have hP : 2 ≤ P.card := by decide
  have hvP : v ∉ P := by decide
  have hsurvP : ∀ w ∈ P, w ∉ d := by
    intro w hw
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> decide
  have hs : startCount false hn d = 1 := by decide
  have hb : incomingLoss false hn d v = 1 := by decide
  have hit : ∃ w ∈ P, occupancyLoss d w < (lostBoundaries false hn d w).card :=
    ⟨(0, false), by decide, by decide⟩
  have support := (interior_support_iff false hn d v P hv hfull hP hvP hsurvP).mpr
    (Or.inr ⟨hs, hb, hit⟩)
  rcases (h false hn d v P hv hfull hP hvP hsurvP).mp support with htwo | ⟨_, hz, _⟩
  · omega
  · exact Nat.zero_ne_one hz

private theorem incoming_varies : ObservationalDependence IncomingSignature incoming := by
  rintro ⟨⟩
  let hn : 2 ≤ (3 : ℕ) := by decide
  refine ⟨⟨3, {(0, true), (2, true)}, (0, false)⟩, incomingLoss false hn, incomingLoss true hn, ?_⟩
  decide

def incomingEvidence : Registration incomingArena (type_of% @interior_support_iff) where
  actual := incoming
  bridge := Iff.rfl
  variation := ⟨@interior_support_iff, zeroIncoming, zeroIncoming_rejected⟩
  sensitivity := sensitivity incomingArena.Law incoming zeroIncoming zeroIncoming_rejected
  dependence := incoming_varies

def incomingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@interior_support_iff) (Realization IncomingSignature) Unit Unit where
  unitName := `BipartiteLadder.interior_support_iff.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.InteriorSupport.incomingEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨incomingArena⟩
  objectArena := .source ⟨incomingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source incomingArena ⟨incomingEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize IncomingSignature (fun _ p loss => loss p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.InteriorSupport
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.InteriorSupport
