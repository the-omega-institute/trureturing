import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source registration for the real-weighted Deng–Yu cube theorem. -/

open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic (deng_yu_cube)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic

noncomputable section

abbrev Vertex := Fin 3 → Bool
abbrev Weight := Vertex → ℝ
abbrev Labeling := (hypercube 3).edgeSet ≃ ↥(Set.Icc (1 : ℕ) 12)
abbrev Parameters := Σ _ : Weight, Σ _ : Labeling, Vertex

abbrev signature : Signature where
  Params := Parameters
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

open Classical in
def readScore (_ : Unit) (p : Parameters) (state : ℝ) : ℝ :=
  state + ((∑ e : (hypercube 3).edgeSet,
    if p.2.2 ∈ (e : Sym2 Vertex) then (p.2.1 e : ℕ) else 0 : ℕ) : ℝ)

def actual : Realization signature :=
  realize signature readScore (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ w : Weight, ∃ l : Labeling,
    Function.Injective (fun v => r.readout () ⟨w, ⟨l, v⟩⟩ (w v))

private theorem distinctVertices : (fun _ : Fin 3 => false) ≠ (fun _ => true) := by
  intro h
  have hf := congrFun h 0
  contradiction

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  obtain ⟨l, hinj⟩ := h (fun _ => 0)
  exact distinctVertices (hinj rfl)

def family : Registration arena (type_of% @deng_yu_cube) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨deng_yu_cube, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejectedLaw⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let w : Weight := fun _ => 0
    obtain ⟨l, _⟩ := deng_yu_cube w
    refine ⟨⟨w, ⟨l, fun _ => false⟩⟩, 0, 1, ?_⟩
    intro h
    have h' := add_right_cancel h
    exact zero_ne_one h'

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@deng_yu_cube) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readScore (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic
