import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples

/-! Source-bound comparison observation for the full normed-space noise theorem. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples
open LeanInformationAudit

noncomputable section
universe u
namespace Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

/-- The complete source telescope remains unchanged; only its final real comparison
is observed, including arbitrary normed targets and the per-node certificate. -/
def arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : ℝ) (hq : 0 < q) (J e : ℕ) [NeZero J]
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (V V' : SampleIndex J → E) (η : ℝ)
    (hη : ∀ p, ‖V p - V' p‖ ≤ η),
    R.readout () ()
      ‖sampleReadout q J e s t V - sampleReadout q J e s t V'‖
      (η * q ^ (-((8 + e : ℕ) : ℤ)) / (s * t))

private theorem actual_law : arena.{u}.Law actual := @sample_readout_noise.{u}

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  exact @h PUnit.{u+1} inferInstance inferInstance 1 (by norm_num) 1 0
    inferInstance 1 1 (by norm_num) (by norm_num) (fun _ => 0) (fun _ => 0)
    0 (by simp)

def family : Registration arena.{u} (type_of% (@sample_readout_noise.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_law, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j hji
      exact (hji (show j = i from @Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
    intro he
    have hb : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
    norm_num at hb

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sample_readout_noise.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples.noiseUnit
  realizationName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit
end Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples
