import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence
import Reg.Support.DependentFamily
import Mathlib.MeasureTheory.Measure.Dirac.Basic

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology ENNReal
open D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence

open LeanInformationAudit

universe u
private abbrev Torus := UnitAddTorus (Fin 2)
private abbrev Law := ProbabilityMeasure Torus

private def observe (b c : Fin 8) (v : Law) : ℝ≥0∞ :=
  (v : Measure Torus) (pairedArc b c)

private abbrev signature : Signature where
  Params := Type u × Fin 8 × Fin 8
  State p := p.1 → Law
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → ℝ≥0∞
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p v j => observe p.2.1 p.2.2 (v j)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u}
  Law r := ∀ {ι : Type u} {l : Filter ι} {μ : ι → Law},
    Tendsto μ l (𝓝 (uniformTorus (Fin 2))) → ∀ b c : Fin 8,
      Tendsto (r.readout () (ι,b,c) μ) l (𝓝 (1/64))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let μ : ULift.{u} ℕ → Law := fun _ => uniformTorus (Fin 2)
  have hμ : Tendsto μ (pure ⟨0⟩) (𝓝 (uniformTorus (Fin 2))) := tendsto_const_nhds
  have hbad := h hμ 0 0
  have hbad' : Tendsto (fun _ : ULift.{u} ℕ => (0 : ℝ≥0∞)) (pure ⟨0⟩) (𝓝 (1/64)) := hbad
  have hs : (0 : ℝ≥0∞) = 1/64 := tendsto_nhds_unique tendsto_const_nhds hbad'
  exact (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by simp⟩) hs.symm

private def pointLaw : Law := ⟨Measure.dirac 0, inferInstance⟩

private theorem observe_pointLaw : observe 1 1 pointLaw = 0 := by
  have hn : (0 : Torus) ∉ pairedArc 1 1 := by
    intro h
    have hz : ((0 : ℝ) : UnitAddCircle) ∈ eighthArc 1 := by
      exact h.1
    have hfloor := (eighthArc_iff_floor (x := 0) (b := 1)).mp hz
    norm_num at hfloor
  change Measure.dirac (0 : Torus) (pairedArc 1 1) = 0
  rw [Measure.dirac_apply,Set.indicator_of_notMem hn]

def family : Registration arena.{u} (type_of% @tendsto_pairedArc.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tendsto_pairedArc.{u},rejected,rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected,?_,rfl,rejected_law⟩
      intro j h
      change Unit at i j
      exact False.elim (h (Subsingleton.elim j i))
    · intro i; exact nomatch i
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Unit,1,1⟩, (fun _ => pointLaw), (fun _ => uniformTorus (Fin 2)), ?_⟩
    intro he
    have h := congrFun he ⟨()⟩
    change observe 1 1 pointLaw = observe 1 1 (uniformTorus (Fin 2)) at h
    rw [observe_pointLaw,show observe 1 1 (uniformTorus (Fin 2)) = 1/64 from uniformTorus_pairedArc 1 1] at h
    exact (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by simp⟩) h.symm

/-- Registration of the actual paired-arc evaluation operator. -/
def pairedArcAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@tendsto_pairedArc.{u}) (type_of% actual.{u}) Unit Unit where
  unitName := `D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence.tendsto_pairedArc.audit
  realizationName := `Reg.D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p v j => observe p.2.1 p.2.2 (v j)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence
    definition := none
    coordinates := #[0,4,5]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence
