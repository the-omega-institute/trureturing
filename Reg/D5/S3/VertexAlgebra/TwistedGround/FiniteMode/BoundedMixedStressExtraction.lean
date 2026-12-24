import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction

/-! Full-source dependent comparison observation for the composed shared-table
certificate. The sample cardinality conjunct and all three modes are retained. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters
open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples
open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction
open LeanInformationAudit

noncomputable section
universe u v w
namespace Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction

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

/-- No Hilbert, grading, bounded-column, shared-measurement or noise premise is
removed. The three universes are independent, and the sample count is unchanged. -/
def arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} {D : Type v} {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    (b : HilbertBasis ι ℂ H) (energy : ι → ℕ)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (J : ℕ) [NeZero J] (hJ : 16 < J)
    (Z BY : D →L[ℂ] H) (LY : Fin 3 → D →L[ℂ] H)
    (W U : Bool → H →L[ℂ] H) (s t C C0 kA kB bB : ℝ) (l : Fin 3 → ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (hEsSA : IsSelfAdjoint (centered s W))
    (hZ : ‖Z‖ ≤ C)
    (hEs : ‖centered s W‖ ≤ 1 / s) (hDt : ‖centered t U‖ ≤ 1 / t)
    (hB : ‖(centered s W).comp ((shell b energy 4).comp Z) - BY‖ ≤ kB * s ^ 2)
    (hBY : ‖BY‖ ≤ bB)
    (hA : ∀ n : Fin 3,
      ‖(shell b energy (4 + 3 * (n.val + 2))).comp
        ((centered t U).comp ((shell b energy 4).comp Z)) - LY n‖ ≤ kA * t ^ 2 * C0)
    (hLY : ∀ n : Fin 3, ‖LY n‖ ≤ l n * C0)
    (V : SampleIndex J → D →L[ℂ] D) (η : ℝ)
    (hnoise : ∀ p, ‖V p - measurements Z J (collar b energy q hq.le hq1.le) W U p‖ ≤ η),
    Fintype.card (SampleIndex J) = 4 * J ^ 3 ∧
    ∀ n : Fin 3,
      R.readout () () ‖threeReadouts q J s t V n - BY.adjoint.comp (LY n)‖
        (3 * C ^ 2 * q ^ J / (s * t) +
        kB * s ^ 2 * (l n + kA * t ^ 2) * C0 + bB * kA * t ^ 2 * C0 +
        η * q ^ (-((12 + 3 * (n.val + 2) : ℕ) : ℤ)) / (s * t))

private theorem actual_law : arena.{u,v,w}.Law actual :=
  @three_native_amplitudes_certificate

private def emptyBasis : HilbertBasis PEmpty.{u+1} ℂ PUnit.{w+1} where
  repr := {
    toFun := fun _ => 0
    invFun := fun _ => 0
    map_add' := by intros; simp
    map_smul' := by intros; simp
    left_inv := fun x => Subsingleton.elim _ _
    right_inv := by intro x; ext i; exact isEmptyElim i
    norm_map' := by
      intro x
      have hx : x = 0 := Subsingleton.elim _ _
      simp [hx] }

private theorem rejected_fails : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  have hb := @h PEmpty.{u+1} PUnit.{v+1} PUnit.{w+1}
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    emptyBasis (fun _ => 0) (1 / 2) (by norm_num) (by norm_num) 17 inferInstance
    (by norm_num) 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
    1 1 0 0 0 0 0 (fun _ => 0) (by norm_num) (by norm_num)
    (by simp [centered]) (by simp) (by simp [centered]) (by simp [centered])
    (by simp [centered]) (by simp) (by intro n; simp [centered])
    (by intro n; simp) (fun _ => 0) 0
    (by intro p; simp [measurements, orderedTable])
  exact hb.2 ⟨0, by decide⟩

def family : Registration arena.{u,v,w}
    (type_of% (@three_native_amplitudes_certificate)) where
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
    (@three_native_amplitudes_certificate) (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit
end Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction
