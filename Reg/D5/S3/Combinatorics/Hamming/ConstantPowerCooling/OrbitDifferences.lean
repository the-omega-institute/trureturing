import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitDifferences
import Reg.Support.DependentFamily

/-! Observe the incidence relation in the offset set. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.FixedTraces

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitDifferences

noncomputable section

abbrev signature : Signature where
  Params := Σ _ : Type, Type
  State p := p.1 → p.2 → Prop
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → p.2 → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => fun _ _ => False) (fun e => nomatch e)

open Classical in
def arena : Arena where
  signature := signature
  Law O := ∀ {G P B : Type} [Group G] [Fintype G] [Fintype P] [Fintype B]
    [MulAction G P] [MulAction G B] (φ : Fin 7 ≃ G)
    (_add : ∀ i j, φ (i + j) = φ i * φ j) (R : P → B → Prop)
    (_act : ∀ (g : G) x b, R x b → R (g • x) (g • b)),
    (∀ y c t i, i - t ∈ shifts φ (O.readout () ⟨P,B⟩ R) y c ↔ R (φ i • y) (φ t • c)) ∧
    (regular (flip R) → partitioned G R → partitioned G (flip R) →
      ∀ y : B → P, (∀ f ∈ fixed G B, y f ∈ moving G (flip R) f) → counts φ R y)

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro law
  let φ := Multiplicative.ofAdd (α := Fin 7)
  have h := (law (G := Multiplicative (Fin 7)) (P := Multiplicative (Fin 7))
    (B := Multiplicative (Fin 7)) φ (by intros; rfl) (fun _ _ => True)
    (by intros; trivial)).1 1 1 0 0
  have bad := h.mpr trivial
  exact (Finset.mem_filter.mp bad).2

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨Unit,Unit⟩, (fun _ _ => False), (fun _ _ => True), ?_⟩
  intro h
  exact False.elim ((congrFun (congrFun h ()) ()).mpr trivial)

def source_registration : Registration arena (type_of% (@orbit_differences)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orbit_differences, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orbit_differences) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitDifferences.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitDifferences.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitDifferences
    definition := none
    coordinates := #[1,2]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "body","body","body","fn","arg","body","body","body","body","fn","arg",
        "fn","arg","fn","fn","arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitDifferences
