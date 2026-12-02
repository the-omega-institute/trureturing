import LeanInformationAuditInterface.Contract.Registration
import D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction
import Reg.Support.DependentFamily

/-! Observe the entire selected-face function of a variable analytic family. -/

namespace Reg.D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction

open _root_.D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

abbrev signature : Signature where
  Params := Σ V : Type u, SimpleGraph V
  State p := Family p.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Height p.2 → Height p.2 → Height p.2 → Height p.2 → ℂ → ℂ → ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ P => entry P) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law O := ∀ {V : Type u} {G : SimpleGraph V} [Finite V] (L M : Height G) (x : V),
    L.val ∪ M.val = Set.univ → x ∈ L.val →
    ∀ (Ω : Set ℂ), IsOpen Ω → IsConnected Ω →
    ∀ (P Q R : Family G),
    (∀ p ∈ Ω, ∀ q ∈ Ω, ColumnSupported (P p q)) →
    (∀ p ∈ Ω, ∀ q ∈ Ω, ColumnSupported (Q p q)) →
    SeparatelyHolomorphic P Ω → SeparatelyHolomorphic Q Ω → SeparatelyHolomorphic R Ω →
    (∀ p ∈ Ω, ∀ q ∈ Ω, ∀ r ∈ Ω,
      ∃ ρ : ℂˣ, ∀ a b c d e f : Height G, EqAt (P p q) (Q p r) (R q r) ρ a b c d e f) →
    VanishesOn Ω (O.readout () ⟨V, G⟩ P L (empty G) (empty G) M) ∨
      VanishesOn Ω (entry Q (empty G) L L (empty G)) ∨
      VanishesOn Ω (entry R L (singleton G x) (empty G) M)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let V := ULift.{u} Unit
  let G : SimpleGraph V := ⊥
  let x : V := ULift.up ()
  let L := singleton G x
  let M := empty G
  let P : Family G := fun _ _ _ _ _ _ => 0
  let Q : Family G := fun _ _ a b c d =>
    if Disjoint a.val c.val ∧ Disjoint b.val d.val then 1 else 0
  let R : Family G := fun _ _ _ _ _ _ => 1
  have hcover : L.val ∪ M.val = Set.univ := by
    ext y
    have hy : y = x := Subsingleton.elim _ _
    simp [L, M, _root_.D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction.singleton, empty, hy]
  have hx : x ∈ L.val := by simp [L, _root_.D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction.singleton]
  have hP : ∀ p ∈ (Set.univ : Set ℂ), ∀ q ∈ (Set.univ : Set ℂ),
      ColumnSupported (P p q) := by
    intro p hp q hq a b c d hbad
    rfl
  have hQ : ∀ p ∈ (Set.univ : Set ℂ), ∀ q ∈ (Set.univ : Set ℂ),
      ColumnSupported (Q p q) := by
    intro p hp q hq a b c d hbad
    simp [Q, hbad]
  have hPa : SeparatelyHolomorphic P Set.univ := by
    constructor <;> intro z hz a b c d <;> exact differentiableOn_const _
  have hQa : SeparatelyHolomorphic Q Set.univ := by
    constructor <;> intro z hz a b c d <;> exact differentiableOn_const _
  have hRa : SeparatelyHolomorphic R Set.univ := by
    constructor <;> intro z hz a b c d <;> exact differentiableOn_const _
  have heq : ∀ p ∈ (Set.univ : Set ℂ), ∀ q ∈ (Set.univ : Set ℂ), ∀ r ∈ (Set.univ : Set ℂ),
      ∃ ρ : ℂˣ, ∀ a b c d e f : Height G, EqAt (P p q) (Q p r) (R q r) ρ a b c d e f := by
    intro p hp q hq r hr
    refine ⟨1, fun a b c d e f => ?_⟩
    simp [EqAt, P]
  rcases h L M x hcover hx Set.univ isOpen_univ isConnected_univ
      P Q R hP hQ hPa hQa hRa heq with hzero | hzero | hzero
  · have hbad := hzero 0 (Set.mem_univ _) 0 (Set.mem_univ _)
    change (1 : ℂ) = 0 at hbad
    exact one_ne_zero hbad
  · have hbad := hzero 0 (Set.mem_univ _) 0 (Set.mem_univ _)
    have hdis : Disjoint (empty G).val L.val ∧ Disjoint L.val (empty G).val := by
      simp [empty]
    simp [entry, Q, hdis] at hbad
  · have hbad := hzero 0 (Set.mem_univ _) 0 (Set.mem_univ _)
    change (1 : ℂ) = 0 at hbad
    exact one_ne_zero hbad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let V := ULift.{u} Unit
  let G : SimpleGraph V := ⊥
  refine ⟨⟨V, G⟩, (fun _ _ _ _ _ _ => 0), (fun _ _ _ _ _ _ => 1), ?_⟩
  intro he
  have hf := congrFun (congrFun (congrFun (congrFun he (empty G)) (empty G))
    (empty G)) (empty G)
  have hbad := congrFun (congrFun hf (0 : ℂ)) (0 : ℂ)
  change (0 : ℂ) = 1 at hbad
  exact zero_ne_one hbad

def family : Registration arena.{u} (type_of% @result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction.auditUnit
  realizationName := `Reg.D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ P => entry P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "fn", "fn", "fn"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end
end Reg.D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction
