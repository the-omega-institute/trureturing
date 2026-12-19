import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
import Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

/-! Source-bound audits of the connectivity bounds and sharpness in both degree families. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

noncomputable section

private abbrev WitnessVertex (d : ℕ) := (ULift.{u} (Fin 2) × Fin 3 × Fin (d / 2)) ⊕ (Fin 3 × Fin 2)

private abbrev boundSignature : Signature where
  Params := Σ V : Type u, Σ _ : Fintype V, DecidableEq V
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def boundActual : Realization boundSignature.{u} :=
  realize boundSignature (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G)
    (fun e => nomatch e)

private def boundErased : Realization boundSignature.{u} :=
  realize boundSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev boundArena : Arena where
  signature := boundSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] {d : ℕ}, 12 ≤ d →
    (d % 6 = 0 ∨ d % 6 = 2) → G.Connected → (∀ v, G.degree v = d) → ShapeL G U →
    6 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private theorem boundErasedFails : ¬ boundArena.{u}.Law boundErased := by
  intro h
  obtain ⟨G, U, adj, hL, hconn, hreg, _⟩ := exists_degree_twelve_shapeL.{u}
  letI := adj
  exact (by decide : ¬ (6 : ℕ) ≤ 0)
    (h (G := G) (U := U) (d := 12) (by decide) (Or.inl rfl) hconn hreg hL)

def boundFamily : Registration boundArena.{u}
    (type_of% @six_le_vertexConnectivity_of_even_degree.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation := ⟨@six_le_vertexConnectivity_of_even_degree.{u}, boundErased, boundErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ boundErasedFails
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_twelve_shapeL.{u}
    refine ⟨⟨WitnessVertex.{u} 12, inferInstance, inferInstance⟩, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph (WitnessVertex.{u} 12))
    rw [h, ShapeL.emptyGraphConnectivity]
    decide

def evenDegreeBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@six_le_vertexConnectivity_of_even_degree.{u}) (Realization boundSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.boundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena.{u}⟩
  objectArena := .source ⟨boundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena.{u} ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev witnessSignature : Signature where
  Params := ℕ
  State d := SimpleGraph (WitnessVertex.{u} d)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def witnessActual : Realization witnessSignature.{u} :=
  realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def witnessErased : Realization witnessSignature.{u} :=
  realize witnessSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev witnessArena : Arena where
  signature := witnessSignature.{u}
  Law R := ∀ {d : ℕ}, 12 ≤ d → (d % 6 = 0 ∨ d % 6 = 2) →
    ∃ (G : SimpleGraph (WitnessVertex.{u} d)) (U : Finset (WitnessVertex.{u} d))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = d) ∧ R.readout () d G = 6

private theorem witnessErasedFails : ¬ witnessArena.{u}.Law witnessErased := by
  intro h
  obtain ⟨_, _, _, _, _, _, h⟩ := h (d := 12) (by decide) (Or.inl rfl)
  exact (by decide : (0 : ℕ) ≠ 6) h

def witnessFamily : Registration witnessArena.{u}
    (type_of% @exists_even_degree_shapeL.{u}) where
  actual := witnessActual
  bridge := Iff.rfl
  variation := ⟨@exists_even_degree_shapeL.{u}, witnessErased, witnessErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ witnessErasedFails
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_twelve_shapeL.{u}
    refine ⟨12, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph (WitnessVertex.{u} 12))
    rw [h, ShapeL.emptyGraphConnectivity]
    decide

def evenDegreeWitnessAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_even_degree_shapeL.{u}) (Realization witnessSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.witnessUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena.{u}⟩
  objectArena := .source ⟨witnessArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena.{u} ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev primeBoundArena : Arena where
  signature := boundSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] {p : ℕ}, Nat.Prime p → 3 ≤ p →
    G.Connected → (∀ v, G.degree v = 3 * p + 1) → ShapeL G U →
    6 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private theorem primeBoundErasedFails : ¬ primeBoundArena.{u}.Law boundErased := by
  intro h
  obtain ⟨G, U, adj, hL, hconn, hreg, _⟩ :=
    exists_three_mul_prime_add_one_shapeL.{u} (p := 3) (by decide) le_rfl
  letI := adj
  exact (by decide : ¬ (6 : ℕ) ≤ 0)
    (h (G := G) (U := U) (p := 3) (by decide) le_rfl hconn hreg hL)

def primeBoundFamily : Registration primeBoundArena.{u}
    (type_of% @six_le_vertexConnectivity_of_three_mul_prime_add_one.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation :=
    ⟨@six_le_vertexConnectivity_of_three_mul_prime_add_one.{u}, boundErased, primeBoundErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ primeBoundErasedFails
  dependence := boundFamily.{u}.dependence

def primeDegreeBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@six_le_vertexConnectivity_of_three_mul_prime_add_one.{u}) (Realization boundSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.primeBoundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.primeBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨primeBoundArena.{u}⟩
  objectArena := .source ⟨primeBoundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source primeBoundArena.{u} ⟨primeBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev singleLabelBoundArena : Arena where
  signature := boundSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] {q : ℕ}, 5 ≤ q →
    G.Connected → (∀ v, G.degree v = 3 * q + 1) → ShapeL G U →
    (∀ (A : Finset V), IsAtom G A → A ⊆ U → (∀ z ∈ boundary G A, z ∉ U) →
      ∀ {t k : ℕ}, 2 ≤ k → 3 * q + 1 = k * t → (boundary G A).card ≤ 5 →
        (∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t) →
        (∀ x ∈ A, ((Finset.univ \ U).bipartiteAbove G.Adj x).card = 1) →
        (∀ x ∈ A, (A.bipartiteAbove G.Adj x).card = 3 * q) → False) →
    6 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private theorem singleLabelBoundErasedFails : ¬ singleLabelBoundArena.{u}.Law boundErased := by
  intro h
  obtain ⟨G, U, adj, hL, hconn, hreg, hκ⟩ :=
    exists_three_mul_prime_add_one_shapeL.{u} (p := 5) (by decide) (by decide)
  let _ := adj
  have hbad := h (G := G) (U := U) (q := 5) le_rfl hconn hreg hL (by
    intro A hA _ _ t k _ _ hsmall
    rw [hA.1.2.2, hκ] at hsmall
    omega)
  exact (by decide : ¬ (6 : ℕ) ≤ 0) hbad

def singleLabelBoundFamily : Registration singleLabelBoundArena.{u}
    (type_of% @six_le_vertexConnectivity_of_single_label_obstruction.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation := ⟨@six_le_vertexConnectivity_of_single_label_obstruction.{u},
    boundErased, singleLabelBoundErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ singleLabelBoundErasedFails
  dependence := boundFamily.{u}.dependence

def singleLabelBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@six_le_vertexConnectivity_of_single_label_obstruction.{u})
      (Realization boundSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.singleLabelBoundUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.singleLabelBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨singleLabelBoundArena.{u}⟩
  objectArena := .source ⟨singleLabelBoundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source singleLabelBoundArena.{u} ⟨singleLabelBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev PrimeWitnessVertex (p : ℕ) := WitnessVertex.{u} (3 * p + 1)

private abbrev primeWitnessSignature : Signature where
  Params := ℕ
  State p := SimpleGraph (PrimeWitnessVertex.{u} p)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def primeWitnessActual : Realization primeWitnessSignature.{u} :=
  realize primeWitnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def primeWitnessErased : Realization primeWitnessSignature.{u} :=
  realize primeWitnessSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev primeWitnessArena : Arena where
  signature := primeWitnessSignature.{u}
  Law R := ∀ {p : ℕ}, Nat.Prime p → 3 ≤ p →
    ∃ (G : SimpleGraph (PrimeWitnessVertex.{u} p)) (U : Finset (PrimeWitnessVertex.{u} p))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 3 * p + 1) ∧ R.readout () p G = 6

private theorem primeWitnessErasedFails : ¬ primeWitnessArena.{u}.Law primeWitnessErased := by
  intro h
  obtain ⟨_, _, _, _, _, _, h⟩ := h (p := 3) (by decide) le_rfl
  exact (by decide : (0 : ℕ) ≠ 6) h

def primeWitnessFamily : Registration primeWitnessArena.{u}
    (type_of% @exists_three_mul_prime_add_one_shapeL.{u}) where
  actual := primeWitnessActual
  bridge := Iff.rfl
  variation := ⟨@exists_three_mul_prime_add_one_shapeL.{u}, primeWitnessErased, primeWitnessErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ primeWitnessErasedFails
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ :=
      exists_three_mul_prime_add_one_shapeL.{u} (p := 3) (by decide) le_rfl
    refine ⟨3, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph (PrimeWitnessVertex.{u} 3))
    rw [h, ShapeL.emptyGraphConnectivity]
    decide

def primeDegreeWitnessAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_three_mul_prime_add_one_shapeL.{u}) (Realization primeWitnessSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.primeWitnessUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.primeWitnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨primeWitnessArena.{u}⟩
  objectArena := .source ⟨primeWitnessArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source primeWitnessArena.{u} ⟨primeWitnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize primeWitnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
