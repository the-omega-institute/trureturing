import D5.S3.Arith.Lattices.PadicTree.HurwitzMachine
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine
import Reg.D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting
import Reg.Support.UniverseSingleReadout

/-! Observations of contents, of fired rules and of halting times on the tree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Lattices.PadicTree.HurwitzMachine

open scoped Quaternion
open Quaternion (normSq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.SinglePrimeQuaternion.Machine
open _root_.D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
open _root_.D5.S3.Arith.Lattices.PadicTree.LatticeTree
open _root_.D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting
open _root_.D5.S3.Arith.Lattices.PadicTree.HurwitzMachine
open _root_.Reg.D5.S0.Computability.SinglePrimeQuaternion.Machine
  (quarter quarter_not_mem haltingTime_ones_ne)
open _root_.Reg.D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting
  (exists_splitting three three_ne_zero' content_one_ne_three)

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

namespace DistRootVertexVertex

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (ℕ) (fun _ => ℍ[ℚ]) (fun _ => ℤ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p x => height p x - 2 * content p x) (fun e => nomatch e)

/-- Every distance is replaced by a negative number. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} [Fact p.Prime] {φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]}
      (_ : IsIntegralSplitting φ) {x : ℍ[ℚ]} (_ : x ∈ hurwitzAway p) (_ : x ≠ 0),
    ((latticeGraph p).dist (rootVertex p) (vertex φ x) : ℤ) = F.readout () p x

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨φ, hφ⟩ := exists_splitting
  have h : ((latticeGraph 3).dist (rootVertex 3) (vertex φ 1) : ℤ) = -1 :=
    law hφ (hurwitzAway 3).one_mem one_ne_zero
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨3, 1, ⟨1, 1, 1, 0⟩, fun h => ?_⟩
  have h1 : height 3 1 - 2 * content 3 1 =
    height 3 ⟨1, 1, 1, 0⟩ - 2 * content 3 ⟨1, 1, 1, 0⟩ := h
  have h2 : height 3 1 = 0 := by simp [height]
  have h3 : height 3 ⟨1, 1, 1, 0⟩ = 1 := by
    have h4 : normSq (⟨1, 1, 1, 0⟩ : ℍ[ℚ]) = ((3 : ℕ) : ℚ) := by
      rw [Quaternion.normSq_def']
      norm_num
    rw [height, h4, padicValRat.self (by norm_num)]
  rw [h2, h3] at h1
  omega

noncomputable def source : Registration arena (type_of% @dist_rootVertex_vertex) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dist_rootVertex_vertex, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dist_rootVertex_vertex)
    (Realization signature) Unit Unit where
  unitName := .str ``dist_rootVertex_vertex "__information_unit"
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
    (realize signature (fun _ p x => height p x - 2 * content p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.HurwitzMachine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DistRootVertexVertex

namespace ContentMul

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℍ[ℚ]) (fun _ => ℍ[ℚ]ˣ) (fun _ => ℤ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ r q => content r.1 (r.2 * q)) (fun e => nomatch e)

/-- The content of a product is raised by one. -/
private noncomputable def rejected : Realization signature :=
  realize signature (fun _ r q => content r.1 (r.2 * q) + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} [Fact p.Prime] {φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]}
      (_ : IsIntegralSplitting φ) {Ψ : ℍ[ℚ]} (_ : Ψ ∈ hurwitzAway p) (_ : Ψ ≠ 0) (q : ℍ[ℚ]ˣ)
      (_ : (q : ℍ[ℚ]) ∈ hurwitzAway p),
    vertex φ (Ψ * q) = treeMul φ q (vertex φ Ψ) ∧
      F.readout () ⟨p, Ψ⟩ q = content p Ψ + content p q +
        commonEdges (latticeGraph p) (rootVertex p) (vertex φ Ψ)
          ((treeMul φ q).symm (rootVertex p)) ∧
      (Ψ * q ∈ hurwitz ↔ -content p q - commonEdges (latticeGraph p) (rootVertex p) (vertex φ Ψ)
        ((treeMul φ q).symm (rootVertex p)) ≤ content p Ψ) ∧
      (-content p q ≤ content p Ψ → ∀ Q : List ℍ[ℚ], step (q :: Q) Ψ = some (Ψ * q))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨φ, hφ⟩ := exists_splitting
  have h1 := (law hφ (hurwitzAway 3).one_mem one_ne_zero 1 (hurwitzAway 3).one_mem).2.1
  have h2 := (content_mul hφ (hurwitzAway 3).one_mem one_ne_zero 1 (hurwitzAway 3).one_mem).2.1
  have h3 : content 3 (1 * ((1 : ℍ[ℚ]ˣ) : ℍ[ℚ])) + 1 = content 3 (1 * ((1 : ℍ[ℚ]ˣ) : ℍ[ℚ])) :=
    h1.trans h2.symm
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨3, 1⟩, 1, Units.mk0 three three_ne_zero', fun h => content_one_ne_three ?_⟩
  simpa [actual, realize] using h

noncomputable def source : Registration arena (type_of% @content_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@content_mul, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@content_mul)
    (Realization signature) Unit Unit where
  unitName := .str ``content_mul "__information_unit"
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
    (realize signature (fun _ r q => content r.1 (r.2 * q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.HurwitzMachine
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContentMul

namespace FiredRuleCongr

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (List ℍ[ℚ]) (fun _ => ℍ[ℚ]) (fun _ => Option ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ Q Ψ => firedRule Q Ψ) (fun e => nomatch e)

/-- The first rule is declared to fire at every state. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => some 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} [Fact p.Prime] {φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]}
      (_ : IsIntegralSplitting φ) {Q : List ℍ[ℚ]} (_ : ∀ q ∈ Q, q ∈ hurwitzAway p ∧ q ≠ 0)
      {M : ℤ} {R : ℕ} (_ : ∀ q ∈ Q, -content p q ≤ M)
      (_ : ∀ q ∈ Q, height p q - 2 * content p q ≤ R) {Ψ Ψ' : ℍ[ℚ]} (_ : Ψ ∈ hurwitzAway p)
      (_ : Ψ' ∈ hurwitzAway p) (_ : Ψ ≠ 0) (_ : Ψ' ≠ 0)
      (_ : min (content p Ψ) M = min (content p Ψ') M)
      {P : (latticeGraph p).Walk (rootVertex p) (vertex φ Ψ)}
      {P' : (latticeGraph p).Walk (rootVertex p) (vertex φ Ψ')} (_ : P.IsPath) (_ : P'.IsPath)
      (_ : ∀ k ≤ R, P.getVert k = P'.getVert k),
    F.readout () Q Ψ = firedRule Q Ψ'

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨φ, hφ⟩ := exists_splitting
  obtain ⟨P, hP, -⟩ := (isTree_latticeGraph 3).1.connected.exists_path_of_dist (rootVertex 3)
    (vertex φ 1)
  have h : some 0 = firedRule [] 1 :=
    law hφ (Q := []) (by simp) (M := 0) (R := 0) (by simp) (by simp) (hurwitzAway 3).one_mem
      (hurwitzAway 3).one_mem one_ne_zero one_ne_zero rfl hP hP fun _ _ => rfl
  simp [firedRule] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨[1], 1, quarter, fun h => ?_⟩
  have h1 : firedRule [1] 1 = some 0 := by simp [firedRule, hurwitz.one_mem]
  have h2 : firedRule [1] quarter = none := by simp [firedRule, quarter_not_mem]
  exact Option.some_ne_none 0 ((h1.symm.trans h).trans h2)

noncomputable def source : Registration arena (type_of% @firedRule_congr) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@firedRule_congr, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@firedRule_congr)
    (Realization signature) Unit Unit where
  unitName := .str ``firedRule_congr "__information_unit"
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
    (realize signature (fun _ Q Ψ => firedRule Q Ψ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.HurwitzMachine
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiredRuleCongr

namespace RunCongr

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (List ℍ[ℚ]) (fun _ => ℍ[ℚ]) (fun _ => ℕ∞)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ Q Ψ => haltingTime (step Q) Ψ) (fun e => nomatch e)

/-- The first of the two runs is declared infinite. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {p : ℕ} [Fact p.Prime] {φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]}
      (_ : IsIntegralSplitting φ) {Q : List ℍ[ℚ]} (_ : ∀ q ∈ Q, q ∈ hurwitzAway p ∧ q ≠ 0)
      {Ψ Ψ' : ℍ[ℚ]} (_ : Ψ ∈ hurwitzAway p) (_ : Ψ' ∈ hurwitzAway p) (_ : Ψ ≠ 0) (_ : Ψ' ≠ 0)
      (_ : vertex φ Ψ = vertex φ Ψ') (_ : content p Ψ = content p Ψ'),
    (∀ n, (run (step Q) n Ψ).map (fun x => (vertex φ x, content p x, firedRule Q x)) =
      (run (step Q) n Ψ').map (fun x => (vertex φ x, content p x, firedRule Q x))) ∧
      F.readout () Q Ψ = haltingTime (step Q) Ψ'

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨φ, hφ⟩ := exists_splitting
  have h : ⊤ = haltingTime (step []) 1 :=
    (law hφ (Q := []) (by simp) (hurwitzAway 3).one_mem (hurwitzAway 3).one_mem one_ne_zero
      one_ne_zero rfl rfl).2
  rw [haltingTime_eq] at h
  exact (by simp : (⊤ : ℕ∞) ≠ 0) h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨[1], 1, quarter, haltingTime_ones_ne [] (by simp)⟩

noncomputable def source : Registration arena (type_of% @run_congr) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_congr, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_congr)
    (Realization signature) Unit Unit where
  unitName := .str ``run_congr "__information_unit"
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
    (realize signature (fun _ Q Ψ => haltingTime (step Q) Ψ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.PadicTree.HurwitzMachine
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunCongr

end Reg.D5.S3.Arith.Lattices.PadicTree.HurwitzMachine
