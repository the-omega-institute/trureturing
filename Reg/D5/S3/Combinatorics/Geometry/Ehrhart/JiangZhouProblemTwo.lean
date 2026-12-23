import D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

section

open _root_.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts
  (indicatorPolynomial orderedTuples coeff_pow_eq_card_orderedTuples)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts

universe u

noncomputable section

abbrev Parameters := Σ V : Type u, Σ _ : Finset (V →₀ ℕ), ℕ

abbrev signature : Signature where
  Params := Parameters.{u}
  State := fun p => p.1 →₀ ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def readCoefficient (_ : Unit) (p : Parameters.{u}) (x : p.1 →₀ ℕ) : ℕ :=
  (indicatorPolynomial p.2.1 ^ p.2.2).coeff x

def actual : Realization signature.{u} :=
  realize signature readCoefficient (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) actual.anchor

def law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} [DecidableEq V] (A : Finset (V →₀ ℕ)) (k : ℕ) (x : V →₀ ℕ),
    R.readout () ⟨V, ⟨A, k⟩⟩ x = (orderedTuples A k x).card

def arena : Arena where
  signature := signature.{u}
  Law := law

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  let A : Finset (ULift.{u} Unit →₀ ℕ) := ∅
  have hgood := coeff_pow_eq_card_orderedTuples A 0 0
  rw [pow_zero, AddMonoidAlgebra.coeff_one_zero] at hgood
  have hbad : 0 = (orderedTuples A 0 0).card := h A 0 0
  exact Nat.one_ne_zero (hgood.trans hbad.symm)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let V := ULift.{u} Unit
  let x : V →₀ ℕ := Finsupp.single ⟨()⟩ 1
  refine ⟨⟨V, ⟨∅, 0⟩⟩, 0, x, ?_⟩
  have hx : 0 ≠ x := by
    intro h
    have hv := congrArg (fun y : V →₀ ℕ => y ⟨()⟩) h
    simp [x] at hv
  change (indicatorPolynomial (∅ : Finset (V →₀ ℕ)) ^ (0 : ℕ)).coeff 0 ≠
    (indicatorPolynomial (∅ : Finset (V →₀ ℕ)) ^ (0 : ℕ)).coeff x
  rw [pow_zero, AddMonoidAlgebra.coeff_one_zero, MvPolynomial.coeff_one, ite_eq_right hx]
  exact Nat.one_ne_zero

def family : Registration arena.{u} (type_of% (@_root_.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.coeff_pow_eq_card_orderedTuples.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.coeff_pow_eq_card_orderedTuples.{u}, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro j h
      exact (h (Subsingleton.elim (α := Unit) j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, 0, 0, 0}
    (@_root_.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.coeff_pow_eq_card_orderedTuples.{u}) (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.unit
  realizationName := `Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readCoefficient (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts
-- Candidate fragment for the end of the existing counting mirror.
-- The selector and typed witness require production Lean and Inspector checks.
open _root_.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts
  (unorderedPolynomial MultiplicityFiber coeff_unordered_eq_card_multiplicities)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.UnorderedMultiplicity

universe u

noncomputable section

abbrev Parameters := Σ _ : Type u, ℕ

abbrev signature : Signature where
  Params := Parameters.{u}
  State := fun p => p.1 →₀ ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => Option p.1 →₀ ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def readExponent (_ : Unit) (p : Parameters.{u}) (x : p.1 →₀ ℕ) :
    Option p.1 →₀ ℕ :=
  x.optionElim p.2

def actual : Realization signature.{u} :=
  realize signature readExponent (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p x => x.optionElim (p.2 + 1)) actual.anchor

def law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} (A : Finset (V →₀ ℕ)) (k : ℕ) (x : V →₀ ℕ),
    (unorderedPolynomial A k).coeff (R.readout () ⟨V, k⟩ x) =
      Nat.card (MultiplicityFiber (α := ↥A) Subtype.val k x)

def arena : Arena where
  signature := signature.{u}
  Law := law

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let V := ULift.{u} Unit
  let A : Finset (V →₀ ℕ) := ∅
  have hgood := coeff_unordered_eq_card_multiplicities A 0 0
  have hbad := h A 0 0
  change (unorderedPolynomial A 0).coeff ((0 : V →₀ ℕ).optionElim 1) =
    Nat.card (MultiplicityFiber (α := ↥A) Subtype.val 0 (0 : V →₀ ℕ)) at hbad
  have hn : (0 : Option V →₀ ℕ) ≠ (0 : V →₀ ℕ).optionElim 1 :=
    (Finsupp.optionElim_ne_zero_of_left 1 0 Nat.one_ne_zero).symm
  simp [A, unorderedPolynomial] at hgood
  rw [show unorderedPolynomial A 0 = 1 by simp [A, unorderedPolynomial],
    MvPolynomial.coeff_one, ite_eq_right hn] at hbad
  exact Nat.one_ne_zero (hgood.trans hbad.symm)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let V := ULift.{u} Unit
  let x : V →₀ ℕ := Finsupp.single ⟨()⟩ 1
  refine ⟨⟨V, 0⟩, 0, x, ?_⟩
  change (0 : V →₀ ℕ).optionElim 0 ≠ x.optionElim 0
  intro h
  have hv := congrArg (fun y : Option V →₀ ℕ => y (some ⟨()⟩)) h
  simp [x] at hv

def family : Registration arena.{u} (type_of% (@coeff_unordered_eq_card_multiplicities.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coeff_unordered_eq_card_multiplicities.{u}, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro j hj
      exact (hj (Subsingleton.elim (α := Unit) j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, u, 0, 0}
    (@coeff_unordered_eq_card_multiplicities.{u}) (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.UnorderedMultiplicity.unit
  realizationName := `Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.UnorderedMultiplicity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readExponent (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace Multiset

open _root_.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts
  (WeightedMultisets multisetMultiplicityEquiv coeff_unordered_eq_card_multisets)

def law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} (A : Finset (V →₀ ℕ)) (k : ℕ) (x : V →₀ ℕ),
    (unorderedPolynomial A k).coeff (R.readout () ⟨V, k⟩ x) =
      Nat.card (WeightedMultisets (α := ↥A) Subtype.val k x)

def arena : Arena where
  signature := signature.{u}
  Law := law

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  apply UnorderedMultiplicity.rejectedLaw
  intro V A k x
  exact (h A k x).trans (Nat.card_congr (multisetMultiplicityEquiv Subtype.val k x))

def family : Registration arena.{u} (type_of% (@coeff_unordered_eq_card_multisets.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coeff_unordered_eq_card_multisets.{u}, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro j hj
      exact (hj (Subsingleton.elim (α := Unit) j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, u, 0, 0}
    (@coeff_unordered_eq_card_multisets.{u}) (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.UnorderedMultiplicity.Multiset.unit
  realizationName := `Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.UnorderedMultiplicity.Multiset.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readExponent (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Multiset

end
end Reg.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts.UnorderedMultiplicity

end

section

open _root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport
  (zonotope endpointVectors nat_mem_zonotope_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators Pointwise

namespace Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport

universe u

noncomputable section

abbrev signature : Signature where
  Params := Type u
  State := fun V => V →₀ ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ V => V → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def readEmbedding (_ : Unit) (V : Type u) (x : V →₀ ℕ) : V → ℝ :=
  fun v => (x v : ℝ)

def actual : Realization signature.{u} :=
  realize signature readEmbedding (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => 1) actual.anchor

def law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V →₀ ℕ),
    R.readout () V x ∈ zonotope G ↔ x ∈ endpointVectors G

def arena : Arena where
  signature := signature.{u}
  Law := law

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  let V := ULift.{u} Unit
  let G : SimpleGraph V := ⊥
  have : IsEmpty G.edgeSet := ⟨fun e => by
    have he := e.property
    simp [G, SimpleGraph.edgeSet_bot] at he⟩
  have hz : zonotope G = (0 : Set (V → ℝ)) := by simp [zonotope]
  have hreal : (fun v : V => ((0 : V →₀ ℕ) v : ℝ)) ∈ zonotope G := by
    rw [hz]
    apply Set.mem_singleton_iff.mpr
    funext v
    change ((0 : V →₀ ℕ) v : ℝ) = 0
    simp
  have hx := (nat_mem_zonotope_iff G (0 : V →₀ ℕ)).mp hreal
  have hbad : (fun _ : V => (1 : ℝ)) ∈ zonotope G := (h G (0 : V →₀ ℕ)).mpr hx
  rw [hz] at hbad
  have hzero : (fun _ : V => (1 : ℝ)) = 0 := Set.mem_singleton_iff.mp hbad
  exact one_ne_zero (congrFun hzero ⟨()⟩)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let V := ULift.{u} Unit
  let x : V →₀ ℕ := Finsupp.single ⟨()⟩ 1
  refine ⟨V, 0, x, ?_⟩
  intro h
  have hv := congrFun h (⟨()⟩ : V)
  change ((0 : V →₀ ℕ) ⟨()⟩ : ℝ) = (x ⟨()⟩ : ℝ) at hv
  simp [x] at hv

def family : Registration arena.{u} (type_of% (@_root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.nat_mem_zonotope_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.nat_mem_zonotope_iff.{u}, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro j h
      exact (h (Subsingleton.elim (α := Unit) j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, u, 0, 0}
    (@_root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.nat_mem_zonotope_iff.{u}) (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readEmbedding (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport

open _root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport
  (graphPolynomial support_graphPolynomial nonneg_of_mem_dilate)

namespace Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport

universe u

noncomputable section

namespace Support

abbrev Parameters := Σ V : Type u, Σ _ : Fintype V, DecidableEq V

abbrev signature : Signature where
  Params := Parameters.{u}
  State := fun p => SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => Finset (p.1 →₀ ℕ)
  Anchor := Empty
  finiteAnchor := inferInstance

def readSupport (_ : Unit) (p : Parameters.{u}) (G : SimpleGraph p.1) :
    Finset (p.1 →₀ ℕ) :=
  (@graphPolynomial p.1 p.2.1 p.2.2 G).support

def actual : Realization signature.{u} :=
  realize signature readSupport (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) actual.anchor

def law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} [f : Fintype V] [d : DecidableEq V] (G : SimpleGraph V),
    R.readout () ⟨V, f, d⟩ G = endpointVectors G

def arena : Arena where
  signature := signature.{u}
  Law := law

private theorem bottomPolynomial {V : Type u} [Fintype V] [DecidableEq V] :
    graphPolynomial (⊥ : SimpleGraph V) = 1 := by
  classical
  have : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e => by
    have he := e.property
    simp [SimpleGraph.edgeSet_bot] at he⟩
  simp [graphPolynomial]

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  let V := ULift.{u} Bool
  have hEmpty : (graphPolynomial (⊥ : SimpleGraph V)).support = ∅ :=
    (support_graphPolynomial _).trans (h (⊥ : SimpleGraph V)).symm
  have hm : (0 : V →₀ ℕ) ∈ (graphPolynomial (⊥ : SimpleGraph V)).support := by
    rw [bottomPolynomial, MvPolynomial.mem_support_iff]
    simp
  rw [hEmpty] at hm
  exact Finset.notMem_empty _ hm

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let V := ULift.{u} Bool
  let e : (⊤ : SimpleGraph V).edgeSet :=
    ⟨s(⟨false⟩, ⟨true⟩), (SimpleGraph.mem_edgeSet _).mpr
      ((SimpleGraph.top_adj _ _).mpr (by decide))⟩
  refine ⟨⟨V, inferInstance, inferInstance⟩, ⊥, ⊤, ?_⟩
  change (graphPolynomial (⊥ : SimpleGraph V)).support ≠
    (graphPolynomial (⊤ : SimpleGraph V)).support
  intro h
  have hm : (0 : V →₀ ℕ) ∈ (graphPolynomial (⊤ : SimpleGraph V)).support := by
    rw [← h, bottomPolynomial, MvPolynomial.mem_support_iff]
    simp
  have hc : (graphPolynomial (⊤ : SimpleGraph V)).constantCoeff = 0 := by
    rw [graphPolynomial, map_prod]
    refine Finset.prod_eq_zero (i := e) ?_ ?_
    · simp
    · rw [map_sum]
      simp
  exact (MvPolynomial.mem_support_iff.mp hm) hc

def family : Registration arena.{u} (type_of% (@support_graphPolynomial.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@support_graphPolynomial.{u}, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro j h
      exact (h (Subsingleton.elim (α := Unit) j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, u, 0, 0}
    (@support_graphPolynomial.{u}) (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.Support.unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.Support.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readSupport (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Support

namespace Dilate

abbrev Parameters := Σ V : Type u, V

abbrev signature : Signature where
  Params := Parameters.{u}
  State := fun p => p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def readCoordinate (_ : Unit) (p : Parameters.{u}) (y : p.1 → ℝ) : ℝ :=
  y p.2

def actual : Realization signature.{u} :=
  realize signature readCoordinate (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p y => y p.2 - 1) actual.anchor

def law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {c : ℝ} (_ : 0 ≤ c)
    {y : V → ℝ} (_ : y ∈ c • zonotope G) (v : V), 0 ≤ R.readout () ⟨V, v⟩ y

def arena : Arena where
  signature := signature.{u}
  Law := law

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  let V := ULift.{u} Unit
  let G : SimpleGraph V := ⊥
  have : IsEmpty G.edgeSet := ⟨fun e => by
    have he := e.property
    simp [G, SimpleGraph.edgeSet_bot] at he⟩
  have hz : (0 : V → ℝ) ∈ zonotope G := by simp [zonotope]
  have hy : (0 : V → ℝ) ∈ (0 : ℝ) • zonotope G :=
    Set.mem_smul_set.mpr ⟨0, hz, zero_smul ℝ 0⟩
  have hbad := h G (le_refl (0 : ℝ)) hy (⟨()⟩ : V)
  change (0 : ℝ) ≤ 0 - 1 at hbad
  exact (not_le.mpr (sub_neg.mpr zero_lt_one)) hbad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let V := ULift.{u} Unit
  refine ⟨⟨V, ⟨()⟩⟩, 0, fun _ => 1, ?_⟩
  exact zero_ne_one

def family : Registration arena.{u} (type_of% (@nonneg_of_mem_dilate.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonneg_of_mem_dilate.{u}, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro j h
      exact (h (Subsingleton.elim (α := Unit) j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, 0, 0, 0}
    (@nonneg_of_mem_dilate.{u}) (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.Dilate.unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.Dilate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readCoordinate (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dilate

end
end Reg.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport

end

section

open _root_.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
  (latticeEmbed latticeExponent OrderedDecompositions UnorderedDecompositions)
open _root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport
  (zonotope graphPolynomial edgeSegment)
open _root_.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts
  (indicatorPolynomial unorderedPolynomial)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators Pointwise

namespace Reg.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo

universe u

noncomputable section

abbrev Parameters := Σ V : Type u, Fintype V

abbrev signature : Signature where
  Params := Parameters.{u}
  State := fun p => p.1 → ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => p.1 →₀ ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def readExponent (_ : Unit) (p : Parameters.{u}) (x : p.1 → ℤ) : p.1 →₀ ℕ :=
  @latticeExponent p.1 p.2 x

def actual : Realization signature.{u} :=
  realize signature readExponent (fun e => nomatch e)

def law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (x : V → ℤ)
    (hx : latticeEmbed x ∈ (k : ℝ) • zonotope G),
    Nat.card (OrderedDecompositions G k x) =
        (indicatorPolynomial (graphPolynomial G).support ^ k).coeff (R.readout () ⟨V, ‹Fintype V›⟩ x) ∧
      Nat.card (UnorderedDecompositions G k x) =
        (unorderedPolynomial (graphPolynomial G).support k).coeff
          ((latticeExponent x).optionElim k)

def arena : Arena where
  signature := signature.{u}
  Law := law

abbrev sourceStatement : Prop := type_of% (@_root_.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo.result.{u})

theorem bridge : sourceStatement.{u} ↔ arena.{u}.Law actual := Iff.rfl

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => @latticeExponent p.1 p.2 (fun _ => 1)) actual.anchor

theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  let G : SimpleGraph (ULift.{u} Bool) := ⊥
  have : IsEmpty G.edgeSet := ⟨fun e => by
    have he := e.property
    simp [G, SimpleGraph.edgeSet_bot] at he⟩
  have hz : (0 : ULift.{u} Bool → ℝ) ∈ zonotope G := by
    simp [zonotope]
  have hembed : latticeEmbed (0 : ULift.{u} Bool → ℤ) = 0 := by
    funext v
    change ((0 : ℤ) : ℝ) = 0
    exact Int.cast_zero
  have hx : latticeEmbed (0 : ULift.{u} Bool → ℤ) ∈ ((0 : ℕ) : ℝ) • zonotope G := by
    rw [hembed]
    exact Set.zero_mem_smul_set hz
  have hactual := (_root_.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo.result G 0 0 hx).1
  have hbad := (h G 0 0 hx).1
  have hzero : latticeExponent (0 : ULift.{u} Bool → ℤ) = 0 := by
    ext v
    rfl
  have hnonzero : (0 : ULift.{u} Bool →₀ ℕ) ≠ latticeExponent (fun _ : ULift.{u} Bool => 1) := by
    intro he
    have hv := congrArg (fun a : ULift.{u} Bool →₀ ℕ => a ⟨false⟩) he
    change 0 = 1 at hv
    exact Nat.zero_ne_one hv
  change Nat.card (OrderedDecompositions G 0 0) =
    (indicatorPolynomial (graphPolynomial G).support ^ (0 : ℕ)).coeff
      (latticeExponent (fun _ : ULift.{u} Bool => 1)) at hbad
  rw [pow_zero, hzero, AddMonoidAlgebra.coeff_one_zero] at hactual
  simp only [pow_zero, MvPolynomial.coeff_one, hnonzero, ite_false] at hbad
  exact Nat.one_ne_zero (hactual.symm.trans hbad)

private abbrev Vertices := ULift.{u} Bool

private def singleEdge : SimpleGraph Vertices.{u} :=
  SimpleGraph.fromEdgeSet {s(⟨false⟩, ⟨true⟩)}

private def integralUnit (v : Vertices.{u}) : Vertices.{u} → ℤ := fun w => if v = w then 1 else 0

private theorem integralUnit_mem (v : Vertices.{u}) :
    latticeEmbed (integralUnit v) ∈ ((1 : ℕ) : ℝ) • zonotope singleEdge := by
  let e : singleEdge.edgeSet := ⟨s(⟨false⟩, ⟨true⟩), by simp [singleEdge]⟩
  have hzonotope : zonotope singleEdge = edgeSegment s(⟨false⟩, ⟨true⟩) := by
    unfold zonotope
    rw [Finset.sum_eq_single e]
    · intro other _ hne
      exfalso
      apply hne
      apply Subtype.ext
      have hm := other.property
      change other.val ∈ (SimpleGraph.fromEdgeSet {s(⟨false⟩, ⟨true⟩)}).edgeSet at hm
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
      exact Set.mem_singleton_iff.mp hm.1
    · simp
  have hunit : latticeEmbed (integralUnit v) = _root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.unit v := by
    funext w
    by_cases h : v = w <;> simp [integralUnit, latticeEmbed, _root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport.unit, h]
  rw [Nat.cast_one, one_smul, hzonotope, hunit]
  obtain ⟨v⟩ := v
  cases v
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

theorem endpointReadouts :
    let p : Parameters.{u} := ⟨Vertices.{u}, inferInstance⟩
    let x := integralUnit.{u} ⟨false⟩
    let y := integralUnit.{u} ⟨true⟩
    latticeEmbed x ∈ ((1 : ℕ) : ℝ) • zonotope singleEdge ∧
      latticeEmbed y ∈ ((1 : ℕ) : ℝ) • zonotope singleEdge ∧
      actual.readout () p x ≠ actual.readout () p y := by
  refine ⟨integralUnit_mem _, integralUnit_mem _, ?_⟩
  intro h
  have hv := congrArg (fun a : Vertices.{u} →₀ ℕ => a ⟨false⟩) h
  change 1 = 0 at hv
  exact Nat.one_ne_zero hv

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  exact ⟨⟨Vertices.{u}, inferInstance⟩, integralUnit ⟨false⟩, integralUnit ⟨true⟩,
    endpointReadouts.{u}.2.2⟩

def family : Registration arena.{u} sourceStatement.{u} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@_root_.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo.result.{u}), rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro j h
      exact (h (Subsingleton.elim (α := Unit) j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, u, 0, 0}
    (@_root_.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo.result.{u}) (Realization signature.{u}) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo.unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readExponent (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Enter the left conjunct, then the right-hand coefficient's exponent.
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo

end
