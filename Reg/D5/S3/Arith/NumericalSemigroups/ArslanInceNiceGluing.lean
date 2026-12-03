import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.NumericalSemigroups.ArslanInceNiceGluing
import Reg.Support.DependentFamily

/-! The Apéry modulus reads the multiplicity of the glued minimal generator family. -/

namespace Reg.D5.S3.Arith.NumericalSemigroups.ArslanInceNiceGluing

open ArslanInce LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe v

private def naturals : GeneratorFamily.{v} where
  Index := ULift.{v} Unit
  finite := inferInstance
  gens := fun _ => 1
  first := ⟨()⟩
  valid := by
    constructor
    · intro _
      decide
    · intro _
      exact le_rfl
    · classical
      intro i c hc
      have hi : (default : ULift.{v} Unit) = i := Subsingleton.elim _ _
      have hc' : c i = 1 := by simpa [value, Fintype.sum_unique, hi] using hc
      funext j
      have hj : j = i := Subsingleton.elim _ _
      subst j
      simpa [ArslanInce.pure] using hc'
    · refine ⟨0, fun x _ => ?_⟩
      have h : 1 ∈ generated (fun _ : ULift.{v} Unit => 1) :=
        AddSubmonoid.subset_closure ⟨⟨()⟩, rfl⟩
      simpa [nsmul_eq_mul] using nsmul_mem h x

private def witness (p q : ℕ) (hle : q ≤ p) (hc : p.Coprime q) (hq : 0 < q) :
    Nice naturals.{v}.gens p q where
  a := fun _ => p
  value_a := by
    change (∑ _ : ULift.{v} Unit, p * 1) = p
    rw [Fintype.sum_unique, mul_one]
  length := by
    change q ≤ ∑ _ : ULift.{v} Unit, p
    rwa [Fintype.sum_unique]
  coprime := hc
  q_pos := hq

private theorem box_naturals (x : ℕ) : x ∈ naturals.{v}.gammaBox ↔ x = 0 := by
  change (∃ c : Coeff (ULift.{v} Unit), c ⟨()⟩ = 0 ∧
    (∀ i, c i ≤ _) ∧ value (fun _ => 1) c = x) ↔ x = 0
  constructor
  · rintro ⟨c, hc, _, hx⟩
    simpa [value, Fintype.sum_unique, hc] using hx.symm
  · rintro rfl
    exact ⟨0, rfl, fun _ => Nat.zero_le _, by simp [value]⟩

private theorem rectangular_naturals : naturals.{v}.gammaRectangular := by
  change apery naturals.{v}.semigroup 1 = naturals.{v}.gammaBox
  ext x
  rw [box_naturals]
  constructor
  · rintro ⟨_, hx⟩
    by_contra! hne
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have h : 1 ∈ naturals.{v}.semigroup :=
      AddSubmonoid.subset_closure ⟨⟨()⟩, rfl⟩
    have hn : n ∈ naturals.{v}.semigroup := by
      simpa [nsmul_eq_mul] using nsmul_mem h n
    exact hx ⟨n, hn, by omega⟩
  · rintro rfl
    exact ⟨zero_mem _, by rintro ⟨y, _, hy⟩; omega⟩

abbrev signature : Signature where
  Params := Unit
  State _ := GeneratorFamily.{v}
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ _ F => F.multiplicity) (fun e => nomatch e)

private def erased : Realization signature.{v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{v}
  Law R := ∀ (F : GeneratorFamily.{v}) (p q : ℕ) (w : Nice F.gens p q),
    let S := gluingFamily F w
    apery (generated (glued F.gens p q)) (R.readout () () S) = S.gammaBox ↔
      F.gammaRectangular

private theorem erased_fails : ¬ arena.{v}.Law erased := by
  intro h
  have he := (h naturals 1 1 (witness 1 1 (by decide) (by decide) (by decide))).mpr
    rectangular_naturals
  change apery (generated (glued naturals.{v}.gens 1 1)) 0 = naturals.{v}.gammaBox at he
  have hz : 0 ∈ naturals.{v}.gammaBox := (box_naturals 0).mpr rfl
  rw [← he] at hz
  exact hz.2 ⟨0, zero_mem _, rfl⟩

private theorem dependence : ObservationalDependence signature.{v} actual := by
  intro _
  refine ⟨(), naturals, gluingFamily naturals (witness 3 2 (by decide) (by decide) (by decide)), ?_⟩
  exact (by decide : 1 ≠ 2)

def evidence : Registration arena.{v} (type_of% @question_2_7.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨question_2_7, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@question_2_7.{v}) (Realization signature.{v}) Unit Unit where
  unitName := `ArslanInce.question_2_7.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.ArslanInceNiceGluing.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.ArslanInceNiceGluing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.NumericalSemigroups.ArslanInceNiceGluing
