import D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
import D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Reg.Support.UniverseSingleReadout

/-! Observation of products of scales and of the powers of one scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.LinearRules
open AddMonoidAlgebra

universe u v

namespace Products

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℕ (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ b c => b * c)
    (fun e => nomatch e)

/-- Every product is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {V : Type u} {A : Type v} [Div V] [NatCast V] [IsBlockLattice V]
    {F : (V → A) → V → A} {b c : ℕ} (_ : b ∈ scaleSet F),
    T.readout () b c ∈ scaleSet F ↔ c ∈ scaleSet F

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := (law (V := PUnit.{u + 1} → ℤ) (A := PUnit.{v + 1}) (F := id) (b := 1) (c := 1)
    (one_mem _)).2 (one_mem _)
  exact absurd h.1 (by simp [rejected, realize])

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(1 : ℕ), (0 : ℕ), (1 : ℕ), fun h => ?_⟩
  have h1 : 1 * 0 = 1 * 1 := h
  omega

noncomputable def source : Registration arena.{u,v} (type_of% @mul_mem_scaleSet_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mul_mem_scaleSet_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mul_mem_scaleSet_iff.{u,v})
    (Realization signature) Unit Unit where
  unitName := .str ``mul_mem_scaleSet_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ b c => b * c)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Products

namespace Trichotomy

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => Submonoid ℕ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ g => Submonoid.powers g)
    (fun e => nomatch e)

/-- The powers of every integer are replaced by the trivial set of scales. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {V : Type u} {A : Type v} [Div V] [NatCast V] [IsBlockLattice V]
    (F : (V → A) → V → A),
    scaleSet F = ⊥ ∨ (∃ g, 2 ≤ g ∧ scaleSet F = T.readout () () g) ∨
      ∃ a ∈ scaleSet F, ∃ b ∈ scaleSet F, 2 ≤ a ∧ 2 ≤ b ∧ MultIndep a b

private abbrev Bit := ULift.{v} (ZMod 2)

/-- The sum of two neighbours modulo 2. -/
private noncomputable def xor : Bit.{v}[PUnit.{u + 1} → ℤ] := single 0 1 + single 1 1

private theorem zero_ne_one : (0 : PUnit.{u + 1} → ℤ) ≠ 1 := fun h =>
  absurd (congrFun h PUnit.unit) (by simp)

private theorem two_mem : 2 ∈ scaleSet (linearRule xor.{u,v}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by norm_num, (scaleLaw_linearRule_iff_coeff 2 1 xor.{u,v}).2 fun v => ?_⟩
  obtain ⟨c⟩ := xor.{u,v}.coeff v
  exact congrArg ULift.up (by revert c; decide)

private theorem eq_two_pow {b : ℕ} (hb : b ∈ scaleSet (linearRule xor.{u,v})) :
    ∃ e, b = 2 ^ e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  push Not at hne
  have hb2 : 2 ≤ b := by
    have := hb.1
    have := hne 0
    omega
  have hchar : ringChar Bit.{v} = 2 := ringChar.eq Bit.{v} 2
  have h0 : xor.{u,v}.coeff 0 = 1 := by simp [xor]
  have h1 : xor.{u,v}.coeff 1 = 1 := by simp [xor]
  rcases (scaleLaw_linearRule_iff_monomial hb2 (by rwa [hchar]) xor.{u,v}).1 hb.2 with
    h | ⟨v, c, -, h⟩
  · rw [h] at h0
    simp at h0
  · rw [h, coeff_single, Finsupp.single_apply] at h0 h1
    split_ifs at h0 h1 with h2 h3
    · exact zero_ne_one (h2.symm.trans h3)
    all_goals simp at h0 h1

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have hbot : scaleSet (linearRule xor.{u,v}) ≠ ⊥ := fun h => by
    have h2 := two_mem.{u,v}
    rw [h, Submonoid.mem_bot] at h2
    omega
  rcases law (linearRule xor.{u,v}) with h | ⟨g, -, h⟩ | ⟨a, ha, b, hb, h2a, h2b, hab⟩
  · exact hbot h
  · exact hbot h
  · obtain ⟨m, rfl⟩ := eq_two_pow ha
    obtain ⟨n, rfl⟩ := eq_two_pow hb
    have h := (hab n m (by rw [← pow_mul, ← pow_mul, mul_comm])).1
    subst h
    simp at h2b

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (1 : ℕ), (2 : ℕ), fun h => ?_⟩
  have h1 : Submonoid.powers 1 = Submonoid.powers 2 := h
  have h2 : 2 ∈ Submonoid.powers 1 := h1 ▸ Submonoid.mem_powers 2
  obtain ⟨n, hn⟩ := h2
  simp at hn

noncomputable def source : Registration arena.{u,v} (type_of% @scaleSet_trichotomy.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleSet_trichotomy, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleSet_trichotomy.{u,v})
    (Realization signature) Unit Unit where
  unitName := .str ``scaleSet_trichotomy "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ _ g => Submonoid.powers g)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "body", "arg",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Trichotomy

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
