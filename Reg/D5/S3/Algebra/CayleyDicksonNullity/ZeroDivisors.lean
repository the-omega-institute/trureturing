import D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Reg.Support.UniverseSingleReadout

/-! Registrations for the zero divisor criterion and the two counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors

open _root_.D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors
open _root_.D5.S3.Algebra.CayleyDicksonNullity.PairNullity
open _root_.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
open _root_.D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

/-- The rational field in an arbitrary universe. -/
private abbrev Q := ULift.{u} ℚ

private theorem two_ne : (2 : Q.{u}) ≠ 0 := by
  intro h
  have h' := congrArg ULift.down h
  norm_num at h'

private theorem e_ne_zero {n a : ℕ} (ha : a < 2 ^ n) : e (std Q.{u}) n a ≠ 0 := by
  rw [← (basis_products (g := std Q.{u}) n).1 ⟨a, ha⟩]
  exact (basis (std Q.{u}) n).ne_zero _

namespace Criterion

private abbrev sig : Signature :=
  signature (Σ F : Type u, Σ _ : Field F, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, F)
    (fun p => letI := p.2.1; CD (std p.1) p.2.2.1) (fun p => letI := p.2.1; CD (std p.1) p.2.2.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p y =>
    letI := p.2.1
    (e (std p.1) p.2.2.1 p.2.2.2.1 + p.2.2.2.2.2 • e (std p.1) p.2.2.1 p.2.2.2.2.1) * y)
        (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ => letI := p.2.1; (0 : CD (std p.1) p.2.2.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {F : Type u} [field : Field F] {n a b t : ℕ} (_ : (2 : F) ≠ 0) (_ : a < 2 ^ n)
      (_ : b < 2 ^ n)
    (_ : a.testBit t ≠ b.testBit t) (_ : ∀ u, t < u → a.testBit u = b.testBit u)
    {s : F} (_ : s = 1 ∨ s = -1),
    ((∃ y, y ≠ 0 ∧ r.readout () ⟨F, field, n, a, b, s⟩ y = 0) ↔
      3 ≤ t ∧ Indep (a % 2 ^ t) (b % 2 ^ t)) ∧
    ((∃ y, y ≠ 0 ∧ y * (e (std F) n a + s • e (std F) n b) = 0) ↔
      3 ≤ t ∧ Indep (a % 2 ^ t) (b % 2 ^ t))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h (F := Q.{u}) (n := 1) (a := 0) (b := 1) (t := 0) two_ne (by decide) (by decide)
    (by decide) (fun s hs => by
      have h1 : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]) (.inl rfl)).1.1
    ⟨e (std Q.{u}) 1 0, e_ne_zero (by norm_num), rfl⟩
  omega

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 1, 0, 1, 0⟩, 0, 1, ?_⟩
  change (e (std Q.{u}) 1 0 + (0 : Q.{u}) • e (std Q.{u}) 1 1) * 0 ≠
    (e (std Q.{u}) 1 0 + (0 : Q.{u}) • e (std Q.{u}) 1 1) * 1
  rw [mul_zero, mul_one, zero_smul, add_zero]
  exact (e_ne_zero (by norm_num)).symm

def source : Registration arena.{u} (type_of% @zero_divisor_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_divisor_iff.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_divisor_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors.zero_divisor_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors.Criterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p y =>
    letI := p.2.1
    (e (std p.1) p.2.2.1 p.2.2.2.1 + p.2.2.2.2.2 • e (std p.1) p.2.2.1 p.2.2.2.2.1) * y)
        (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors
    definition := none
    coordinates := #[0, 2, 3, 4, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body", "arg", "fn",
          "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

namespace OppositeHalves

private abbrev sig : Signature :=
  signature (Σ F : Type u, Σ _ : Field F, ℕ)
    (fun p => p.1) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p s =>
    letI := p.2.1
    {q : ℕ × ℕ | q.1 < 2 ^ p.2.2 ∧ q.2 < 2 ^ p.2.2 ∧
      ∃ y, y ≠ 0 ∧ (e (std p.1) (p.2.2 + 1) q.1 +
        s • e (std p.1) (p.2.2 + 1) (2 ^ p.2.2 + q.2)) * y = 0}.ncard) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {F : Type u} [field : Field F] {m : ℕ} (_ : (2 : F) ≠ 0) (_ : 3 ≤ m) {s : F}
    (_ : s = 1 ∨ s = -1),
    r.readout () ⟨F, field, m⟩ s = (2 ^ m - 1) * (2 ^ m - 2) ∧
    {p : ℕ × ℕ | p.1 < 2 ^ m ∧ p.2 < 2 ^ m ∧
      ¬ ∃ y, y ≠ 0 ∧ (e (std F) (m + 1) p.1 + s • e (std F) (m + 1) (2 ^ m + p.2)) * y = 0}.ncard =
        3 * 2 ^ m - 2 ∧
    {d | d ≠ 0 ∧ ∃ i < 2 ^ m, ∃ j < 2 ^ m, Module.finrank F (LinearMap.ker (LinearMap.mulLeft F
      (e (std F) (m + 1) i + s • e (std F) (m + 1) (2 ^ m + j)))) = d} =
      {d | ∃ x < 2 ^ (m - 3), d = 8 * x + 4}

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h (F := Q.{u}) (m := 3) two_ne le_rfl (.inl rfl)).1
  change 0 = (2 ^ 3 - 1) * (2 ^ 3 - 2) at h0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 3⟩, 1, 0, ?_⟩
  have h1 := (opposite_half_distribution (F := Q.{u}) (m := 3) two_ne le_rfl (.inl rfl)).1
  have h2 : {q : ℕ × ℕ | q.1 < 2 ^ 3 ∧ q.2 < 2 ^ 3 ∧ ∃ y, y ≠ 0 ∧ (e (std Q.{u}) (3 + 1) q.1 +
      (0 : Q.{u}) • e (std Q.{u}) (3 + 1) (2 ^ 3 + q.2)) * y = 0} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨i, j⟩ ⟨hi, hj, y, hy, h⟩
    have h3 := (finrank_ker_two_term (g := std Q.{u}) (n := 3 + 1) (a := i) (b := 2 ^ 3 + j)
      (α := 1) (β := 0) (fun _ _ => by simp [std]) two_ne (by omega) (by omega) (by omega)
      (.inl one_ne_zero) (.inl rfl)).2.2 (by simp [nrm, std]) (by simp [nrm, std])
    rw [one_smul, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot'] at h3
    exact hy (h3 y h)
  have h3 := (congrArg Set.ncard h2).trans (Set.ncard_empty _)
  exact fun h => absurd ((h1.symm.trans h).trans h3) (by decide)

def source : Registration arena.{u} (type_of% @opposite_half_distribution.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@opposite_half_distribution.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@opposite_half_distribution.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors.opposite_half_distribution.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors.OppositeHalves.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s =>
    letI := p.2.1
    {q : ℕ × ℕ | q.1 < 2 ^ p.2.2 ∧ q.2 < 2 ^ p.2.2 ∧
      ∃ y, y ≠ 0 ∧ (e (std p.1) (p.2.2 + 1) q.1 +
        s • e (std p.1) (p.2.2 + 1) (2 ^ p.2.2 + q.2)) * y = 0}.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn",
          "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OppositeHalves

namespace PairCount

private abbrev sig : Signature :=
  signature (Σ F : Type u, Field F)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p n =>
    letI := p.2
    {z : Sym2 (Sym2 (Fin (2 ^ (n + 1)))) | ∃ a b c d : Fin (2 ^ (n + 1)), a ≠ b ∧ c ≠ d ∧
      z = s(s(a, b), s(c, d)) ∧ ∃ s t : p.1, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        (e (std p.1) (n + 1) a + s • e (std p.1) (n + 1) b) *
          (e (std p.1) (n + 1) c + t • e (std p.1) (n + 1) d) = 0}.ncard) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {F : Type u} [field : Field F] (n : ℕ), (2 : F) ≠ 0 →
    2 * r.readout () ⟨F, field⟩ n = (2 ^ n - 1) * (2 ^ n - 2) * (2 ^ n - 4)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := h (F := Q.{u}) 3 two_ne
  change 2 * 0 = _ at h0
  norm_num at h0

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, 3, 0, ?_⟩
  have h1 := two_mul_ncard_zero_divisor_pairs (F := Q.{u}) 3 two_ne
  have h2 := two_mul_ncard_zero_divisor_pairs (F := Q.{u}) 0 two_ne
  intro h
  replace h := congrArg (2 * ·) h
  exact absurd ((h1.symm.trans h).trans h2) (by norm_num)

def source : Registration arena.{u} (type_of% @two_mul_ncard_zero_divisor_pairs.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_mul_ncard_zero_divisor_pairs.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_mul_ncard_zero_divisor_pairs.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors.two_mul_ncard_zero_divisor_pairs.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors.PairCount.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p n =>
    letI := p.2
    {z : Sym2 (Sym2 (Fin (2 ^ (n + 1)))) | ∃ a b c d : Fin (2 ^ (n + 1)), a ≠ b ∧ c ≠ d ∧
      z = s(s(a, b), s(c, d)) ∧ ∃ s t : p.1, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        (e (std p.1) (n + 1) a + s • e (std p.1) (n + 1) b) *
          (e (std p.1) (n + 1) c + t • e (std p.1) (n + 1) d) = 0}.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairCount

end Reg.D5.S3.Algebra.CayleyDicksonNullity.ZeroDivisors
