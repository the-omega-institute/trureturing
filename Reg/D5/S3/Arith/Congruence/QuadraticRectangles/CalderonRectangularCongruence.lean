import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Arith.Congruence.QuadraticRectangles.CalderonRectangularCongruence

/-! The width of Calderon’s scaled source rectangle as a dependent readout. -/

namespace Reg.D5.S3.Arith.Congruence.QuadraticRectangles.CalderonRectangularCongruence

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open CalderonReciprocalMoments (Admissible R coordinateEquiv)
open CalderonRectangles (K intoK sourceRatio padicOrderTopology conjecture64)
open Filter
open scoped QuadraticAlgebra

set_option autoImplicit false

noncomputable section

private abbrev widthSignature := signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization widthSignature :=
  realize widthSignature (fun _ q k => q.1 ^ k * q.2) (fun e => nomatch e)

private def erased : Realization widthSignature :=
  realize widthSignature (fun _ q k => if k = 0 then q.2 else 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := widthSignature
  Law observation := ∀ (p : ℕ) [Fact p.Prime] (T N : ℤ) [Fact (Admissible p T N)]
      (A B C D : ℕ) (_hC : 1 ≤ C) (_hD : 1 ≤ D) (_hA : C ≤ A) (_hB : D ≤ B),
    let ratio := fun k : ℕ =>
      sourceRatio p T N (p ^ k * A) (p ^ k * B)
        (observation.readout () ⟨p, C⟩ k) (p ^ k * D)
    (∀ k : ℕ, 1 ≤ k → ∃ w : R p T N,
      ratio k - ratio (k-1) = intoK p T N ((p : R p T N) ^ (3*k) * w)) ∧
    (∃ (f : ℕ → R p T N) (l : R p T N),
      (∀ k, ratio k = intoK p T N (f k)) ∧
      @Tendsto _ _ f atTop (@nhds _ (padicOrderTopology p T N) l))

section Gaussian

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance : Fact (Admissible 7 0 1) := ⟨by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change legendreSym 7 (-4) = -1
  apply (legendreSym.eq_neg_one_iff 7).2
  change ¬ IsSquare (-4 : ZMod 7)
  rintro ⟨x, hx⟩
  have hx' : x ^ 2 = -(2 : ZMod 7) ^ 2 := by
    rw [pow_two, ← hx]
    decide +kernel
  exact (by decide : ¬ (7 % 4 ≠ 3))
    (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (by decide : (2 : ZMod 7) ≠ 0) hx')⟩

private theorem baseRatio : sourceRatio 7 0 1 2 2 1 1 = 2 := by
  let root : K 7 0 1 := QuadraticAlgebra.omega
  have hden : (1 : K 7 0 1) + root ≠ 0 := by
    intro h
    have hreal := congrArg QuadraticAlgebra.re h
    simp [root] at hreal
  unfold sourceRatio
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    pow_one, Fin.val_eq_zero,
    Nat.cast_zero, zero_mul, add_zero, sub_zero, zero_add, Nat.cast_one, one_mul]
  change ((2 : K 7 0 1) + 2 * root) / ((1 : K 7 0 1) + root) = 2
  apply (div_eq_iff hden).2
  ring

private theorem erased_law : ¬ arena.Law erased := by
  intro h
  obtain ⟨w, hw⟩ := (h 7 0 1 2 2 1 1 (by decide) (by decide) (by decide) (by decide)).1
    1 (by decide)
  change sourceRatio 7 0 1 14 14 0 7 - sourceRatio 7 0 1 2 2 1 1 =
    intoK 7 0 1 ((7 : R 7 0 1) ^ 3 * w) at hw
  have hempty : sourceRatio 7 0 1 14 14 0 7 = 1 := by simp [sourceRatio]
  rw [hempty, baseRatio] at hw
  have he : (1 : R 7 0 1) - 2 = (7 : R 7 0 1) ^ 3 * w := by
    have hmap : intoK 7 0 1 ((1 : R 7 0 1) - 2) = intoK 7 0 1 ((7 : R 7 0 1) ^ 3 * w) := by
      simpa only [map_sub, map_one, map_ofNat] using hw
    apply (coordinateEquiv (0 : ℤ_[7]) (1 : ℤ_[7])).injective
    exact QuadraticAlgebra.ext
      (Subtype.coe_injective (congrArg QuadraticAlgebra.re hmap))
      (Subtype.coe_injective (congrArg QuadraticAlgebra.im hmap))
  let reduce := QuadraticAlgebra.mapRingHom (PadicInt.toZMod (p := 7))
    (-(1 : ℤ_[7])) (0 : ℤ_[7])
  let e : R 7 0 1 →+* _ :=
    reduce.comp (coordinateEquiv (0 : ℤ_[7]) (1 : ℤ_[7])).toRingHom
  have hp : (7 : ZMod 7) = 0 := by decide +kernel
  have hz : e ((7 : R 7 0 1) ^ 3 * w) = 0 := by
    rw [map_mul, map_pow, map_ofNat]
    have hzero : (7 : QuadraticAlgebra (ZMod 7)
        (PadicInt.toZMod (-(1 : ℤ_[7]))) (PadicInt.toZMod (0 : ℤ_[7]))) = 0 := by
      ext
      · exact hp
      · rfl
    rw [hzero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul]
  have hr := congrArg e he
  rw [map_sub, map_one, map_ofNat, hz] at hr
  exact (by decide +kernel : (1 : ZMod 7) - 2 ≠ 0)
    (congrArg QuadraticAlgebra.re hr)

end Gaussian

def family : Registration arena (type_of% (@conjecture64)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture64, erased, erased_law⟩
  sensitivity := sensitivity arena.Law actual erased erased_law
  dependence := by
    intro _
    refine ⟨⟨7, 1⟩, 0, 1, ?_⟩
    change (1 : ℕ) ≠ 7
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@conjecture64) (Realization widthSignature) Unit Unit where
  unitName := `CalderonRectangles.conjecture64.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.Congruence.QuadraticRectangles.CalderonRectangularCongruence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature (fun _ q k => q.1 ^ k * q.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.QuadraticRectangles.CalderonRectangularCongruence
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace OrderConvergence

open CalderonRectangles (padicOrder_tendsto_iff)

private abbrev exponentSignature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization exponentSignature :=
  realize exponentSignature (fun _ _ n => n) (fun e => nomatch e)

private def erased : Realization exponentSignature :=
  realize exponentSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := exponentSignature
  Law observation := ∀ (p : ℕ) [Fact p.Prime] (T N : ℤ) (f : ℕ → R p T N) (l : R p T N),
    @Tendsto _ _ f atTop (@nhds _ (padicOrderTopology p T N) l) ↔
      ∀ n : ℕ, ∀ᶠ k in atTop, (p : R p T N) ^ observation.readout () () n ∣ f k - l

private theorem erased_law : ¬ arena.Law erased := by
  intro h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let f : ℕ → R 7 0 1 := fun _ => 0
  have ht := (h 7 0 1 f 1).mpr (fun _ => Filter.Eventually.of_forall (fun _ => by
    change (7 : R 7 0 1) ^ 0 ∣ _
    rw [pow_zero]
    exact one_dvd _))
  obtain ⟨_, w, hw⟩ := ((padicOrder_tendsto_iff 7 0 1 f 1).mp ht 1).exists
  change (0 : R 7 0 1) - 1 = (7 : R 7 0 1) ^ 1 * w at hw
  let reduce := QuadraticAlgebra.mapRingHom (PadicInt.toZMod (p := 7))
    (-(1 : ℤ_[7])) (0 : ℤ_[7])
  let e : R 7 0 1 →+* _ :=
    reduce.comp (coordinateEquiv (0 : ℤ_[7]) (1 : ℤ_[7])).toRingHom
  have hzero : (7 : QuadraticAlgebra (ZMod 7)
      (PadicInt.toZMod (-(1 : ℤ_[7]))) (PadicInt.toZMod (0 : ℤ_[7]))) = 0 := by
    ext
    · decide +kernel
    · rfl
  have hr := congrArg e hw
  simp only [map_sub, map_zero, map_one, map_mul, pow_one, map_ofNat, hzero, zero_mul] at hr
  exact (by decide +kernel : (0 : ZMod 7) - 1 ≠ 0) (congrArg QuadraticAlgebra.re hr)

def family : Registration arena (type_of% (@padicOrder_tendsto_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@padicOrder_tendsto_iff, erased, erased_law⟩
  sensitivity := sensitivity arena.Law actual erased erased_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@padicOrder_tendsto_iff) (Realization exponentSignature) Unit Unit where
  unitName := `CalderonRectangles.padicOrder_tendsto_iff.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exponentSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.QuadraticRectangles.CalderonRectangularCongruence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderConvergence

end
end Reg.D5.S3.Arith.Congruence.QuadraticRectangles.CalderonRectangularCongruence
