import D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift
import Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
import Reg.Support.UniverseSingleReadout

/-! Registrations for the clocks that are not multiplicative on the attained innovations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks

open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
open _root_.D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
open _root_.Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped IntermediateField

universe u v w

/-- The form of the exceptional clock over `ℚ(√2)`, in arbitrary universes. -/
private def conj (σ : ℚ⟮√2⟯ ≃ₐ[ℚ] ℚ⟮√2⟯) : ULift.{u} ℚ⟮√2⟯ →+* ULift.{v} ℚ⟮√2⟯ :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((σ : ℚ⟮√2⟯ →+* ℚ⟮√2⟯).comp ULift.ringEquiv.toRingHom)

/-- The data of the counterexample: a square root of two that a conjugation makes negative. -/
private theorem exists_conj : ∃ (s : ℚ⟮√2⟯) (σ : ULift.{u} ℚ⟮√2⟯ →+* ULift.{v} ℚ⟮√2⟯),
    (ULift.up s : ULift.{u} ℚ⟮√2⟯) ^ 2 = 2 ∧ (0 : ULift.{u} ℚ⟮√2⟯) < ULift.up s ∧
      σ (ULift.up s) < 0 := by
  obtain ⟨s, σ, h1, h2, -⟩ := signClock_sqrt_two (ι := Fin 3) (i₀ := 0) (i := 1) (j := 2)
    (by decide) (by decide) (by decide)
  have h3 : (0 : ℚ⟮√2⟯) < s := by
    change ((0 : ℚ⟮√2⟯) : ℝ) < (s : ℝ)
    rw [h1]
    simp
  refine ⟨s, conj σ, ULift.ext (Subtype.ext ?_), h3, ?_⟩
  · change (s : ℝ) ^ 2 = 2
    rw [h1]
    norm_num
  · change σ s < 0
    rw [h2]
    exact neg_neg_of_pos h3

/-- Three distinct indices. -/
private abbrev I := ULift.{w} (Fin 3)

private theorem ne10 : (ULift.up 1 : I.{w}) ≠ ULift.up 0 := fun h => by
  simpa using congrArg ULift.down h

private theorem ne20 : (ULift.up 2 : I.{w}) ≠ ULift.up 0 := fun h => by
  simpa using congrArg ULift.down h

private theorem ne12 : (ULift.up 1 : I.{w}) ≠ ULift.up 2 := fun h => by
  simpa using congrArg ULift.down h

/-! ### The odd-valuation clock counts vectors -/

namespace OddCount

private abbrev sig : Signature :=
  signature (ℕ)
    (fun _ => List (Fin 3 → ℚ)) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ p L => clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock p) L)
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ (p : ℕ) [Fact p.Prime] (_ : p % 4 = 3) {L : List (Fin 3 → ℚ)}
      (_ : Admissible ℚ ![1, 0, 0] L),
      r.readout () p L = ((L.countP fun x => Odd (padicValRat p (x ⬝ᵥ x)) : ℕ) : ℤ) ∧
        ∀ L' : List (Fin 3 → ℚ), L.Perm L' →
          clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock p) L =
            clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock p) L'

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h1 := (h 3 rfl oddClock_three_not_function_of_gramRatio.1).1
  change (-1 : ℤ) = ((_ : ℕ) : ℤ) at h1
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  have h := oddClock_three_not_function_of_gramRatio
  refine ⟨3, [![1, 1, 1], ![1, 1, -1]], [![0, 1, 0], ![2, 1, 2]], fun h1 => ?_⟩
  exact two_ne_zero (h.2.2.2.2.1.symm.trans (Eq.trans h1 h.2.2.2.2.2.1))

private abbrev statement : Prop := type_of% @oddClock_eq_countP

def source : Registration arena statement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oddClock_eq_countP, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oddClock_eq_countP) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.oddClock_eq_countP.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.OddCount.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p L => clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock p) L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OddCount

/-! ### Two lists with the same Gram ratio and different totals -/

namespace OddValues

private abbrev sig : Signature :=
  signature (Unit)
    (fun _ => List (Fin 3 → ℚ)) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ _ L => clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock 3) L)
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    let o : Fin 3 → ℚ := ![1, 0, 0]
    let L₁ : List (Fin 3 → ℚ) := [![1, 1, 1], ![1, 1, -1]]
    let L₂ : List (Fin 3 → ℚ) := [![0, 1, 0], ![2, 1, 2]]
    Admissible ℚ o L₁ ∧ Admissible ℚ o L₂ ∧
    gramRatio (dotProductBilin ℚ ℚ) o L₁ = 4 / 9 ∧ gramRatio (dotProductBilin ℚ ℚ) o L₂ = 4 / 9 ∧
    r.readout () () L₁ = 2 ∧
    clock (dotProductBilin ℚ ℚ) o (oddClock 3) L₂ = 0 ∧
    2 / 3 ∈ attained (dotProductBilin ℚ ℚ) o ∧ 2 / 3 * (2 / 3) ∈ attained (dotProductBilin ℚ ℚ) o ∧
    oddClock 3 (2 / 3 * (2 / 3)) - oddClock 3 1 ≠
      (oddClock 3 (2 / 3) - oddClock 3 1) + (oddClock 3 (2 / 3) - oddClock 3 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : (0 : ℤ) = 2 := h.2.2.2.2.1
  exact absurd h1 (by norm_num)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  have h := oddClock_three_not_function_of_gramRatio
  refine ⟨(), [![1, 1, 1], ![1, 1, -1]], [![0, 1, 0], ![2, 1, 2]], fun h1 => ?_⟩
  exact two_ne_zero (h.2.2.2.2.1.symm.trans (Eq.trans h1 h.2.2.2.2.2.1))

private abbrev statement : Prop := type_of% @oddClock_three_not_function_of_gramRatio

def source : Registration arena statement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oddClock_three_not_function_of_gramRatio, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oddClock_three_not_function_of_gramRatio) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.oddClock_three_not_function_of_gramRatio.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.OddValues.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ L => clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock 3) L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OddValues

/-! ### The sign clock counts vectors -/

namespace SignCount

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ F : Type v, Σ ι : Type w, Σ _ : Field K, Σ _ : Field F,
    Σ _ : LinearOrder F,
    Σ _ : K →+* F, Σ _ : K, ι)
    (fun ⟨K, _, ι, x3, _, _, _, _, _⟩ => letI := x3; List (ι →₀ K)) (fun _ => ℤ)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ ⟨K, _, _, x3, x4, x5, x6, x7, x8⟩ L =>
      letI := x3; letI := x4; letI := x5; clock (weightedForm x7 x8) (Finsupp.single x8 1) (fun t
      : K => if x6 t < 0 then (1 : ℤ) else 0) L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law r :=
    ∀ {K : Type u} {F : Type v} {ι : Type w} [a : Field K] [b : Field F] [LinearOrder K]
      [IsStrictOrderedRing K] [c : LinearOrder F] [IsStrictOrderedRing F] (σ : K →+* F) {d : K}
      (_ : 0 < d) (_ : σ d < 0) (i₀ : ι) {L : List (ι →₀ K)}
      (_ : Admissible K (Finsupp.single i₀ 1) L),
      let o : ι →₀ K := Finsupp.single i₀ 1
      let f : K → ℤ := fun t => if σ t < 0 then 1 else 0
      r.readout () ⟨K, F, ι, a, b, c, σ, d, i₀⟩ L =
          ((L.countP fun x => 0 < σ (weightedForm d i₀ x x) : ℕ) : ℤ) ∧
        ∀ L' : List (ι →₀ K), L.Perm L' →
          clock (weightedForm d i₀) o f L = clock (weightedForm d i₀) o f L'

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  obtain ⟨s, σ, h1, h2, h3⟩ := exists_conj.{u, v}
  have h4 := signClock_not_function_of_gramRatio σ h1 h2 h3 ne10.{w} ne20 ne12
  have h5 := (h σ h2 h3 (ULift.up 0) h4.2.1).1
  change (-1 : ℤ) = ((_ : ℕ) : ℤ) at h5
  omega

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  obtain ⟨s, σ, h1, h2, h3⟩ := exists_conj.{u, v}
  have h := signClock_not_function_of_gramRatio σ h1 h2 h3 ne10.{w} ne20 ne12
  refine ⟨⟨ULift.{u} ℚ⟮√2⟯, ULift.{v} ℚ⟮√2⟯, I.{w}, inferInstance, inferInstance, inferInstance, σ,
    ULift.up s, ULift.up 0⟩,
    [Finsupp.single (ULift.up 0) 2 + Finsupp.single (ULift.up 1) 1,
      Finsupp.single (ULift.up 0) 2 + Finsupp.single (ULift.up 2) 1],
    [Finsupp.single (ULift.up 2) 1, Finsupp.single (ULift.up 0) (2 * ULift.up s) +
      Finsupp.single (ULift.up 1) 1 + Finsupp.single (ULift.up 2) (2 * ULift.up s)], fun h4 => ?_⟩
  exact two_ne_zero (h.2.2.2.2.2.1.symm.trans (Eq.trans h4 h.2.2.2.2.2.2.1))

private abbrev statement : Prop := type_of% @signClock_eq_countP.{u, v, w}

def source : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signClock_eq_countP.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signClock_eq_countP.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.signClock_eq_countP.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.SignCount.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v, w} (fun _ ⟨K, _, _, x3, x4, x5, x6, x7, x8⟩ L =>
      letI := x3; letI := x4; letI := x5; clock (weightedForm x7 x8) (Finsupp.single x8 1) (fun t
      : K => if x6 t < 0 then (1 : ℤ) else 0) L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
    definition := none
    coordinates := #[0, 1, 2, 9, 10, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
          "fn", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SignCount

/-! ### The sign clock on two lists with the same Gram ratio -/

namespace SignValues

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ F : Type v, Σ ι : Type w, Σ _ : Field K, Σ _ : Field F,
    Σ _ : LinearOrder F,
    Σ _ : K →+* F, Σ _ : K, ι)
    (fun ⟨K, _, ι, x3, _, _, _, _, _⟩ => letI := x3; List (ι →₀ K)) (fun _ => ℤ)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ ⟨K, _, _, x3, x4, x5, x6, x7, x8⟩ L =>
      letI := x3; letI := x4; letI := x5; clock (weightedForm x7 x8) (Finsupp.single x8 1) (fun t
      : K => if x6 t < 0 then (1 : ℤ) else 0) L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law r :=
    ∀ {K : Type u} {F : Type v} {ι : Type w} [a : Field K] [b : Field F] [LinearOrder K]
      [IsStrictOrderedRing K] [c : LinearOrder F] [IsStrictOrderedRing F] (σ : K →+* F) {s : K}
      (_ : s ^ 2 = 2) (_ : 0 < s) (_ : σ s < 0) {i₀ i j : ι} (_ : i ≠ i₀) (_ : j ≠ i₀) (_ : i ≠ j),
      let e : ι → K → ι →₀ K := Finsupp.single
      let f : K → ℤ := fun t => if σ t < 0 then 1 else 0
      let L₁ : List (ι →₀ K) := [e i₀ 2 + e i 1, e i₀ 2 + e j 1]
      let L₂ : List (ι →₀ K) := [e j 1, e i₀ (2 * s) + e i 1 + e j (2 * s)]
      let a' : K := s / (4 + s)
      a' * a' = 1 / (9 + 4 * s) ∧ Admissible K (e i₀ 1) L₁ ∧ Admissible K (e i₀ 1) L₂ ∧
      gramRatio (weightedForm s i₀) (e i₀ 1) L₁ = a' * a' ∧
      gramRatio (weightedForm s i₀) (e i₀ 1) L₂ = a' * a' ∧
      r.readout () ⟨K, F, ι, a, b, c, σ, s, i₀⟩ L₁ = 2 ∧
      clock (weightedForm s i₀) (e i₀ 1) f L₂ = 0 ∧
      a' ∈ attained (weightedForm s i₀) (e i₀ 1) ∧
      a' * a' ∈ attained (weightedForm s i₀) (e i₀ 1) ∧
      f (a' * a') - f 1 ≠ (f a' - f 1) + (f a' - f 1)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  obtain ⟨s, σ, h1, h2, h3⟩ := exists_conj.{u, v}
  have h4 := h σ h1 h2 h3 ne10.{w} ne20 ne12
  have h5 : (0 : ℤ) = 2 := h4.2.2.2.2.2.1
  exact absurd h5 (by norm_num)

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  obtain ⟨s, σ, h1, h2, h3⟩ := exists_conj.{u, v}
  have h := signClock_not_function_of_gramRatio σ h1 h2 h3 ne10.{w} ne20 ne12
  refine ⟨⟨ULift.{u} ℚ⟮√2⟯, ULift.{v} ℚ⟮√2⟯, I.{w}, inferInstance, inferInstance, inferInstance, σ,
    ULift.up s, ULift.up 0⟩,
    [Finsupp.single (ULift.up 0) 2 + Finsupp.single (ULift.up 1) 1,
      Finsupp.single (ULift.up 0) 2 + Finsupp.single (ULift.up 2) 1],
    [Finsupp.single (ULift.up 2) 1, Finsupp.single (ULift.up 0) (2 * ULift.up s) +
      Finsupp.single (ULift.up 1) 1 + Finsupp.single (ULift.up 2) (2 * ULift.up s)], fun h4 => ?_⟩
  exact two_ne_zero (h.2.2.2.2.2.1.symm.trans (Eq.trans h4 h.2.2.2.2.2.2.1))

private abbrev statement : Prop := type_of% @signClock_not_function_of_gramRatio.{u, v, w}

def source : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signClock_not_function_of_gramRatio.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signClock_not_function_of_gramRatio.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.signClock_not_function_of_gramRatio.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.SignValues.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v, w} (fun _ ⟨K, _, _, x3, x4, x5, x6, x7, x8⟩ L =>
      letI := x3; letI := x4; letI := x5; clock (weightedForm x7 x8) (Finsupp.single x8 1) (fun t
      : K => if x6 t < 0 then (1 : ℤ) else 0) L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
    definition := none
    coordinates := #[0, 1, 2, 9, 10, 14]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "fn",
          "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SignValues

/-! ### The sign clock over the field of the square root of two -/

namespace SqrtTwo

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : ι, Σ _ : ℚ⟮√2⟯, ℚ⟮√2⟯ ≃ₐ[ℚ] ℚ⟮√2⟯)
    (fun p => List (p.1 →₀ ℚ⟮√2⟯)) (fun _ => ℤ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨_, x1, x2, x3⟩ L =>
      clock (weightedForm x2 x1) (Finsupp.single x1 1) (fun t => if x3 t < 0 then (1 : ℤ) else 0)
      L)
    (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {ι : Type u} {i₀ i j : ι} (_ : i ≠ i₀) (_ : j ≠ i₀) (_ : i ≠ j),
      ∃ (s : ℚ⟮√2⟯) (σ : ℚ⟮√2⟯ ≃ₐ[ℚ] ℚ⟮√2⟯), (s : ℝ) = √2 ∧ σ s = -s ∧
        let B := weightedForm s i₀
        let o : ι →₀ ℚ⟮√2⟯ := Finsupp.single i₀ 1
        let f : ℚ⟮√2⟯ → ℤ := fun t => if σ t < 0 then 1 else 0
        (∀ L : List (ι →₀ ℚ⟮√2⟯), Admissible ℚ⟮√2⟯ o L →
          r.readout () ⟨ι, i₀, s, σ⟩ L = ((L.countP fun x => 0 < σ (B x x) : ℕ) : ℤ)) ∧
        (∀ L L' : List (ι →₀ ℚ⟮√2⟯), Admissible ℚ⟮√2⟯ o L → L.Perm L' →
          clock B o f L = clock B o f L') ∧
        (∃ L L' : List (ι →₀ ℚ⟮√2⟯), Admissible ℚ⟮√2⟯ o L ∧ Admissible ℚ⟮√2⟯ o L' ∧
          L.length = 2 ∧ L'.length = 2 ∧ gramRatio B o L = gramRatio B o L' ∧
          clock B o f L = 2 ∧ clock B o f L' = 0) ∧
        ∃ a ∈ attained B o, a * a ∈ attained B o ∧
          f (a * a) - f 1 ≠ (f a - f 1) + (f a - f 1)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨s, σ, -, -, h1, -, ⟨L, _, h2, -⟩, -⟩ := h ne10.{u} ne20 ne12
  have h3 := h1 L h2
  change (-1 : ℤ) = ((_ : ℕ) : ℤ) at h3
  omega

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  obtain ⟨s, σ, -, -, -, -, ⟨L, L', -, -, -, -, -, h1, h2⟩, -⟩ :=
    signClock_sqrt_two ne10.{u} ne20 ne12
  exact ⟨⟨I.{u}, ULift.up 0, s, σ⟩, L, L', fun h => two_ne_zero (h1.symm.trans (h.trans h2))⟩

private abbrev statement : Prop := type_of% @signClock_sqrt_two.{u}

def source : Registration arena.{u} statement.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signClock_sqrt_two.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signClock_sqrt_two.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.signClock_sqrt_two.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks.SqrtTwo.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ ⟨_, x1, x2, x3⟩ L =>
      clock (weightedForm x2 x1) (Finsupp.single x1 1) (fun t => if x3 t < 0 then (1 : ℤ) else 0)
      L)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
    definition := none
    coordinates := #[0, 1, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
          "body", "arg", "arg", "body", "body", "body", "fn", "arg", "body", "body", "fn",
          "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SqrtTwo

end Reg.D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
