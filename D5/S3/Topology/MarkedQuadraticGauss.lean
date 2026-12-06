/- GID: D5/S3/Topology/MarkedQuadraticGauss
   generality: G
   mirror-B: none(waiver:finite-quadratic-gauss-infrastructure)
   mirror-E: none(waiver:finite-quadratic-gauss-infrastructure)
   anchors: []
   utility: none
   digest: Nondegenerate finite quadratic phases have nonzero Gauss responses and exact marked twist ambiguity. -/
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A field-valued finite quadratic Gauss interface. This is the algebraic core of
the marked Pin-minus response problem, not a construction of Pin structures,
a proof of Brown's bordism theorem, or a Pfaffian realization.

The square-root normalization of a complex Gauss sum cancels from response
ratios and equality comparisons. Nondegeneracy and characteristic zero remain
explicit. No norm-one or eighth-root statement is asserted here.
-/

namespace D5.S3.Topology.MarkedQuadraticGauss

open scoped BigOperators

variable {H K : Type*} [AddCommGroup H] [Fintype H] [Field K] [CharZero K]

/-- A nonvanishing quadratic phase with a specified character-valued polar form. -/
structure QuadraticPhase (B : H → AddChar H K) where
  value : H → K
  nonzero : ∀ x, value x ≠ 0
  quadratic : ∀ x y, value (x + y) = value x * value y * B x y

instance {B : H → AddChar H K} : CoeFun (QuadraticPhase B) (fun _ => H → K) :=
  ⟨QuadraticPhase.value⟩

variable {B : H → AddChar H K}

private theorem phase_zero (q : QuadraticPhase B) : q 0 = 1 := by
  have h := q.quadratic 0 0
  simp only [zero_add, AddChar.map_zero_eq_one, mul_one] at h
  exact mul_left_cancel₀ (q.nonzero 0) (by simpa using h.symm)

private theorem character_nonzero (χ : AddChar H K) (x : H) : χ x ≠ 0 := by
  intro h
  have e := χ.map_add_eq_mul x (-x)
  simp only [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at e
  exact one_ne_zero e

/-- Absolute response, before the common positive square-root normalization. -/
def response (q : QuadraticPhase B) (a : H) : K := ∑ x, q x * B a x

/-- Response relative to the zero-background Gauss value. -/
def normalizedResponse (q : QuadraticPhase B) (a : H) : K :=
  response q a / response q 0

private theorem response_zero (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x) : response q 0 = ∑ x, q x := by
  apply Finset.sum_congr rfl
  intro x _
  rw [hs, AddChar.map_zero_eq_one, mul_one]

/-- Completing the square transports the marked response to the baseline. -/
theorem response_mul_phase (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x) (a : H) :
    response q a * q a = response q 0 := by
  rw [response_zero q hs]
  calc
    response q a * q a = ∑ x, q (x + a) := by
      rw [response, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [q.quadratic, hs a x]
      ring
    _ = ∑ x, q x :=
      Fintype.sum_equiv (Equiv.addRight a) (fun x => q (x + a)) q (fun _ => rfl)

/-- Nondegenerate finite quadratic phases have a nonzero Gauss baseline.
The proof sums every background response, then uses character orthogonality. -/
theorem response_ne_zero (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x)
    (hnd : ∀ x, x ≠ 0 → B x ≠ 0) (a : H) : response q a ≠ 0 := by
  classical
  have hB0 : B 0 = 0 := by
    ext x
    simpa using hs 0 x
  have horth (x : H) : (∑ a, B a x) = if x = 0 then (Fintype.card H : K) else 0 := by
    calc
      (∑ a, B a x) = ∑ a, B x a :=
        Finset.sum_congr rfl (fun a _ => hs a x)
      _ = _ := by
        rw [AddChar.sum_eq_ite]
        by_cases hx : x = 0
        · subst x
          simp [hB0]
        · simp [hx, hnd x hx]
  have htotal : (∑ a, response q a) = (Fintype.card H : K) := by
    simp only [response]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, horth]
    simp [mul_ite, phase_zero q]
  have hbaseline : response q 0 ≠ 0 := by
    intro hz
    have hall (x : H) : response q x = 0 := by
      have hx := response_mul_phase q hs x
      rw [hz] at hx
      exact (mul_eq_zero.mp hx).resolve_right (q.nonzero x)
    have hc : (Fintype.card H : K) = 0 := by
      rw [← htotal]
      simp [hall]
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hc
  intro ha
  apply hbaseline
  rw [← response_mul_phase q hs a, ha, zero_mul]

/-- Multiplication by a character preserves the same polar form. -/
def twist (q : QuadraticPhase B) (χ : AddChar H K) : QuadraticPhase B where
  value x := q x * χ x
  nonzero x := mul_ne_zero (q.nonzero x) (character_nonzero χ x)
  quadratic x y := by
    rw [q.quadratic, AddChar.map_add_eq_mul]
    ring

/-- The normalized response is the reciprocal of the quadratic phase. -/
theorem normalizedResponse_eq (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x)
    (hnd : ∀ x, x ≠ 0 → B x ≠ 0) (a : H) :
    normalizedResponse q a = (q a)⁻¹ := by
  unfold normalizedResponse
  have h := response_mul_phase q hs a
  have h0 := response_ne_zero q hs hnd 0
  apply (div_eq_iff h0).2
  calc
    response q a = (response q a * q a) * (q a)⁻¹ := by
      field_simp [q.nonzero a]
    _ = (q a)⁻¹ * response q 0 := by rw [h]; ring

/-- Exact partial normalized ambiguity: a twist is invisible precisely where
its character is trivial. This does not assert the corresponding absolute law. -/
theorem normalized_twist_iff (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x)
    (hnd : ∀ x, x ≠ 0 → B x ≠ 0)
    (χ : AddChar H K) (P : Set H) :
    (∀ a ∈ P, normalizedResponse (twist q χ) a = normalizedResponse q a) ↔
      ∀ a ∈ P, χ a = 1 := by
  constructor
  · intro h a ha
    have e := h a ha
    rw [normalizedResponse_eq _ hs hnd, normalizedResponse_eq _ hs hnd] at e
    have e' : q a * χ a = q a := inv_injective e
    exact mul_left_cancel₀ (q.nonzero a) (by simpa using e')
  · intro h a ha
    rw [normalizedResponse_eq _ hs hnd, normalizedResponse_eq _ hs hnd]
    change (q a * χ a)⁻¹ = (q a)⁻¹
    rw [h a ha, mul_one]

/-- Exact absolute ambiguity for a polar-character twist. The baseline phase
condition is retained, including when the probe set is empty. -/
theorem absolute_twist_iff (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x)
    (hnd : ∀ x, x ≠ 0 → B x ≠ 0) (t : H) (P : Set H) :
    (∀ a ∈ P, response (twist q (B t)) a = response q a) ↔
      ∀ a ∈ P, q t * B a t = 1 := by
  have hshift (a : H) : response (twist q (B t)) a = response q (a + t) := by
    apply Finset.sum_congr rfl
    intro x _
    change (q x * B t x) * B a x = q x * B (a + t) x
    rw [hs (a + t) x, AddChar.map_add_eq_mul, hs x a, hs x t]
    ring
  have htransport (a : H) :
      response (twist q (B t)) a * (q t * B a t) = response q a := by
    apply mul_right_cancel₀ (q.nonzero a)
    calc
      (response (twist q (B t)) a * (q t * B a t)) * q a =
          response q (a + t) * q (a + t) := by
            rw [hshift, q.quadratic]
            ring
      _ = response q a * q a := by
        rw [response_mul_phase q hs, response_mul_phase q hs]
  constructor
  · intro h a ha
    have e := htransport a
    rw [h a ha] at e
    exact mul_left_cancel₀ (response_ne_zero q hs hnd a) (by simpa using e)
  · intro h a ha
    have e := htransport a
    simpa [h a ha] using e

end D5.S3.Topology.MarkedQuadraticGauss
