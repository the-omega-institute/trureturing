/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/ExactRationalRecurrence
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/ExactRationalRecurrence
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Exact recurrence order for odd-distance Toeplitz determinants over rational functions. -/

import D5.S3.LinearAlgebra.Matrix.Toeplitz.DaySignedEnvelope
import D5.S3.LinearAlgebra.Matrix.Toeplitz.ReciprocalModes
import D5.S3.LinearAlgebra.Matrix.Toeplitz.RecurrenceTheory

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open Finset Polynomial
open scoped Polynomial

namespace EulerianToeplitz

/-- The literal determinant with the diagonal parameter left polynomial. -/
private noncomputable def distanceDetPolynomial (p n : ℕ) : ℚ[X] :=
  (Matrix.of fun i j : Fin n =>
    if i = j then X else (((i : ℤ) - (j : ℤ)).natAbs : ℚ[X]) ^ p).det

private theorem map_distanceDetPolynomial {L : Type*} [Field L] (f : ℚ[X] →+* L) (p n : ℕ) :
    f (distanceDetPolynomial p n) = originalDet p n (f X) := by
  rw [distanceDetPolynomial, RingHom.map_det, originalDet]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem eval₂_distanceDetPolynomial {L : Type*} [Field L]
    (f : ℚ →+* L) (x : L) (p n : ℕ) :
    (distanceDetPolynomial p n).eval₂ f x = originalDet p n x := by
  change eval₂RingHom f x (distanceDetPolynomial p n) = _
  simpa only [coe_eval₂RingHom, eval₂_X] using
    map_distanceDetPolynomial (eval₂RingHom f x) p n

private theorem algebraMap_distanceDetPolynomial (p n : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (distanceDetPolynomial p n) =
      originalDet p n RatFunc.X := by
  rw [map_distanceDetPolynomial, RatFunc.algebraMap_X]

/-- The least eventual order for odd exponent `2*m-1`. -/
def oddDistanceOrder (m : ℕ) : ℕ := ((2*m*m+1)*3^m+1)/2

private theorem infinite_transcendental_Ioo {ε : ℝ} (hε : 0 < ε) :
    {x ∈ Set.Ioo (0 : ℝ) ε | Transcendental ℚ x}.Infinite := by
  intro hfinite
  have hsub : Set.Ioo (0 : ℝ) ε ⊆
      {x ∈ Set.Ioo (0 : ℝ) ε | Transcendental ℚ x} ∪ {x : ℝ | IsAlgebraic ℚ x} := by
    intro x hx
    by_cases halg : IsAlgebraic ℚ x
    · exact Or.inr halg
    · exact Or.inl ⟨hx, halg⟩
  exact (not_le_of_gt hε) (Cardinal.Real.Ioo_countable_iff.mp
    ((hfinite.countable.union (Algebraic.countable ℚ ℝ)).mono hsub))

private theorem scalar_exact_order_on_interval (m : ℕ) (hm : 0 < m) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Set.Ioo 0 ε, Transcendental ℚ x →
      (∃ R : LinearRecurrence ℂ, R.order = oddDistanceOrder m ∧
        R.IsSolution (fun n => originalDet (2*m-1) n (x : ℂ))) ∧
      (∀ (R : LinearRecurrence ℂ) (N : ℕ),
        R.IsSolution (fun n => originalDet (2*m-1) (N+n) (x : ℂ)) →
        oddDistanceOrder m ≤ R.order) := by
  classical
  obtain ⟨ε, hε, henvelope⟩ := exists_small_pos_signedEnvelope m hm
  refine ⟨ε, hε, fun x hx htrans => ?_⟩
  obtain ⟨q, hq, hneg, hrev, hroots, Q, hdeg, hnz, hseq⟩ := henvelope x hx
  have hrealRoots (i : Fin (m + m)) : (distantFactor (2*m-2) x).IsRoot (q i) := by
    apply (Polynomial.isRoot_map_iff Complex.ofRealHom.injective).mp
    rw [distantFactor_map]
    exact hroots i
  have hproducts := (distantFactor_mode_bases_injective (m := m) (k := 2*m-2)
    (by omega) htrans hx.1 q hq hrealRoots hneg).2
  let b (s : ReciprocalSelection.SignedLabel m) := ReciprocalSelection.signedNumericBase (x : ℂ) (fun i => (q i : ℂ)) s
  have hinjReal := ReciprocalSelection.signedNumericBase_injective (fun i => (hneg i).ne)
    hrev hproducts
  have hbaseInj : Function.Injective b := by
    intro s t h
    apply hinjReal
    apply Complex.ofRealHom.injective
    rw [ReciprocalSelection.map_signedNumericBase, ReciprocalSelection.map_signedNumericBase]
    exact h
  have hp (s : ReciprocalSelection.SignedLabel m) : Q s ≠ 0 := (hdeg s).2
  have hdegree (s : ReciprocalSelection.SignedLabel m) :
      (Q s).natDegree = ReciprocalSelection.maxDegree m
        ((ReciprocalSelection.lowerOnly s).card + (ReciprocalSelection.upperOnly s).card) :=
    (hdeg s).1
  have hsum : (∑ s, ((Q s).natDegree + 1)) = oddDistanceOrder m := by
    simp_rw [hdegree]
    exact ReciprocalSelection.sum_multiplicities m
  have hsolution (n : ℕ) (_ : n ≥ 0) :
      originalDet (2*m-1) n (x : ℂ) = PolynomialExponentialRecurrence.modeSum b Q n := by
    rw [hseq n]
    symm
    simp only [PolynomialExponentialRecurrence.modeSum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  obtain ⟨⟨R, _, horder, hR⟩, hlower⟩ :=
    PolynomialExponentialRecurrence.least_eventual_recurrence_order b hbaseInj
      hnz Q hp _ 0 hsolution
  exact ⟨⟨R, horder.trans hsum, by simpa only [Nat.zero_add] using hR⟩,
    fun R N hR => hsum ▸ hlower R N hR⟩

private theorem exists_parameter_embedding (x : ℝ) (hx : Transcendental ℚ x) :
    ∃ f : RatFunc ℚ →+* ℂ, f RatFunc.X = (x : ℂ) := by
  let ev := (aeval (R := ℚ) x).toRingHom
  have hev : Function.Injective ev := transcendental_iff_injective.mp hx
  let f : RatFunc ℚ →+* ℝ := IsFractionRing.lift (g := ev) hev
  refine ⟨Complex.ofRealHom.comp f, congrArg Complex.ofReal ?_⟩
  rw [← RatFunc.algebraMap_X]
  exact (IsFractionRing.lift_algebraMap hev _).trans (aeval_X (R := ℚ) x)

/-- The literal odd-distance Toeplitz determinants over `ℚ(x)` satisfy a
recurrence of order `oddDistanceOrder m` from size zero. Every recurrence
valid on any tail over the same field has at least that order. -/
theorem result (m : ℕ) (hm : 0 < m) :
    (∃ E : LinearRecurrence (RatFunc ℚ), E.order = oddDistanceOrder m ∧
      E.IsSolution (fun n => originalDet (2*m-1) n RatFunc.X)) ∧
    (∀ (E : LinearRecurrence (RatFunc ℚ)) (N : ℕ),
      E.IsSolution (fun n => originalDet (2*m-1) (N+n) RatFunc.X) →
      oddDistanceOrder m ≤ E.order) := by
  obtain ⟨ε, hε, hscalar⟩ := scalar_exact_order_on_interval m hm
  let G := {x ∈ Set.Ioo (0 : ℝ) ε | Transcendental ℚ x}
  have hG : G.Infinite := infinite_transcendental_Ioo hε
  constructor
  · obtain ⟨x, hx, htrans⟩ := hG.nonempty
    obtain ⟨f, hf⟩ := exists_parameter_embedding x htrans
    have heval (n : ℕ) :
        f (originalDet (2*m-1) n RatFunc.X) = originalDet (2*m-1) n (x : ℂ) := by
      rw [← algebraMap_distanceDetPolynomial]
      change (f.comp (algebraMap ℚ[X] (RatFunc ℚ))) (distanceDetPolynomial (2*m-1) n) = _
      rw [map_distanceDetPolynomial, RingHom.comp_apply, RatFunc.algebraMap_X, hf]
    obtain ⟨R, horder, hR⟩ := (hscalar x hx htrans).1
    have hmap : R.IsSolution (fun n => f (originalDet (2*m-1) n RatFunc.X)) := by
      simpa only [heval] using hR
    obtain ⟨E, hE, hsol⟩ := LinearRecurrence.exists_isSolution_of_map f _ R hmap
    exact ⟨E, hE.trans horder, hsol⟩
  · intro E N hE
    refine RationalRecurrenceSpecialization.order_lower_bound (algebraMap ℚ ℂ)
      (distanceDetPolynomial (2*m-1)) (Complex.ofReal '' G)
      (hG.image Complex.ofReal_injective.injOn) (oddDistanceOrder m) ?_ E N ?_
    · rintro _ ⟨x, hx, rfl⟩ R M hR
      apply (hscalar x hx.1 hx.2).2 R M
      simpa only [eval₂_distanceDetPolynomial] using hR
    · simpa only [algebraMap_distanceDetPolynomial] using hE

end EulerianToeplitz

end
