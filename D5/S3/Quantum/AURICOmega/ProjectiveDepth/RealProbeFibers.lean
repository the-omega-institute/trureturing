/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/RealProbeFibers
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational representatives of the projective fibers of any nonzero real probe. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealLinearPatterns

/-!
Omega original.

Equality of signed endpoint readings is a finite system of homogeneous
linear equations in the preparation coordinates. Its complete zero pattern
has a nonzero rational representative.
-/

open scoped Quaternion
open Finset Module
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealLinearPatterns

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealProbeFibers

private theorem realify_neg (q : ℍ[ℚ]) : realify (-q) = -realify q := by
  ext <;> simp [realify]

private theorem realify_mul (p q : ℍ[ℚ]) : realify (p*q) = realify p * realify q := by
  ext <;> simp [realify, sub_eq_add_neg]

private theorem realify_star (q : ℍ[ℚ]) : realify (star q) = star (realify q) := by
  ext <;> simp [realify]

private theorem realify_one : realify (1 : ℍ[ℚ]) = 1 := by
  ext <;> simp [realify]

private abbrev Route := Side × Side

private def coordinates (R : Type*) [CommRing R] : ℍ[R] ≃ₗ[R] (Fin 4 → R) :=
  QuaternionAlgebra.linearEquivTuple (-1 : R) 0 (-1)

private def coordinateBasis (R : Type*) [CommRing R] : Basis (Fin 4) R ℍ[R] :=
  QuaternionAlgebra.basisOneIJK (-1 : R) 0 (-1)

private theorem coordinateBasis_repr (R : Type*) [CommRing R] (q : ℍ[R]) (i : Fin 4) :
    (coordinateBasis R).repr q i = coordinates R q i := rfl

private theorem coordinates_realify (q : ℍ[ℚ]) (i : Fin 4) :
    coordinates ℝ (realify q) i = (coordinates ℚ q i : ℝ) := by
  fin_cases i <;> rfl

private theorem realify_basis (i : Fin 4) :
    realify (coordinateBasis ℚ i) = coordinateBasis ℝ i := by
  apply (coordinateBasis ℝ).repr.injective
  ext j
  rw [coordinateBasis_repr, coordinates_realify, ← coordinateBasis_repr, Basis.repr_self,
    Basis.repr_self]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

private def rotateLinear {R : Type*} [CommRing R] (a b : ℍ[R]) : ℍ[R] →ₗ[R] ℍ[R] where
  toFun q := a * q * star b
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' r x := by simp

private def rationalRoute : Option Route → ℍ[ℚ] →ₗ[ℚ] ℍ[ℚ]
  | none => 0
  | some (l,r) => rotateLinear (projectiveHurwitz l) (projectiveHurwitz r)

private def realRoute : Option Route → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]
  | none => 0
  | some (l,r) => rotateLinear (realify (projectiveHurwitz l)) (realify (projectiveHurwitz r))

private theorem realify_route (a : Option Route) (q : ℍ[ℚ]) :
    realify (rationalRoute a q) = realRoute a (realify q) := by
  rcases a with _ | ⟨l,r⟩
  · ext <;> simp [rationalRoute, realRoute, realify]
  · simp [rationalRoute, realRoute, rotateLinear, realify_mul, realify_star]

private def combine {R : Type*} [CommRing R] (a b : ℍ[R] →ₗ[R] ℍ[R]) (negative : Bool) :
    ℍ[R] →ₗ[R] ℍ[R] :=
  if negative then a + b else a - b

private abbrev Comparison := Option Route × Option Route × Bool × Fin 4

private def rationalTest (c : Comparison) : ℍ[ℚ] →ₗ[ℚ] ℚ :=
  ((LinearMap.proj c.2.2.2).comp (coordinates ℚ).toLinearMap).comp
    (combine (rationalRoute c.1) (rationalRoute c.2.1) c.2.2.1)

private def realTest (c : Comparison) : ℍ[ℝ] →ₗ[ℝ] ℝ :=
  ((LinearMap.proj c.2.2.2).comp (coordinates ℝ).toLinearMap).comp
    (combine (realRoute c.1) (realRoute c.2.1) c.2.2.1)

private theorem test_coefficients (c : Comparison) (i : Fin 4) :
    (rationalTest c (coordinateBasis ℚ i) : ℝ) = realTest c (coordinateBasis ℝ i) := by
  rw [← realify_basis]
  let w := coordinateBasis ℚ i
  change (coordinates ℚ (combine (rationalRoute c.1) (rationalRoute c.2.1) c.2.2.1 w)
    c.2.2.2 : ℝ) = coordinates ℝ
      (combine (realRoute c.1) (realRoute c.2.1) c.2.2.1 (realify w)) c.2.2.2
  rw [← coordinates_realify]
  obtain ⟨a,b,negative,j⟩ := c
  have hadd (x y : ℍ[ℚ]) : realify (x+y) = realify x + realify y := by
    ext <;> simp [realify]
  have hsub (x y : ℍ[ℚ]) : realify (x-y) = realify x - realify y := by
    simpa [sub_eq_add_neg, realify_neg] using hadd x (-y)
  cases negative <;> simp [combine, hadd, hsub, realify_route]

private theorem test_from_coefficients {R : Type*} [CommRing R] (f : ℍ[R] →ₗ[R] R)
    (q : ℍ[R]) :
    (∑ i, f (coordinateBasis R i) * coordinates R q i) = f q := by
  conv_rhs => rw [← (coordinateBasis R).sum_repr q]
  simp only [map_sum, map_smul, smul_eq_mul, coordinateBasis_repr]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem comparison_zero_pattern (q : ℍ[ℝ]) :
    ∃ w : ℍ[ℚ], ∀ c : Comparison, rationalTest c w = 0 ↔ realTest c q = 0 := by
  let rows (c : Comparison) (i : Fin 4) := rationalTest c (coordinateBasis ℚ i)
  obtain ⟨v,hv⟩ := rational_real_linear_zero_pattern rows (coordinates ℝ q)
  let w := (coordinates ℚ).symm v
  refine ⟨w,fun c => ?_⟩
  have hw : coordinates ℚ w = v := (coordinates ℚ).apply_symm_apply v
  have ha : (∑ i, rows c i * v i) = rationalTest c w := by
    change (∑ i, rationalTest c (coordinateBasis ℚ i) * v i) = _
    rw [← hw, test_from_coefficients]
  have hb : (∑ i, (rows c i : ℝ) * coordinates ℝ q i) = realTest c q := by
    change (∑ i, (rationalTest c (coordinateBasis ℚ i) : ℝ) * coordinates ℝ q i) = _
    simp only [test_coefficients, test_from_coefficients]
  have hz : (∑ i, rows c i * v i) = 0 ↔
      (∑ i, (rows c i : ℝ) * coordinates ℝ q i) = 0 := hv c
  simpa only [ha,hb] using hz

private def identityRoute : Route := (.inl 0,.inl 0)

private theorem identity_rep : projectiveHurwitz (.inl 0) = 1 := by
  decide +kernel

private theorem rationalRoute_identity (q : ℍ[ℚ]) : rationalRoute (some identityRoute) q = q := by
  change projectiveHurwitz (.inl 0) * q * star (projectiveHurwitz (.inl 0)) = q
  simp [identity_rep]

private theorem realRoute_identity (q : ℍ[ℝ]) : realRoute (some identityRoute) q = q := by
  change realify (projectiveHurwitz (.inl 0)) * q * star (realify (projectiveHurwitz (.inl 0))) = q
  simp [identity_rep, realify_one]

private def signed {R : Type*} [CommRing R] (negative : Bool) (q : ℍ[R]) : ℍ[R] :=
  if negative then -q else q

private theorem combine_zero_iff {R : Type*} [CommRing R] (f g : ℍ[R] →ₗ[R] ℍ[R])
    (negative : Bool) (q : ℍ[R]) :
    combine f g negative q = 0 ↔ f q = signed negative (g q) := by
  cases negative <;> simp [combine,signed,sub_eq_zero,eq_neg_iff_add_eq_zero]

private theorem all_coordinates_zero {R : Type*} [CommRing R] (q : ℍ[R]) :
    (∀ j, coordinates R q j = 0) ↔ q = 0 := by
  constructor
  · intro h
    apply (coordinates R).injective
    rw [map_zero]
    exact funext h
  · rintro rfl j
    simp

private theorem route_equality_pattern (q : ℍ[ℝ]) (hq : q ≠ 0) :
    ∃ w : ℍ[ℚ], w ≠ 0 ∧ ∀ a b : Option Route, ∀ negative : Bool,
      rationalRoute a w = signed negative (rationalRoute b w) ↔
        realRoute a q = signed negative (realRoute b q) := by
  obtain ⟨w,hh⟩ := comparison_zero_pattern q
  have he (a b : Option Route) (negative : Bool) :
      rationalRoute a w = signed negative (rationalRoute b w) ↔
        realRoute a q = signed negative (realRoute b q) := by
    rw [← combine_zero_iff, ← combine_zero_iff, ← all_coordinates_zero, ← all_coordinates_zero]
    exact forall_congr' (fun j => hh (a,b,negative,j))
  refine ⟨w,?_ ,he⟩
  have hn := he (some identityRoute) none false
  rw [rationalRoute_identity,realRoute_identity] at hn
  change (w = 0 ↔ q = 0) at hn
  exact fun hz => hq (hn.mp hz)

/-- Every nonzero real preparation has the same fibers over the finite route space as
a nonzero rational preparation. -/
theorem real_probe_fibers_rational (q : ℍ[ℝ]) (hq : q ≠ 0) :
    ∃ w : ℍ[ℚ], w ≠ 0 ∧ ∀ a b : Route,
      rationalEndpoint a w = rationalEndpoint b w ↔ realEndpoint a q = realEndpoint b q := by
  obtain ⟨w,hw,h⟩ := route_equality_pattern q hq
  refine ⟨w,hw,fun a b => ?_⟩
  have signEq (R : Type) [CommRing R] (x y : ℍ[R]) :
      (x = y ∨ x = -y) ↔ ∃ negative, x = signed negative y := by
    constructor
    · rintro (ha | ha)
      · exact ⟨false,ha⟩
      · exact ⟨true,ha⟩
    · rintro ⟨negative,ha⟩
      cases negative
      · exact Or.inl ha
      · exact Or.inr ha
  have ratEq : rationalEndpoint a w = rationalEndpoint b w ↔
      (rationalRoute (some a) w = rationalRoute (some b) w ∨
        rationalRoute (some a) w = -rationalRoute (some b) w) :=
    ⟨Quotient.exact, Quotient.sound (s := signSetoid ℚ)⟩
  have realEq : realEndpoint a q = realEndpoint b q ↔
      (realRoute (some a) q = realRoute (some b) q ∨
        realRoute (some a) q = -realRoute (some b) q) :=
    ⟨Quotient.exact, Quotient.sound (s := signSetoid ℝ)⟩
  rw [ratEq, realEq, signEq ℚ, signEq ℝ]
  exact exists_congr (fun negative => h (some a) (some b) negative)

/-- The common right labels fix the probe line when paired with a suitable left label. -/
def realCommonGroup (q : ℍ[ℝ]) : Finset Side := by
  classical
  exact univ.filter fun r => ∃ l : Side,
    realEndpoint (l,r) q = realEndpoint identityRoute q

private theorem rational_common_fiber (q : ℍ[ℚ]) (l r : Side) :
    rationalEndpoint (l,r) q = rationalEndpoint identityRoute q ↔
      sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q) := by
  have h := probe_fiber_iff q identityRoute (l,r)
  simp only [identityRoute,identity_rep,star_one,one_mul] at h
  rw [← h,eq_comm]
  change signQuotient (probeOutput q identityRoute) = signQuotient (probeOutput q (l,r)) ↔ _
  constructor
  · intro he
    have hs : probeOutput q identityRoute = probeOutput q (l,r) ∨
        probeOutput q identityRoute = -probeOutput q (l,r) := Quotient.exact (s := signSetoid ℚ) he
    exact decide_eq_true hs
  · intro hs
    have hp : probeOutput q identityRoute = probeOutput q (l,r) ∨
        probeOutput q identityRoute = -probeOutput q (l,r) := of_decide_eq_true hs
    exact Quotient.sound (s := signSetoid ℚ) hp

/-- Matching output fibers identify the common-side labels. -/
theorem common_group_of_fibers {q : ℍ[ℝ]} {w : ℍ[ℚ]}
    (h : ∀ a b : Route, rationalEndpoint a w = rationalEndpoint b w ↔
      realEndpoint a q = realEndpoint b q) : realCommonGroup q = commonGroup w := by
  classical
  ext r
  simp only [realCommonGroup,commonGroup,mem_filter,mem_univ,true_and]
  exact exists_congr (fun l => (h (l,r) identityRoute).symm.trans (rational_common_fiber w l r))

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.RealProbeFibers
