/- GID: D5/S3/Combinatorics/MeshPattern/GaoDistributions
   generality: I
   mirror-B: D5/B/S3/Combinatorics/MeshPattern/GaoDistributions
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Evaluate the exact bivariate coefficients of separable mesh distributions. -/

/- Four-slot audit disposition: https://github.com/the-omega-institute/trureturing/issues/39907. -/

import D5.S3.Combinatorics.MeshPattern.ConcreteMarkingStates

/-!
# Coefficients of the registered mesh distributions

The masks are the increasing representatives in Gao, Kitaev, Li and Li,
arXiv:2610.08865v1, Tables 3–5. S105 is a literature comparison.
-/

namespace GaoConcreteMarkingStates

open D5.S1.Words.Patterns.Separable.CutFactorization (Avoider)
open D5.S1.Words.Patterns.Separable.MinimumCutKernel (identityAvoider)
open D5.S3.Combinatorics.MeshPattern.SeparableHistogram
open D5.S3.Combinatorics.MeshPattern.Class69InvolutionRefutation (occ)
open scoped BigOperators

set_option autoImplicit false

abbrev Vector := Q → ℕ

/-- The finite degree-mass domains from the recurrence, with no states at size zero. -/
def registeredDomain (n : ℕ) : Finset Vector :=
  if n = 0 then ∅ else vectorDomain degree n

/-- Exactly the registered degree totals characterize the positive-size domain. -/
theorem registeredDomain_spec {n : ℕ} (hn : 0 < n) (z : Vector) :
    z ∈ registeredDomain n ↔
      z q₀ = 1 ∧ degreeMass degree z 1 = n ∧ degreeMass degree z 2 = n.choose 2 := by
  have degreeZero : degreeMass degree z 0 = z q₀ := by
    unfold degreeMass
    rw [Finset.sum_eq_single q₀]
    · rfl
    · intro q _ different
      rcases q with ⟨⟨⟩⟩ | (_ | _)
      · exact (different rfl).elim
      · rfl
      · rfl
    · simp
  have totals : z ∈ vectorDomain degree n ↔
      ∀ d : Fin 3, degreeMass degree z d = n.choose d := by
    simp only [vectorDomain, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have bound (q : Q) : z q ≤ n.choose (degree q) := by
      rw [← h ⟨degree q, Nat.lt_succ_of_le (degree_le q)⟩]
      simpa [degreeMass] using
        (Finset.single_le_sum
          (f := fun a => if degree a = degree q then z a else 0)
          (fun a _ => Nat.zero_le _) (Finset.mem_univ q))
    exact ⟨fun q => ⟨z q, Nat.lt_succ_of_le (bound q)⟩, rfl⟩
  rw [registeredDomain, ite_eq_right (Nat.ne_of_gt hn), totals]
  constructor
  · intro h
    exact ⟨by simpa [degreeZero] using h 0, by simpa using h 1, h 2⟩
  · rintro ⟨h₀, h₁, h₂⟩ d
    fin_cases d
    · simpa [degreeZero] using h₀
    · simpa using h₁
    · exact h₂

def initialVector : Vector :=
  fun q => (if q₀ = q then 1 else 0) + (if qStar = q then 1 else 0)

def system : VectorSystem Vector :=
  markingVectorSystem degree initialVector transition

def readout (R : Finset (ℕ × ℕ)) : Vector → ℕ :=
  maskReadout (meshAccept increasingPair occupied R)

/-- The generic recurrence calls the vector domain only at positive child sizes. -/
theorem signedHistogram_registered (n : ℕ) (sign : Bool) (z : Vector) :
    signedHistogram system n sign z =
      ∑ cut : ↥(Finset.Ioo 0 n), ∑ u ∈ registeredDomain cut.val,
        ∑ v ∈ registeredDomain (n - cut.val),
          if vectorConvolution (transition sign) u v = z then
            (singletonHistogram system cut.val u + signedHistogram system cut.val (!sign) u) *
              histogram system (n - cut.val) v
          else 0 := by
  rw [signedHistogram.eq_def]
  apply Finset.sum_congr rfl
  intro cut _
  have bounds := Finset.mem_Ioo.mp cut.property
  have left : cut.val ≠ 0 := by omega
  have right : n - cut.val ≠ 0 := by omega
  simp only [registeredDomain, left, right, ite_false, histogram]
  rfl

theorem convolution_mem_registeredDomain (sign : Bool) {i j : ℕ} {u v : Vector}
    (hu : u ∈ registeredDomain i) (hv : v ∈ registeredDomain j) :
    vectorConvolution (transition sign) u v ∈ registeredDomain (i + j) := by
  have hi : i ≠ 0 := by
    intro eq
    simp [registeredDomain, eq] at hu
  have hj : j ≠ 0 := by
    intro eq
    simp [registeredDomain, eq] at hv
  have hij : i + j ≠ 0 := by omega
  simpa only [registeredDomain, hij, ite_false] using
    vectorConvolution_mem_vectorDomain degree degree_le (transition sign) (transition_degree sign)
      (by simpa only [registeredDomain, hi, ite_false] using hu)
      (by simpa only [registeredDomain, hj, ite_false] using hv)

/-- The registered size and occurrence coefficient, including the empty size convention. -/
def gaoCoefficient (R : Finset (ℕ × ℕ)) (n k : ℕ) : ℕ :=
  ∑ z ∈ registeredDomain n, if readout R z = k then histogram system n z else 0

@[simp] theorem gaoCoefficient_zero (R : Finset (ℕ × ℕ)) (k : ℕ) :
    gaoCoefficient R 0 k = 0 := by
  simp [gaoCoefficient, registeredDomain]

/-- Every coefficient of the concrete recurrence is the literal mesh-occurrence fiber. -/
theorem gaoCoefficient_eq_literal (R : Finset (ℕ × ℕ)) (n k : ℕ) :
    gaoCoefficient R n k = literalCoefficient R n k := by
  by_cases zero : n = 0
  · subst n
    simp [literalCoefficient]
  have same : gaoCoefficient R n k = coefficient system (readout R) n k := by
    simp [gaoCoefficient, registeredDomain, zero, coefficient, system, markingVectorSystem]
  rw [same]
  have exactCoefficient := coefficient_eq_literal_of_transitions degree degree_le transition
    (@state) (@degree_state) transition_defined
    (fun hi hj sign α β m => transition_split hi hj sign α.val β.val m)
    increasingPair occupied
    (fun _ π m => tag_state π.val m)
    (fun hn π m i j => occupied_pair hn π.val m i j) R n k
  rw [singletonVector_state] at exactCoefficient
  exact exactCoefficient

theorem gaoCoefficient_eq_card (R : Finset (ℕ × ℕ)) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    gaoCoefficient R n k = Nat.card {π : Avoider n // occ R π.val = k} := by
  rw [gaoCoefficient_eq_literal, literalCoefficient, ite_eq_right (Nat.ne_of_gt hn)]

/-- The shaded cells of the literature comparison. -/
def s105 : Finset (ℕ × ℕ) := {(1, 0), (1, 1)}

/-- The thirteen increasing representatives. -/
def representatives : List (ℕ × Finset (ℕ × ℕ)) :=
  [
    (3, {(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)}),
    (4, {(0, 1), (1, 0), (1, 2), (2, 1)}),
    (6, {(0, 0), (0, 2), (2, 0), (2, 2)}),
    (7, {(1, 1)}),
    (8, ∅),
    (15, {(1, 0), (1, 2)}),
    (81, {(0, 0), (1, 1), (1, 2), (2, 0)}),
    (85, {(0, 0), (1, 1), (2, 0)}),
    (89, {(0, 0), (1, 2), (2, 0)}),
    (93, {(0, 0), (2, 0)}),
    (97, {(0, 1), (1, 0), (1, 1), (2, 1)}),
    (101, {(0, 1), (1, 0), (2, 1)}),
    (109, {(1, 0)})]

/-- The literal-coefficient identity instantiated at each entry of the registered table. -/
theorem registered_coefficients (index : Fin representatives.length) (n k : ℕ) :
    gaoCoefficient representatives[index].2 n k =
      literalCoefficient representatives[index].2 n k :=
  gaoCoefficient_eq_literal _ n k

end GaoConcreteMarkingStates
