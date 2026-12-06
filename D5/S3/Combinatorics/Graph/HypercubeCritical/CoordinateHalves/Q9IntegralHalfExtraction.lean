/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9IntegralHalfExtraction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9IntegralHalfExtraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Integral separated half-pieces inherit ternary Huang lifts and component closure. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.Q9HalfExtraction
import D5.S3.Combinatorics.Graph.HypercubeCritical.SupportedEigenSaturation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Module

/-! Integrality of the selected first half suffices for extraction. The Gram
identity and the unit bound on the whole opposite half force agreement on
the support of the selected opposite half, without assuming its ternarity. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.Q9IntegralHalfExtraction

open scoped BigOperators Matrix
open BalancedCriticalSpectrum (Q)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9HalfExtraction (opposite)
open private huangMatrix from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private coeff coeff_apply matrix_coeff matrix_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum
open private lift_dotProduct opposite_sub opposite_of_eigenvector from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.Q9HalfExtraction

private theorem matrix_integral (x y : Q 8) :
    ∃ z : ℤ, (z : ℝ) = huangMatrix 8 x y := by
  classical
  have h := matrix_support x y
  by_cases hxy : (hypercube 8).Adj x y
  · rw [ite_eq_left hxy] at h
    rcases eq_or_eq_neg_of_abs_eq h with h | h
    · exact ⟨1, by simpa using h.symm⟩
    · exact ⟨-1, by simpa using h.symm⟩
  · rw [ite_eq_right hxy, abs_eq_zero] at h
    exact ⟨0, by simpa using h.symm⟩

/-- Integer first-half entries give integer opposite-half entries. -/
theorem opposite_integral {a : Q 8 → ℝ} (ha : ∀ x, ∃ z : ℤ, (z : ℝ) = a x) :
    ∀ x, ∃ z : ℤ, (z : ℝ) = opposite a x := by
  classical
  choose A hA using ha
  choose M hM using matrix_integral
  intro x
  refine ⟨3 * A x - ∑ y, M x y * A y, ?_⟩
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, hM, hA,
    opposite, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

private theorem integral_mul_sub_nonneg {z w : ℝ}
    (hz : ∃ k : ℤ, (k : ℝ) = z) (hw : |w| ≤ 1) : 0 ≤ z * (z - w) := by
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp hw
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : k ≤ -1 := by omega
    have hz : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · simp [hk]
  · have hk' : 1 ≤ k := by omega
    have hz : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    exact mul_nonneg (by linarith) (by linarith)

private theorem separated_pairings {a b : Q 8 → ℝ}
    (hdisjoint : ∀ x, a x ≠ 0 → b x = 0)
    (hnoedge : ∀ x y, a x ≠ 0 → b y ≠ 0 → ¬ (hypercube 8).Adj x y) :
    a ⬝ᵥ b = 0 ∧ a ⬝ᵥ (huangMatrix 8).mulVec b = 0 := by
  classical
  constructor
  · apply Finset.sum_eq_zero
    intro x _
    by_cases hx : a x = 0
    · simp [hx]
    · simp [hdisjoint x hx]
  · apply Finset.sum_eq_zero
    intro x _
    by_cases hx : a x = 0
    · simp [hx]
    · have hrow : (huangMatrix 8).mulVec b x = 0 := by
        change ∑ y, huangMatrix 8 x y * b y = 0
        apply Finset.sum_eq_zero
        intro y _
        by_cases hy : b y = 0
        · simp [hy]
        · have hm := matrix_support x y
          rw [ite_eq_right (hnoedge x y hx hy), abs_eq_zero] at hm
          simp [hm]
      simp [hrow]

private theorem opposite_add (a b : Q 8 → ℝ) :
    opposite (a + b) = opposite a + opposite b := by
  have h := opposite_sub (a + b) a
  rw [add_sub_cancel_left] at h
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)

/-- The integral opposite half of a separated piece agrees with the bounded
whole opposite half wherever the piece's opposite half is nonzero. -/
theorem opposite_eq_on_integral_support {a b : Q 8 → ℝ}
    (ha : ∀ x, ∃ z : ℤ, (z : ℝ) = a x)
    (hdisjoint : ∀ x, a x ≠ 0 → b x = 0)
    (hnoedge : ∀ x y, a x ≠ 0 → b y ≠ 0 → ¬ (hypercube 8).Adj x y)
    (hwhole : ∀ x, |opposite (a + b) x| ≤ 1)
    (x : Q 8) (hx : opposite a x ≠ 0) : opposite (a + b) x = opposite a x := by
  have hp := separated_pairings hdisjoint hnoedge
  have horth := lift_dotProduct a b
  rw [hp.1, hp.2] at horth
  have hzero : opposite a ⬝ᵥ (opposite (a + b) - opposite a) = 0 := by
    rw [opposite_add, add_sub_cancel_left]
    linarith
  have hsum : ∑ y, opposite a y * (opposite a y - opposite (a + b) y) = 0 := by
    change opposite a ⬝ᵥ (opposite a - opposite (a + b)) = 0
    rw [dotProduct_sub] at hzero ⊢
    linarith
  have hnonneg (y : Q 8) (_ : y ∈ Finset.univ) :
      0 ≤ opposite a y * (opposite a y - opposite (a + b) y) :=
    integral_mul_sub_nonneg (opposite_integral ha y) (hwhole y)
  have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum x (Finset.mem_univ x)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hpoint).resolve_left hx)).symm

/-- An integral separated half-piece extracts a ternary opposite half, and
the complementary opposite half vanishes on its support. -/
theorem integral_half_extraction {a b : Q 8 → ℝ}
    (ha : ∀ x, ∃ z : ℤ, (z : ℝ) = a x)
    (hdisjoint : ∀ x, a x ≠ 0 → b x = 0)
    (hnoedge : ∀ x y, a x ≠ 0 → b y ≠ 0 → ¬ (hypercube 8).Adj x y)
    (hwhole : ∀ x, |opposite (a + b) x| ≤ 1) :
    (∀ x, opposite a x = -1 ∨ opposite a x = 0 ∨ opposite a x = 1) ∧
      (∀ x, opposite a x ≠ 0 →
        opposite (a + b) x = opposite a x ∧ opposite b x = 0) := by
  have hagree := opposite_eq_on_integral_support ha hdisjoint hnoedge hwhole
  constructor
  · intro x
    by_cases hx : opposite a x = 0
    · exact Or.inr (Or.inl hx)
    · obtain ⟨k, hk⟩ := opposite_integral ha x
      have hb := hwhole x
      rw [hagree x hx, ← hk] at hb
      have hki : (-1 : ℤ) ≤ k ∧ k ≤ 1 := by exact_mod_cast (abs_le.mp hb)
      have hi : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hi with hi | hi | hi
      · left
        simpa [hi] using hk.symm
      · exact Or.inr (Or.inl (by simpa [hi] using hk.symm))
      · exact Or.inr (Or.inr (by simpa [hi] using hk.symm))
  · intro x hx
    refine ⟨hagree x hx, ?_⟩
    have heq := hagree x hx
    rw [opposite_add] at heq
    simpa only [Pi.add_apply, add_eq_left] using heq

/-- The integral strengthening of `Q9HalfExtraction.second_half_agrees_on_piece`:
only the selected first half is assumed integral. -/
theorem second_half_agrees_on_integral_piece {v : Sensitivity.V 9}
    (hv : Sensitivity.f 9 v = (3 : ℝ) • v) {a b : Q 8 → ℝ}
    (hfirst : ∀ x, Sensitivity.ε x v.1 = (a + b) x)
    (ha : ∀ x, ∃ z : ℤ, (z : ℝ) = a x)
    (hdisjoint : ∀ x, a x ≠ 0 → b x = 0)
    (hnoedge : ∀ x y, a x ≠ 0 → b y ≠ 0 → ¬ (hypercube 8).Adj x y)
    (hsecond : ∀ x, |Sensitivity.ε x v.2| ≤ 1)
    (x : Q 8) (hx : opposite a x ≠ 0) : Sensitivity.ε x v.2 = opposite a x := by
  have hw : opposite (a + b) = fun y => Sensitivity.ε y v.2 := by
    rw [← funext hfirst, opposite_of_eigenvector hv]
  have hbounded (y : Q 8) : |opposite (a + b) y| ≤ 1 := by
    rw [congrFun hw y]
    exact hsecond y
  exact Q9HalfExtraction.second_half_agrees_on_piece hv hfirst hdisjoint hnoedge
    (integral_half_extraction ha hdisjoint hnoedge hbounded).1 hsecond x hx

/-- The full nine-cube word with the prescribed first half. -/
def lift (a : Q 8 → ℝ) : Q 9 → ℝ :=
  coeff 9 ((coeff 8).symm a, (coeff 8).symm (opposite a))

private theorem coeff_pair {n : ℕ} (a b : Q n → ℝ) (x : Q (n + 1)) :
    coeff (n + 1) ((coeff n).symm a, (coeff n).symm b) x =
      if x 0 then a (Sensitivity.π x) else b (Sensitivity.π x) := by
  rw [coeff_apply]
  cases hx : x 0
  · simp only [Sensitivity.ε, hx, Bool.cond_false, Bool.false_eq_true, ite_false]
    change Sensitivity.ε (Sensitivity.π x) ((coeff n).symm b) = b (Sensitivity.π x)
    rw [← coeff_apply n, (coeff n).apply_symm_apply]
  · simp only [Sensitivity.ε, hx, Bool.cond_true, ite_true]
    change Sensitivity.ε (Sensitivity.π x) ((coeff n).symm a) = a (Sensitivity.π x)
    rw [← coeff_apply n, (coeff n).apply_symm_apply]

private theorem lift_apply (a : Q 8 → ℝ) (x : Q 9) :
    lift a x = if x 0 then a (Sensitivity.π x) else opposite a (Sensitivity.π x) := by
  exact coeff_pair a (opposite a) x

private theorem vector_lift_eigenvector {n : ℕ} (hn : (n : ℝ) = 8)
    (p : Sensitivity.V n) :
    Sensitivity.f (n + 1) (p, (3 : ℝ) • p - Sensitivity.f n p) =
      (3 : ℝ) • (p, (3 : ℝ) • p - Sensitivity.f n p) := by
  rw [Sensitivity.f_succ_apply]
  apply Prod.ext
  · change Sensitivity.f n p + ((3 : ℝ) • p - Sensitivity.f n p) = (3 : ℝ) • p
    abel
  · change p - Sensitivity.f n ((3 : ℝ) • p - Sensitivity.f n p) =
      (3 : ℝ) • ((3 : ℝ) • p - Sensitivity.f n p)
    rw [map_sub, map_smul, Sensitivity.f_squared, hn]
    module

/-- Every first half has a full Huang lift with eigenvalue three. -/
theorem lift_eigenvector (a : Q 8 → ℝ) :
    (huangMatrix 9).mulVec (lift a) = (3 : ℝ) • lift a := by
  let p := (coeff 8).symm a
  have hsecond : (coeff 8).symm (opposite a) = (3 : ℝ) • p - Sensitivity.f 8 p := by
    apply (coeff 8).injective
    rw [(coeff 8).apply_symm_apply, map_sub, map_smul, ← matrix_coeff]
    simp only [p, (coeff 8).apply_symm_apply, opposite]
  have heigen := vector_lift_eigenvector (n := 8) (by norm_num) p
  simp only [lift, matrix_coeff, (coeff 9).symm_apply_apply, hsecond]
  simpa only [map_smul] using congrArg (coeff 9) heigen

private theorem lift_add (a b : Q 8 → ℝ) : lift (a + b) = lift a + lift b := by
  funext x
  simp only [lift_apply, opposite_add, Pi.add_apply]
  split_ifs <;> rfl

private theorem lift_agrees_on_support {a b : Q 8 → ℝ}
    (ha : ∀ x, ∃ z : ℤ, (z : ℝ) = a x)
    (hdisjoint : ∀ x, a x ≠ 0 → b x = 0)
    (hnoedge : ∀ x y, a x ≠ 0 → b y ≠ 0 → ¬ (hypercube 8).Adj x y)
    (hwhole : ∀ x, |opposite (a + b) x| ≤ 1)
    (x : Q 9) (hx : lift a x ≠ 0) : lift (a + b) x = lift a x := by
  simp only [lift_apply] at hx ⊢
  split_ifs at hx ⊢ with h
  · simp only [Pi.add_apply, hdisjoint _ hx, add_zero]
  · exact opposite_eq_on_integral_support ha hdisjoint hnoedge hwhole _ hx

/-- The two lifted words sum to the original and have disjoint supports;
the selected lift agrees with the original wherever it is nonzero. -/
theorem lifted_split {a b : Q 8 → ℝ}
    (ha : ∀ x, ∃ z : ℤ, (z : ℝ) = a x)
    (hdisjoint : ∀ x, a x ≠ 0 → b x = 0)
    (hnoedge : ∀ x y, a x ≠ 0 → b y ≠ 0 → ¬ (hypercube 8).Adj x y)
    (hwhole : ∀ x, |opposite (a + b) x| ≤ 1) :
    lift a + lift b = lift (a + b) ∧
      (∀ x, lift a x ≠ 0 → lift b x = 0 ∧ lift (a + b) x = lift a x) := by
  refine ⟨(lift_add a b).symm, ?_⟩
  intro x hx
  have heq := lift_agrees_on_support ha hdisjoint hnoedge hwhole x hx
  refine ⟨?_, heq⟩
  rw [lift_add] at heq
  simpa only [Pi.add_apply, add_eq_left] using heq

open Classical in
/-- Inside a cubic full support, membership in the extracted lifted support
is constant on graph components. The extracted support itself is cubic. -/
theorem lifted_support_components {a b : Q 8 → ℝ}
    (ha : ∀ x, ∃ z : ℤ, (z : ℝ) = a x)
    (hdisjoint : ∀ x, a x ≠ 0 → b x = 0)
    (hnoedge : ∀ x y, a x ≠ 0 → b y ≠ 0 → ¬ (hypercube 8).Adj x y)
    (hwhole : ∀ x, |opposite (a + b) x| ≤ 1)
    (U : Finset (Q 9)) (hU : ∀ x, x ∈ U ↔ lift (a + b) x ≠ 0)
    (hcubic : ((hypercube 9).induce (U : Set (Q 9))).IsRegularOfDegree 3) :
    (∀ x y : (U : Set (Q 9)),
      ((hypercube 9).induce (U : Set (Q 9))).Reachable x y →
        (lift a x ≠ 0 ↔ lift a y ≠ 0)) ∧
      ((hypercube 9).induce
        (SupportedEigenSaturation.nonzeroSupport U (lift a) : Set (Q 9))).IsRegularOfDegree 3 := by
  classical
  have hsupport : ∀ x ∉ U, lift a x = 0 := by
    intro x hx
    by_contra hax
    apply hx
    apply (hU x).mpr
    rw [lift_agrees_on_support ha hdisjoint hnoedge hwhole x hax]
    exact hax
  have hdeg (x : (U : Set (Q 9))) :
      ((hypercube 9).induce (U : Set (Q 9))).degree x ≤ 3 :=
    le_of_eq (hcubic.degree_eq x)
  have along {x y : (U : Set (Q 9))}
      (hxy : ((hypercube 9).induce (U : Set (Q 9))).Reachable x y) :
      lift a x = 0 → lift a y = 0 := by
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact id
    | @cons u v _ h _ ih =>
        intro hx
        exact ih (SupportedEigenSaturation.zero_of_adj_zero U (lift a) hdeg
          hsupport (lift_eigenvector a) u.property v.property h hx)
  constructor
  · intro x y hxy
    exact not_congr ⟨along hxy, along hxy.symm⟩
  · intro x
    let S := SupportedEigenSaturation.nonzeroSupport U (lift a)
    have hx : x.1 ∈ S := x.2
    obtain ⟨hxU, hax⟩ := SupportedEigenSaturation.mem_nonzeroSupport.mp hx
    have hneighbors : (hypercube 9).neighborFinset x.1 ∩ S =
        (hypercube 9).neighborFinset x.1 ∩ U := by
      ext y
      simp only [Finset.mem_inter]
      constructor
      · intro hy
        exact ⟨hy.1, (SupportedEigenSaturation.mem_nonzeroSupport.mp hy.2).1⟩
      · intro hy
        refine ⟨hy.1, SupportedEigenSaturation.mem_nonzeroSupport.mpr ⟨hy.2, ?_⟩⟩
        intro hay
        have hxy : (hypercube 9).Adj x.1 y := by
          simpa only [SimpleGraph.mem_neighborFinset] using hy.1
        exact hax (SupportedEigenSaturation.zero_of_adj_zero U (lift a) hdeg
          hsupport (lift_eigenvector a) hy.2 hxU hxy.symm hay)
    rw [← SupportedEigenSaturation.selected_neighbor_card hx, hneighbors,
      SupportedEigenSaturation.selected_neighbor_card hxU, hcubic.degree_eq]

#print axioms opposite_integral
#print axioms opposite_eq_on_integral_support
#print axioms integral_half_extraction
#print axioms second_half_agrees_on_integral_piece
#print axioms lift_eigenvector
#print axioms lifted_split
#print axioms lifted_support_components

end D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.Q9IntegralHalfExtraction
