/- GID: D5/S3/Geometry/ProbabilityTransport/ClockOffsetSeparation
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ClockOffsetSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact signed certificates and exclusion intervals for finite clock histories. -/

module

public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite mixture fits a history when its expected reading lies in the closed coordinate box. -/

set_option autoImplicit false

public section

open Set Finset
open scoped BigOperators

namespace D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The vector of means for a table of cell masses. -/
@[expose] def weightedReadout (a : J → I → ℝ) (p : J → ℝ) : I → ℝ :=
  fun i => ∑ j, p j * a j i

/-- The signed weighted sum of a reading vector. -/
@[expose] def pairing (y x : I → ℝ) : ℝ := ∑ i, y i * x i

/-- The sum of absolute certificate weights. -/
@[expose] def weightNorm (y : I → ℝ) : ℝ := ∑ i, |y i|

/-- Compatibility with a nonnegative unit-mass table within coordinate tolerance. -/
@[expose] def Fits (a : J → I → ℝ) (r : I → ℝ) (τ : ℝ) : Prop :=
  ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
    ∀ i, |weightedReadout a p i - r i| ≤ τ

/-- A strict certificate that every column lies below the tolerated reading box. -/
@[expose] def Separates (a : J → I → ℝ) (r y : I → ℝ) (τ : ℝ) : Prop :=
  ∀ j, pairing y (a j) + τ * weightNorm y < pairing y r

omit [Fintype I] in
private theorem hull_eq (a : J → I → ℝ) (x : I → ℝ) :
    x ∈ convexHull ℝ (Set.range a) ↔
      ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ weightedReadout a p = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, w, hwn, hw, hcomb⟩
    rw [affineCombination_eq_centerMass hw, Finset.centerMass_eq_of_sum_1 _ _ hw] at hcomb
    let p j := if j ∈ s then w j else 0
    have hp (j : J) : 0 ≤ p j := by
      by_cases hj : j ∈ s <;> simp [p, hj, hwn]
    have hpsum : (∑ j, p j) = 1 := by simpa [p] using hw
    refine ⟨p, hp, hpsum, funext fun i => ?_⟩
    have hpoint := congrFun hcomb i
    simpa [weightedReadout, p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul] using hpoint
  · rintro ⟨p, hpn, hp, rfl⟩
    refine ⟨univ, p, fun j _ => hpn j, hp, ?_⟩
    rw [affineCombination_eq_centerMass hp, Finset.centerMass_eq_of_sum_1 _ _ hp]
    ext i
    simp [weightedReadout, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private def box (r : I → ℝ) (τ : ℝ) : Set (I → ℝ) :=
  Set.Icc (fun i => r i - τ) (fun i => r i + τ)

omit [Fintype I] in
private theorem mem_box_iff {r x : I → ℝ} {τ : ℝ} :
    x ∈ box r τ ↔ ∀ i, |x i - r i| ≤ τ := by
  constructor
  · intro h i
    exact abs_le.mpr ⟨by linarith [h.1 i], by linarith [h.2 i]⟩
  · intro h
    exact ⟨fun i => by linarith [(abs_le.mp (h i)).1],
      fun i => by linarith [(abs_le.mp (h i)).2]⟩

private theorem box_dot_min (r y : I → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ z ∈ box r τ, pairing y z = pairing y r - τ * weightNorm y := by
  let z i := if 0 ≤ y i then r i - τ else r i + τ
  refine ⟨z, mem_box_iff.mpr fun i => ?_, ?_⟩
  · by_cases hi : 0 ≤ y i
    · simp [z, hi, abs_le, hτ]
    · simp [z, hi, abs_le, hτ]
  · simp only [pairing, weightNorm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ y i
    · simp only [z, ite_eq_left hi, abs_of_nonneg hi]
      ring
    · simp only [z, ite_eq_right hi, abs_of_neg (lt_of_not_ge hi)]
      ring

private theorem box_dot_bound (r y x : I → ℝ) {τ : ℝ} (hx : x ∈ box r τ) :
    pairing y r - τ * weightNorm y ≤ pairing y x := by
  simp only [pairing, weightNorm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : 0 ≤ y i
  · rw [abs_of_nonneg hi, mul_comm τ, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hx.1 i) hi
  · have hi' := lt_of_not_ge hi
    rw [abs_of_neg hi', mul_neg, sub_neg_eq_add, mul_comm τ, ← mul_add]
    exact mul_le_mul_of_nonpos_left (hx.2 i) hi'.le

private theorem linear_dot (f : StrongDual ℝ (I → ℝ)) :
    ∃ y : I → ℝ, ∀ x, f x = pairing y x := by
  classical
  refine ⟨fun i => f (Pi.single i 1), fun x => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [pairing, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- A finite normalized table is infeasible exactly when a strict signed witness separates
its response columns from the closed observation box. -/
theorem no_fit_iff_separates (a : J → I → ℝ) (r : I → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ¬ Fits a r τ ↔ ∃ y, Separates a r y τ := by
  classical
  constructor
  · intro hn
    have hdis : Disjoint (convexHull ℝ (range a)) (box r τ) := by
      rw [Set.disjoint_left]
      intro x hx hz
      obtain ⟨p, hp, hs, rfl⟩ := (hull_eq a x).mp hx
      exact hn ⟨p, hp, hs, mem_box_iff.mp hz⟩
    obtain ⟨f, s, t, hs, hst, ht⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) ((Set.finite_range a).isCompact_convexHull ℝ)
      (convex_Icc _ _) isClosed_Icc hdis
    obtain ⟨y, hy⟩ := linear_dot f
    obtain ⟨z, hz, hmin⟩ := box_dot_min r y hτ
    refine ⟨y, fun j => ?_⟩
    have hcol := hs (a j) (subset_convexHull ℝ _ (mem_range_self j))
    have hz' := ht z hz
    rw [hy] at hcol hz'
    linarith
  · rintro ⟨y, hy⟩ ⟨p, hp, hs, hfit⟩
    have hbox := box_dot_bound r y (weightedReadout a p) (mem_box_iff.mpr hfit)
    let H : Set (I → ℝ) := {x | pairing y x < pairing y r - τ * weightNorm y}
    have hH : Convex ℝ H := by
      intro x hx z hz l r hl hr hlr
      have hsum : pairing y (l • x + r • z) = l * pairing y x + r * pairing y z := by
        simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
      change pairing y (l • x + r • z) < _
      rw [hsum]
      change pairing y x < _ at hx
      change pairing y z < _ at hz
      by_cases h : 0 < l
      · calc
          l * pairing y x + r * pairing y z < l * (pairing y _ - τ * weightNorm y) +
              r * (pairing y _ - τ * weightNorm y) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h)
              (mul_le_mul_of_nonneg_left hz.le hr)
          _ = _ := by rw [← add_mul, hlr, one_mul]
      · have hl0 : l = 0 := le_antisymm (le_of_not_gt h) hl
        have hr1 : r = 1 := by linarith
        simpa [hl0, hr1] using hz
    have hsub : range a ⊆ H := by
      rintro x ⟨j, rfl⟩
      change pairing y (a j) < _
      linarith [hy j]
    have hmem := convexHull_min hsub hH ((hull_eq a _).mpr ⟨p, hp, hs, rfl⟩)
    exact not_lt_of_ge hbox hmem


/-- A certificate verified with the inflated tolerance excludes every allowed nearby offset
whose coefficients satisfy the stated variation bound. -/
theorem separates_excludes_near
    (a : ℝ → J → I → ℝ) (r y : I → ℝ) {u v τ L h : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hv : |v - u| ≤ h)
    (hLip : ∀ j i, |a u j i - a v j i| ≤ L * |v - u|)
    (hy : Separates (a u) r y (τ + L * h)) :
    ¬ Fits (a v) r τ := by
  have hh : 0 ≤ h := (abs_nonneg _).trans hv
  have hτ' : 0 ≤ τ + L * h := add_nonneg hτ (mul_nonneg hL hh)
  have hno := (no_fit_iff_separates (a u) r hτ').mpr ⟨y, hy⟩
  rintro ⟨p, hp, hs, hfit⟩
  apply hno
  refine ⟨p, hp, hs, fun i => ?_⟩
  have hdelta : |weightedReadout (a u) p i - weightedReadout (a v) p i| ≤ L * h := by
    unfold weightedReadout
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    calc
      _ ≤ ∑ j, |p j * (a u j i - a v j i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, p j * (L * h) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hp j)]
        exact mul_le_mul_of_nonneg_left
          ((hLip j i).trans (mul_le_mul_of_nonneg_left hv hL)) (hp j)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  exact (abs_sub_le _ _ _).trans (by linarith [hfit i])

/-- Finite cell count gives a positive minimum certificate gap and thus a positive radius
for tolerance inflation at every infeasible center. -/
theorem no_fit_has_radius [Nonempty J]
    (a : J → I → ℝ) (r : I → ℝ) {τ L : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hno : ¬ Fits a r τ) :
    ∃ h > 0, ∃ y, Separates a r y (τ + L * h) := by
  classical
  obtain ⟨y, hy⟩ := (no_fit_iff_separates a r hτ).mp hno
  let gap j := pairing y r - (pairing y (a j) + τ * weightNorm y)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image univ gap Finset.univ_nonempty
  have hjpos : 0 < gap j₀ := sub_pos.mpr (hy j₀)
  have hm : 0 ≤ weightNorm y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdenom : 0 < L * weightNorm y + 1 := by linarith [mul_nonneg hL hm]
  let h := gap j₀ / (L * weightNorm y + 1)
  have hh : 0 < h := div_pos hjpos hdenom
  have heq : h * (L * weightNorm y + 1) = gap j₀ := div_mul_cancel₀ _ hdenom.ne'
  refine ⟨h, hh, y, fun j => ?_⟩
  have hmin : gap j₀ ≤ gap j := hj₀ j (Finset.mem_univ j)
  have hgap : h * (L * weightNorm y) < gap j := by
    rw [mul_add, mul_one] at heq
    linarith
  dsimp [gap] at hgap
  change pairing y (a j) + (τ + L * h) * weightNorm y < pairing y r
  nlinarith only [hgap]

end D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
