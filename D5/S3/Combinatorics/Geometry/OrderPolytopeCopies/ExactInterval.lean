/- GID: D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExactInterval
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact copy counts for three disjoint two-element chains. -/

import D5.S3.Combinatorics.Geometry.OrderPolytopeCopies.RealCopyBounds
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination

/-! Exact copy counts for three disjoint two-element chains. -/

namespace MouOrderPolytope

/-- The order polytope of one two-element chain. -/
def chainPolytope : Set Plane := {x | 0 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ 1}

/-- The order polytope with paired coordinates (0,3), (1,4), and (2,5). -/
def orderPolytope : Set Space := chainPolytope ×ˢ (chainPolytope ×ˢ chainPolytope)

private theorem chainPolytope_convex : Convex ℝ chainPolytope := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₁, hx₂, hx₃⟩
  rcases hy with ⟨hy₁, hy₂, hy₃⟩
  change 0 ≤ a * x.1 + b * y.1 ∧
      a * x.1 + b * y.1 ≤ a * x.2 + b * y.2 ∧ a * x.2 + b * y.2 ≤ 1
  exact ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁),
    add_le_add (mul_le_mul_of_nonneg_left hx₂ ha) (mul_le_mul_of_nonneg_left hy₂ hb),
    hab ▸ add_le_add (mul_le_of_le_one_right ha hx₃)
      (mul_le_of_le_one_right hb hy₃)⟩

private theorem chainVertex_mem_polytope (i : Fin 3) : chainVertex i ∈ chainPolytope := by
  fin_cases i
  · change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (1 : ℝ)
    norm_num
  · change 0 ≤ (0 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 1 ≤ (1 : ℝ)
    norm_num
  · change 0 ≤ (1 : ℝ) ∧ 1 ≤ (1 : ℝ) ∧ 1 ≤ (1 : ℝ)
    norm_num

private theorem chainPolytope_eq_convexHull :
    chainPolytope = convexHull ℝ (realTriangle : Set Plane) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨h₀, h₁, h₂⟩
    let w : Fin 3 → ℝ := ![1 - x.2, x.2 - x.1, x.1]
    apply mem_convexHull_of_exists_fintype w chainVertex
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr h₂
      · exact sub_nonneg.mpr h₁
      · exact h₀
    · rw [Fin.sum_univ_three]
      change (1 - x.2) + (x.2 - x.1) + x.1 = 1
      ring
    · intro i
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · rw [Fin.sum_univ_three]
      apply Prod.ext
      · change (1 - x.2) * 0 + (x.2 - x.1) * 0 + x.1 * 1 = x.1
        ring
      · change (1 - x.2) * 0 + (x.2 - x.1) * 1 + x.1 * 1 = x.2
        ring
  · apply convexHull_min _ chainPolytope_convex
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact chainVertex_mem_polytope i

private theorem binary_coordinate_extreme {u v x α β : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (he : α * u + β * v = x) (hx : x = 0 ∨ x = 1) : u = x := by
  rcases hx with rfl | rfl
  · by_contra! h
    have hu : 0 < α * u := mul_pos hα (lt_of_le_of_ne hu₀ (Ne.symm h))
    have hv : 0 ≤ β * v := mul_nonneg hβ.le hv₀
    linarith
  · by_contra! h
    have hu : α * u < α := by
      simpa using mul_lt_mul_of_pos_left (lt_of_le_of_ne hu₁ h) hα
    have hv : β * v ≤ β := mul_le_of_le_one_right hβ.le hv₁
    linarith

private theorem chainPolytope_extremePoints :
    chainPolytope.extremePoints ℝ = (realTriangle : Set Plane) := by
  apply Set.Subset.antisymm
  · rw [chainPolytope_eq_convexHull]
    exact extremePoints_convexHull_subset
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    apply mem_extremePoints_iff_left.mpr
    refine ⟨chainVertex_mem_polytope i, ?_⟩
    rintro u ⟨hu₀, hu₁, hu₂⟩ v ⟨hv₀, hv₁, hv₂⟩ ⟨a, b, ha, hb, hab, he⟩
    have hbin := (chainVertex_spec (chainVertex i)).mp
      (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have h₁ : a * u.1 + b * v.1 = (chainVertex i).1 := congrArg Prod.fst he
    have h₂ : a * u.2 + b * v.2 = (chainVertex i).2 := congrArg Prod.snd he
    exact Prod.ext
      (binary_coordinate_extreme hu₀ (hu₁.trans hu₂) hv₀ (hv₁.trans hv₂) ha hb hab h₁ hbin.1)
      (binary_coordinate_extreme (hu₀.trans hu₁) hu₂ (hv₀.trans hv₁) hv₂ ha hb hab h₂ hbin.2.1)

theorem orderPolytope_extremePoints :
    orderPolytope.extremePoints ℝ = (vertices : Set Space) := by
  rw [orderPolytope, extremePoints_prod, extremePoints_prod, chainPolytope_extremePoints,
    vertices_eq_product]
  ext x
  rcases x with ⟨a, b, c⟩
  change (a ∈ realTriangle ∧ b ∈ realTriangle ∧ c ∈ realTriangle) ↔
    (a, b, c) ∈ realTriangle.product (realTriangle.product realTriangle)
  have hp : (a,b,c) ∈ realTriangle.product (realTriangle.product realTriangle) ↔
      a ∈ realTriangle ∧ (b,c) ∈ realTriangle.product realTriangle := Finset.mem_product
  have hq : (b,c) ∈ realTriangle.product realTriangle ↔ b ∈ realTriangle ∧ c ∈ realTriangle :=
    Finset.mem_product
  rw [hp, hq]

/-- Fitting requires the image of every extreme point to lie in the host. -/
theorem mem_fittingCopies_iff_extremePoints_image (S : Finset Space) (p : Homothet) :
    p ∈ fittingCopies S ↔ p.point '' orderPolytope.extremePoints ℝ ⊆ (S : Set Space) := by
  rw [mem_fittingCopies, orderPolytope_extremePoints]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact h (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h _ hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact h ⟨x, hx, rfl⟩

private theorem fits_extremePoints_finite (S : Finset Space) :
    {p : Homothet | p.point '' orderPolytope.extremePoints ℝ ⊆ (S : Set Space)}.Finite := by
  refine (fittingCopies S).finite_toSet.subset ?_
  intro p hp
  exact (mem_fittingCopies_iff_extremePoints_image S p).mpr hp

/-- All positive scaled translates whose extreme-point images lie in the given host. -/
noncomputable def orderPolytopeCopies (S : Finset Space) : Finset Homothet :=
  (fits_extremePoints_finite S).toFinset

private theorem orderPolytopeCopies_eq (S : Finset Space) :
    orderPolytopeCopies S = fittingCopies S := by
  ext p
  rw [orderPolytopeCopies, Set.Finite.mem_toFinset]
  exact (mem_fittingCopies_iff_extremePoints_image S p).symm

/-- The sharp bound over all real hosts, attained by a real host of the specified size. -/
def IsExtremal (N m : ℕ) : Prop :=
  (∀ S : Finset Space, S.card = N → (orderPolytopeCopies S).card ≤ m) ∧
  ∃ S : Finset Space, S.card = N ∧ (orderPolytopeCopies S).card = m

private theorem isExtremal_between_thresholds (m N : ℕ) (hm : m ≤ 6)
    (hl : threshold m ≤ N) (hu : N < threshold (m + 1)) : IsExtremal N m := by
  have hup (S : Finset Space) (hS : S.card = N) : (orderPolytopeCopies S).card ≤ m := by
    rw [orderPolytopeCopies_eq]
    by_contra! h
    have h' := threshold_le_host S (m + 1) (by omega) (by omega)
    omega
  obtain ⟨S, hS, A, hA, hfit⟩ := exists_host_of_threshold hm hl
  have hlow : m ≤ (orderPolytopeCopies S).card := by
    rw [orderPolytopeCopies_eq, ← hA]
    exact Finset.card_le_card (fun p hp => (mem_fittingCopies S p).mpr (hfit p hp))
  exact ⟨hup, S, hS, le_antisymm (hup S hS) hlow⟩

def intervalCount (N : ℕ) : ℕ :=
  if N < 45 then 1 else if N < 54 then 2 else if N < 72 then 3 else
  if N < 81 then 4 else if N < 90 then 5 else 6

/-- Mou p6_157, for arbitrary finite hosts of sizes 27 through 90. -/
theorem exact_registered_interval (N : ℕ) (hlo : 27 ≤ N) (hhi : N ≤ 90) :
    IsExtremal N (intervalCount N) := by
  unfold intervalCount
  split_ifs
  all_goals
    apply isExtremal_between_thresholds
    · decide
    · simp [threshold]
      omega
    · simp [threshold]
      omega

end MouOrderPolytope
