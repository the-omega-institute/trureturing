/- GID: D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Incidence of closed spherical coordinate chambers and their walls. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.SetTheory.Cardinal.Finite

public section

namespace SphericalCoordinateFaces

abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-- The coordinate evaluated in the chosen sign orientation. -/
@[expose] def signed (positive : Bool) (x : ℝ) : ℝ := if positive then x else -x

/-- Intersection of the unit sphere with the chosen coordinate half-spaces. -/
@[expose] def chamber {ι : Type*} [Fintype ι] (s : ι → Bool) : Set (V ι) :=
  {x | ‖x‖ = 1 ∧ ∀ j, 0 ≤ signed (s j) (x j)}

/-- Unit points on a coordinate hyperplane with specified signs on the other axes. -/
@[expose] def wall {ι : Type*} [Fintype ι] (i : ι) (a : {j // j ≠ i} → Bool) : Set (V ι) :=
  {x | ‖x‖ = 1 ∧ x i = 0 ∧ ∀ j : {j // j ≠ i}, 0 ≤ signed (a j) (x j)}

private theorem signed_zero (b : Bool) : signed b 0 = 0 := by
  cases b <;> simp [signed]

private theorem signed_self (b : Bool) : signed b (signed b 1) = 1 := by
  cases b <;> norm_num [signed]

private theorem sign_forced (b c : Bool) (h : 0 ≤ signed b (signed c 1)) : b = c := by
  cases b <;> cases c
  · rfl
  · exfalso
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) h
  · exfalso
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) h
  · rfl

/-- Sign agreement off the omitted axis is equivalent to geometric wall incidence. -/
theorem wall_sub_chamber_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : {j // j ≠ i} → Bool) (s : ι → Bool) :
    wall i a ⊆ chamber s ↔ ∀ j : {j // j ≠ i}, a j = s j := by
  constructor
  · intro h j
    let x : V ι := EuclideanSpace.single (j : ι) (signed (a j) 1)
    have hxwall : x ∈ wall i a := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp [x]
        rw [PiLp.norm_single]
        cases hj : a j <;> norm_num [signed, hj]
      · simp [x, j.property.symm]
      · intro k
        by_cases e : k = j
        · subst k
          simp [x, signed_self]
        · have ev : (k : ι) ≠ (j : ι) := fun h => e (Subtype.ext h)
          simp [x, ev, signed_zero]
    have necessary := (h hxwall).2 (j : ι)
    have hs : 0 ≤ signed (s j) (signed (a j) 1) := by
      simpa [x, PiLp.single_apply] using necessary
    exact (sign_forced _ _ hs).symm
  · intro same x hx
    refine ⟨hx.1, ?_⟩
    intro j
    by_cases e : j = i
    · subst j
      rw [hx.2.1, signed_zero]
    · exact (same ⟨j, e⟩) ▸ hx.2.2 ⟨j, e⟩

/-- Flipping one chamber sign makes the intersection precisely its shared wall. -/
theorem chamber_intersection_is_wall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (s t : ι → Bool) (hd : s i ≠ t i) (hs : ∀ j ≠ i, s j = t j) :
    chamber s ∩ chamber t = wall i (fun j => s j) := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1.1, ?_, fun j => hx.1.2 j⟩
    have ha := hx.1.2 i
    have hb := hx.2.2 i
    cases ea : s i <;> cases eb : t i <;> simp_all [signed] <;> linarith
  · intro hx
    exact ⟨(wall_sub_chamber_iff i _ s).2 (fun _ => rfl) hx,
      (wall_sub_chamber_iff i _ t).2 (fun j => hs j j.2) hx⟩

/-- Each wall lies in exactly two closed coordinate chambers. -/
theorem wall_incidence_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : {j // j ≠ i} → Bool) :
    Nat.card {s : ι → Bool // wall i a ⊆ chamber s} = 2 := by
  let split := Equiv.funSplitAt i Bool
  let incidentEquiv : {s : ι → Bool // wall i a ⊆ chamber s} ≃ Bool :=
    { toFun := fun s => (split s).1
      invFun := fun b => ⟨split.symm (b, a), by
        apply (wall_sub_chamber_iff i a _).2
        intro j
        exact (congrFun (congrArg Prod.snd (split.apply_symm_apply (b, a))) j).symm⟩
      left_inv := fun s => Subtype.ext (split.injective (by
        rw [split.apply_symm_apply]
        apply Prod.ext
        · rfl
        · exact funext ((wall_sub_chamber_iff i a s).mp s.property)))
      right_inv := fun b => congrArg Prod.fst (split.apply_symm_apply (b, a)) }
  rw [Nat.card_congr incidentEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The positive coordinate arc in the plane with first coordinate zero. -/
@[expose] noncomputable def quarterCircle (t : ℝ) : V (Fin 3) :=
  WithLp.toLp 2 ![0, Real.cos t, Real.sin t]

/-- The positive wall in the first coordinate plane is parametrized by a right angle. -/
theorem positive_wall_quarter_circle :
    wall (0 : Fin 3) (fun _ => true) = quarterCircle '' Set.Icc 0 (Real.pi / 2) := by
  ext x
  constructor
  · intro hx
    have hx₀ := hx.2.1
    have hx₁ : 0 ≤ x 1 := hx.2.2 ⟨1, by decide⟩
    have hx₂ : 0 ≤ x 2 := hx.2.2 ⟨2, by decide⟩
    have hxunit := EuclideanSpace.real_norm_sq_eq x
    rw [hx.1, Fin.sum_univ_three, hx₀] at hxunit
    have hUpper : x 1 ≤ 1 := by nlinarith [sq_nonneg (x 2)]
    let t := Real.arccos (x 1)
    have ht : t ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hx₁⟩
    have htCos : Real.cos t = x 1 := Real.cos_arccos (by linarith) hUpper
    have htSin : Real.sin t = x 2 := by
      dsimp [t]
      rw [Real.sin_arccos, show 1 - (x 1)^2 = (x 2)^2 by nlinarith,
        Real.sqrt_sq hx₂]
    refine ⟨t, ht, PiLp.ext fun j => ?_⟩
    fin_cases j
    · exact hx₀.symm
    · exact htCos
    · exact htSin
  · rintro ⟨t, ht, rfl⟩
    have hnorm := EuclideanSpace.real_norm_sq_eq (quarterCircle t)
    rw [Fin.sum_univ_three] at hnorm
    change ‖quarterCircle t‖ ^ 2 = 0 ^ 2 + (Real.cos t)^2 + (Real.sin t)^2 at hnorm
    have hu : ‖quarterCircle t‖ = 1 := by
      have hs := Real.sin_sq_add_cos_sq t
      have hn := norm_nonneg (quarterCircle t)
      nlinarith
    refine ⟨hu, rfl, ?_⟩
    intro j
    have hc : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos, ht.2])
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact (hj rfl).elim
    · exact hc
    · exact hs

end SphericalCoordinateFaces
