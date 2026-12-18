/- GID: D5/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/SphericalCoordinateFaces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Incidence of closed spherical coordinate chambers and their walls. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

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
private theorem chamber_intersection_is_wall {ι : Type*} [Fintype ι] [DecidableEq ι]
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

/-- Exactly two distinct chamber point sets contain the wall, and their intersection is the wall. -/
theorem wall_chambers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : {j // j ≠ i} → Bool) :
    let split := Equiv.funSplitAt i Bool
    let s := split.symm (true, a)
    let t := split.symm (false, a)
    {C : Set (V ι) | ∃ b : ι → Bool, C = chamber b ∧ wall i a ⊆ C} =
        {chamber s, chamber t} ∧
      chamber s ≠ chamber t ∧ chamber s ∩ chamber t = wall i a := by
  dsimp only
  let split := Equiv.funSplitAt i Bool
  let s := split.symm (true, a)
  let t := split.symm (false, a)
  change _ = {chamber s, chamber t} ∧ chamber s ≠ chamber t ∧ _
  have hs : split s = (true, a) := split.apply_symm_apply _
  have ht : split t = (false, a) := split.apply_symm_apply _
  have hsi : s i = true := congrArg Prod.fst hs
  have hti : t i = false := congrArg Prod.fst ht
  have hsa (j : {j // j ≠ i}) : s j = a j := congrFun (congrArg Prod.snd hs) j
  have hta (j : {j // j ≠ i}) : t j = a j := congrFun (congrArg Prod.snd ht) j
  refine ⟨?_, ?_, ?_⟩
  · ext C
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, rfl, hb⟩
      have restrict := funext (((wall_sub_chamber_iff i a b).mp hb) · |>.symm)
      have eq : split b = ((split b).1, a) := Prod.ext rfl restrict
      cases e : (split b).1
      · right
        congr 1
        exact split.injective (by rw [eq, e, ht])
      · left
        congr 1
        exact split.injective (by rw [eq, e, hs])
    · rintro (rfl | rfl)
      · exact ⟨s, rfl, (wall_sub_chamber_iff i a s).mpr fun j => (hsa j).symm⟩
      · exact ⟨t, rfl, (wall_sub_chamber_iff i a t).mpr fun j => (hta j).symm⟩
  · intro e
    let x : V ι := EuclideanSpace.single i 1
    have hx : x ∈ chamber s := by
      refine ⟨by simp [x, PiLp.norm_single], ?_⟩
      intro j
      by_cases ej : j = i
      · subst j
        simp [x, hsi, signed]
      · simp [x, ej, signed_zero]
    rw [e] at hx
    have impossible := hx.2 i
    norm_num [x, hti, signed] at impossible
  · have hd : s i ≠ t i := by simp [hsi, hti]
    have same (j : ι) (hj : j ≠ i) : s j = t j := (hsa ⟨j, hj⟩).trans (hta ⟨j, hj⟩).symm
    have hRestrict : (fun j : {j // j ≠ i} => s j) = a := funext hsa
    simpa only [hRestrict] using chamber_intersection_is_wall i s t hd same

end SphericalCoordinateFaces
