/- GID: D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts
   generality: I
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual chamber, wall and pole counts and quarter-arc geometry for three coordinate circles. -/

module

public import D5.S3.Geometry.FiniteGeometry.SphericalCoordinateFaces

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

public section

namespace SphericalCoordinateCounts

open SphericalCoordinateFaces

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

/-- Distinct sign assignments give distinct chamber point sets. -/
private theorem chamber_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (chamber : (ι → Bool) → Set (V ι)) := by
  intro s t same
  funext i
  let x : V ι := EuclideanSpace.single i (signed (s i) 1)
  have hx : x ∈ chamber s := by
    refine ⟨?_, ?_⟩
    · rw [show x = EuclideanSpace.single i (signed (s i) 1) by rfl, PiLp.norm_single]
      cases s i <;> norm_num [signed]
    · intro j
      by_cases h : j = i
      · subst j
        simp [x, signed_self]
      · simp [x, h, signed_zero]
  rw [same] at hx
  have h := hx.2 i
  simp only [x, PiLp.single_apply] at h
  exact (sign_forced _ _ h).symm

/-- A unit vector on a retained axis distinguishes walls with different omitted axes. -/
private theorem geometric_wall_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (fun q : Σ i : ι, ({j // j ≠ i} → Bool) => wall q.1 q.2) := by
  rintro ⟨i, a⟩ ⟨k, b⟩ same
  change wall i a = wall k b at same
  by_cases eq : i = k
  · subst k
    let s := (Equiv.funSplitAt i Bool).symm (true, a)
    have hw : wall i a ⊆ chamber s :=
      (wall_sub_chamber_iff i a s).mpr (fun j => by
        have ha := congrFun (congrArg Prod.snd ((Equiv.funSplitAt i Bool).apply_symm_apply (true, a))) j
        exact ha.symm)
    rw [same] at hw
    have bEq := (wall_sub_chamber_iff i b s).mp hw
    have ha j := congrFun (congrArg Prod.snd
      ((Equiv.funSplitAt i Bool).apply_symm_apply (true, a))) j
    have ab : a = b := funext (fun j => (ha j).symm.trans (bEq j).symm)
    cases ab
    rfl
  · let x : V ι := EuclideanSpace.single k (signed (a ⟨k, Ne.symm eq⟩) 1)
    have hx : x ∈ wall i a := by
      refine ⟨?_, ?_, ?_⟩
      · rw [show x = EuclideanSpace.single k (signed (a ⟨k, Ne.symm eq⟩) 1) by rfl,
          PiLp.norm_single]
        cases a ⟨k, Ne.symm eq⟩ <;> norm_num [signed]
      · simp [x, eq]
      · intro j
        by_cases hj : j = ⟨k, Ne.symm eq⟩
        · subst j
          simp [x, signed_self]
        · have jv : (j : ι) ≠ k := fun h => hj (Subtype.ext h)
          simp [x, jv, signed_zero]
    rw [same] at hx
    have zero : x k = 0 := hx.2.1
    cases hb : a ⟨k, Ne.symm eq⟩ <;> norm_num [x, signed, hb] at zero


/-- The three-coordinate sphere has eight closed chamber sets and twelve closed wall sets. -/
theorem chamber_wall_counts :
    Nat.card (Set.range (chamber : (Fin 3 → Bool) → Set (V (Fin 3)))) = 8 ∧
      Nat.card (Set.range (fun q : Σ i : Fin 3, ({j // j ≠ i} → Bool) =>
        wall q.1 q.2)) = 12 := by
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofInjective _ chamber_injective)]
    simp [Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [← Nat.card_congr (Equiv.ofInjective _ geometric_wall_injective),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    apply Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
      (show (∑ _ : Fin 3, (4 : ℕ)) = 12 by simp)
    have h : Fintype.card {j : Fin 3 // j ≠ i} = 2 :=
      Fintype.card_congr (finSuccAboveEquiv i).symm
    simp [Fintype.card_bool, h]


/-- A signed coordinate pole of the unit sphere in three dimensions. -/
noncomputable def pole (ib : Fin 3 × Bool) : V (Fin 3) :=
  EuclideanSpace.single ib.1 (signed ib.2 1)

private theorem pole_norm (ib : Fin 3 × Bool) : ‖pole ib‖ = 1 := by
  rw [pole, PiLp.norm_single]
  cases ib.2 <;> norm_num [signed]

/-- The actual set of axial poles has cardinality six. -/
theorem pole_count : Nat.card (Set.range pole) = 6 := by
  have inj : Function.Injective pole := by
    intro x y h
    have axis : x.1 = y.1 := by
      by_contra neq
      have hzero := congrArg (fun p : V (Fin 3) => p x.1) h
      cases he : x.2 <;> simp [pole, neq, signed, he] at hzero
    have hsign := congrArg (fun p : V (Fin 3) => p x.1) h
    have signEq : x.2 = y.2 := by
      cases hx : x.2 <;> cases hy : y.2 <;>
        first | rfl | norm_num [pole, signed, axis, hx, hy] at hsign
    exact Prod.ext axis signEq
  rw [← Nat.card_congr (Equiv.ofInjective _ inj)]
  simp [Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem coordinates_all (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (s : Fin 3) : s = i ∨ s = j ∨ s = k := by
  by_contra! hs
  fin_cases s <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Two distinct coordinate great circles intersect in the two opposite poles
on the remaining axis. -/
theorem coordinate_circle_intersection (i j k : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    {x : V (Fin 3) | ‖x‖ = 1 ∧ x i = 0 ∧ x j = 0} =
      {pole (k, true), pole (k, false)} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu, hi, hj⟩
    have e : x = EuclideanSpace.single k (x k) := by
      apply PiLp.ext
      intro s
      rcases coordinates_all i j k ij ik jk s with rfl | rfl | rfl
      · simp [hi, ik]
      · simp [hj, jk]
      · simp
    have hn : |x k| = 1 := by
      have hnorm := congrArg (fun q : V (Fin 3) => ‖q‖) e
      rw [PiLp.norm_single, hu] at hnorm
      exact hnorm.symm
    rcases (abs_eq_abs.mp (by simpa using hn : |x k| = |(1 : ℝ)|)) with ht | hf
    · exact Or.inl (e.trans (by simp [pole, ht, signed]))
    · exact Or.inr (e.trans (by simp [pole, hf, signed]))
  · rintro (rfl | rfl)
    · exact ⟨pole_norm _, by simp [pole, ik], by simp [pole, jk]⟩
    · exact ⟨pole_norm _, by simp [pole, ik], by simp [pole, jk]⟩

private theorem norm_eq_coords (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : V (Fin 3)) : ‖x‖ ^ 2 = x i ^ 2 + x j ^ 2 + x k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hu : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext s
    simpa using coordinates_all i j k ij ik jk s
  rw [hu]
  simp [ij, ik, jk, add_assoc]

private theorem signed_sq (b : Bool) (x : ℝ) : signed b x ^ 2 = x ^ 2 := by
  cases b <;> simp [signed]

private theorem signed_signed (b : Bool) (x : ℝ) : signed b (signed b x) = x := by
  cases b <;> simp [signed]

noncomputable def arc (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k)
    (a : {u // u ≠ i} → Bool) (t : ℝ) : V (Fin 3) :=
  EuclideanSpace.single j (signed (a ⟨j, ij.symm⟩) (Real.cos t)) +
  EuclideanSpace.single k (signed (a ⟨k, ik.symm⟩) (Real.sin t))

theorem wall_eq_arc (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : {u // u ≠ i} → Bool) :
    wall i a = Set.range (fun t : Set.Icc (0 : ℝ) (Real.pi / 2) => arc i j k ij ik a t) := by
  ext x
  constructor
  · intro hx
    have hu := hx.1
    have hi := hx.2.1
    let u : ℝ := signed (a ⟨j, ij.symm⟩) (x j)
    let v : ℝ := signed (a ⟨k, ik.symm⟩) (x k)
    have hu0 : 0 ≤ u := hx.2.2 ⟨j, ij.symm⟩
    have hv0 : 0 ≤ v := hx.2.2 ⟨k, ik.symm⟩
    have sum : u^2 + v^2 = 1 := by
      have n := norm_eq_coords i j k ij ik jk x
      rw [hu, hi] at n
      simpa [u, v, signed_sq] using n.symm
    have hule : u ≤ 1 := by nlinarith [sq_nonneg v]
    let t : Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨Real.arccos u, Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hu0⟩
    have ct : Real.cos t = u := Real.cos_arccos (by linarith) hule
    have st : Real.sin t = v := by
      have nonnegative : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi t.property.1
          (t.property.2.trans (by linarith [Real.pi_pos]))
      have ss := Real.sin_sq_add_cos_sq t
      rw [ct] at ss
      apply (sq_eq_sq₀ nonnegative hv0).mp
      linarith
    refine ⟨t, ?_⟩
    apply PiLp.ext
    intro s
    rcases coordinates_all i j k ij ik jk s with rfl | rfl | rfl
    · simp [arc, ij, ik, hi]
    · simp [arc, jk, ct, u, signed_signed]
    · simp [arc, jk.symm, st, v, signed_signed]
  · rintro ⟨t, rfl⟩
    have eqi : arc i j k ij ik a t i = 0 := by simp [arc, ij, ik]
    have eqj : arc i j k ij ik a t j = signed (a ⟨j, ij.symm⟩) (Real.cos t) := by simp [arc, jk]
    have eqk : arc i j k ij ik a t k = signed (a ⟨k, ik.symm⟩) (Real.sin t) := by simp [arc, jk.symm]
    refine ⟨?_, eqi, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [norm_eq_coords i j k ij ik jk, eqi, eqj, eqk, signed_sq, signed_sq]
      simp
    · intro s
      rcases coordinates_all i j k ij ik jk s.val with eq | eq | eq
      · exact (s.property eq).elim
      · have same : s = ⟨j, ij.symm⟩ := Subtype.ext eq
        subst s
        rw [eqj, signed_signed]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [t.property.1, Real.pi_pos], t.property.2⟩
      · have same : s = ⟨k, ik.symm⟩ := Subtype.ext eq
        subst s
        rw [eqk, signed_signed]
        exact Real.sin_nonneg_of_nonneg_of_le_pi t.property.1
          (t.property.2.trans (by linarith [Real.pi_pos]))

theorem arc_injective (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : {u // u ≠ i} → Bool) :
    Function.Injective (fun t : Set.Icc (0 : ℝ) (Real.pi / 2) => arc i j k ij ik a t) := by
  intro x y equal
  have component := congrArg (fun q : V (Fin 3) => q j) equal
  have ce : Real.cos x = Real.cos y := by
    have h : signed (a ⟨j, ij.symm⟩) (Real.cos x) =
        signed (a ⟨j, ij.symm⟩) (Real.cos y) := by simpa [arc, jk] using component
    simpa only [signed_signed] using congrArg (signed (a ⟨j, ij.symm⟩)) h
  apply Subtype.ext
  have hx : x.val ≤ Real.pi := x.property.2.trans (by linarith [Real.pi_pos])
  have hy : y.val ≤ Real.pi := y.property.2.trans (by linarith [Real.pi_pos])
  simpa only [Real.arccos_cos x.property.1 hx, Real.arccos_cos y.property.1 hy] using
    congrArg Real.arccos ce

theorem unit_speed (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : {u // u ≠ i} → Bool) (t : ℝ) :
    ∃ v : V (Fin 3), HasDerivAt (arc i j k ij ik a) v t ∧ ‖v‖ = 1 := by
  let jaxis : V (Fin 3) := EuclideanSpace.single j (signed (a ⟨j, ij.symm⟩) 1)
  let kaxis : V (Fin 3) := EuclideanSpace.single k (signed (a ⟨k, ik.symm⟩) 1)
  have shape : arc i j k ij ik a =
      fun s => Real.cos s • jaxis + Real.sin s • kaxis := by
    funext s
    apply PiLp.ext
    intro u
    rcases coordinates_all i j k ij ik jk u with equal | equal | equal
    · subst u
      simp [arc, jaxis, kaxis, ij, ik]
    · subst u
      cases h : a ⟨j, ij.symm⟩ <;> simp [arc, jaxis, kaxis, jk, signed, h]
    · subst u
      cases h : a ⟨k, ik.symm⟩ <;> simp [arc, jaxis, kaxis, jk.symm, signed, h]
  let v : V (Fin 3) := (-Real.sin t) • jaxis + Real.cos t • kaxis
  refine ⟨v, ?_, ?_⟩
  · rw [shape]
    exact ((Real.hasDerivAt_cos t).smul_const jaxis).add
      ((Real.hasDerivAt_sin t).smul_const kaxis)
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_eq_coords i j k ij ik jk]
    simp [v, jaxis, kaxis, ij, ik, jk, jk.symm, mul_pow, signed_sq]

theorem scaled_arc_length (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : {u // u ≠ i} → Bool) (r : ℝ) (hr : 0 ≤ r) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), ‖deriv (fun s => r • arc i j k ij ik a s) t‖) =
      r * (Real.pi / 2) := by
  have speed (t : ℝ) : ‖deriv (fun s => r • arc i j k ij ik a s) t‖ = r := by
    obtain ⟨v, differentiates, unit⟩ := unit_speed i j k ij ik jk a t
    have scaled : HasDerivAt (fun s => r • arc i j k ij ik a s) (r • v) t :=
      differentiates.const_smul r
    rw [scaled.deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, unit, mul_one]
  simp_rw [speed]
  simp [intervalIntegral.integral_const, mul_comm]


end SphericalCoordinateCounts
