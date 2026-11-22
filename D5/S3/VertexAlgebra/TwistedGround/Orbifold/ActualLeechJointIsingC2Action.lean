/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Negative modes of the actual Leech axes on the odd relative C2 quotient. -/

import D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechExtensionC2
import D5.S3.VertexAlgebra.Lattice.LeechFrame.ActualLeechIsingFrame
import D5.S3.VertexAlgebra.Lattice.LeechFrame.ActualLeechNormFourFrame
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2Cyclic

/-! The negative Virasoro modes of the actual Leech Ising axes on the full
fixed-source relative C₂ quotient of the odd twisted sector. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechJointIsingC2

open ActualLeechHyperbolic (leechData leech_spec)
open ActualLeechNormFourFrame (charge charge_norm)
open ActualLeechIsingFrame (AxisIndex sign)
open ActualLeechExtensionC2 (relativeOddC2 LeechRelativeOddQuotient)
open HalfFock.LatticeHalfFockParityField (paritySpace)
open HalfFock.NormFourFirstGradeSpectrum (normFourFixedSource)
open LatticeGeneratingFieldLocality (LatticeData)
open LatticeInvolution (FixedCarrier fixedMode fixedTranslation)
open NormFourAxisRelativeC2 (Odd ρ)
open scoped NormFourAxisRelativeC2 BigOperators VertexOperator

open private fixedInclusion finsum_mem from D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

section FixedSource

variable {D : LatticeData} {hu : IsUnit D.G.det}

theorem fixed_mode_mem_relativeOddC2 (u : FixedCarrier D) (m : Odd D hu)
    (n : ℤ) (hn : n ≤ -2) : ρ u n m ∈ relativeOddC2 D hu := by
  suffices h : ∀ k : ℕ, ∀ v : FixedCarrier D,
      ρ v (-(k : ℤ) - 2) m ∈ relativeOddC2 D hu by
    simpa only [show -(((-n - 2).toNat : ℕ) : ℤ) - 2 = n by omega] using h (-n - 2).toNat u
  intro k
  induction k with
  | zero =>
    intro v
    exact Submodule.subset_span ⟨v, m, rfl⟩
  | succ k ih =>
    intro v
    have hm := ih (fixedTranslation D v)
    have hT := OriginalOrbifoldTranslation.vm_translation D hu (-(k : ℤ) - 2) v m
    change ρ (fixedTranslation D v) (-(k : ℤ) - 2) m =
      -((-(k : ℤ) - 2 : ℤ) : ℂ) • ρ v (-(k : ℤ) - 2 - 1) m at hT
    rw [hT] at hm
    have hc : -((-(k : ℤ) - 2 : ℤ) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (by exact_mod_cast (show -(k : ℤ) - 2 ≠ 0 by omega))
    rw [Nat.cast_succ, show -((k : ℤ) + 1) - 2 = -(k : ℤ) - 2 - 1 by omega]
    exact (Submodule.smul_mem_iff _ hc).mp hm

private theorem fixed_source_generator_preserved (u v : FixedCarrier D) (m : Odd D hu)
    (p : ℤ) (hp : p ≤ 0) :
    ρ u p (ρ v (-2) m) ∈ relativeOddC2 D hu := by
  let C := relativeOddC2 D hu
  let f (i : ℕ) : Odd D hu := StateFieldResidueReconstruction.integerBinomial p i •
    ρ (fixedMode D u i v) (p + -2 - i) m
  have hsum : (∑ᶠ i : ℕ, f i) ∈ C :=
    @finsum_mem (Odd D hu) (paritySpace D hu (-1)).addCommMonoid
      (paritySpace D hu (-1)).module C f
      (fun i => C.smul_mem _ (fixed_mode_mem_relativeOddC2 (fixedMode D u i v) m _ (by omega)))
  have hsub : ρ u p (ρ v (-2) m) - ρ v (-2) (ρ u p m) ∈ C :=
    Eq.mpr (congrArg (fun w : Odd D hu => w ∈ C) (FixedSourceIsing.odd_commutator u v m p (-2))) hsum
  exact (C.sub_mem_iff_left (fixed_mode_mem_relativeOddC2 v (ρ u p m) (-2) le_rfl)).mp hsub

/-- All nonpositive integer modes of every fixed source preserve full relative C₂. -/
theorem fixed_mode_preserves_relativeOddC2 (u : FixedCarrier D) (p : ℤ) (hp : p ≤ 0) :
    relativeOddC2 D hu ≤ (relativeOddC2 D hu).comap (ρ u p) := by
  let S : Set (Odd D hu) := {z | ∃ (v : FixedCarrier D) (m : Odd D hu), z = ρ v (-2) m}
  have h : ∀ x ∈ S, ρ u p x ∈ relativeOddC2 D hu := by
    rintro _ ⟨v, m, rfl⟩
    exact fixed_source_generator_preserved u v m p hp
  exact @Submodule.span_le ℂ (Odd D hu) _ (paritySpace D hu (-1)).addCommMonoid
    (paritySpace D hu (-1)).module S ((relativeOddC2 D hu).comap (ρ u p)) |>.mpr h

/-- The relative C₂ of each embedded axis maps into the full fixed-source relative C₂. -/
theorem axis_relativeC2_le (a : LatticeGeneratingFieldLocality.Charge D) (s : ℂ) :
    NormFourAxisRelativeC2.relativeC2 D hu a s ≤ relativeOddC2 D hu := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, m, rfl⟩
  exact Submodule.subset_span ⟨fixedInclusion v, m, rfl⟩

end FixedSource

local notation "uΛ" => And.left (And.right leech_spec)
local notation "pΛ" => And.left (And.right (And.right leech_spec))
local notation "C" => relativeOddC2 leechData uΛ

abbrev LeechOdd := NormFourAxisRelativeC2.Odd leechData uΛ
abbrev Q := LeechRelativeOddQuotient

/-- The projection to the full relative quotient. -/
def oddClass : LeechOdd →ₗ[ℂ] Q := (C).mkQ

private theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by
  cases s <;> norm_num [sign]

/-- The Virasoro mode of the actual axis on the odd twisted sector. -/
def oddMode (p : AxisIndex) (n : ℤ) : Module.End ℂ LeechOdd :=
  NormFourAxisRelativeC2.axisMode leechData uΛ (charge p.1) (sign p.2) n

theorem axisMode_on_odd (p : AxisIndex) (n : ℤ) (v : LeechOdd) :
    ActualLeechIsingFrame.axisMode p n (0, v) = (0, oddMode p n v) := by
  change ((OriginalOrbifoldField.Y leechData uΛ pΛ
    (normFourFixedSource leechData (charge p.1) (sign p.2), 0))[[n+1]]) (0, v) = _
  exact (OriginalOrbifoldField.Y_fixed_ncoeff_apply leechData uΛ pΛ (n + 1)
    (normFourFixedSource leechData (charge p.1) (sign p.2)) (0, v)).trans
      (Prod.ext (map_zero (fixedMode leechData
        (normFourFixedSource leechData (charge p.1) (sign p.2)) (n + 1))) rfl)

theorem oddMode_preserves (p : AxisIndex) (n : ℤ) (hn : n ≤ -1) :
    C ≤ (C).comap (oddMode p n) :=
  fixed_mode_preserves_relativeOddC2 _ (n + 1) (by omega)

/-- The actual negative Virasoro modes descended to the same full relative quotient. -/
def quotientMode (p : AxisIndex) (n : ℤ) (hn : n ≤ -1) : Module.End ℂ Q :=
  (C).mapQ C (oddMode p n) (oddMode_preserves p n hn)

theorem quotientMode_oddClass (p : AxisIndex) (n : ℤ) (hn : n ≤ -1) (v : LeechOdd) :
    quotientMode p n hn (oddClass v) = oddClass (oddMode p n v) := rfl

theorem oddMode_mem (p : AxisIndex) (n : ℤ) (hn : n ≤ -3) (v : LeechOdd) :
    oddMode p n v ∈ C :=
  fixed_mode_mem_relativeOddC2 _ v (n + 1) (by omega)

theorem quotientMode_eq_zero (p : AxisIndex) (n : ℤ) (hn : n ≤ -3) :
    quotientMode p n (by omega) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (C).mkQ_surjective z
  change oddClass (oddMode p n v) = 0
  exact (Submodule.Quotient.mk_eq_zero C).mpr (oddMode_mem p n hn v)

/-- All negative Virasoro modes commute in the full relative quotient. -/
theorem quotientModes_commute (p q : AxisIndex) (m n : ℤ) (hm : m ≤ -1) (hn : n ≤ -1) :
    Commute (quotientMode p m hm) (quotientMode q n hn) := by
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (C).mkQ_surjective z
  change oddClass (oddMode p m (oddMode q n v)) =
    oddClass (oddMode q n (oddMode p m v))
  by_cases hpq : p = q
  · subst q
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero C).mpr
    by_cases hmn : m = n
    · simp [hmn]
    · have h := congrArg Prod.snd (ActualLeechIsingFrame.axis_virasoro p m n (0, v))
      have hneg : m + n ≠ 0 := by omega
      simp only [axisMode_on_odd, ite_eq_right hneg, add_zero, Prod.snd_sub] at h
      rw [h]
      exact (C).smul_mem _ (oddMode_mem p (m + n) (by omega) v)
  · have h := congrArg Prod.snd (LinearMap.congr_fun
        (ActualLeechIsingFrame.axis_modes_commute hpq m n).eq (0, v))
    simp only [Module.End.mul_apply, axisMode_on_odd] at h
    rw [h]

theorem quotientMode_cube (p : AxisIndex) :
    quotientMode p (-2) (by decide) ^ 3 = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (C).mkQ_surjective z
  change oddClass (oddMode p (-2) (oddMode p (-2) (oddMode p (-2) v))) = 0
  apply (Submodule.Quotient.mk_eq_zero C).mpr
  let A := NormFourAxisRelativeC2.relativeC2 leechData uΛ (charge p.1) (sign p.2)
  have h : A.mkQ (oddMode p (-2) (oddMode p (-2) (oddMode p (-2) v))) = 0 :=
    NormFourAxisRelativeC2.axis_cube_mod (charge_norm p.1) (sign_sq p.2) v
  exact axis_relativeC2_le (charge p.1) (sign p.2) ((Submodule.Quotient.mk_eq_zero A).mp h)

/-- The first descendant of an actual odd highest-weight vector of weight zero vanishes. -/
theorem odd_highest_weight_zero_level_one (p : AxisIndex) (v : LeechOdd)
    (hweight : oddMode p 0 v = 0)
    (hpos : ∀ n : ℤ, 0 < n → oddMode p n v = 0) : oddMode p (-1) v = 0 := by
  exact FixedSourceIsing.highest_weight_zero_level_one v (charge_norm p.1) (sign_sq p.2)
    hweight hpos

/-- Exact level-two coefficient for each of the three possible highest weights.
The zero-weight relation follows from the vanishing first descendant. -/
theorem odd_highest_weight_square (p : AxisIndex) (v : LeechOdd) (h : ℂ)
    (hlabel : h = 0 ∨ h = 1/2 ∨ h = 1/16)
    (hweight : oddMode p 0 v = h • v)
    (hpos : ∀ n : ℤ, 0 < n → oddMode p n v = 0) :
    oddMode p (-1) (oddMode p (-1) v) =
      (if h = 0 then 0 else (4*h+2)/3) • oddMode p (-2) v := by
  rcases hlabel with rfl | hlabel
  · have hz := odd_highest_weight_zero_level_one p v (by simpa only [zero_smul] using hweight) hpos
    rw [ite_eq_left (show (0 : ℂ) = 0 from rfl), zero_smul, hz, map_zero]
  · have hnz : h ≠ 0 := by rcases hlabel with rfl | rfl <;> norm_num
    rw [ite_eq_right hnz]
    exact NormFourAxisRelativeC2.odd_highest_weight_level_two (charge_norm p.1) (sign_sq p.2)
      v h hlabel hweight hpos

#print axioms odd_highest_weight_zero_level_one
#print axioms odd_highest_weight_square

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechJointIsingC2
