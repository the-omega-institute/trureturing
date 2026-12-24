/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetBoundsOperations
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Bounds Operations for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetBounds

open Finset Finsupp MvPowerSeries
namespace NymanTaylor

def constantBounds (a : ℚ) : Bounds := ⟨a,a⟩

theorem constantBounds_sound (a : ℚ) : (constantBounds a).Holds (a : ℝ) := by
  exact ⟨le_rfl,le_rfl⟩

def JetBounds.constant {ι : Type*} [DecidableEq ι] (I : Bounds) : JetBounds ι :=
  fun m => if m = 0 then I else constantBounds 0

theorem JetBounds.constant_sound {ι : Type*} [DecidableEq ι] {I : Bounds} {x : ℝ}
    (hx : I.Holds x) (n : ℕ) :
    (JetBounds.constant (ι := ι) I).Encloses (MvPowerSeries.C x) n := by
  intro m _
  by_cases h : m = 0
  · subst m
    simpa [JetBounds.constant] using hx
  · simpa only [JetBounds.constant,if_neg h,MvPowerSeries.coeff_C_of_ne_zero h, Rat.cast_zero]
      using constantBounds_sound 0

def JetBounds.coordinate {ι : Type*} [DecidableEq ι] (i : ι) : JetBounds ι :=
  fun m => if m i = 1 ∧ m.support = {i} then constantBounds 1 else constantBounds 0

theorem JetBounds.coordinate_sound {ι : Type*} [DecidableEq ι] (i : ι) (n : ℕ) :
    (JetBounds.coordinate i).Encloses (MvPowerSeries.X i) n := by
  intro m _
  have hEq : (m i = 1 ∧ m.support = {i}) ↔ m = single i 1 := by
    constructor
    · rintro ⟨hi, hs⟩
      ext j
      by_cases h : j = i
      · subst j
        simp [hi]
      · have hz : m j = 0 := notMem_support_iff.mp (by simpa [hs] using h)
        simp [h, hz]
    · rintro rfl
      simp
  by_cases h : m = single i 1
  · rw [JetBounds.coordinate, if_pos (hEq.mpr h), h, MvPowerSeries.coeff_index_single_X]
    simpa using constantBounds_sound 1
  · simpa [JetBounds.coordinate,MvPowerSeries.coeff_X,hEq,h,Ne.symm h] using constantBounds_sound 0

def JetBounds.scale {ι : Type*} (I : Bounds) (J : JetBounds ι) : JetBounds ι :=
  fun m => I.mul (J m)

theorem JetBounds.scale_sound {ι : Type*} {I : Bounds} {x : ℝ}
    {J : JetBounds ι} {p : MvPowerSeries ι ℝ} {n : ℕ}
    (hx : I.Holds x) (hp : J.Encloses p n) :
    (JetBounds.scale I J).Encloses (MvPowerSeries.C x*p) n := by
  intro m hm
  rw [MvPowerSeries.coeff_C_mul]
  exact Bounds.mul_sound hx (hp m hm)

def JetBounds.pow {ι : Type*} [Fintype ι] [DecidableEq ι] (I : JetBounds ι) :
    ℕ → JetBounds ι
  | 0 => JetBounds.constant (constantBounds 1)
  | n+1 => I.mul (I.pow n)

theorem JetBounds.pow_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : JetBounds ι} {p : MvPowerSeries ι ℝ} {n : ℕ}
    (hp : I.Encloses p n) (d : ℕ) :
    (I.pow d).Encloses (p^d) n := by
  induction d with
  | zero =>
    simpa [JetBounds.pow] using
      (JetBounds.constant_sound (ι := ι) (constantBounds_sound 1) n)
  | succ d hd =>
    simpa only [JetBounds.pow,pow_succ'] using JetBounds.mul_sound hp hd

def JetBounds.pderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : JetBounds ι) (i : ι) : JetBounds ι :=
  fun m => (I (ofCoordinates fun j => m j + if j = i then 1 else 0)).mul
    (constantBounds (m i+1))

theorem JetBounds.pderiv_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : JetBounds ι} {p : MvPowerSeries ι ℝ} {n : ℕ}
    (hp : I.Encloses p (n+1)) (i : ι) :
    (I.pderiv i).Encloses (MvPowerSeries.pderiv i p) n := by
  intro m hm
  have hDeg : (m+single i 1).degree = m.degree+1 := by
    simp [Finsupp.degree_eq_sum,Finset.sum_add_distrib,Finsupp.single_apply]
  rw [MvPowerSeries.coeff_pderiv]
  have hIndex : ofCoordinates (fun j => m j + if j = i then 1 else 0) =
      m + single i 1 := by
    ext j
    simp [ofCoordinates_apply, Finsupp.single_apply, eq_comm]
  have hBound : (m+single i 1).degree < n+1 := by rw [hDeg]; omega
  have h := Bounds.mul_sound (hp _ hBound) (constantBounds_sound ((m i : ℚ)+1))
  simpa [JetBounds.pderiv, hIndex] using h

def JetBounds.homogeneous {ι : Type*} (I : JetBounds ι) (d : ℕ) : JetBounds ι :=
  fun m => if m.degree = d then I m else constantBounds 0

theorem JetBounds.homogeneous_sound {ι : Type*} {I : JetBounds ι} {p : MvPowerSeries ι ℝ}
    {n : ℕ} (hp : I.Encloses p n) (d : ℕ) :
    (I.homogeneous d).Encloses (p.homogeneousComponent d) n := by
  intro m hm
  rw [MvPowerSeries.coeff_homogeneousComponent]
  by_cases h : m.degree = d
  · simpa only [JetBounds.homogeneous,if_pos h] using hp m hm
  · simpa only [JetBounds.homogeneous,if_neg h, Rat.cast_zero] using constantBounds_sound 0

end NymanTaylor
