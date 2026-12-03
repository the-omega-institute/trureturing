/- GID: D5/S3/Geometry/AngularReadouts/FixedTableAxialExposures
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FixedTableAxialExposures
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp joint error at a common start and two axial endpoints with fixed address tables. -/
import D5.S3.Geometry.AngularReadouts.AxialAddressMinimax

noncomputable section
open D5.S3.Geometry.AngularReadouts.AxialAddressMinimax

namespace D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures

/-- A single pair of address laws serves both the common starting exposure and the terminal comparison. -/
def Joint (t s d e : ℝ) : Prop :=
  ∃ P Q : Address → ℝ, Probability P ∧ Probability Q ∧ drift P Q ≤ d ∧
    (∀ h : Four, 0 < h.square → |readout P 0 h - readout Q 0 h| ≤ e) ∧
    ∀ h : Four, 0 < h.square → |readout P t h - readout Q s h| ≤ e

def jointMinimum (C : Calibration) : ℝ :=
  max ((threshold C.first C.second-C.budget)/5) (2*threshold C.first C.second/15)

def JointLaw (C : Calibration) (z : ℝ) : Prop :=
  ∀ e : ℝ, Joint C.first C.second C.budget e ↔ 0 ≤ C.budget ∧ z ≤ e

/-- Exact uniform tolerances when both the identity and terminal exposures use the same pair of tables. -/
theorem fixed_table_exposure_law (C : Calibration) : JointLaw C (jointMinimum C) := by
  obtain ⟨t,s,d⟩ := C
  intro e
  change Joint t s d e ↔ 0 ≤ d ∧ max ((threshold t s-d)/5) (2*threshold t s/15) ≤ e
  obtain ⟨lower, family⟩ := two_exposure_bounds t s
  constructor
  · rintro ⟨P,Q,p,q,hd,startBound,endBound⟩
    have floor := lower P Q e p q startBound endBound
    have endOnly : Feasible t s d e := ⟨P,Q,p,q,hd,endBound⟩
    have ⟨db, eb⟩ := (axial_address_minimax ⟨t,s,d⟩ e).mp endOnly
    change max (threshold t s-d) 0/5 ≤ e at eb
    exact ⟨db,max_le ((by linarith [le_max_left (threshold t s-d) 0] : (threshold t s-d)/5 ≤ e))
      floor⟩
  · rintro ⟨hd,ge⟩
    have ea := (max_le_iff.mp ge).1
    have eb := (max_le_iff.mp ge).2
    have construct (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) (cost : l*threshold t s ≤ d)
        (atStart : 2/5*(l*threshold t s) ≤ e) (atEnd : (1-l)*threshold t s/5 ≤ e) :
        Joint t s d e := by
      obtain ⟨P,Q,p,q,driftEq,startBound,endBound⟩ := family l lo hi
      exact ⟨P,Q,p,q,driftEq.le.trans cost,fun h hh => (startBound h hh).trans atStart,
        fun h hh => (endBound h hh).trans atEnd⟩
    by_cases saturated : threshold t s/3 ≤ d
    · apply construct (1/3) (by norm_num) (by norm_num) <;> linarith
    · have ht : 0 < threshold t s := by linarith
      have low : 0 ≤ d/threshold t s := div_nonneg hd ht.le
      have bounded : d/threshold t s ≤ 1 := (div_le_one ht).mpr (by linarith)
      have hmul := div_mul_cancel₀ d ht.ne'
      apply construct (d/threshold t s) low bounded hmul.le
      · rw [hmul]; linarith
      · rw [sub_mul,one_mul,hmul]; exact ea

end D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures
