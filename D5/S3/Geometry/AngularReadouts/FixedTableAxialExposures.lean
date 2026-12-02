/- GID: D5/S3/Geometry/AngularReadouts/FixedTableAxialExposures
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FixedTableAxialExposures
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp joint error at a common start and two axial endpoints with fixed address tables. -/
import D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
import Batteries.Tactic.OpenPrivate

noncomputable section
open D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
open private gate_coords ham_coords conj_coords axes mass mass_drift readout_contrast contrast_bound
  parity_probability parity_drift shape_range blend blend_drift blend_range blend_readout
  parity_readout angular fourthSum paired crossed
  from D5.S3.Geometry.AngularReadouts.AxialAddressMinimax

namespace D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures

/-- A single pair of address laws serves both the common starting exposure and the terminal comparison. -/
def Joint (t s d e : ℝ) : Prop :=
  ∃ P Q : Address → ℝ, Probability P ∧ Probability Q ∧ drift P Q ≤ d ∧
    (∀ h : Four, 0 < h.square → |readout P 0 h - readout Q 0 h| ≤ e) ∧
    ∀ h : Four, 0 < h.square → |readout P t h - readout Q s h| ≤ e

private def meanAxes (f : Four → ℝ) : ℝ := (∑ i, f (axes i))/4

set_option maxHeartbeats 3000000 in
private theorem startGate (w : Address) :
    meanAxes (click 0 w) = 4/5 - (if pos w then 2/5 else 0) := by
  rcases w with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [meanAxes,Fin.sum_univ_four,axes,click,
      D5.S3.Geometry.AngularReadouts.PairedRouteReference.meter,transported,Four.inner,Four.square,
      ham_coords,conj_coords,gate_coords,pos,evenGate]

private theorem startMean (P : Address → ℝ) (hP : Probability P) :
    meanAxes (readout P 0) = 4/5 - (2/5)*mass P := by
  have eq : meanAxes (readout P 0) = ∑ w, P w * meanAxes (click 0 w) := by
    unfold meanAxes readout
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.mul_sum]
    ring
  rw [eq]
  simp_rw [startGate, mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hP.2,one_mul]
  congr 1
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split <;> ring

private theorem startBound (P Q : Address → ℝ) (hP : Probability P) (hQ : Probability Q)
    (e : ℝ) (hb : ∀ h : Four, 0 < h.square → |readout P 0 h - readout Q 0 h| ≤ e) :
    |(2/5)*(mass P - mass Q)| ≤ e := by
  have b (i : Fin 4) := abs_le.mp (hb (axes i) (by fin_cases i <;> norm_num [axes,Four.square]))
  have c : |meanAxes (readout P 0) - meanAxes (readout Q 0)| ≤ e := by
    unfold meanAxes
    simp only [Fin.sum_univ_four]
    exact abs_le.mpr ⟨by linarith [(b 0).1,(b 1).1,(b 2).1,(b 3).1],
      by linarith [(b 0).2,(b 1).2,(b 2).2,(b 3).2]⟩
  rw [startMean _ hP,startMean _ hQ] at c
  have cc := abs_le.mp c
  exact abs_le.mpr ⟨by linarith [cc.2],by linarith [cc.1]⟩

private theorem floorBound (t s d e : ℝ) (a : Joint t s d e) : 2*threshold t s/15 ≤ e := by
  obtain ⟨P,Q,hP,hQ,_,h0,h1⟩ := a
  have hs := abs_le.mp (startBound P Q hP hQ e h0)
  have hc := contrast_bound _ _ e h1
  rw [readout_contrast P hP,readout_contrast Q hQ] at hc
  have cc := abs_le.mp hc
  unfold threshold
  rcases le_total (shape t) (shape s) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [cc.2,hs.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [cc.1,hs.2]

private theorem startTable (a b : ℝ) (h : Four) (hh : 0 < h.square) :
    |readout (parityWeight a) 0 h - readout (parityWeight b) 0 h| ≤ 2/5*|a-b| := by
  rw [parity_readout _ _ _ hh,parity_readout _ _ _ hh]
  have hshape : shape 0 = 0 := by norm_num [shape,normFactor]
  rw [hshape]
  set z := fourthSum h-2*paired h-2*crossed h
  have zabs : |z| ≤ h.square^2 := by
    unfold z fourthSum paired crossed Four.square
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (h.a^2),sq_nonneg (h.b^2),sq_nonneg (h.c^2),sq_nonneg (h.d^2)]
    · nlinarith [mul_nonneg (sq_nonneg h.a) (sq_nonneg h.b),
        mul_nonneg (sq_nonneg h.c) (sq_nonneg h.d),
        mul_nonneg (by positivity : 0≤h.a^2+h.b^2) (by positivity : 0≤h.c^2+h.d^2)]
  have eq : 2/3-2/15*angular a 0 h/h.square^2-(2/3-2/15*angular b 0 h/h.square^2) =
      -(2/5)*(a-b)*z/h.square^2 := by unfold angular z; ring
  rw [eq,abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg h.square)]
  norm_num
  apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
  exact mul_le_mul_of_nonneg_left zabs (by positivity)

def jointMinimum (C : Calibration) : ℝ :=
  max ((threshold C.first C.second-C.budget)/5) (2*threshold C.first C.second/15)

def JointLaw (C : Calibration) (z : ℝ) : Prop :=
  ∀ e : ℝ, Joint C.first C.second C.budget e ↔ 0 ≤ C.budget ∧ z ≤ e

/-- Exact uniform tolerances when both the identity and terminal exposures use the same pair of tables. -/
theorem fixed_table_exposure_law (C : Calibration) : JointLaw C (jointMinimum C) := by
  obtain ⟨t,s,d⟩ := C
  intro e
  change Joint t s d e ↔ 0 ≤ d ∧ max ((threshold t s-d)/5) (2*threshold t s/15) ≤ e
  constructor
  · intro a
    have floor := floorBound t s d e a
    obtain ⟨P,Q,p,q,hd,_,endBound⟩ := a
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
      have good (x : ℝ) := blend_range l (shape x) lo hi (shape_range x).1 (shape_range x).2
      refine ⟨_,_,parity_probability _ (good s).1 (good s).2,
        parity_probability _ (good t).1 (good t).2,?_,?_,?_⟩
      · rwa [blend_drift _ _ _ lo]
      · intro h hh
        have b := startTable (blend l (shape s)) (blend l (shape t)) h hh
        rw [← parity_drift (blend l (shape s)) (blend l (shape t)),blend_drift _ _ _ lo] at b
        exact b.trans atStart
      · exact fun h hh => (blend_readout t s l h hh hi).trans atEnd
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
