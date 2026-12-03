/- GID: D5/S3/Geometry/UnitQuaternions/PairedFrameCorrectionMenu
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PairedFrameCorrectionMenu
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The common-gate correction has four quaternion targets with sharp one-to-four-menu thresholds. -/
import D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu
open HurwitzEndpointMoment (Address Gate unit sign)
open BilateralRouteMoments (endpoint)
open scoped Quaternion

def frame (b : Bool) (g : Gate) : ℍ[ℝ] := unit g.1 * endpoint b * star (unit g.2)
def corrector (g : Gate) : ℍ[ℝ] := frame true g * star (frame false g)

private theorem unit_energy (a : Address) : Quaternion.normSq (unit a) = 1 := by
  obtain ⟨a,b,c⟩ := a
  cases a <;> cases b <;> cases c <;> norm_num [unit,sign,Quaternion.normSq_def']

private theorem centre_product :
    endpoint true * star (endpoint false) = (⟨180/181,19/181,0,0⟩ : ℍ[ℝ]) := by
  have hs : (Real.sqrt 575761)^2=(575761:ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 575761 ≠ 0 := by positivity
  ext <;> norm_num [endpoint, smul_eq_mul] <;> field_simp [hn] <;> nlinarith only [hs]

/-- The common right gate cancels in the physical output correction. -/
private theorem corrector_eq (g : Gate) :
    corrector g = ⟨180/181,0,
      19/181*((sign g.1.1*sign g.1.2.1+sign g.1.2.2)/2),
      19/181*((sign g.1.1*sign g.1.2.2-sign g.1.2.1)/2)⟩ := by
  have r : star (unit g.2)*unit g.2 = 1 := by rw [Quaternion.star_mul_self,unit_energy];rfl
  have cancel : corrector g = unit g.1 * (endpoint true * star (endpoint false)) * star (unit g.1) := by
    simp only [corrector,frame,star_mul,star_star]
    calc
      _ = unit g.1 * endpoint true * (star (unit g.2) * unit g.2) *
          star (endpoint false) * star (unit g.1) := by noncomm_ring
      _ = _ := by rw [r,mul_one]; simp only [mul_assoc]
  rw [cancel,centre_product]
  obtain ⟨⟨a,b,c⟩,r⟩ := g
  cases a <;> cases b <;> cases c <;> ext <;> norm_num [unit,sign]

abbrev Q := ℍ[ℝ]
abbrev UnitCorrection := {q : Q // Quaternion.normSq q = 1}

/-- The real Euclidean dot product of quaternion coordinates. -/
def dot (q v : Q) : ℝ :=
  q.re * v.re + q.imI * v.imI + q.imJ * v.imJ + q.imK * v.imK

/-- On unit lifts this is the squared absolute projective overlap. -/
def squaredOverlap (q v : Q) : ℝ := (dot q v) ^ 2

private theorem dot_eq_re_mul_star (q v : Q) : dot q v = (q * star v).re := by
  simp only [dot, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star] ; ring

private theorem dot_add_right (q u v : Q) : dot q (u + v) = dot q u + dot q v := by
  simp [dot] ; ring

private theorem dot_neg_right (q v : Q) : dot q (-v) = -dot q v := by
  simp [dot] ; ring

private theorem dot_smul_left (a : ℝ) (q v : Q) : dot (a • q) v = a * dot q v := by
  simp only [dot, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul] ; ring

private theorem dot_self (q : Q) : dot q q = Quaternion.normSq q := by
  simp only [dot, Quaternion.normSq_def'] ; ring

private theorem dot_sq_le_normSq (q v : Q) :
    dot q v ^ 2 ≤ Quaternion.normSq q * Quaternion.normSq v := by
  have h : Quaternion.normSq (q * star v) = Quaternion.normSq q * Quaternion.normSq v := by
    rw [map_mul, Quaternion.normSq_star]
  rw [dot_eq_re_mul_star, ← h]
  simp only [Quaternion.normSq_def']
  nlinarith only [sq_nonneg (q * star v).imI, sq_nonneg (q * star v).imJ,
    sq_nonneg (q * star v).imK]

private theorem normSq_add_dot (u v : Q) :
    Quaternion.normSq (u + v) = Quaternion.normSq u + Quaternion.normSq v + 2 * dot u v := by
  simp [Quaternion.normSq_def', dot] ; ring

private theorem min_sq_le_sum_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (a ^ 2) (b ^ 2) ≤ (a + b) ^ 2 / 4 := by
  rcases le_total a b with h | h
  · have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3 * a + b by linarith)
    exact (min_le_left _ _).trans (by nlinarith only [hp])
  · have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a + 3 * b by linarith)
    exact (min_le_right _ _).trans (by nlinarith only [hp])

private theorem min_sq_le_sum {a b : ℝ} (h : 0 ≤ a * b) :
    min (a ^ 2) (b ^ 2) ≤ (a + b) ^ 2 / 4 := by
  rcases mul_nonneg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact min_sq_le_sum_of_nonneg ha hb
  · simpa only [← neg_add, neg_sq] using
      (min_sq_le_sum_of_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr hb))

/-- If the centre dots have the same sign, the sum of the lifts bounds their overlap. -/
private theorem pair_same_sign_bound {q u v : Q} (hq : Quaternion.normSq q = 1)
    (hu : Quaternion.normSq u = 1) (hv : Quaternion.normSq v = 1)
    (hd : 0 ≤ dot q u * dot q v) :
    min (squaredOverlap q u) (squaredOverlap q v) ≤ (1 + dot u v) / 2 := by
  have hs := dot_sq_le_normSq q (u + v)
  rw [hq, one_mul, dot_add_right, normSq_add_dot, hu, hv] at hs
  unfold squaredOverlap
  exact (min_sq_le_sum hd).trans (by linarith only [hs])

/-- If the centre dots have opposite signs, the difference of the lifts gives the bound. -/
private theorem pair_opposite_sign_bound {q u v : Q} (hq : Quaternion.normSq q = 1)
    (hu : Quaternion.normSq u = 1) (hv : Quaternion.normSq v = 1)
    (hd : dot q u * dot q v ≤ 0) :
    min (squaredOverlap q u) (squaredOverlap q v) ≤ (1 - dot u v) / 2 := by
  have hv' : Quaternion.normSq (-v) = 1 := by simpa only [Quaternion.normSq_neg] using hv
  have hd' : 0 ≤ dot q u * dot q (-v) := by
    rw [dot_neg_right, mul_neg]
    exact neg_nonneg.mpr hd
  simpa only [squaredOverlap, dot_neg_right, neg_sq, sub_eq_add_neg] using
    (pair_same_sign_bound hq hu hv' hd')

/-- The two Gram bounds give a sign-insensitive upper bound for any two unit lifts. -/
private theorem pair_overlap_le {q u v : Q} (hq : Quaternion.normSq q = 1)
    (hu : Quaternion.normSq u = 1) (hv : Quaternion.normSq v = 1) :
    min (squaredOverlap q u) (squaredOverlap q v) ≤ (1 + |dot u v|) / 2 := by
  rcases le_total 0 (dot q u * dot q v) with hd | hd
  · exact (pair_same_sign_bound hq hu hv hd).trans (by linarith only [le_abs_self (dot u v)])
  · exact (pair_opposite_sign_bound hq hu hv hd).trans
      (by linarith only [neg_le_abs (dot u v)])

def c : ℝ := 180 / 181
def s : ℝ := 19 / 181
def middleOverlap : ℝ := (1 + c ^ 2) / 2

/-- The target order is positive j, positive k, negative j, negative k. -/
def target : Fin 4 → Q :=
  ![⟨c, 0, s, 0⟩, ⟨c, 0, 0, s⟩, ⟨c, 0, -s, 0⟩, ⟨c, 0, 0, -s⟩]

private theorem target_unit (i : Fin 4) : Quaternion.normSq (target i) = 1 := by
  fin_cases i <;> norm_num [target, c, s, Quaternion.normSq_def']

private theorem opposite_axis_dot : dot (target 0) (target 2) = c ^ 2 - s ^ 2 := by
  norm_num [dot, target, c, s]

/-- On the opposite j-axis pair, the explicit difference branch has ceiling s². -/
private theorem opposite_axis_opposite_sign_le (q : UnitCorrection)
    (hd : dot q.val (target 0) * dot q.val (target 2) ≤ 0) :
    min (squaredOverlap q.val (target 0)) (squaredOverlap q.val (target 2)) ≤ s ^ 2 := by
  have h := pair_opposite_sign_bound q.property (target_unit 0) (target_unit 2) hd
  rw [opposite_axis_dot] at h
  exact h.trans (by norm_num [c,s])

private theorem opposite_axis_le (q : UnitCorrection) :
    min (squaredOverlap q.val (target 0)) (squaredOverlap q.val (target 2)) ≤ c ^ 2 := by
  rcases le_total 0 (dot q.val (target 0) * dot q.val (target 2)) with hd | hd
  · have h := pair_same_sign_bound q.property (target_unit 0) (target_unit 2) hd
    rw [opposite_axis_dot] at h
    exact h.trans (by norm_num [c,s])
  · exact (opposite_axis_opposite_sign_le q hd).trans (by norm_num [c, s])

private theorem target_dot_le (i j : Fin 4) (hij : i ≠ j) :
    |dot (target i) (target j)| ≤ c ^ 2 := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | norm_num [target, dot, c, s]

/-- A threshold is feasible if every target admits a correction from the same menu. -/
def Covers (n : ℕ) (threshold : ℝ) : Prop :=
  ∃ centers : Fin n → UnitCorrection,
    ∀ i : Fin 4, ∃ j : Fin n, threshold ≤ squaredOverlap (centers j).val (target i)

def identity : UnitCorrection :=
  ⟨⟨1, 0, 0, 0⟩, by norm_num [Quaternion.normSq_def']⟩

private theorem middleOverlap_pos : 0 < middleOverlap := by
  unfold middleOverlap
  positivity

private def midpointRaw (positive : Bool) : Q :=
  let a := if positive then s / 2 else -(s / 2)
  ⟨c, 0, a, a⟩

private theorem midpointRaw_normSq (positive : Bool) :
    Quaternion.normSq (midpointRaw positive) = middleOverlap := by
  cases positive <;> norm_num [midpointRaw, c, s, middleOverlap, Quaternion.normSq_def']

private theorem midpointScale_sq : (Real.sqrt middleOverlap)⁻¹ ^ 2 = middleOverlap⁻¹ := by
  rw [inv_pow, Real.sq_sqrt middleOverlap_pos.le]

/-- The two centres normalize the sum of the lifts with the same imaginary sign. -/
def midpointCenter (positive : Bool) : UnitCorrection :=
  ⟨(Real.sqrt middleOverlap)⁻¹ • midpointRaw positive, by
    rw [Quaternion.normSq_smul, midpointScale_sq, midpointRaw_normSq,
      inv_mul_cancel₀ middleOverlap_pos.ne']⟩

private def targetIsPositive (i : Fin 4) : Bool := decide (i.val < 2)

private theorem midpointRaw_dot (i : Fin 4) :
    dot (midpointRaw (targetIsPositive i)) (target i) = middleOverlap := by
  fin_cases i <;> norm_num [midpointRaw, targetIsPositive, target, dot, c, s, middleOverlap]

private theorem midpointCenter_overlap (i : Fin 4) :
    squaredOverlap (midpointCenter (decide (i.val < 2))).val (target i) = middleOverlap := by
  change squaredOverlap (midpointCenter (targetIsPositive i)).val (target i) = middleOverlap
  simp only [squaredOverlap, midpointCenter, dot_smul_left, mul_pow, midpointScale_sq,
    midpointRaw_dot]
  rw [pow_two, ← mul_assoc, inv_mul_cancel₀ middleOverlap_pos.ne', one_mul]

private theorem one_lower : Covers 1 (c ^ 2) := by
  refine ⟨fun _ => identity, fun i => ⟨0, ?_⟩⟩
  fin_cases i <;> norm_num [squaredOverlap, identity, target, dot, c, s]

private theorem one_upper {t : ℝ} (h : Covers 1 t) : t ≤ c ^ 2 := by
  obtain ⟨centers, hcover⟩ := h
  have h0 (i : Fin 4) : t ≤ squaredOverlap (centers 0).val (target i) := by
    obtain ⟨j, hj⟩ := hcover i
    have hj0 : j = 0 := Subsingleton.elim _ _
    simpa only [hj0] using hj
  exact (le_min (h0 0) (h0 2)).trans (opposite_axis_le (centers 0))

private def midpointMenu {n : ℕ} (j : Fin n) : UnitCorrection :=
  if j.val = 0 then midpointCenter true else if j.val = 1 then midpointCenter false else identity

private theorem middle_lower {n : ℕ} (hn : 2 ≤ n) : Covers n middleOverlap := by
  refine ⟨midpointMenu, ?_⟩
  intro i
  let j : Fin n := ⟨if i.val < 2 then 0 else 1, by split <;> omega⟩
  refine ⟨j, ?_⟩
  have h : midpointMenu j = midpointCenter (decide (i.val < 2)) := by
    by_cases hi : i.val < 2 <;> simp [midpointMenu, j, hi]
  simpa only [h, midpointCenter_overlap] using (le_refl middleOverlap)

private theorem collision {n : ℕ} (hn : n < 4) (pick : Fin 4 → Fin n) :
    ∃ i j : Fin 4, i ≠ j ∧ pick i = pick j := by
  classical
  by_contra h
  have hinj : Function.Injective pick := by
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  have hcard : 4 ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick hinj
  exact (Nat.not_le_of_lt hn) hcard

private theorem middle_upper {n : ℕ} {t : ℝ} (hn : n < 4)
    (h : Covers n t) : t ≤ middleOverlap := by
  classical
  obtain ⟨centers, hcover⟩ := h
  choose pick hpick using hcover
  obtain ⟨i, j, hne, hij⟩ := collision hn pick
  have hj : t ≤ squaredOverlap (centers (pick i)).val (target j) := by
    simpa only [← hij] using hpick j
  have hpair := pair_overlap_le (centers (pick i)).property (target_unit i) (target_unit j)
  refine (le_min (hpick i) hj).trans (hpair.trans ?_)
  unfold middleOverlap
  linarith only [target_dot_le i j hne]

private theorem four_lower : Covers 4 1 := by
  refine ⟨fun i => ⟨target i, target_unit i⟩, fun i => ⟨i, ?_⟩⟩
  simp [squaredOverlap, dot_self, target_unit]

private theorem four_upper {t : ℝ} (h : Covers 4 t) : t ≤ 1 := by
  obtain ⟨centers, hcover⟩ := h
  obtain ⟨j, hj⟩ := hcover 0
  have hb := dot_sq_le_normSq (centers j).val (target 0)
  rw [(centers j).property, target_unit, one_mul] at hb
  exact hj.trans hb

/-- The identity attains the sharp single-correction squared overlap. -/
private theorem one_correction : IsGreatest {t : ℝ | Covers 1 t} (c ^ 2) := by
  refine ⟨one_lower, ?_⟩
  intro t ht
  exact one_upper ht

/-- Two normalized adjacent-pair sums attain the sharp two-correction value. -/
private theorem two_corrections : IsGreatest {t : ℝ | Covers 2 t} middleOverlap := by
  refine ⟨middle_lower (by decide), ?_⟩
  intro t ht
  exact middle_upper (by decide) ht

/-- A third correction cannot improve the worst squared overlap of the two-centre menu. -/
private theorem three_corrections : IsGreatest {t : ℝ | Covers 3 t} middleOverlap := by
  refine ⟨middle_lower (by decide), ?_⟩
  intro t ht
  exact middle_upper (by decide) ht

/-- Selecting the target itself gives exact alignment with four corrections. -/
private theorem four_corrections : IsGreatest {t : ℝ | Covers 4 t} 1 := by
  refine ⟨four_lower, ?_⟩
  intro t ht
  exact four_upper ht


/-- Feasible thresholds for a single shared menu of n freely chosen unit left corrections. -/
def Feasible (readout : Gate → Q) (n : ℕ) : Set ℝ :=
  {t | ∃ centers : Fin n → UnitCorrection,
    ∀ g : Gate, ∃ j : Fin n, t ≤ squaredOverlap (centers j).val (readout g)}

private theorem range_targets (g : Gate) : ∃ i : Fin 4, corrector g = target i := by
  rw [corrector_eq]
  obtain ⟨⟨a,b,d⟩,r⟩ := g
  cases a <;> cases b <;> cases d
  · exact ⟨1, by norm_num [target,c,s,sign]⟩
  · exact ⟨0, by norm_num [target,c,s,sign]⟩
  · exact ⟨2, by norm_num [target,c,s,sign]⟩
  · exact ⟨3, by norm_num [target,c,s,sign]⟩
  · exact ⟨2, by norm_num [target,c,s,sign]⟩
  · exact ⟨1, by norm_num [target,c,s,sign]⟩
  · exact ⟨3, by norm_num [target,c,s,sign]⟩
  · exact ⟨0, by norm_num [target,c,s,sign]⟩

private theorem all_targets (i : Fin 4) : ∃ g : Gate, corrector g = target i := by
  fin_cases i
  · exact ⟨((true,true,true),(true,true,true)), by rw [corrector_eq]; norm_num [target,c,s,sign]⟩
  · exact ⟨((true,false,true),(true,true,true)), by rw [corrector_eq]; norm_num [target,c,s,sign]⟩
  · exact ⟨((true,false,false),(true,true,true)), by rw [corrector_eq]; norm_num [target,c,s,sign]⟩
  · exact ⟨((true,true,false),(true,true,true)), by rw [corrector_eq]; norm_num [target,c,s,sign]⟩

private theorem physical_coverage (n : ℕ) : Feasible corrector n = {t : ℝ | Covers n t} := by
  ext t
  constructor
  · rintro ⟨centers,h⟩
    refine ⟨centers,fun i => ?_⟩
    obtain ⟨g,hg⟩ := all_targets i
    simpa only [hg] using h g
  · rintro ⟨centers,h⟩
    refine ⟨centers,fun g => ?_⟩
    obtain ⟨i,hi⟩ := range_targets g
    simpa only [hi] using h i

/-- The score measures the two prepared frames after a left correction on the second. -/
def frameScore (q : Q) (g : Gate) : ℝ := squaredOverlap (frame true g) (q * frame false g)

private theorem score_eq (q : Q) (g : Gate) : frameScore q g = squaredOverlap q (corrector g) := by
  have symm : dot q (corrector g) = dot (corrector g) q := by simp [dot,mul_comm]
  unfold frameScore squaredOverlap
  rw [symm,dot_eq_re_mul_star,dot_eq_re_mul_star]
  simp only [corrector,star_mul,mul_assoc]

/-- The four sharp worst-address thresholds for a menu shared across all 64 gates. -/
def menuLaw (readout : Gate → Q) : Prop :=
  IsGreatest (Feasible readout 1) (c^2) ∧ IsGreatest (Feasible readout 2) middleOverlap ∧
  IsGreatest (Feasible readout 3) middleOverlap ∧ IsGreatest (Feasible readout 4) 1

/-- The common right address cancels from the exact left correction. Its four targets give
sharp optimal squared overlaps for arbitrary menus of one through four unit quaternions. -/
theorem paired_frame_correction_menu (g : Gate) :
    corrector g = ⟨180/181,0,
      19/181*((sign g.1.1*sign g.1.2.1+sign g.1.2.2)/2),
      19/181*((sign g.1.1*sign g.1.2.2-sign g.1.2.1)/2)⟩ ∧ (∀ q : Q, frameScore q g = squaredOverlap q (corrector g)) ∧ menuLaw corrector := by
  refine ⟨corrector_eq g,fun q => score_eq q g,?_⟩
  unfold menuLaw
  simp only [physical_coverage]
  exact ⟨one_correction,two_corrections,three_corrections,four_corrections⟩

end D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu
