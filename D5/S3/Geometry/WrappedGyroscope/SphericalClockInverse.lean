/- GID: D5/S3/Geometry/WrappedGyroscope/SphericalClockInverse
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/SphericalClockInverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Clock length and endpoint angle recover ordered obtuse spherical legs and give a sharp finite uncertainty box. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
open Real
abbrev Legs := ℝ × ℝ
def admissible (x : Legs) := π/2 < x.2 ∧ x.2 ≤ x.1 ∧ x.1 < π
def clock (x : Legs) := x.1+x.2
def angle (x : Legs) := arccos (cos x.1*cos x.2)
def gap (L η : ℝ) := arccos (2*cos η-cos L)
def recover (L η : ℝ) : Legs := ((L+gap L η)/2,(L-gap L η)/2)
def below (x y : Legs) := clock x ≤ clock y ∧ angle x ≤ angle y

private lemma angle_cos (x : Legs) : cos (angle x)=cos x.1*cos x.2 := by
  have v : |cos x.1*cos x.2|≤1 := by
    rw [abs_mul]; convert mul_le_mul (abs_cos_le_one x.1) (abs_cos_le_one x.2) (abs_nonneg _) zero_le_one using 1; norm_num
  exact cos_arccos (abs_le.mp v).1 (abs_le.mp v).2

private lemma gap_eq (x : Legs) (hx : admissible x) : gap (clock x) (angle x)=x.1-x.2 := by
  obtain ⟨lo,ord,hi⟩ := hx
  have id : 2*cos (angle x)-cos (clock x)=cos (x.1-x.2) := by
    rw [angle_cos,clock,cos_add,cos_sub]; ring
  rw [gap,id,arccos_cos (by linarith) (by linarith [pi_pos])]

private lemma leg_order (x y : Legs) (hx : admissible x) (hy : admissible y) (h : below x y) :
    x.1 ≤ y.1 ∧ y.2 ≤ x.2 := by
  obtain ⟨hL,hη⟩ := h
  obtain ⟨xl,xo,xu⟩ := hx
  obtain ⟨yl,yo,yu⟩ := hy
  have cη : cos (angle y)≤cos (angle x) := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _) hη
  have cL : cos (clock x) ≤ cos (clock y) := by
    have c := cos_le_cos_of_nonneg_of_le_pi (x:=2*π-clock y) (y:=2*π-clock x)
      (by unfold clock; linarith) (by unfold clock; linarith) (by linarith)
    simpa [cos_sub] using c
  have G : x.1-x.2≤y.1-y.2 := by
    rw [←gap_eq x ⟨xl,xo,xu⟩,←gap_eq y ⟨yl,yo,yu⟩]
    exact arccos_le_arccos (by linarith)
  have first : x.1≤y.1 := by unfold clock at hL; linarith
  refine ⟨first,?_⟩
  by_contra! q
  have xp := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0≤x.1) yu.le first
  have xq := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0≤x.2) (yo.trans yu.le) q
  have nx : cos x.1<0 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0≤π/2) xu.le (xl.trans_le xo)
  have ny : cos y.2<0 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0≤π/2) (yo.trans yu.le) yl
  rw [angle_cos,angle_cos] at cη
  exact (not_lt_of_ge cη) ((mul_lt_mul_of_neg_left xq nx).trans_le (mul_le_mul_of_nonpos_right xp ny.le))

/-- The ordered legs are recovered even at equality. Increasing both observations
weakly increases the longer leg and weakly decreases the shorter one; both inequalities are strict when either observation strictly increases. -/
theorem inverse_order (x : Legs) (hx : admissible x) :
    recover (clock x) (angle x)=x ∧
    ∀ y : Legs, admissible y → below x y →
      (x.1≤y.1 ∧ y.2≤x.2) ∧
      ((clock x<clock y ∨ angle x<angle y) → x.1<y.1 ∧ y.2<x.2) := by
  constructor
  · unfold recover
    rw [gap_eq x hx]
    apply Prod.ext <;> dsimp only [clock] <;> ring
  · intro y hy obs
    obtain ⟨a,b⟩ := leg_order x y hx hy obs
    refine ⟨⟨a,b⟩,?_⟩
    intro changed
    have neq : x≠y := by
      rintro rfl; rcases changed with c|c <;> exact lt_irrefl _ c
    have hL := obs.1
    have p : x.1<y.1 := by
      apply lt_of_le_of_ne a; intro eq
      apply neq; apply Prod.ext eq
      unfold clock at hL; linarith
    refine ⟨p,lt_of_le_of_ne b ?_⟩
    intro eq
    have order : cos (angle y)≤cos (angle x) :=
      cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _) obs.2
    rw [angle_cos,angle_cos,eq] at order
    have xp := cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.1,hx.2.1,pi_pos] : 0≤x.1) hy.2.2.le p
    have nx : cos x.2<0 := by
      simpa using cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0≤π/2) (hx.2.1.trans hx.2.2.le) hx.1
    exact (not_lt_of_ge order) (mul_lt_mul_of_neg_right xp nx)

def inBox (l u x : Legs) := admissible x ∧ below l x ∧ below x u
def center (l u : Legs) : Legs := ((l.1+u.1)/2,(l.2+u.2)/2)
def radius (l u : Legs) := max ((u.1-l.1)/2) ((l.2-u.2)/2)
def error (e x : Legs) := max |e.1-x.1| |e.2-x.2|

/-- Realizable diagonal corners determine both marginal ranges and the least
uniform maximum-norm error over every admissible route in the observation box. -/
theorem sharp_box (l u : Legs) (hl : admissible l) (hu : admissible u) (ord : below l u) :
    inBox l u l ∧ inBox l u u ∧
    (∀ x : Legs, inBox l u x → l.1≤x.1 ∧ x.1≤u.1 ∧ u.2≤x.2 ∧ x.2≤l.2) ∧
    (∀ x : Legs, inBox l u x → error (center l u) x ≤ radius l u) ∧
    ∀ r : ℝ, (∃ e : Legs, ∀ x : Legs, inBox l u x → error e x ≤ r) ↔ radius l u ≤ r := by
  have lc : inBox l u l := ⟨hl,⟨le_rfl,le_rfl⟩,ord⟩
  have uc : inBox l u u := ⟨hu,ord,⟨le_rfl,le_rfl⟩⟩
  have bounds (x : Legs) (mem : inBox l u x) := And.intro (leg_order l x hl mem.1 mem.2.1) (leg_order x u mem.1 hu mem.2.2)
  have right (x : Legs) (mem : inBox l u x) : error (center l u) x ≤ radius l u := by
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := bounds x mem
    unfold error center radius; dsimp only
    exact max_le (le_trans (abs_le.mpr ⟨by linarith,by linarith⟩) (le_max_left _ _))
      (le_trans (abs_le.mpr ⟨by linarith,by linarith⟩) (le_max_right _ _))
  refine ⟨lc,uc,?_,right,?_⟩
  · intro x mem
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := bounds x mem
    exact ⟨a,c,d,b⟩
  · intro r
    constructor
    · rintro ⟨e,all⟩
      have a := max_le_iff.mp (all l lc)
      have b := max_le_iff.mp (all u uc)
      obtain ⟨h₁,h₂⟩ := abs_le.mp a.1
      obtain ⟨h₃,h₄⟩ := abs_le.mp a.2
      obtain ⟨h₅,h₆⟩ := abs_le.mp b.1
      obtain ⟨h₇,h₈⟩ := abs_le.mp b.2
      exact max_le (by linarith) (by linarith)
    · exact fun h => ⟨center l u,fun x hx => (right x hx).trans h⟩

end D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
