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
private theorem midpoint_bounds (l u : Legs) (hl : admissible l) (hu : admissible u) (ord : below l u) :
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

private theorem radius_eq (l u : Legs) (ord : below l u) :
    radius l u = (u.1 - l.1) / 2 := by
  have h := ord.1
  unfold clock at h
  unfold radius
  exact max_eq_left (by linarith)

private theorem exact_minimizers (l u e : Legs)
    (hl : admissible l) (hu : admissible u) (ord : below l u) :
    (∀ x : Legs, inBox l u x → error e x ≤ radius l u) ↔
      e.1 = (center l u).1 ∧
      l.2 - radius l u ≤ e.2 ∧ e.2 ≤ u.2 + radius l u := by
  rw [radius_eq l u ord]
  obtain ⟨lc, uc, hb, _, _⟩ := midpoint_bounds l u hl hu ord
  constructor
  · intro h
    have a := max_le_iff.mp (h l lc)
    have b := max_le_iff.mp (h u uc)
    change |e.1-l.1| ≤ (u.1-l.1)/2 ∧ |e.2-l.2| ≤ (u.1-l.1)/2 at a
    change |e.1-u.1| ≤ (u.1-l.1)/2 ∧ |e.2-u.2| ≤ (u.1-l.1)/2 at b
    unfold center
    exact ⟨by dsimp only; linarith [(abs_le.mp a.1).2, (abs_le.mp b.1).1],
      by linarith [(abs_le.mp a.2).1], by linarith [(abs_le.mp b.2).2]⟩
  · rintro ⟨h₁, h₂, h₃⟩ x hx
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hb x hx
    unfold center at h₁
    dsimp only at h₁
    unfold error
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma angle_anti_first (p p' q : ℝ) (hp : 0 ≤ p) (hp' : p' ≤ π)
    (hq : π / 2 < q) (hq' : q ≤ π) (h : p ≤ p') : angle (p', q) ≤ angle (p, q) := by
  have neg : cos q ≤ 0 := by
    simpa using cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/2) hq' hq.le
  exact arccos_le_arccos (mul_le_mul_of_nonpos_right
    (cos_le_cos_of_nonneg_of_le_pi hp hp' h) neg)

private theorem rectangle_realizable (l u : Legs) (hl : admissible l) (hu : admissible u)
    (ord : below l u) (L η : ℝ) (Llo : clock l ≤ L) (Lhi : L ≤ clock u)
    (ηlo : angle l ≤ η) (ηhi : η ≤ angle u) :
    ∃ x : Legs, admissible x ∧ clock x = L ∧ angle x = η := by
  have qorder := (leg_order l u hl hu ord).2
  obtain ⟨lq, lord, lp⟩ := hl
  obtain ⟨uq, uord, up⟩ := hu
  unfold clock at Llo Lhi
  let a := L - l.2
  let b := L - u.2
  have ha : l.1 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb : b ≤ u.1 := by dsimp [b]; linarith
  let f : ℝ → ℝ := fun t => angle (t, L-t)
  have fa : f a ≤ η := by
    have ha' : L - a = l.2 := by dsimp [a]; ring
    change angle (a,L-a) ≤ η
    rw [ha']
    exact (angle_anti_first l.1 a l.2 (by linarith [pi_pos]) (by linarith)
      lq (by linarith) ha).trans ηlo
  have fb : η ≤ f b := by
    have hb' : L - b = u.2 := by dsimp [b]; ring
    change η ≤ angle (b,L-b)
    rw [hb']
    exact ηhi.trans (angle_anti_first b u.1 u.2 (by linarith [pi_pos]) up.le
      uq (by linarith) hb)
  have hc : Continuous f := by
    change Continuous (fun t : ℝ => arccos (cos t * cos (L - t)))
    exact continuous_arccos.comp (continuous_cos.mul (continuous_cos.comp
      (continuous_const.sub continuous_id)))
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab hc.continuousOn
    (show η ∈ Set.Icc (f a) (f b) from ⟨fa,fb⟩)
  have hta : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  refine ⟨(t,L-t), ⟨?_, ?_, ?_⟩, ?_, e⟩
  · change π/2 < L-t
    linarith [show b = L-u.2 from rfl]
  · change L-t ≤ t
    linarith [show a = L-l.2 from rfl]
  · exact (htb.trans hb).trans_lt up
  · change t + (L-t) = L
    ring


/-- The physical observation rectangle has a unique inverse throughout. The longer leg's
width gives the sharp radius, and the minimax estimates form an explicit vertical segment. -/
theorem sharp_box (l u : Legs) (hl : admissible l) (hu : admissible u) (ord : below l u) :
    inBox l u l ∧ inBox l u u ∧
    (∀ x : Legs, inBox l u x → l.1≤x.1 ∧ x.1≤u.1 ∧ u.2≤x.2 ∧ x.2≤l.2) ∧
    (∀ x : Legs, inBox l u x → error (center l u) x ≤ radius l u) ∧
    (∀ r : ℝ, (∃ e : Legs, ∀ x : Legs, inBox l u x → error e x ≤ r) ↔ radius l u ≤ r) ∧
    (∀ L η : ℝ, clock l ≤ L → L ≤ clock u → angle l ≤ η → η ≤ angle u →
      ∃! x : Legs, admissible x ∧ clock x = L ∧ angle x = η) ∧
    radius l u = (u.1-l.1)/2 ∧
    (∀ e : Legs, (∀ x : Legs, inBox l u x → error e x ≤ radius l u) ↔
      e.1 = (center l u).1 ∧ l.2-radius l u ≤ e.2 ∧ e.2 ≤ u.2+radius l u) ∧
    (u.2+radius l u) - (l.2-radius l u) = clock u-clock l := by
  obtain ⟨lc,uc,bounds,midpoint,optimal⟩ := midpoint_bounds l u hl hu ord
  refine ⟨lc,uc,bounds,midpoint,optimal,?_,radius_eq l u ord,?_,?_⟩
  · intro L η hL hU hη hη'
    obtain ⟨x,hx,xL,xη⟩ := rectangle_realizable l u hl hu ord L η hL hU hη hη'
    refine ⟨x,⟨hx,xL,xη⟩,?_⟩
    rintro y ⟨hy,yL,yη⟩
    have ix := (inverse_order x hx).1
    have iy := (inverse_order y hy).1
    rw [xL,xη] at ix
    rw [yL,yη] at iy
    exact iy.symm.trans ix
  · exact fun e => exact_minimizers l u e hl hu ord
  · rw [radius_eq l u ord]
    unfold clock
    ring

end D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
