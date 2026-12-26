/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCirculantScalar
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCirculantScalar
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: Exact all-six-support Fourier simplex threshold for circulant rank-two companions in original physical latitude and exact strict subhalf interval. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar
noncomputable section

def a (s : ℝ) := (1+s)^2/4
def c (s : ℝ) := (1-s^2)/2
def d (s : ℝ) := (1-s)^2/4
def t02 (s : ℝ) := 5/4-2*a s+s/(4*c s)
def t13 (s : ℝ) := 3/2-2*c s

theorem coeff_data (s : ℝ) (hs : 0≤s) (hs1 : s≤1) :
    0≤a s ∧ 0≤c s ∧ 0≤d s ∧ d s≤1/4 ∧ c s≤1/2 ∧ a s-d s=s := by
  unfold a c d
  have h := mul_nonneg hs (sub_nonneg.mpr hs1)
  exact ⟨by positivity,by nlinarith,by positivity,by nlinarith,by nlinarith,by ring⟩

inductive Pair where | p01 | p02 | p03 | p12 | p13 | p23

def y0 (P : Pair) (s p : ℝ) : ℝ := match P with
  | .p01 => a s*p
  | .p02 => a s*p+d s*(1-p)
  | .p03 => a s*p+c s*(1-p)
  | .p12 => d s*(1-p)
  | .p13 => c s*(1-p)
  | .p23 => d s*p+c s*(1-p)
def y1 (P : Pair) (s p : ℝ) : ℝ := match P with
  | .p01 => c s*p+a s*(1-p)
  | .p02 => c s*p
  | .p03 => c s*p+d s*(1-p)
  | .p12 => a s*p
  | .p13 => a s*p+d s*(1-p)
  | .p23 => d s*(1-p)
def y2 (P : Pair) (s p : ℝ) : ℝ := match P with
  | .p01 => d s*p+c s*(1-p)
  | .p02 => d s*p+a s*(1-p)
  | .p03 => d s*p
  | .p12 => c s*p+a s*(1-p)
  | .p13 => c s*p
  | .p23 => a s*p
def y3 (P : Pair) (s p : ℝ) : ℝ := match P with
  | .p01 => d s*(1-p)
  | .p02 => c s*(1-p)
  | .p03 => a s*(1-p)
  | .p12 => d s*p+c s*(1-p)
  | .p13 => d s*p+a s*(1-p)
  | .p23 => c s*p+a s*(1-p)
def Feasible (P : Pair) (s p t : ℝ) : Prop :=
  0≤p ∧ p≤1 ∧ 1/8≤y1 P s p ∧ 1/8≤y2 P s p ∧
    1/8≤y3 P s p ∧ 5/4-2*y0 P s p≤t

theorem adjacent_03_forces_balance (s p : ℝ) (hs : 0≤s) (hs1 : s≤1)
    (h2 : 1/8≤d s*p) (h3 : 1/8≤a s*(1-p)) : s=0 := by
  have ha : 0≤a s := by unfold a; positivity
  have hd : 0≤d s := by unfold d; positivity
  have h := mul_le_mul_of_nonneg_left h2 ha
  have h' := mul_le_mul_of_nonneg_left h3 hd
  have hb : (a s+d s)/8≤a s*d s := by nlinarith
  unfold a d at hb
  have ht : 0≤s^2*(1-s^2) := mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)])
  nlinarith [sq_nonneg s]

theorem large_d_small_s (s : ℝ) (hs : 0≤s) (hs1 : s≤1) (hd : 1/8≤d s) :
    s≤1/3 ∧ a s≤1/2 ∧ s^2≤1/2 := by
  have hsd : s≤1/3 := by
    by_contra! h
    have hh := mul_nonneg (show 0≤s-1/3 by linarith) (show 0≤5/3-s by linarith)
    unfold d at hd
    nlinarith
  have hsq : s^2≤1/9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsd) (show 0≤1/3+s by linarith)]
  exact ⟨hsd,by unfold a; nlinarith,by linarith⟩

theorem support01 (s p t : ℝ) (hs : 0≤s) (hs1 : s≤1)
    (h : Feasible .p01 s p t) : s^2≤1/2 ∧ 3/4≤t := by
  obtain ⟨hp,hp1,h1,h2,h3,ht⟩ := h
  change 1/8≤d s*(1-p) at h3
  change 5/4-2*(a s*p)≤t at ht
  have ⟨ha,hc,hd,hd1,_,_⟩ := coeff_data s hs hs1
  have hdp : d s*(1-p)≤d s := by nlinarith [mul_nonneg hd hp]
  have hs' := large_d_small_s s hs hs1 (h3.trans hdp)
  have hpp : p≤1/2 := by
    have hh := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr hp1)
    linarith
  have hh := mul_le_mul hs'.2.1 hpp hp (by norm_num)
  exact ⟨hs'.2.2,by nlinarith⟩

theorem support12 (s p t : ℝ) (hs : 0≤s) (hs1 : s≤1)
    (ht1 : t≤1) (h : Feasible .p12 s p t) : s^2≤1/2 ∧ 3/4≤t := by
  obtain ⟨hp,hp1,h1,h2,h3,ht⟩ := h
  change 5/4-2*(d s*(1-p))≤t at ht
  have ⟨_,_,hd,hd1,_,_⟩ := coeff_data s hs hs1
  have hdp : d s*(1-p)≤d s := by nlinarith [mul_nonneg hd hp]
  have hpos : 1/8≤d s := by linarith
  exact ⟨(large_d_small_s s hs hs1 hpos).2.2,by linarith⟩

theorem support03 (s p t : ℝ) (hs : 0≤s) (hs1 : s≤1)
    (h : Feasible .p03 s p t) : s=0 ∧ 1/2≤t := by
  obtain ⟨hp,hp1,h1,h2,h3,ht⟩ := h
  have hz := adjacent_03_forces_balance s p hs hs1 h2 h3
  subst s
  norm_num [y2,d] at h2
  norm_num [y3,a] at h3
  norm_num [y0,a,c] at ht
  exact ⟨rfl,by linarith⟩

theorem support23 (s p t : ℝ) (hs : 0≤s) (hs1 : s≤1)
    (h : Feasible .p23 s p t) : s=0 ∧ 1/2≤t := by
  obtain ⟨hp,hp1,h1,h2,h3,ht⟩ := h
  have h22 : 1/8≤a s*(1-(1-p)) := by simpa [y2] using h2
  have hz := adjacent_03_forces_balance s (1-p) hs hs1 h1 h22
  subst s
  norm_num [y1,d] at h1
  norm_num [y2,a] at h2
  norm_num [y0,d,c] at ht
  exact ⟨rfl,by linarith⟩

theorem support02 (s p t : ℝ) (hs : 0≤s) (hs1 : s≤1)
    (h : Feasible .p02 s p t) : s^2≤1/2 ∧ t02 s≤t := by
  obtain ⟨hp,hp1,h1,h2,h3,ht⟩ := h
  change 1/8≤c s*p at h1
  change 1/8≤c s*(1-p) at h3
  change 5/4-2*(a s*p+d s*(1-p))≤t at ht
  have hc : 1/4≤c s := by nlinarith
  have hcpos : 0<c s := by linarith
  have hsp : 1/(8*c s)≤1-p := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hz := mul_le_mul_of_nonneg_left hsp hs
  have hcoef : a s-d s=s := (coeff_data s hs hs1).2.2.2.2.2
  have hrew : a s*p+d s*(1-p)=a s-s*(1-p) := by
    calc
      _ = a s-(a s-d s)*(1-p) := by ring
      _ = _ := by rw [hcoef]
  unfold t02
  have hv : 2*(s*(1/(8*c s)))=s/(4*c s) := by field_simp; ring
  constructor
  · unfold c at hc; linarith
  · rw [hrew] at ht
    nlinarith

theorem support13 (s p t : ℝ) (_hs : 0≤s) (_hs1 : s≤1)
    (ht1 : t≤1) (h : Feasible .p13 s p t) : s^2≤1/2 ∧ t13 s≤t := by
  obtain ⟨hp,hp1,h1,h2,h3,ht⟩ := h
  change 1/8≤c s*p at h2
  change 5/4-2*(c s*(1-p))≤t at ht
  have hc : 1/4≤c s := by nlinarith
  exact ⟨by unfold c at hc; linarith,by unfold t13; nlinarith⟩

theorem half_factor (s : ℝ) (hs : s^2<1) :
    4*(1-s^2)*(1/2-t02 s)=(1-2*s^2)*(s^2+2*s-1) := by
  have hh : 1-s^2≠0 := by linarith
  unfold t02 a c
  field_simp [hh]
  ring

theorem min_le_three_quarters (s : ℝ) (hs : 0≤s) (hs2 : s^2≤1/2) :
    min (t02 s) (t13 s)≤3/4 := by
  by_cases h : s≤1/2
  · have hsq : s^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/2+s by linarith)]
    exact (min_le_right _ _).trans (by unfold t13 c; linarith)
  · have hf := half_factor s (by linarith)
    have hpos : 0<4*(1-s^2) := by linarith
    have hn : 0≤(1-2*s^2)*(s^2+2*s-1) := mul_nonneg (by linarith) (by nlinarith [sq_nonneg s])
    have he : 1/2-t02 s≥0 := nonneg_of_mul_nonneg_left (by rw [mul_comm,hf]; exact hn) hpos
    exact (min_le_left _ _).trans (by linarith)

theorem all_support_lower (P : Pair) (s p t : ℝ)
    (hs : 0≤s) (hs1 : s≤1) (ht1 : t≤1) (h : Feasible P s p t) :
    s^2≤1/2 ∧ min (t02 s) (t13 s)≤t := by
  cases P
  · have h' := support01 s p t hs hs1 h
    exact ⟨h'.1,(min_le_three_quarters s hs h'.1).trans h'.2⟩
  · have h' := support02 s p t hs hs1 h
    exact ⟨h'.1,(min_le_left _ _).trans h'.2⟩
  · obtain ⟨rfl,h'⟩ := support03 s p t hs hs1 h
    exact ⟨by norm_num,(min_le_right _ _).trans (by norm_num [t13,c]; exact h')⟩
  · have h' := support12 s p t hs hs1 ht1 h
    exact ⟨h'.1,(min_le_three_quarters s hs h'.1).trans h'.2⟩
  · have h' := support13 s p t hs hs1 ht1 h
    exact ⟨h'.1,(min_le_right _ _).trans h'.2⟩
  · obtain ⟨rfl,h'⟩ := support23 s p t hs hs1 h
    exact ⟨by norm_num,(min_le_right _ _).trans (by norm_num [t13,c]; exact h')⟩

theorem optimal_parameter_data (s : ℝ) (hs : 0≤s) (hs1 : s≤1) (hs2 : s^2≤1/2) :
    let u:=1/(8*c s)
    0≤u ∧ u≤1/2 ∧ c s*u=1/8 ∧ 1/8≤c s*(1-u) ∧
      1/8≤d s+s*u ∧ 1/8≤a s*(1-u)+d s*u := by
  let u:ℝ:=1/(8*c s)
  have ⟨ha,hc,hd,hd1,hc1,hdiff⟩ := coeff_data s hs hs1
  have hc4 : 1/4≤c s := by unfold c; linarith
  have hcpos : 0<c s := by linarith
  have hc8 : 0<8*c s := by positivity
  have hu : 0≤u := by unfold u; positivity
  have hu1 : u≤1/2 := by
    unfold u
    rw [div_le_iff₀ hc8]
    linarith
  have hmul : c s*u=1/8 := by unfold u; field_simp
  have hrem : 1/8≤c s*(1-u) := by nlinarith
  have hu4 : 1/4≤u := by
    unfold u
    rw [le_div_iff₀ hc8]
    linarith
  have hsu := mul_le_mul_of_nonneg_left hu4 hs
  have hd4 : 3/16≤d s+s/4 := by unfold d; nlinarith [sq_nonneg (s-1/2)]
  have hda : 1/8≤d s+s*u := by linarith
  have hsum : a s+d s≥1/2 := by unfold a d; nlinarith [sq_nonneg s]
  have hh := mul_nonneg (show 0≤1/2-u by linarith) (show 0≤a s-d s by linarith)
  have hdb : 1/8≤a s*(1-u)+d s*u := by nlinarith
  exact ⟨hu,hu1,hmul,hrem,hda,hdb⟩

theorem even_support_attains (s : ℝ) (hs : 0≤s) (hs1 : s≤1) (hs2 : s^2≤1/2) :
    Feasible .p02 s (1-1/(8*c s)) (t02 s) := by
  let u:ℝ:=1/(8*c s)
  have hd := optimal_parameter_data s hs hs1 hs2
  change 0≤u ∧ u≤1/2 ∧ c s*u=1/8 ∧ 1/8≤c s*(1-u) ∧ 1/8≤d s+s*u ∧ 1/8≤a s*(1-u)+d s*u at hd
  obtain ⟨hu,hu1,hcu,hrem,hy2,hy3⟩ := hd
  have hcoef := (coeff_data s hs hs1).2.2.2.2.2
  have hc : 0<c s := by unfold c; linarith
  change 0≤1-u ∧ 1-u≤1 ∧ 1/8≤c s*(1-u) ∧
    1/8≤d s*(1-u)+a s*(1-(1-u)) ∧ 1/8≤c s*(1-(1-u)) ∧
    5/4-2*(a s*(1-u)+d s*(1-(1-u)))≤t02 s
  refine ⟨by linarith,by linarith,hrem,?_,?_,?_⟩
  · have he : d s*(1-u)+a s*(1-(1-u))=d s+s*u := by
      calc
        _=d s+(a s-d s)*u := by ring
        _=_ := by rw [hcoef]
    rwa [he]
  · rw [show 1-(1-u)=u by ring,hcu]
  · have he : a s*(1-u)+d s*(1-(1-u))=a s-s*u := by
      calc
        _=a s-(a s-d s)*u := by ring
        _=_ := by rw [hcoef]
    rw [he]
    unfold t02 u
    field_simp
    ring_nf
    exact le_rfl

theorem odd_support_attains (s : ℝ) (hs : 0≤s) (hs1 : s≤1) (hs2 : s^2≤1/2) :
    Feasible .p13 s (1/(8*c s)) (t13 s) := by
  let u:ℝ:=1/(8*c s)
  have hd := optimal_parameter_data s hs hs1 hs2
  change 0≤u ∧ u≤1/2 ∧ c s*u=1/8 ∧ 1/8≤c s*(1-u) ∧ 1/8≤d s+s*u ∧ 1/8≤a s*(1-u)+d s*u at hd
  obtain ⟨hu,hu1,hcu,hrem,hy1,hy3⟩ := hd
  have hcoef := (coeff_data s hs hs1).2.2.2.2.2
  change 0≤u ∧ u≤1 ∧ 1/8≤a s*u+d s*(1-u) ∧ 1/8≤c s*u ∧ 1/8≤d s*u+a s*(1-u) ∧
    5/4-2*(c s*(1-u))≤t13 s
  refine ⟨hu,by linarith,?_,hcu.ge,by simpa [add_comm] using hy3,?_⟩
  · have he : a s*u+d s*(1-u)=d s+s*u := by
      calc
        _=d s+(a s-d s)*u := by ring
        _=_ := by rw [hcoef]
    rwa [he]
  · unfold t13
    nlinarith

theorem exact_circulant_threshold (s : ℝ) (hs : 0≤s) (hs1 : s≤1) (t : ℝ) (ht1 : t≤1) :
    (∃ P p, Feasible P s p t) ↔ s^2≤1/2 ∧ min (t02 s) (t13 s)≤t := by
  constructor
  · rintro ⟨P,p,h⟩
    exact all_support_lower P s p t hs hs1 ht1 h
  · rintro ⟨hs2,ht⟩
    by_cases h : t02 s≤t13 s
    · rw [min_eq_left h] at ht
      obtain ⟨hp,hp1,h1,h2,h3,h4⟩ := even_support_attains s hs hs1 hs2
      exact ⟨.p02,1-1/(8*c s),hp,hp1,h1,h2,h3,h4.trans ht⟩
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h))] at ht
      obtain ⟨hp,hp1,h1,h2,h3,h4⟩ := odd_support_attains s hs hs1 hs2
      exact ⟨.p13,1/(8*c s),hp,hp1,h1,h2,h3,h4.trans ht⟩

theorem subhalf_interval (s : ℝ) (hs : 0≤s) (hs1 : s≤1) :
    (∃ P p t, t<1/2 ∧ Feasible P s p t) ↔
      s^2<1/2 ∧ 0<s^2+2*s-1 := by
  constructor
  · rintro ⟨P,p,t,ht,h⟩
    have hh := all_support_lower P s p t hs hs1 (by linarith) h
    have h13 : 1/2≤t13 s := by unfold t13 c; nlinarith [sq_nonneg s]
    have h02 : t02 s<1/2 := by
      by_contra! h02
      have hmin := le_min h02 h13
      linarith [hmin.trans hh.2]
    have hf := half_factor s (by linarith [hh.1])
    have hprod : 0<(1-2*s^2)*(s^2+2*s-1) := by
      rw [← hf]
      exact mul_pos (by linarith [hh.1]) (by linarith)
    have hleft : 0≤1-2*s^2 := by linarith [hh.1]
    have hright : 0<s^2+2*s-1 := pos_of_mul_pos_right hprod hleft
    have hleft' : 0<1-2*s^2 := pos_of_mul_pos_left hprod hright.le
    exact ⟨by linarith,hright⟩
  · rintro ⟨hs2,hr⟩
    have hf := half_factor s (by linarith)
    have hprod := mul_pos (show 0<1-2*s^2 by linarith) hr
    rw [← hf] at hprod
    have h' : 0<1/2-t02 s := pos_of_mul_pos_right hprod (by linarith)
    exact ⟨.p02,1-1/(8*c s),t02 s,by linarith,even_support_attains s hs hs1 hs2.le⟩


end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeCirculantScalar

