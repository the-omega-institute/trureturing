/- GID: D5/S3/Observer/Conditioning/BinaryRefreshPrediction
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/BinaryRefreshPrediction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common pair of stationary click moments determines the exact image and attained diameter of next-bit predictions over admissible inherited moments, with complete pure-retention and pure-refresh boundaries. -/
import D5.S3.Observer.Conditioning.BinaryRefreshExactImage
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Observer.Conditioning.BinaryRefreshPrediction

/-- The mean and second raw moment of a click probability. -/
abbrev Moments := ℝ × ℝ

def admissible (p : Moments) := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1^2 ≤ p.2 ∧ p.2 ≤ p.1

def evidence (bit : Bool) (p : Moments) := if bit then p.1 else 1-p.1

def joint (bit : Bool) (p : Moments) := if bit then p.2 else p.1-p.2

def mass (r : ℝ) (bit : Bool) (p h : Moments) :=
  (1-r)*evidence bit p + r*evidence bit h

def predict (r : ℝ) (bit : Bool) (p h : Moments) :=
  (1-r)*p.1 + r*((1-r)*joint bit p+r*joint bit h)/mass r bit p h

def capacity (r : ℝ) (bit : Bool) (p : Moments) := (1-r)*evidence bit p+r

def lower (r : ℝ) (bit : Bool) (p : Moments) :=
  (1-r)*p.1 + r*((1-r)*joint bit p)/capacity r bit p

private lemma likelihood_bounds (bit : Bool) (p : Moments) (hp : admissible p) :
    0 ≤ joint bit p ∧ joint bit p ≤ evidence bit p ∧ evidence bit p ≤ 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := hp
  cases bit
  · exact ⟨sub_nonneg.mpr hd,by dsimp [joint,evidence]; nlinarith [sq_nonneg (p.1-1)], by dsimp [evidence]; linarith⟩
  · exact ⟨(sq_nonneg p.1).trans hc,hd,hb⟩

private lemma interval (r : ℝ) (bit : Bool) (p h : Moments) (hp : admissible p)
    (hh : admissible h) (hr : 0 ≤ r) (hu : r ≤ 1) (pos : 0 < mass r bit p h) :
    lower r bit p ≤ predict r bit p h ∧
      predict r bit p h ≤ lower r bit p + r^2/capacity r bit p := by
  obtain ⟨pj,pe,pu⟩ := likelihood_bounds bit p hp
  obtain ⟨hj,he,hw⟩ := likelihood_bounds bit h hh
  have free : 0 ≤ 1-r := sub_nonneg.mpr hu
  have lecap : mass r bit p h ≤ capacity r bit p := by
    unfold mass capacity; gcongr; simpa using mul_le_mul_of_nonneg_left hw hr
  have cap := pos.trans_le lecap
  let N := (1-r)*joint bit p+r*joint bit h
  have low_nonneg := mul_nonneg free pj
  have raw : (1-r)*joint bit p ≤ N := by dsimp [N]; linarith [mul_nonneg hr hj]
  have low : (1-r)*joint bit p/capacity r bit p ≤ N/mass r bit p h :=
    (div_le_div_of_nonneg_left low_nonneg pos lecap).trans (div_le_div_of_nonneg_right raw pos.le)
  have diff : 0 ≤ (1-r)*(evidence bit p-joint bit p) := mul_nonneg free (sub_nonneg.mpr pe)
  have high : (1-r)*(evidence bit p-joint bit p) ≤ mass r bit p h-N := by
    unfold mass; dsimp [N]; nlinarith [mul_nonneg hr (sub_nonneg.mpr he)]
  have complement : (1-r)*(evidence bit p-joint bit p)/capacity r bit p ≤
      (mass r bit p h - N)/mass r bit p h :=
    (div_le_div_of_nonneg_left diff pos lecap).trans (div_le_div_of_nonneg_right high pos.le)
  have ub : N/mass r bit p h ≤ ((1-r)*joint bit p+r)/capacity r bit p := by
    rw [sub_div, div_self pos.ne'] at complement
    have split : ((1-r)*joint bit p+r)/capacity r bit p =
        1-(1-r)*(evidence bit p-joint bit p)/capacity r bit p := by
      field_simp [cap.ne']; unfold capacity; ring
    rw [split]; linarith
  unfold lower predict
  change (1-r)*p.1+r*((1-r)*joint bit p)/_ ≤ (1-r)*p.1+r*N/_ ∧
    (1-r)*p.1+r*N/_ ≤ (1-r)*p.1+r*((1-r)*joint bit p)/_+r^2/_
  constructor
  · simpa only [← mul_div_assoc] using add_le_add_right (mul_le_mul_of_nonneg_left low hr) ((1-r)*p.1)
  · have e := mul_le_mul_of_nonneg_left ub hr
    calc (1-r)*p.1+r*N/mass r bit p h ≤
          (1-r)*p.1+r*(((1-r)*joint bit p+r)/capacity r bit p) := by
            simpa only [← mul_div_assoc] using add_le_add_right e ((1-r)*p.1)
         _ = _ := by ring


/-- Mean of the observed bit and its second raw moment. -/
def oriented (bit : Bool) (p : Moments) : Moments :=
  if bit then p else (1-p.1, 1-2*p.1+p.2)

/-- A success prediction written in the coordinates of the bit just observed. -/
def readBit (bit : Bool) (v : ℝ) := if bit then v else 1-v

def sharpLower (r : ℝ) (bit : Bool) (p : Moments) :=
  let q := oriented bit p
  (1-r)*q.1+r*(2*BinaryRefreshExactImage.vertex ((1-r)*q.1) ((1-r)*q.2) r)

def sharpUpper (r : ℝ) (bit : Bool) (p : Moments) :=
  let q := oriented bit p
  (1-r)*q.1+r*(((1-r)*q.2+r)/((1-r)*q.1+r))

private lemma oriented_valid (bit : Bool) (p : Moments) (hp : admissible p) :
    admissible (oriented bit p) := by
  obtain ⟨h1,h2,h3,h4⟩ := hp
  cases bit <;> simp [admissible,oriented] <;> exact ⟨by linarith,by linarith,by nlinarith,by linarith⟩

private lemma oriented_twice (bit : Bool) (p : Moments) : oriented bit (oriented bit p)=p := by
  cases bit
  · simp [oriented]
    ext <;> simp
    ring
  · rfl

private lemma oriented_event (bit : Bool) (p : Moments) : (oriented bit p).1=evidence bit p := by
  cases bit <;> rfl

private lemma readBit_distance (bit : Bool) (v w : ℝ) :
    |readBit bit v - readBit bit w|=|v-w| := by
  cases bit <;> simp [readBit]
  exact abs_sub_comm w v

private lemma readBit_predict (r : ℝ) (bit : Bool) (p h : Moments) (hm : 0<mass r bit p h) :
    let q := oriented bit p
    let t := oriented bit h
    readBit bit (predict r bit p h) = (1-r)*q.1 + r*
      BinaryRefreshExactImage.posterior ((1-r)*q.1) ((1-r)*q.2) r t.1 t.2 := by
  cases bit
  · simp [mass,evidence] at hm
    simp [readBit,predict,oriented,joint,mass,evidence,BinaryRefreshExactImage.posterior]
    field_simp [ne_of_gt hm]
    ring
  · simp [readBit,predict,oriented,joint,mass,evidence,BinaryRefreshExactImage.posterior]
    ring

private lemma interior_image (r : ℝ) (bit : Bool) (p : Moments) (hp : admissible p)
    (hr : 0<r) (hu : r<1) (pe : 0<evidence bit p) (y : ℝ) :
    (∃ h : Moments, admissible h ∧ 0<mass r bit p h ∧ readBit bit (predict r bit p h)=y) ↔
      y∈Set.Icc (sharpLower r bit p) (sharpUpper r bit p) := by
  let q := oriented bit p
  let a := (1-r)*q.1
  let b := (1-r)*q.2
  have qp := oriented_valid bit p hp
  change admissible q at qp
  have qe : 0<q.1 := (oriented_event bit p).symm ▸ pe
  have ha : 0<a := mul_pos (sub_pos.mpr hu) qe
  have hb : 0≤b := mul_nonneg (sub_nonneg.mpr hu.le) ((sq_nonneg q.1).trans qp.2.2.1)
  have ba : b≤a := mul_le_mul_of_nonneg_left qp.2.2.2 (sub_nonneg.mpr hu.le)
  have pos (h : Moments) (hh : admissible h) : 0<mass r bit p h := by
    have hq := (oriented_valid bit h hh).1
    rw [oriented_event] at hq
    unfold mass
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) pe) (mul_nonneg hr.le hq)
  let value := (y-a)/r
  have target : (2*BinaryRefreshExactImage.vertex a b r ≤ value ∧ value ≤ (b+r)/(a+r)) ↔
      y∈Set.Icc (sharpLower r bit p) (sharpUpper r bit p) := by
    change (_ ≤ (y-a)/r ∧ (y-a)/r ≤ _) ↔ a+r*(2*_)≤y ∧ y≤a+r*((b+r)/(a+r))
    rw [le_div_iff₀ hr,div_le_iff₀ hr]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
  have law := (BinaryRefreshExactImage.attainable_interval a b r value ha hb ba hr).1
  constructor
  · rintro ⟨h,hh,hm,hy⟩
    let t := oriented bit h
    have ht := oriented_valid bit h hh
    apply target.mp
    apply law.mp
    refine ⟨t.1,t.2,ht,?_⟩
    rw [readBit_predict r bit p h hm] at hy
    change a+r*BinaryRefreshExactImage.posterior a b r t.1 t.2=y at hy
    apply (eq_div_iff hr.ne').2
    linarith
  · intro hy
    obtain ⟨z,w,hd,hval⟩ := law.mpr (target.mpr hy)
    let t : Moments := (z,w)
    have ht : admissible t := hd
    let h := oriented bit t
    have hh := oriented_valid bit t ht
    have hm := pos h hh
    refine ⟨h,hh,hm,?_⟩
    rw [readBit_predict r bit p h hm]
    change a+r*BinaryRefreshExactImage.posterior a b r (oriented bit (oriented bit t)).1
      (oriented bit (oriented bit t)).2 = y
    rw [oriented_twice]
    change a+r*BinaryRefreshExactImage.posterior a b r z w=y
    rw [hval]
    dsimp [value]
    field_simp
    ring


private lemma strict_saving (r : ℝ) (bit : Bool) (p : Moments) (hp : admissible p)
    (hr : 0<r) (hu : r<1) (pe : 0<evidence bit p) :
    sharpUpper r bit p - sharpLower r bit p < r^2/capacity r bit p := by
  let q := oriented bit p
  let a := (1-r)*q.1
  let b := (1-r)*q.2
  let s := Real.sqrt (a^2+r*b)
  have qp := oriented_valid bit p hp
  change admissible q at qp
  have qe : 0<q.1 := (oriented_event bit p).symm ▸ pe
  have ha : 0<a := mul_pos (sub_pos.mpr hu) qe
  have hb : 0<b := mul_pos (sub_pos.mpr hu) ((sq_pos_of_pos qe).trans_le qp.2.2.1)
  have ba : b≤a := mul_le_mul_of_nonneg_left qp.2.2.2 (sub_nonneg.mpr hu.le)
  have ss : s^2=a^2+r*b := Real.sq_sqrt (by positivity)
  have sn : 0≤s := Real.sqrt_nonneg _
  have hsa : 0<s+a := by linarith
  have comp : s<a+r := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤s+(a+r) by linarith),
      mul_le_mul_of_nonneg_left ba hr.le,mul_pos ha hr,sq_pos_of_pos hr]
  have rat : BinaryRefreshExactImage.vertex a b r=b/(s+a) := by
    change (s-a)/r=_
    apply (div_eq_div_iff hr.ne' hsa.ne').2
    nlinarith
  have sep : b/(a+r)<2*(b/(s+a)) := by
    have c := div_lt_div_of_pos_left hb hsa (show s+a<2*(a+r) by linarith)
    have db : b/(a+r)=2*(b/(2*(a+r))) := by field_simp
    rw [db]
    linarith
  have cap : capacity r bit p = a+r := by simp [capacity,a,q,oriented_event]
  rw [cap]
  change a+r*((b+r)/(a+r))-(a+r*(2*BinaryRefreshExactImage.vertex a b r))<_
  rw [rat]
  have e := mul_lt_mul_of_pos_left sep hr
  rw [add_div]
  nlinarith [show r^2/(a+r)=r*(r/(a+r)) by ring]

private lemma attained_endpoints (r : ℝ) (bit : Bool) (p : Moments) (hp : admissible p)
    (hr : 0<r) (hu : r<1) (pe : 0<evidence bit p) :
    (∀ h k : Moments, admissible h → admissible k → 0<mass r bit p h → 0<mass r bit p k →
      |predict r bit p h-predict r bit p k| ≤ sharpUpper r bit p-sharpLower r bit p) ∧
    ∃ h k : Moments, admissible h ∧ admissible k ∧ 0<mass r bit p h ∧ 0<mass r bit p k ∧
      |predict r bit p h-predict r bit p k| = sharpUpper r bit p-sharpLower r bit p := by
  have image := interior_image r bit p hp hr hu pe
  have pp : 0<mass r bit p p := by
    unfold mass
    positivity
  have mark := (image _).mp ⟨p,hp,pp,rfl⟩
  have order := mark.1.trans mark.2
  constructor
  · intro h k hh hk ph pk
    have A := (image _).mp ⟨h,hh,ph,rfl⟩
    have B := (image _).mp ⟨k,hk,pk,rfl⟩
    rw [← readBit_distance bit]
    exact abs_le.mpr ⟨by linarith [B.2,A.1],by linarith [A.2,B.1]⟩
  · obtain ⟨h,hh,ph,hy⟩ := (image _).mpr (Set.right_mem_Icc.mpr order)
    obtain ⟨k,hk,pk,ky⟩ := (image _).mpr (Set.left_mem_Icc.mpr order)
    exact ⟨h,k,hh,hk,ph,pk,by rw [← readBit_distance bit,hy,ky,abs_of_nonneg (sub_nonneg.mpr order)]⟩

private lemma pure_image (bit : Bool) (p : Moments) (y : ℝ) :
    (∃ h : Moments, admissible h ∧ 0<mass 1 bit p h ∧ readBit bit (predict 1 bit p h)=y) ↔
      y∈Set.Ioc 0 1 := by
  have value (h : Moments) (hm : 0<mass 1 bit p h) :
      readBit bit (predict 1 bit p h)=(oriented bit h).2/(oriented bit h).1 := by
    rw [readBit_predict 1 bit p h hm]
    simp [BinaryRefreshExactImage.posterior]
  constructor
  · rintro ⟨h,hh,hm,hy⟩
    have ht := oriented_valid bit h hh
    have he : 0<(oriented bit h).1 := by simpa [oriented_event,mass] using hm
    rw [← hy,value h hm]
    exact ⟨div_pos ((sq_pos_of_pos he).trans_le ht.2.2.1) he,
      (div_le_one he).2 ht.2.2.2⟩
  · rintro ⟨hp,hu⟩
    let t : Moments := (y,y^2)
    have ht : admissible t := ⟨hp.le,hu,le_rfl,by change y^2≤y; nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hu)]⟩
    let h := oriented bit t
    have hm : 0<mass 1 bit p h := by
      simp only [mass,sub_self,zero_mul,one_mul,zero_add,← oriented_event]
      change 0<(oriented bit (oriented bit t)).1
      simpa only [oriented_twice] using hp
    refine ⟨h,oriented_valid bit t ht,hm,?_⟩
    rw [value h hm]
    change (oriented bit (oriented bit t)).2/(oriented bit (oriented bit t)).1=y
    rw [oriented_twice]
    change y^2/y=y
    field_simp

private lemma zero_event_image (r : ℝ) (bit : Bool) (p : Moments) (hp : admissible p)
    (hr : 0<r) (pe : evidence bit p=0) (y : ℝ) :
    (∃ h : Moments, admissible h ∧ 0<mass r bit p h ∧ readBit bit (predict r bit p h)=y) ↔
      y ∈ Set.Ioc 0 r := by
  have he : (oriented bit p).1=0 := (oriented_event bit p).trans pe
  have bounds := oriented_valid bit p hp
  have hw : (oriented bit p).2=0 := by
    obtain ⟨_,_,lo,hi⟩ := bounds
    rw [he] at lo hi
    exact le_antisymm hi (by simpa using lo)
  have pos (h : Moments) : 0<mass r bit p h ↔ 0<mass 1 bit p h := by
    simp [mass,pe,hr]
  have scale (h : Moments) (hm : 0<mass r bit p h) :
      readBit bit (predict r bit p h)=r*readBit bit (predict 1 bit p h) := by
    rw [readBit_predict r bit p h hm,readBit_predict 1 bit p h ((pos h).mp hm)]
    simp [he,hw,BinaryRefreshExactImage.posterior,hr.ne',mul_div_mul_left]
  have image := pure_image bit p (y/r)
  constructor
  · rintro ⟨h,hh,hm,hy⟩
    rw [scale h hm] at hy
    have eq : readBit bit (predict 1 bit p h)=y/r := (eq_div_iff hr.ne').mpr (by linarith)
    obtain ⟨lo,hi⟩ := image.mp ⟨h,hh,(pos h).mp hm,eq⟩
    exact ⟨(div_pos_iff_of_pos_right hr).mp lo,(div_le_one hr).mp hi⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨h,hh,hm,hy⟩ := image.mpr ⟨div_pos lo hr,(div_le_one hr).mpr hi⟩
    have hm' := (pos h).mpr hm
    exact ⟨h,hh,hm',by rw [scale h hm',hy,mul_div_cancel₀ _ hr.ne']⟩

/-- Every inherited history with positive evidence lies in one interval depending only
on the observed bit and the two stationary moments. In the interior the sharper oriented
image has attained endpoints and its diameter is strictly smaller. Both boundary images are explicit. -/
theorem prediction_diameter (r : ℝ) (bit : Bool) (p : Moments) (hp : admissible p)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    (∀ h : Moments, admissible h → 0 < mass r bit p h →
      lower r bit p ≤ predict r bit p h ∧
        predict r bit p h ≤ lower r bit p + r^2/capacity r bit p) ∧
    (∀ h k : Moments, admissible h → admissible k → 0 < mass r bit p h → 0 < mass r bit p k →
      |predict r bit p h-predict r bit p k| ≤ r^2/capacity r bit p ∧
      (0 < evidence bit p → r^2/capacity r bit p ≤ r^2/evidence bit p)) ∧
    (0<r → r<1 → 0<evidence bit p →
      (∀ y : ℝ, (∃ h : Moments, admissible h ∧ 0<mass r bit p h ∧ readBit bit (predict r bit p h)=y) ↔
        y∈Set.Icc (sharpLower r bit p) (sharpUpper r bit p)) ∧
      sharpUpper r bit p-sharpLower r bit p < r^2/capacity r bit p ∧
      (∀ h k : Moments, admissible h → admissible k → 0<mass r bit p h → 0<mass r bit p k →
        |predict r bit p h-predict r bit p k| ≤ sharpUpper r bit p-sharpLower r bit p) ∧
      ∃ h k : Moments, admissible h ∧ admissible k ∧ 0<mass r bit p h ∧ 0<mass r bit p k ∧
        |predict r bit p h-predict r bit p k| = sharpUpper r bit p-sharpLower r bit p) ∧
    (0<r → evidence bit p=0 → ∀ y : ℝ,
      (∃ h : Moments, admissible h ∧ 0<mass r bit p h ∧ readBit bit (predict r bit p h)=y) ↔
      y ∈ Set.Ioc 0 r) ∧
    (r=0 → ∀ h : Moments, predict r bit p h=p.1) ∧
    (r=1 → ∀ y : ℝ, (∃ h : Moments, admissible h ∧ 0<mass r bit p h ∧ readBit bit (predict r bit p h)=y) ↔
      y∈Set.Ioc 0 1) := by
  refine ⟨fun h hh hm => interval r bit p h hp hh hr hu hm, ?_, fun hl ht pe =>
    ⟨interior_image r bit p hp hl ht pe,strict_saving r bit p hp hl ht pe,attained_endpoints r bit p hp hl ht pe⟩,
    zero_event_image r bit p hp, ?_, ?_⟩
  rotate_left
  · rintro rfl h
    simp [predict]
  · rintro rfl y
    exact pure_image bit p y
  intro h k hh hk ph pk
  have first := interval r bit p h hp hh hr hu ph
  have second := interval r bit p k hp hk hr hu pk
  refine ⟨abs_le.mpr ⟨by linarith [first.1,second.2],by linarith [first.2,second.1]⟩, ?_⟩
  intro pe
  apply div_le_div_of_nonneg_left (sq_nonneg r) pe
  have e := (likelihood_bounds bit p hp).2.2
  unfold capacity; nlinarith [mul_nonneg hr (sub_nonneg.mpr e)]

end D5.S3.Observer.Conditioning.BinaryRefreshPrediction
