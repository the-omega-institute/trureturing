/- GID: D5/S3/Weil/CayleyLaguerre/CayleyPositiveMomentBoundary
   generality: I
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/CayleyPositiveMomentBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp positive Cayley error sensitivity on the boundary of the anchored moment domain. -/

import D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
import D5.S3.Weil.Mertens.Cryptids.VonMangoldtCount.Foundation

noncomputable section
namespace D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
open D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open Finset Complex
open scoped ComplexConjugate Topology
open D5.S3.Midline.Cayley.CayleyUnitarityDefect
open ConjectureMachines.Semantics.Riemann.VonMangoldtCount

private theorem correction {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (unit : ∀ i,z i*conj (z i)=1) (hu : u*conj u=1) (hv : v*conj v=1)
    (mass : ∑ i,p i=1) (model : ∑ i,q i=1) :
    (∑ i,p i*normSq (vanish u v (z i)))-gap p z q u v =
      2*(lowerOne u v*discrepancy p z q u v 1+lowerTwo u v*discrepancy p z q u v 2).re :=
  by simpa only [measuredGap, reading, gap, mass, model, sub_self, zero_mul, zero_add] using cayley_moment_error_transfer.1 p z q u v unit hu hv

private theorem point_caps (z : ℂ) (h : z*conj z=1) :
    0≤1-z.re ∧ 0≤1-(z^2).re ∧ 1-(z^2).re≤4*(1-z.re) := by
  have eq := congrArg Complex.re h
  simp [Complex.mul_re] at eq
  have circle : z.re^2+z.im^2=1 := by nlinarith only [eq]
  simp only [pow_two,Complex.mul_re]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [circle,sq_nonneg z.im,sq_nonneg (z.re-1)]
  · nlinarith only [circle,sq_nonneg z.im]
  · nlinarith only [circle,sq_nonneg (z.re-1)]

private theorem deficit {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (k : ℕ)
    (mass : ∑ i,p i=1) :
    1-(moment p z k).re=∑ i,p i*(1-(z i^k).re) := by
  simp only [moment,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mul_sub,mul_one,Finset.sum_sub_distrib,mass]

private theorem coalesced_data {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (unit : ∀ i,z i*conj (z i)=1) (positive : ∀ i,0≤p i)
    (mass : ∑ i,p i=1) (model : ∑ i,q i=1) :
    let x := 1-(moment p z 1).re
    let y := 1-(moment p z 2).re
    0≤x ∧ 0≤y ∧ y≤4*x ∧
      (∑ i,p i*normSq (vanish 1 1 (z i)))-gap p z q 1 1=30*x-12*y ∧
      x≤‖discrepancy p z q 1 1 1‖ ∧ y=∑ i,p i*(1-(z i^2).re) ∧
      x= -(discrepancy p z q 1 1 1).re := by
  let x := 1-(moment p z 1).re
  let y := 1-(moment p z 2).re
  have dx : x=∑ i,p i*(1-(z i).re) := by simpa only [pow_one] using deficit p z 1 mass
  have dy : y=∑ i,p i*(1-(z i^2).re) := deficit p z 2 mass
  have hy : 0≤y := by
    rw [dy]
    exact sum_nonneg fun i _ => mul_nonneg (positive i) (point_caps (z i) (unit i)).2.1
  have hx : 0≤x := by
    rw [dx]
    exact sum_nonneg fun i _ => mul_nonneg (positive i) (point_caps (z i) (unit i)).1
  have bound : y≤4*x := by
    rw [dy,dx,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    calc
      _ ≤ p i*(4*(1-(z i).re)) := mul_le_mul_of_nonneg_left
        (point_caps (z i) (unit i)).2.2 (positive i)
      _ = _ := by ring
  have ma (k : ℕ) : moment q (anchor 1 1) k=1 := by
    have all (i : Fin 3) : anchor 1 1 i=1 := by fin_cases i <;> rfl
    simp only [moment,all,one_pow,mul_one,←Complex.ofReal_sum,model,Complex.ofReal_one]
  have first : (discrepancy p z q 1 1 1).re= -x := by simp [discrepancy,ma,x]
  have second : (discrepancy p z q 1 1 2).re= -y := by simp [discrepancy,ma,y]
  have err : (∑ i,p i*normSq (vanish 1 1 (z i)))-gap p z q 1 1=30*x-12*y := by
    rw [correction p z q 1 1 unit (by simp) (by simp) mass model]
    norm_num [lowerOne,lowerTwo,Complex.mul_re,Complex.mul_im,first,second]
    ring
  have normBound := Complex.abs_re_le_norm (discrepancy p z q 1 1 1)
  rw [first,abs_neg,abs_of_nonneg hx] at normBound
  exact ⟨hx,hy,bound,err,normBound,dy,by linarith only [first]⟩

private theorem coalesced_projected {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (unit : ∀ i,z i*conj (z i)=1) (positive : ∀ i,0≤p i)
    (mass : ∑ i,p i=1) (model : ∑ i,q i=1) :
    |(∑ i,p i*normSq (vanish 1 1 (z i)))-gap p z q 1 1|≤30*(-(discrepancy p z q 1 1 1).re) := by
  obtain ⟨hx,hy,bound,err,_,_,first⟩ := coalesced_data p z q unit positive mass model
  rw [err,←first]
  exact abs_le.mpr ⟨by linarith only [bound,hx],by linarith only [hy]⟩

private theorem projection_le_norm (a : ℂ) : -a.re ≤ ‖a‖ :=
  (neg_le_abs a.re).trans (Complex.abs_re_le_norm a)

private theorem coalesced_budget {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (unit : ∀ i,z i*conj (z i)=1) (positive : ∀ i,0≤p i)
    (mass : ∑ i,p i=1) (model : ∑ i,q i=1) :
    |(∑ i,p i*normSq (vanish 1 1 (z i)))-gap p z q 1 1|≤30*‖discrepancy p z q 1 1 1‖ :=
  (coalesced_projected p z q unit positive mass model).trans
    (mul_le_mul_of_nonneg_left (projection_le_norm _) (by norm_num))

open Filter
open scoped Topology

def anchoredCoalescedLaw (read : Observation → ℂ) (q : Fin 3 → ℝ) (A B : ℝ) : Prop :=
  ∀ (p : Fin 3 → ℝ) (z : Fin 3 → ℂ), z 0=1 → Function.Injective z →
    (∀ i,z i*conj (z i)=1) → (∀ i,0<p i) → (∑ i,p i)=1 →
    |(∑ i,p i*normSq (vanish 1 1 (z i)))-measuredGap p z q 1 1 read| ≤
      A*‖discrepancy p z q 1 1 1‖+B*‖discrepancy p z q 1 1 2‖

private def coalescedPoles : Fin 3 → ℂ := ![1,-1,I]
private def coalescedTilt (t : ℝ) : Fin 3 → ℝ := ![t,1-2*t,t]

private theorem anti_law (q : Fin 3 → ℝ) (A B : ℝ) (mass : ∑ i,q i=1)
    (law : anchoredCoalescedLaw reading q A B) : 30≤A := by
  have inject : Function.Injective coalescedPoles := by
    intro i j e
    have eq := congrArg Complex.re e
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [coalescedPoles] at eq
  have unit (i : Fin 3) : coalescedPoles i*conj (coalescedPoles i)=1 := by
    fin_cases i <;> norm_num [coalescedPoles]
  have all (i : Fin 3) : anchor 1 1 i=1 := by fin_cases i <;> rfl
  have ma (k : ℕ) : moment q (anchor 1 1) k=1 := by
    simp only [moment,all,one_pow,mul_one,←Complex.ofReal_sum,mass,Complex.ofReal_one]
  let m1 (t : ℝ) : ℂ := (3*(t:ℂ)-2)+(t:ℂ)*I
  let m2 (t : ℝ) : ℂ := -2*(t:ℂ)
  have d1 (t : ℝ) : discrepancy (coalescedTilt t) coalescedPoles q 1 1 1=m1 t := by
    rw [discrepancy,ma]
    simp [moment,coalescedTilt,coalescedPoles,Fin.sum_univ_three,m1]
    ring
  have d2 (t : ℝ) : discrepancy (coalescedTilt t) coalescedPoles q 1 1 2=m2 t := by
    rw [discrepancy,ma]
    simp [moment,coalescedTilt,coalescedPoles,Fin.sum_univ_three,m2]
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), |60-114*t|≤A*‖m1 t‖+B*‖m2 t‖ := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)] with t hpos hsmall
    have pos : 0<t := hpos
    have mt : ∑ i,coalescedTilt t i=1 := by simp [coalescedTilt,Fin.sum_univ_three]; ring
    have hp (i : Fin 3) : 0<coalescedTilt t i := by fin_cases i <;> simp [coalescedTilt] <;> linarith
    have bd := law (coalescedTilt t) coalescedPoles rfl inject unit hp mt
    change |_-gap (coalescedTilt t) coalescedPoles q 1 1|≤_ at bd
    rw [correction _ _ _ 1 1 unit (by simp) (by simp) mt mass,d1,d2] at bd
    have corr : 2*(lowerOne 1 1*m1 t+lowerTwo 1 1*m2 t).re=60-114*t := by
      norm_num [m1,m2,lowerOne,lowerTwo,Complex.mul_re,Complex.mul_im]
      ring
    rwa [corr] at bd
  have lhs : Continuous (fun t : ℝ => |60-114*t|) := by fun_prop
  have rhs : Continuous (fun t : ℝ => A*‖m1 t‖+B*‖m2 t‖) := by dsimp [m1,m2];fun_prop
  have bd := le_of_tendsto_of_tendsto lhs.continuousWithinAt.tendsto rhs.continuousWithinAt.tendsto near
  norm_num [m1,m2] at bd
  linarith

private theorem anchored_coalesced_iff (q : Fin 3 → ℝ) (A B : ℝ)
    (mass : ∑ i,q i=1) (hB : 0≤B) : anchoredCoalescedLaw reading q A B ↔ 30≤A := by
  constructor
  · exact anti_law q A B mass
  · intro h p z _ _ unit pos hm
    exact (coalesced_budget p z q unit (fun i => (pos i).le) hm mass).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg hB (norm_nonneg _))))

private theorem harmonic_zero (z : ℂ) (unit : z*conj z=1) :
    0≤1-(z^2).re ∧ (1-(z^2).re=0 ↔ z=1 ∨ z= -1) := by
  have eq := congrArg Complex.re unit
  simp [Complex.mul_re] at eq
  have square : 1-(z^2).re=2*z.im^2 := by
    simp [pow_two,Complex.mul_re]
    linarith only [eq]
  rw [square]
  refine ⟨by positivity,?_⟩
  constructor
  · intro h
    have hi : z.im=0 := by nlinarith only [h]
    have factor : (z.re-1)*(z.re+1)=0 := by rw [hi] at eq; nlinarith only [eq]
    obtain h|h := mul_eq_zero.mp factor
    · exact Or.inl (Complex.ext (by change z.re=1; linarith) hi)
    · exact Or.inr (Complex.ext (by simpa using eq_neg_of_add_eq_zero_left h) (by simpa using hi))
  · rintro (rfl|rfl) <;> norm_num

private theorem projected_equality_support {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (unit : ∀ i,z i*conj (z i)=1) (positive : ∀ i,0≤p i)
    (mass : ∑ i,p i=1) (model : ∑ i,q i=1) :
    (|(∑ i,p i*normSq (vanish 1 1 (z i)))-gap p z q 1 1|=30*(-(discrepancy p z q 1 1 1).re)) → ∀ i,0<p i → z i=1 ∨ z i= -1 := by
  let x := 1-(moment p z 1).re
  let y := 1-(moment p z 2).re
  obtain ⟨hx,hy,bound,err,_,dy,first⟩ := coalesced_data p z q unit positive mass model
  have loss (i : Fin n) := harmonic_zero (z i) (unit i)
  intro equality i hi
  rw [err,←first] at equality
  have yz : y=0 := by
    rcases abs_cases (30*x-12*y) with h|h
    · rw [h.1] at equality
      linarith only [equality,hy]
    · rw [h.1] at equality
      linarith only [equality,bound,hy]
  have single := single_le_sum (s:=Finset.univ) (f:=fun i => p i*(1-(z i^2).re))
    (fun j _ => mul_nonneg (positive j) (loss j).1) (mem_univ i)
  have point : p i*(1-(z i^2).re)=0 := by linarith only [single,dy,yz,mul_nonneg hi.le (loss i).1]
  exact (loss i).2.mp ((mul_eq_zero.mp point).resolve_left hi.ne')

private theorem coalesced_equality {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (unit : ∀ i,z i*conj (z i)=1) (positive : ∀ i,0≤p i)
    (mass : ∑ i,p i=1) (model : ∑ i,q i=1) :
    |(∑ i,p i*normSq (vanish 1 1 (z i)))-gap p z q 1 1|=30*‖discrepancy p z q 1 1 1‖
      ↔ ∀ i,0<p i → z i=1 ∨ z i= -1 := by
  let x := 1-(moment p z 1).re
  let y := 1-(moment p z 2).re
  obtain ⟨hx,hy,bound,err,_,dy,_⟩ := coalesced_data p z q unit positive mass model
  have loss (i : Fin n) := harmonic_zero (z i) (unit i)
  constructor
  · intro equality
    apply projected_equality_support p z q unit positive mass model
    apply le_antisymm (coalesced_projected p z q unit positive mass model)
    rw [equality]
    exact mul_le_mul_of_nonneg_left (projection_le_norm _) (by norm_num)
  · intro support
    have term (i : Fin n) : p i*(1-(z i^2).re)=0 := by
      rcases eq_or_lt_of_le (positive i) with e|h
      · rw [←e,zero_mul]
      · rw [(loss i).2.mpr (support i h),mul_zero]
    have yz : y=0 := by simpa only [term,sum_const_zero] using dy
    have im : (moment p z 1).im=0 := by
      simp only [moment,pow_one,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero]
      apply sum_eq_zero
      intro i _
      rcases eq_or_lt_of_le (positive i) with e|h
      · rw [←e,zero_mul]
      · rcases support i h with e|e <;> simp [e]
    have all (i : Fin 3) : anchor 1 1 i=1 := by fin_cases i <;> rfl
    have model1 : moment q (anchor 1 1) 1=1 := by
      simp only [moment,pow_one,all,mul_one,←Complex.ofReal_sum,model,Complex.ofReal_one]
    have delta : discrepancy p z q 1 1 1=(-x:ℝ) := by
      rw [discrepancy,model1]
      apply Complex.ext <;> simp [x,im]
    rw [err,show 1-(moment p z 2).re=0 from yz,delta]
    simp [Complex.norm_real,abs_of_nonneg hx]
    exact (abs_of_nonneg (show 0≤x from hx)).symm

/-- The frozen product estimate in the coordinate t = 1/(2u). -/
private theorem product_iff_cubic {u t : ℝ} (hu : 0 < u) (coord : t = (1/2)/u) :
    (57600 ≤ u^2*(u+2) ↔ 460800*t^3 ≤ 1+4*t) := by
  rw [coord]
  field_simp
  constructor <;> intro h <;> nlinarith only [h]

private theorem product_coordinate {s : ℂ} (line : s.re = 1/2) (root : riemannZeta s = 0) :
    let t := 1-(cayleyCoefficient s).re
    t=(1/2)/(1/4+s.im^2) ∧ 0<t ∧ 460800*t^3≤1+4*t := by
  intro t
  let u := 1/4+s.im^2
  have hu : 0<u := by dsimp [u]; positivity
  have nz : s ≠ 0 := by intro h; rw [h] at line; norm_num at line
  have affine : cayleyCoefficient s = 1-s⁻¹ := by
    change (s-1)/s=1-s⁻¹
    rw [sub_div,div_self nz,one_div]
  have coord : t=(1/2)/u := by
    simp [t,u,affine,Complex.inv_re,Complex.normSq_apply,line,pow_two]
    ring
  have sq0 : ‖s‖^2=u := by rw [Complex.sq_norm,Complex.normSq_apply,line]; dsimp [u]; ring
  have sqm : ‖s-1‖^2=u := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp [line,u]; ring
  have sqp : ‖s+1‖^2=u+2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp [line,u]; ring
  have bound := two_hundred_forty_le_norm_prod_of_riemannZeta_eq_zero_of_re_eq_half line root
  have squared := pow_le_pow_left₀ (by norm_num : 0 ≤ (240:ℝ)) bound 2
  rw [mul_pow,mul_pow,sq0,sqm,sqp] at squared
  exact ⟨coord,coord ▸ div_pos (by norm_num) hu,
    (product_iff_cubic hu coord).mp (by nlinarith only [squared])⟩

private def cubicLevel (t : ℝ) := 460800*t^2-1/t

private theorem cubic_strict {a b : ℝ} (ha : 0<a) (ab : a<b) :
    cubicLevel a < cubicLevel b := by
  have squares : a^2 < b^2 := by nlinarith only [mul_pos (sub_pos.mpr ab) (by linarith : 0<b+a)]
  have inv := one_div_le_one_div_of_le ha ab.le
  dsimp [cubicLevel]
  linarith only [squares,inv]

private theorem cubic_sign {t : ℝ} (ht : 0<t) :
    (460800*t^3 ≤ 1+4*t ↔ cubicLevel t ≤ 4) ∧
    (1+4*t ≤ 460800*t^3 ↔ 4 ≤ cubicLevel t) ∧
    (1+4*t < 460800*t^3 ↔ 4 < cubicLevel t) := by
  have ident : cubicLevel t*t=460800*t^3-1 := by
    dsimp [cubicLevel]; field_simp
  refine ⟨?_,?_,?_⟩
  · calc
      _ ↔ cubicLevel t*t ≤ 4*t := by rw [ident]; constructor <;> intro h <;> linarith
      _ ↔ _ := mul_le_mul_iff_left₀ ht
  · calc
      _ ↔ 4*t ≤ cubicLevel t*t := by rw [ident]; constructor <;> intro h <;> linarith
      _ ↔ _ := mul_le_mul_iff_left₀ ht
  · calc
      _ ↔ 4*t < cubicLevel t*t := by rw [ident]; constructor <;> intro h <;> linarith
      _ ↔ _ := mul_lt_mul_iff_left₀ ht

private theorem cubic_endpoint : ∃ c : ℝ, 0<c ∧ 460800*c^3=1+4*c ∧
    ∀ t : ℝ, 0<t →
      (460800*t^3≤1+4*t ↔ t≤c) ∧ (460800*t^3=1+4*t ↔ t=c) := by
  let f := fun t : ℝ => 460800*t^3-(1+4*t)
  have cont : Continuous f := by dsimp [f]; fun_prop
  have zero := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) by norm_num [f])
  obtain ⟨c,hc,root⟩ := zero
  have eq : 460800*c^3=1+4*c := by simpa [f,sub_eq_zero] using root
  have pos : 0<c := lt_of_le_of_ne hc.1 (by rintro rfl; norm_num at eq)
  have ce : cubicLevel c=4 :=
    le_antisymm ((cubic_sign pos).1.mp eq.le) ((cubic_sign pos).2.1.mp eq.ge)
  refine ⟨c,pos,eq,?_⟩
  intro t ht
  have below : 460800*t^3≤1+4*t ↔ t≤c := by
    rw [(cubic_sign ht).1,←ce]
    constructor
    · intro h; by_contra! rev; exact (cubic_strict pos rev).not_ge h
    · intro h
      rcases h.eq_or_lt with e|l
      · rw [e]
      · exact (cubic_strict ht l).le
  refine ⟨below,?_⟩
  constructor
  · intro e
    apply le_antisymm (below.mp e.le)
    by_contra! rev
    have high := (cubic_sign ht).2.1.mp e.ge
    rw [←ce] at high
    exact (cubic_strict ht rev).not_ge high
  · rintro rfl; exact eq

/-- The exact positive scalar range allowed by the product estimate and its
closed and strict consequences for the packet's second displacement moment. -/
def packetProductEnvelope {n : ℕ} (x : Fin n → ℝ) (Q X excess : ℝ) : Prop :=
  (∀ i, 460800*x i^3≤1+4*x i) ∧
  (∃ c : ℝ, 0<c ∧ 460800*c^3=1+4*c ∧
    ∀ t : ℝ, 0<t → (460800*t^3≤1+4*t ↔ t≤c) ∧ (460800*t^3=1+4*t ↔ t=c)) ∧
  ∀ b : ℝ, 0<b →
    (1+4*b ≤ 460800*b^3 → (∀ i, x i≤b) ∧ Q≤b*X ∧ (18-24*b)*X≤excess) ∧
    (1+4*b < 460800*b^3 → (∀ i, x i<b) ∧ Q<b*X ∧ (18-24*b)*X<excess)

private theorem envelope_of_packet {n : ℕ} (p x : Fin n → ℝ) (X Q excess : ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (j : Fin n) (hj : 0 < p j) (lo : ∀ i, 0 < x i)
    (atom : ∀ i, 460800*x i^3≤1+4*x i)
    (first : X=∑ i, p i*x i) (second : Q=∑ i, p i*x i^2)
    (identity : excess=18*X-24*Q) : packetProductEnvelope x Q X excess := by
  refine ⟨atom,cubic_endpoint,?_⟩
  intro b hb
  have xp (i : Fin n) := (cubic_sign (lo i)).1.mp (atom i)
  have sumform : b*X=∑ i, p i*(b*x i) := by
    rw [first,mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  constructor
  · intro cap
    have high := (cubic_sign hb).2.1.mp cap
    have each (i : Fin n) : x i ≤ b := by
      by_contra! h
      exact (cubic_strict hb h).not_ge ((xp i).trans high)
    have bound : Q≤b*X := by
      rw [second,sumform]
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (each i) (lo i).le) (nonneg i))
    exact ⟨each,bound,by nlinarith only [bound,identity]⟩
  · intro cap
    have high := (cubic_sign hb).2.2.mp cap
    have each (i : Fin n) : x i < b := by
      by_contra! h
      rcases h.eq_or_lt with e|l
      · have contra := xp i; rw [←e] at contra; exact high.not_ge contra
      · exact (cubic_strict hb l).not_ge ((xp i).trans high.le)
    have one (i : Fin n) : x i^2 < b*x i := by rw [pow_two]; exact mul_lt_mul_of_pos_right (each i) (lo i)
    have bound : Q<b*X := by
      rw [second,sumform]
      exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (one i).le (nonneg i))
        ⟨j,mem_univ j,mul_lt_mul_of_pos_left (one j) hj⟩
    exact ⟨each,bound,by nlinarith only [bound,identity]⟩

/-- The measured gap of a normalized packet of nontrivial zeros exceeds its total
energy. Its excess is determined by the first two moments of the real displacements. -/
def coalescedMargin (q : Fin 3 → ℝ) (read : Observation → ℂ) : Prop :=
  ∀ (_ : RiemannHypothesis) {n : ℕ} (packet : ZeroPacket n) (p : Fin n → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    let z := fun k => cayleyCoefficient (packet k).val
    let x := fun k => 1-(z k).re
    let X := -(discrepancy p z q 1 1 1).re
    let energy := fun k => p k * normSq (vanish 1 1 (z k))
    let total := ∑ i, energy i
    let observed := measuredGap p z q 1 1 read
    observed-total = 18*X-24*(∑ i, p i*x i^2) ∧
      ((18-48/151)*X < observed-total ∧ observed-total < 18*X) ∧
      total < observed ∧ X = (∑ i, p i*x i) ∧
      (∀ i, (0 < energy i ↔ 0 < p i) ∧ energy i ≤ total ∧
        x i=(1/2)/(1/4+(packet i).val.im^2) ∧ 0<x i ∧ x i<2/151) ∧
      packetProductEnvelope x (∑ i, p i*x i^2) X (observed-total)

private theorem strict_coalesced_margin (q : Fin 3 → ℝ) (model : ∑ i,q i=1) :
    coalescedMargin q reading := by
  intro rh n packet p nonneg mass z x X energy total observed
  have line (i : Fin n) := rh _ (packet i).property.1 (packet i).property.2.1 (packet i).property.2.2
  have coord (i : Fin n) := product_coordinate (line i) (packet i).property.1
  have lo (i : Fin n) : 0 < x i := (coord i).2.1
  have unit (k : Fin n) : z k*conj (z k)=1 := by
    have u :=
      (D5.S3.Midline.Cayley.CayleyCriticalLineZetaCriterion.cayley_critical_line_zeta_criterion.1 _).2 (line k)
    change cayleyCoefficient (packet k).val * conj (cayleyCoefficient (packet k).val) = 1
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq,u]
  obtain ⟨_,_,_,err,_,dy,dx⟩ := coalesced_data p z q unit nonneg mass model
  have first : X = ∑ i, p i*x i := by
    change -(discrepancy p z q 1 1 1).re = _
    rw [←dx]
    simpa only [pow_one] using deficit p z 1 mass
  have second (i : Fin n) : 1-(z i^2).re = 4*x i-2*x i^2 := by
    have circle := congrArg Complex.re (unit i)
    simp [Complex.mul_re] at circle
    dsimp only [x]
    simp only [pow_two,Complex.mul_re]
    nlinarith only [circle]
  have sumY : (∑ i, p i*(1-(z i^2).re)) = 4*X-2*(∑ i, p i*x i^2) := by
    rw [first,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by rw [second]; ring)
  rw [dy,sumY,dx] at err
  have identity : observed-total = 18*X-24*(∑ i, p i*x i^2) := by
    change gap p z q 1 1-(∑ i, p i*normSq (vanish 1 1 (z i))) = _
    linarith only [err]
  have pos : ∃ i, 0 < p i := by
    by_contra! none
    have all (i : Fin n) : p i = 0 := le_antisymm (none i) (nonneg i)
    simp [all] at mass
  obtain ⟨j,hj⟩ := pos
  have positive : 0 < ∑ i, p i*x i^2 :=
    sum_pos' (fun i _ => mul_nonneg (nonneg i) (sq_nonneg _))
      ⟨j,mem_univ j,mul_pos hj (sq_pos_of_pos (lo j))⟩
  have envelope := envelope_of_packet p x X _ (observed-total) nonneg j hj lo
    (fun i => (coord i).2.2) first rfl identity
  have cut := (envelope.2.2 (2/151) (by norm_num)).2 (by norm_num)
  refine ⟨identity,⟨by linarith only [cut.2.2],by linarith only [identity,positive]⟩,
    by linarith only [identity,cut.2.1,positive],first,?_,envelope⟩
  intro i
  have away : z i ≠ 1 := by
    intro h
    have positive := lo i
    simp [x,h] at positive
  have diff := sub_ne_zero.mpr away
  have factor : 0 < normSq (vanish 1 1 (z i)) :=
    normSq_pos.mpr (mul_ne_zero (mul_ne_zero diff diff) diff)
  have single : energy i ≤ total :=
    Finset.single_le_sum (s:=univ) (f:=energy)
      (fun k _ => mul_nonneg (nonneg k) (normSq_nonneg _)) (mem_univ i)
  exact ⟨mul_pos_iff_of_pos_right factor,single,(coord i).1,lo i,cut.1 i⟩

/-- At a collapsed model positivity allows a budget involving only the first moment.
The sharp coefficient is already forced by distinct, positive, east-anchored triples. -/
def coalescedLaw (read : Observation → ℂ) : Prop :=
  ∀ (q : Fin 3 → ℝ), (∑ i,q i)=1 →
    (∀ {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ), (∀ i,z i*conj (z i)=1) →
      (∀ i,0≤p i) → (∑ i,p i)=1 →
      let residual := |(∑ i,p i*normSq (vanish 1 1 (z i)))-measuredGap p z q 1 1 read|
      residual≤30*‖discrepancy p z q 1 1 1‖ ∧
        (residual=30*‖discrepancy p z q 1 1 1‖ ↔ ∀ i,0<p i → z i=1 ∨ z i= -1)) ∧
    (∀ A B : ℝ, 0≤B → (anchoredCoalescedLaw read q A B ↔ 30≤A)) ∧ coalescedMargin q read ∧
    ∀ {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ), (∀ i,z i*conj (z i)=1) →
      (∀ i,0≤p i) → (∑ i,p i)=1 →
      let residual := |(∑ i,p i*normSq (vanish 1 1 (z i)))-measuredGap p z q 1 1 read|
      let X := -(discrepancy p z q 1 1 1).re
      residual≤30*X ∧ (residual=30*X ↔ ∀ i,0<p i → z i=1 ∨ z i= -1)

/-- The positive coalesced-anchor residual is at most thirty times the first-moment
error. Equality holds exactly for positive-mass support contained in the two antipodes.
Every nonnegative second budget needs the same first coefficient on positive anchored triples. -/
theorem coalesced_positive_budget : coalescedLaw reading := by
  intro q model
  refine ⟨?_,(fun A B hb => anchored_coalesced_iff q A B model hb),strict_coalesced_margin q model,?_⟩
  · intro n p z unit pos mass
    exact ⟨coalesced_budget p z q unit pos mass model,coalesced_equality p z q unit pos mass model⟩
  · intro n p z unit pos mass
    have cap := coalesced_projected p z q unit pos mass model
    refine ⟨cap,projected_equality_support p z q unit pos mass model,?_⟩
    intro support
    apply le_antisymm cap
    change 30*(-(discrepancy p z q 1 1 1).re) ≤ |(∑ i,p i*normSq (vanish 1 1 (z i)))-gap p z q 1 1|
    rw [(coalesced_equality p z q unit pos mass model).mpr support]
    exact mul_le_mul_of_nonneg_left (projection_le_norm _) (by norm_num)

end D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
