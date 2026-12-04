/- GID: D5/S3/Weil/CayleyLaguerre/CayleyPositiveMomentBoundary
   generality: I
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/CayleyPositiveMomentBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp positive Cayley error sensitivity on the boundary of the anchored moment domain. -/

import D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
import D5.S3.Weil.ZetaBridge.AlternatingZetaContinuation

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

/-- For normalized nonnegative weights on a packet of nontrivial zeros, RH gives
a strict projected bound for the total residual and for each individual atom. -/
def coalescedMargin (q : Fin 3 → ℝ) (read : Observation → ℂ) : Prop :=
  ∀ (_ : RiemannHypothesis) {n : ℕ} (packet : ZeroPacket n) (p : Fin n → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    let z := fun k => cayleyCoefficient (packet k).val
    let budget := 30 * (-(discrepancy p z q 1 1 1).re)
    let energy := fun k => p k * normSq (vanish 1 1 (z k))
    let observed := measuredGap p z q 1 1 read
    |(∑ k, energy k) - observed| < budget ∧
      ∀ i, (0 < energy i ↔ 0 < p i) ∧ energy i - budget < observed

private theorem strict_coalesced_margin (q : Fin 3 → ℝ) (model : ∑ i,q i=1) :
    coalescedMargin q reading := by
  intro rh n packet p nonneg mass z budget energy observed
  have unit (k : Fin n) : z k * conj (z k) = 1 := by
    have line := rh _ (packet k).property.1 (packet k).property.2.1 (packet k).property.2.2
    have u :=
      (D5.S3.Midline.Cayley.CayleyCriticalLineZetaCriterion.cayley_critical_line_zeta_criterion.1 _).2 line
    change cayleyCoefficient (packet k).val * conj (cayleyCoefficient (packet k).val) = 1
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, u]
  have east (i : Fin n) : z i ≠ 1 := by
    intro eq
    change ((packet i).val - 1) / (packet i).val = 1 at eq
    have h := (div_eq_iff (isNontrivialZetaZero_ne_zero (packet i).property)).mp eq
    have impossible : (0 : ℂ) = 1 := by linear_combination h
    exact zero_ne_one impossible
  have west (i : Fin n) : z i ≠ -1 := by
    intro eq
    change ((packet i).val - 1) / (packet i).val = -1 at eq
    have h := (div_eq_iff (isNontrivialZetaZero_ne_zero (packet i).property)).mp eq
    have mid : (packet i).val = (1 / 2 : ℂ) := by linear_combination h / 2
    apply D5.S3.Weil.ZetaBridge.AlternatingZetaContinuation.riemannZeta_ne_zero_of_real_mem_Ioo
      (1 / 2) (by norm_num) (by norm_num)
    convert (packet i).property.1 using 1
    rw [mid]
    norm_num
  have pos : ∃ i, 0 < p i := by
    by_contra! none
    have all (i : Fin n) : p i = 0 := le_antisymm (none i) (nonneg i)
    simp [all] at mass
  obtain ⟨j, hj⟩ := pos
  have strict : |(∑ k, energy k) - observed| < budget :=
    lt_of_le_of_ne (coalesced_projected p z q unit nonneg mass model)
      (fun eq => (projected_equality_support p z q unit nonneg mass model eq j hj).elim (east j) (west j))
  refine ⟨strict, ?_⟩
  intro i
  have diff := sub_ne_zero.mpr (east i)
  have factor : 0 < normSq (vanish 1 1 (z i)) :=
    normSq_pos.mpr (mul_ne_zero (mul_ne_zero diff diff) diff)
  have single : energy i ≤ ∑ k, energy k :=
    Finset.single_le_sum (s := univ) (f := energy)
      (fun k _ => mul_nonneg (nonneg k) (normSq_nonneg _)) (mem_univ i)
  have upper := (abs_lt.mp strict).2
  exact ⟨mul_pos_iff_of_pos_right factor, by linarith only [single, upper]⟩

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
