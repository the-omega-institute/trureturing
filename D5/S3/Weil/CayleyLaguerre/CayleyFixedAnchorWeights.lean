/- GID: D5/S3/Weil/CayleyLaguerre/CayleyFixedAnchorWeights
   generality: I
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/CayleyFixedAnchorWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed unit anchors determine the exact first- and second-moment gains for signed and positive Cayley phase readouts. -/
import D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
import D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights
open D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open Finset Complex
open scoped ComplexConjugate
open D5.S3.Midline.Cayley.CayleyUnitarityDefect
open ConjectureMachines.Semantics.Riemann.VonMangoldtCount

private theorem correction {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (unit : ∀ i,z i*conj (z i)=1) (hu : u*conj u=1) (hv : v*conj v=1)
    (mass : ∑ i,p i=1) (model : ∑ i,q i=1) :
    (∑ i,p i*normSq (vanish u v (z i)))-gap p z q u v =
      2*(lowerOne u v*discrepancy p z q u v 1+lowerTwo u v*discrepancy p z q u v 2).re :=
  by simpa only [measuredGap, reading, gap, mass, model, sub_self, zero_mul, zero_add] using cayley_moment_error_transfer.1 p z q u v unit hu hv

def fifthNode : ℂ := ⟨3/5,4/5⟩
def fiveNodes : Fin 5 → ℂ := ![1,-1,I,-I,fifthNode]

/-- Weights on the same five rational angular nodes giving any prescribed pair of complex moments. -/
def fiveWeights (x y : ℂ) : Fin 5 → ℝ :=
  let h := 25*y.im/24
  let a := (1+y.re-18*h/25)/2
  let b := (1-y.re-32*h/25)/2
  ![(a+x.re-3*h/5)/2,(a-x.re+3*h/5)/2,(b+x.im-4*h/5)/2,(b-x.im+4*h/5)/2,h]

private theorem signed_five_realization (x y : ℂ) : (∀ i,fiveNodes i*conj (fiveNodes i)=1) ∧
    (∑ i,fiveWeights x y i)=1 ∧ moment (fiveWeights x y) fiveNodes 1=x ∧
    moment (fiveWeights x y) fiveNodes 2=y := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> apply Complex.ext <;>
      norm_num [fiveNodes,fifthNode,Complex.mul_re,Complex.mul_im]
  · simp [fiveWeights,Fin.sum_univ_succ]; ring
  · apply Complex.ext <;>
      simp [moment,fiveWeights,fiveNodes,fifthNode,Fin.sum_univ_succ,
        Complex.mul_re,Complex.mul_im] <;> ring
  · apply Complex.ext <;>
      simp [moment,fiveWeights,fiveNodes,fifthNode,Fin.sum_univ_succ,pow_two,
        Complex.mul_re,Complex.mul_im] <;> ring

/-- A phase of unit norm at which the real part of multiplication by the
coefficient attains its norm, including the zero coefficient. -/
def alignment (s : ℂ) : {z : ℂ // ‖z‖=1 ∧ (s*z).re=‖s‖} := by
  refine ⟨if s=0 then 1 else conj s/(‖s‖:ℂ), ?_⟩
  by_cases h : s=0
  · simp [h]
  have hn : ‖s‖≠0 := norm_ne_zero_iff.mpr h
  constructor
  · simp [h,Complex.norm_real,hn]
  · rw [ite_eq_right h,← mul_div_assoc,Complex.mul_conj,← Complex.ofReal_div,
        Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    field_simp

abbrev aligning (s : ℂ) : ℂ := (alignment s).val

open Finset Complex
open scoped ComplexConjugate

def fixedErrorLaw (read : Observation → ℂ) (q : Fin 3 → ℝ) (u v : ℂ) (A B : ℝ) : Prop :=
  ∀ {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ),
    (∀ i,z i*conj (z i)=1) → (∑ i,p i)=1 →
    |(∑ i,p i*normSq (vanish u v (z i)))-measuredGap p z q u v read| ≤
      A*‖discrepancy p z q u v 1‖+B*‖discrepancy p z q u v 2‖

private theorem all_errors (q : Fin 3 → ℝ) (u v x y : ℂ) :
    ∃ p : Fin 5 → ℝ, (∀ i,fiveNodes i*conj (fiveNodes i)=1) ∧ (∑ i,p i)=1 ∧
      discrepancy p fiveNodes q u v 1=x ∧ discrepancy p fiveNodes q u v 2=y := by
  let x' := x + moment q (anchor u v) 1
  let y' := y + moment q (anchor u v) 2
  obtain ⟨unit,mass,a,b⟩ := signed_five_realization x' y'
  exact ⟨_,unit,mass,by simp [discrepancy,a,x'],by simp [discrepancy,b,y']⟩

private theorem fixed_upper (a b x y : ℂ) :
    |2*(a*x+b*y).re| ≤ 2*‖a‖*‖x‖+2*‖b‖*‖y‖ := by
  have re := Complex.abs_re_le_norm (a*x+b*y)
  have tr := norm_add_le (a*x) (b*y)
  rw [norm_mul,norm_mul] at tr
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [re,tr]

private theorem fixed_signed_iff (q : Fin 3 → ℝ) (u v : ℂ) (A B : ℝ)
    (model : ∑ i,q i=1) (U : u*conj u=1) (V : v*conj v=1) :
    fixedErrorLaw reading q u v A B ↔ 2*‖lowerOne u v‖≤A ∧ 2*‖lowerTwo u v‖≤B := by
  constructor
  · intro law
    obtain ⟨p,U₁,m₁,x₁,y₁⟩ := all_errors q u v (aligning (lowerOne u v)) 0
    obtain ⟨r,U₂,m₂,x₂,y₂⟩ := all_errors q u v 0 (aligning (lowerTwo u v))
    have a := law p fiveNodes U₁ m₁
    have b := law r fiveNodes U₂ m₂
    change |_-gap p fiveNodes q u v|≤_ at a
    change |_-gap r fiveNodes q u v|≤_ at b
    rw [correction p _ q u v U₁ U V m₁ model,x₁,y₁,mul_zero,add_zero,((alignment _).property).1,
      ((alignment _).property).2,norm_zero,mul_zero,mul_one,add_zero] at a
    rw [correction r _ q u v U₂ U V m₂ model,x₂,y₂,mul_zero,zero_add,((alignment _).property).1,
      ((alignment _).property).2,norm_zero,mul_zero,mul_one,zero_add] at b
    exact ⟨(le_abs_self _).trans a,(le_abs_self _).trans b⟩
  · rintro ⟨a,b⟩ n p z unit mass
    change |_-gap p z q u v|≤_
    rw [correction p z q u v unit U V mass model]
    exact (fixed_upper _ _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_right a (norm_nonneg _))
      (mul_le_mul_of_nonneg_right b (norm_nonneg _)))

open Finset Complex
open scoped ComplexConjugate

private theorem equilateral_only (q : Fin 3 → ℝ) (u v : ℂ) (mass : ∑ i,q i=1)
    (U : u*conj u=1) (V : v*conj v=1) :
    fixedErrorLaw reading q u v 0 0 ↔ u^2+u+1=0 ∧ v=u^2 := by
  have un : u≠0 := by intro h; simp [h] at U
  have vn : v≠0 := by intro h; simp [h] at V
  constructor
  · intro law
    have h := ((fixed_signed_iff q u v 0 0 mass U V).mp law).2
    have hzero : ‖lowerTwo u v‖=0 := by linarith only [h,norm_nonneg (lowerTwo u v)]
    have hz := norm_eq_zero.mp hzero
    have factor : 2*conj (u*v)≠0 := mul_ne_zero (by norm_num)
      ((map_ne_zero_iff _ (RingHom.injective _)).mpr (mul_ne_zero un vn))
    have sumzero := (mul_eq_zero.mp hz).resolve_left factor
    change 1+u+v=0 at sumzero
    have veq : v= -(1+u) := by linear_combination sumzero
    have ueq : 1+u+conj u=0 := by
      rw [veq,map_neg,map_add,map_one] at V
      linear_combination V-U
    have cubic : u^2+u+1=0 := by linear_combination u*ueq-U
    exact ⟨cubic,by linear_combination sumzero-cubic⟩
  · rintro ⟨c,hv⟩
    have sumzero : 1+u+v=0 := by rw [hv]; linear_combination c
    apply (fixed_signed_iff q u v 0 0 mass U V).mpr
    simp [lowerOne,lowerTwo,sumzero]

open Finset Complex
open D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain (Node hx hy)
open D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold (east stereo realization)
open scoped ComplexConjugate Topology

def circleComplex (n : Node) : ℂ := ⟨n.x,n.y⟩

def stereoComplex (t : ℝ) : ℂ := circleComplex (stereo t)

private theorem complex_coords_inj : Function.Injective circleComplex := by
  rintro ⟨x,y,h⟩ ⟨a,b,k⟩ e
  have p := congrArg Complex.re e
  have q := congrArg Complex.im e
  dsimp [circleComplex] at p q
  subst a
  subst b
  rfl

private theorem complex_unit (n : Node) : circleComplex n * conj (circleComplex n)=1 := by
  apply Complex.ext <;> simp [circleComplex,Complex.mul_re,Complex.mul_im]
  · linarith only [n.unit]
  · ring

def positiveRealization (x y : ℂ) := ∃ (p : Fin 3 → ℝ) (z : Fin 3 → ℂ),
  z 0=1 ∧ Function.Injective z ∧ (∀ i, z i*conj (z i)=1) ∧ (∀ i,0<p i) ∧
    (∑ i,p i)=1 ∧ moment p z 1=x ∧ moment p z 2=y

private theorem toComplexRealization (x y : ℂ) (h : realization x.re x.im y.re y.im) :
    positiveRealization x y := by
  obtain ⟨p,n,h0,hn,hp,hm,a,b,c,d⟩ := h
  refine ⟨p,fun i => circleComplex (n i),?_,complex_coords_inj.comp hn,
    fun i => complex_unit _,hp,hm,?_,?_⟩
  · change circleComplex (n 0)=1
    rw [h0]; rfl
  · apply Complex.ext
    · simpa [moment,D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.moment,circleComplex,Complex.mul_re] using a
    · simpa [moment,D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.moment,circleComplex,Complex.mul_im] using b
  · apply Complex.ext
    · simpa [moment,D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.moment,circleComplex,hx,pow_two,
        Complex.mul_re,Complex.mul_im] using c
    · simp [moment,D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.moment,circleComplex,hy,pow_two,
        Complex.mul_re,Complex.mul_im] at d ⊢
      convert d using 1
      apply sum_congr rfl
      intro i _
      ring

def strictCoordinates (a b c d : ℝ) : Prop := 0<a ∧ 0<a*c-b^2 ∧
  a*d^2-2*b*c*d+c^3 < (1-a-2*c)*(a*c-b^2)

private theorem realize_coordinates (x y : ℂ) (h : strictCoordinates
    ((3-4*x.re+y.re)/8) ((2*x.im-y.im)/8) ((1-y.re)/8) ((2*x.im+y.im)/8)) :
    positiveRealization x y := by
  apply toComplexRealization
  have r : realization (1-2*((3-4*x.re+y.re)/8+(1-y.re)/8))
      (2*((2*x.im-y.im)/8+(2*x.im+y.im)/8)) (1-8*((1-y.re)/8))
      (4*((2*x.im+y.im)/8-(2*x.im-y.im)/8)) :=
    (D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold.anchored_circle_quadrature _ _ _ _).1.mpr h
  convert r using 1 <;> ring

private theorem local_ray (x y l k : ℂ) (h : strictCoordinates
    ((3-4*x.re+y.re)/8) ((2*x.im-y.im)/8) ((1-y.re)/8) ((2*x.im+y.im)/8)) :
    ∃ ε : ℝ, 0<ε ∧ positiveRealization (x+ε*l) (y+ε*k) := by
  let a (t : ℝ) := (3-4*(x.re+t*l.re)+(y.re+t*k.re))/8
  let b (t : ℝ) := (2*(x.im+t*l.im)-(y.im+t*k.im))/8
  let c (t : ℝ) := (1-(y.re+t*k.re))/8
  let d (t : ℝ) := (2*(x.im+t*l.im)+(y.im+t*k.im))/8
  let D (t : ℝ) := a t*c t-(b t)^2
  let R (t : ℝ) := (1-a t-2*c t)*D t-(a t*(d t)^2-2*b t*c t*d t+(c t)^3)
  have ha : 0<a 0 := by simpa [a] using h.1
  have hd : 0<D 0 := by simpa [D,a,b,c] using h.2.1
  have hr : 0<R 0 := by simpa [R,D,a,b,c,d] using sub_pos.mpr h.2.2
  have ac : Continuous a := by dsimp [a]; fun_prop
  have dc : Continuous D := by dsimp [D,a,b,c]; fun_prop
  have rc : Continuous R := by dsimp [R,D,a,b,c,d]; fun_prop
  have ev := ((ac.continuousAt.eventually (eventually_gt_nhds ha)).and
    (dc.continuousAt.eventually (eventually_gt_nhds hd))).and
    (rc.continuousAt.eventually (eventually_gt_nhds hr))
  obtain ⟨e,he,⟨ha',hd'⟩,hr'⟩ := ev.exists_gt
  refine ⟨e,he,realize_coordinates _ _ ?_⟩
  simpa [strictCoordinates,a,b,c,d,D,Complex.mul_re,Complex.mul_im]
    using And.intro ha' (And.intro hd' (sub_pos.mp hr'))

open Finset Complex
open D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain (Node hx hy)
open D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold (east stereo realization)
open scoped ComplexConjugate

private theorem anchor_interior (q : Fin 3 → ℝ) (u v : ℂ)
    (U : u*conj u=1) (V : v*conj v=1) (un : u≠1) (vn : v≠1) (uv : u≠v)
    (hp : ∀ i,0<q i) (total : ∑ i,q i=1) :
    let s := moment q (anchor u v) 1
    let t := moment q (anchor u v) 2
    strictCoordinates ((3-4*s.re+t.re)/8) ((2*s.im-t.im)/8)
      ((1-t.re)/8) ((2*s.im+t.im)/8) := by
  let z := anchor u v
  have unit (i : Fin 3) : (z i).re^2+(z i).im^2=1 := by
    have norm : z i*conj (z i)=1 := by fin_cases i <;> simp_all [z,anchor]
    simpa [Complex.mul_re,pow_two] using congrArg Complex.re norm
  let n (i : Fin 3) : Node := ⟨(z i).re,(z i).im,unit i⟩
  have distinct : Function.Injective z := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [z,anchor]
  have design : realization (moment q z 1).re (moment q z 1).im
      (moment q z 2).re (moment q z 2).im := by
    refine ⟨q,n,rfl,fun i j h => distinct (congrArg circleComplex h),hp,total,?_,?_,?_,?_⟩
    · simp [moment,D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.moment,n,Complex.mul_re]
    · simp [moment,D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.moment,n,Complex.mul_im]
    · simp [moment,D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.moment,n,hx,pow_two,Complex.mul_re]
    · simp [moment,D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain.moment,n,hy,pow_two,Complex.mul_im]
      apply sum_congr rfl
      intro i _
      ring
  dsimp only
  apply (D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold.anchored_circle_quadrature _ _ _ _).1.mp
  change realization _ _ _ _
  convert design using 1 <;> dsimp only [z] <;> ring

open Finset Complex
open scoped ComplexConjugate

/-- The observing menu has three positive, distinct nodes and its first node is fixed at 1. -/
def fixedPositiveLaw (read : Observation → ℂ) (q : Fin 3 → ℝ) (u v : ℂ) (A B : ℝ) : Prop :=
  ∀ (p : Fin 3 → ℝ) (z : Fin 3 → ℂ),
    z 0=1 → Function.Injective z → (∀ i,z i*conj (z i)=1) → (∀ i,0<p i) → (∑ i,p i)=1 →
    |(∑ i,p i*normSq (vanish u v (z i)))-measuredGap p z q u v read| ≤
      A*‖discrepancy p z q u v 1‖+B*‖discrepancy p z q u v 2‖

private theorem positive_perturbation (q : Fin 3 → ℝ) (u v l k : ℂ)
    (U : u*conj u=1) (V : v*conj v=1) (un : u≠1) (vn : v≠1) (uv : u≠v)
    (pq : ∀ i,0<q i) (mq : ∑ i,q i=1) :
    ∃ (ε : ℝ) (p : Fin 3 → ℝ) (z : Fin 3 → ℂ), 0<ε ∧ z 0=1 ∧ Function.Injective z ∧
      (∀ i,z i*conj (z i)=1) ∧ (∀ i,0<p i) ∧ (∑ i,p i)=1 ∧
      discrepancy p z q u v 1=ε*l ∧ discrepancy p z q u v 2=ε*k := by
  obtain ⟨ε,he,p,z,hz,hz',unit,pos,mass,m1,m2⟩ :=
    local_ray _ _ l k (anchor_interior q u v U V un vn uv pq mq)
  exact ⟨ε,p,z,he,hz,hz',unit,pos,mass,by simp [discrepancy,m1],by simp [discrepancy,m2]⟩

private theorem scaled_alignment (a : ℂ) (t : ℝ) (ht : 0<t) :
    (a*((t:ℂ)*aligning a)).re=t*‖a‖ ∧ ‖(t:ℂ)*aligning a‖=t := by
  rw [mul_left_comm,Complex.mul_re,norm_mul,((alignment _).property).1,((alignment _).property).2]
  simp [abs_of_pos ht]

private theorem fixed_positive_iff (q : Fin 3 → ℝ) (u v : ℂ) (A B : ℝ)
    (U : u*conj u=1) (V : v*conj v=1) (un : u≠1) (vn : v≠1) (uv : u≠v)
    (pq : ∀ i,0<q i) (mq : ∑ i,q i=1) :
    fixedPositiveLaw reading q u v A B ↔ 2*‖lowerOne u v‖≤A ∧ 2*‖lowerTwo u v‖≤B := by
  constructor
  · intro law
    obtain ⟨t,p,z,ht,hz,hi,unit,pos,mass,h1,h2⟩ :=
      positive_perturbation q u v (aligning (lowerOne u v)) 0 U V un vn uv pq mq
    have a := law p z hz hi unit pos mass
    change |_-gap p z q u v|≤_ at a
    rw [correction p z q u v unit U V mass mq,h1,h2,mul_zero,mul_zero,add_zero,
      (scaled_alignment _ t ht).1,(scaled_alignment _ t ht).2,norm_zero,mul_zero,add_zero] at a
    obtain ⟨s,p',z',hs,hz',hi',unit',pos',mass',h1',h2'⟩ :=
      positive_perturbation q u v 0 (aligning (lowerTwo u v)) U V un vn uv pq mq
    have b := law p' z' hz' hi' unit' pos' mass'
    change |_-gap p' z' q u v|≤_ at b
    rw [correction p' z' q u v unit' U V mass' mq,h1',h2',mul_zero,mul_zero,zero_add,
      (scaled_alignment _ s hs).1,(scaled_alignment _ s hs).2,norm_zero,mul_zero,zero_add] at b
    constructor
    · apply (le_of_mul_le_mul_right · ht)
      linarith only [(le_abs_self _).trans a]
    · apply (le_of_mul_le_mul_right · hs)
      linarith only [(le_abs_self _).trans b]
  · intro h p z _ _ unit _ mass
    exact (fixed_signed_iff q u v A B mq U V).mpr h p z unit mass

open Finset Complex
open scoped Topology ComplexConjugate

private theorem realizesOpen (x y : ℂ) (h : strictCoordinates
    ((3-4*x.re+y.re)/8) ((2*x.im-y.im)/8) ((1-y.re)/8) ((2*x.im+y.im)/8)) :
    ∀ᶠ v in 𝓝 (x,y), positiveRealization v.1 v.2 := by
  let a (v : ℂ × ℂ) := (3-4*v.1.re+v.2.re)/8
  let b (v : ℂ × ℂ) := (2*v.1.im-v.2.im)/8
  let c (v : ℂ × ℂ) := (1-v.2.re)/8
  let d (v : ℂ × ℂ) := (2*v.1.im+v.2.im)/8
  let D (v : ℂ × ℂ) := a v*c v-(b v)^2
  let R (v : ℂ × ℂ) := (1-a v-2*c v)*D v-(a v*(d v)^2-2*b v*c v*d v+(c v)^3)
  have ac : Continuous a := by dsimp [a]; fun_prop
  have dc : Continuous D := by dsimp [D,a,b,c]; fun_prop
  have rc : Continuous R := by dsimp [R,D,a,b,c,d]; fun_prop
  have ht : 0<a (x,y) := h.1
  have hd : 0<D (x,y) := h.2.1
  have hr : 0<R (x,y) := sub_pos.mpr h.2.2
  filter_upwards [ac.continuousAt.eventually (eventually_gt_nhds ht),
    dc.continuousAt.eventually (eventually_gt_nhds hd),
    rc.continuousAt.eventually (eventually_gt_nhds hr)] with v hv hv' hv''
  have s : strictCoordinates (a v) (b v) (c v) (d v) := ⟨hv,hv',sub_pos.mp hv''⟩
  have w := local_ray v.1 v.2 0 0 s
  obtain ⟨e,_,w⟩ := w
  simpa using w

/-- Every sufficiently small change of the two complex moments has an actual
anchored, positive, distinct three-ray realization. -/
private theorem full_moment_neighborhood (q : Fin 3 → ℝ) (u v : ℂ)
    (U : u*conj u=1) (V : v*conj v=1) (un : u≠1) (vn : v≠1) (uv : u≠v)
    (pq : ∀ i,0<q i) (mq : ∑ i,q i=1) :
    ∀ᶠ t in 𝓝 (moment q (anchor u v) 1,moment q (anchor u v) 2),
      positiveRealization t.1 t.2 := by
  exact realizesOpen _ _ (anchor_interior q u v U V un vn uv pq mq)

def calibratedMargin (q : Fin 3 → ℝ) (u v : ℂ) (read : Observation → ℂ) : Prop :=
  ∀ (_ : RiemannHypothesis) {n : ℕ} (packet : ZeroPacket n) (p : Fin n → ℝ),
    (∀ i,0≤p i) → (∑ i,p i)=1 → ∀ three : Fin 3 → Fin n,
    Function.Injective (fun i => (packet (three i)).val) → (∀ t, 0 < p (three t)) →
    let z := fun i => cayleyCoefficient (packet i).val
    let e := fun i => p i*normSq (vanish u v (z i))
    let d₁ := discrepancy p z q u v 1
    let d₂ := discrepancy p z q u v 2
    let B := 2*‖lowerOne u v‖*‖d₁‖ + 2*‖lowerTwo u v‖*‖d₂‖
    let G := measuredGap p z q u v read
    (∃ i, 0<e i ∧ e i-B≤G) ∧
      (∑ i,e i)-B ≤ G ∧ G ≤ (∑ i,e i)+B ∧
      (G = (∑ i,e i)-B ↔
        (lowerOne u v*d₁).re = ‖lowerOne u v‖*‖d₁‖ ∧
        (lowerTwo u v*d₂).re = ‖lowerTwo u v‖*‖d₂‖)

private theorem calibrated_margin (q : Fin 3 → ℝ) (u v : ℂ) (model : ∑ i,q i=1)
    (U : u*conj u=1) (V : v*conj v=1) : calibratedMargin q u v reading := by
  intro rh n packet p nonneg mass three inj pos z e d₁ d₂ B G
  have unit (i : Fin n) : z i*conj (z i)=1 := by
    have line := rh _ (packet i).property.1 (packet i).property.2.1 (packet i).property.2.2
    have norm := (D5.S3.Midline.Cayley.CayleyCriticalLineZetaCriterion.cayley_critical_line_zeta_criterion.1 _).2 line
    simp only [z, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm, one_pow, Complex.ofReal_one]
  obtain ⟨j,positive⟩ := (cayley_moment_error_transfer.2.2 rh packet p q u v
    nonneg (mass.trans model.symm) U V three inj pos).1
  have single := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => p i*normSq (vanish u v (z i)))
    (fun k _ => mul_nonneg (nonneg k) (Complex.normSq_nonneg _)) (Finset.mem_univ j)
  have sharp : fixedErrorLaw reading q u v (2*‖lowerOne u v‖) (2*‖lowerTwo u v‖) :=
    (fixed_signed_iff q u v (2*‖lowerOne u v‖) (2*‖lowerTwo u v‖)
    model U V).mpr ⟨le_rfl,le_rfl⟩
  have b := abs_le.mp (sharp p z unit mass)
  change -B ≤ (∑ i,e i)-G ∧ (∑ i,e i)-G ≤ B at b
  change e j ≤ ∑ i,e i at single
  refine ⟨⟨j,positive,by linarith only [single,b.2]⟩,by linarith only [b.2],
    by linarith only [b.1],?_⟩
  have identity := correction p z q u v unit U V mass model
  change (∑ i,e i)-G = 2*(lowerOne u v*d₁+lowerTwo u v*d₂).re at identity
  rw [Complex.add_re] at identity
  have upper (c w : ℂ) : (c*w).re ≤ ‖c‖*‖w‖ := by
    rw [←norm_mul]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  dsimp only [B]
  constructor
  · intro h
    constructor <;> linarith only [h,identity,upper (lowerOne u v) d₁,upper (lowerTwo u v) d₂]
  · rintro ⟨h₁,h₂⟩
    linarith only [h₁,h₂,identity]

/-- For a fixed pair of unit model phases, the two coefficient norms are attained
coordinatewise. Strictly positive distinct triples also realize an entire moment neighborhood. -/
def fixedAnchorLaw (read : Observation → ℂ) : Prop :=
  (∀ (q : Fin 3 → ℝ) (u v : ℂ), (∑ i,q i)=1 → u*conj u=1 → v*conj v=1 →
    (∀ A B, fixedErrorLaw read q u v A B ↔ 2*‖lowerOne u v‖≤A ∧ 2*‖lowerTwo u v‖≤B) ∧
    (fixedErrorLaw read q u v 0 0 ↔ u^2+u+1=0 ∧ v=u^2) ∧
    (u≠1 → v≠1 → u≠v → (∀ i,0<q i) →
      (∀ A B, fixedPositiveLaw read q u v A B ↔ 2*‖lowerOne u v‖≤A ∧ 2*‖lowerTwo u v‖≤B) ∧
      ∀ᶠ t in 𝓝 (moment q (anchor u v) 1,moment q (anchor u v) 2), positiveRealization t.1 t.2) ∧
    calibratedMargin q u v read) ∧
  ∀ x y : ℂ, positiveRealization x y ↔ strictCoordinates
    ((3-4*x.re+y.re)/8) ((2*x.im-y.im)/8) ((1-y.re)/8) ((2*x.im+y.im)/8)

/-- A circle model calibrates the exact first- and second-moment error coefficients.
Both vanish precisely on the equilateral triad. On every positive distinct model the same
coordinatewise optima hold among anchored, positive, distinct three-point source designs. -/
theorem fixed_anchor_moment_sensitivity : fixedAnchorLaw reading := by
  constructor
  · intro q u v mass U V
    exact ⟨fun A B => fixed_signed_iff q u v A B mass U V,equilateral_only q u v mass U V,
      (fun un vn uv pq => ⟨fun A B => fixed_positive_iff q u v A B U V un vn uv pq mass,
        full_moment_neighborhood q u v U V un vn uv pq mass⟩),calibrated_margin q u v mass U V⟩
  · intro x y
    refine ⟨?_,realize_coordinates x y⟩
    rintro ⟨q,z,hz,inj,unit,pq,mass,rfl,rfl⟩
    have nodes : z=anchor (z 1) (z 2) := by
      funext i
      fin_cases i
      · exact hz
      · rfl
      · rfl
    have ne (i : Fin 3) (hi : i≠0) : z i≠1 := fun h => hi (inj (h.trans hz.symm))
    have separate : z 1≠z 2 := fun h => (by decide : (1:Fin 3)≠2) (inj h)
    have interior := anchor_interior q (z 1) (z 2) (unit 1) (unit 2)
      (ne _ (by decide)) (ne _ (by decide)) separate pq mass
    simpa only [←nodes] using interior

end D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights
